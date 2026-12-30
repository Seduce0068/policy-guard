use std::env;
use std::fs;
use std::io::Write;
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

static COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(prefix: &str) -> Self {
        let id = COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = env::temp_dir().join(format!("pg-pass2-{prefix}-{}-{id}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    let manifest_or_cwd = env::current_dir().expect("cwd");
    if manifest_or_cwd.join(".githooks").is_dir() {
        return manifest_or_cwd;
    }
    panic!("run tests from repository root");
}

fn write_executable(path: &Path, content: &str) {
    fs::write(path, content).expect("write script");
    #[cfg(unix)]
    {
        let mut perms = fs::metadata(path).expect("metadata").permissions();
        perms.set_mode(0o755);
        fs::set_permissions(path, perms).expect("chmod");
    }
}

fn setup_fake_env(root: &Path) -> (PathBuf, PathBuf) {
    let bin_dir = root.join("fake-bin");
    fs::create_dir_all(&bin_dir).expect("mkdir fake-bin");
    let fake_bl = bin_dir.join("betterleaks");
    write_executable(&fake_bl, "#!/usr/bin/env bash\nexit 0\n");

    let pii_file = root.join("pii-patterns.txt");
    fs::write(&pii_file, "# test patterns\nCORP_SECRET_TOKEN_XYZ\n").expect("write pii");
    (bin_dir, pii_file)
}

fn run_git(repo: &Path, args: &[&str]) -> Output {
    Command::new("git")
        .current_dir(repo)
        .args(args)
        .output()
        .expect("run git")
}

fn init_git_repo(repo: &Path) {
    fs::create_dir_all(repo).expect("mkdir repo");
    assert!(run_git(repo, &["init", "-b", "main"]).status.success());
    assert!(
        run_git(repo, &["config", "user.name", "TestUser"])
            .status
            .success()
    );
    assert!(
        run_git(
            repo,
            &[
                "config",
                "user.email",
                "12345+TestUser@users.noreply.github.com",
            ],
        )
        .status
        .success()
    );
}

fn run_pre_commit(repo: &Path, fake_bin: &Path, pii_file: &Path) -> Output {
    let hook = repo_root().join(".githooks/pre-commit");
    let path_env = format!(
        "{}:{}",
        fake_bin.display(),
        env::var("PATH").unwrap_or_default()
    );
    Command::new("bash")
        .arg(&hook)
        .current_dir(repo)
        .env("PATH", path_env)
        .env("HYGIENE_PII_PATTERNS_FILE", pii_file)
        .output()
        .expect("run pre-commit")
}

fn run_pre_push(
    repo: &Path,
    fake_bin: &Path,
    pii_file: &Path,
    remote_name: &str,
    stdin_payload: &str,
) -> Output {
    let hook = repo_root().join(".githooks/pre-push");
    let path_env = format!(
        "{}:{}",
        fake_bin.display(),
        env::var("PATH").unwrap_or_default()
    );
    let mut child = Command::new("bash")
        .arg(&hook)
        .arg(remote_name)
        .current_dir(repo)
        .env("PATH", path_env)
        .env("HYGIENE_PII_PATTERNS_FILE", pii_file)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn pre-push");
    if let Some(mut stdin) = child.stdin.take() {
        stdin
            .write_all(stdin_payload.as_bytes())
            .expect("write stdin");
    }
    child.wait_with_output().expect("wait pre-push")
}

#[test]
fn pre_commit_blocks_double_plus_prefixed_generic_pii() {
    let tmp = TempDir::new("pc-double-plus");
    let (fake_bin, pii_file) = setup_fake_env(tmp.path());
    let repo = tmp.path().join("repo");
    init_git_repo(&repo);

    let pii_line = format!("+/{}/{}/secret\n", "home", "alice");
    fs::write(repo.join("notes.txt"), pii_line).expect("write file");
    assert!(run_git(&repo, &["add", "notes.txt"]).status.success());

    let out = run_pre_commit(&repo, &fake_bin, &pii_file);
    assert!(
        !out.status.success(),
        "pre-commit must block +-prefixed lines containing generic PII; stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn pre_commit_blocks_triple_plus_prefixed_custom_pii() {
    let tmp = TempDir::new("pc-triple-plus");
    let (fake_bin, pii_file) = setup_fake_env(tmp.path());
    let repo = tmp.path().join("repo");
    init_git_repo(&repo);

    fs::write(repo.join("notes.txt"), "++CORP_SECRET_TOKEN_XYZ\n").expect("write file");
    assert!(run_git(&repo, &["add", "notes.txt"]).status.success());

    let out = run_pre_commit(&repo, &fake_bin, &pii_file);
    assert!(
        !out.status.success(),
        "pre-commit must block ++-prefixed lines containing custom PII; stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn pre_commit_blocks_fifo_pii_file_fail_closed() {
    let tmp = TempDir::new("pc-fifo");
    let (fake_bin, _) = setup_fake_env(tmp.path());
    let repo = tmp.path().join("repo");
    init_git_repo(&repo);

    let fifo = tmp.path().join("pii.fifo");
    let mkfifo = Command::new("mkfifo").arg(&fifo).status().expect("mkfifo");
    assert!(mkfifo.success());

    fs::write(repo.join("clean.txt"), "hello world\n").expect("write clean");
    assert!(run_git(&repo, &["add", "clean.txt"]).status.success());

    let out = run_pre_commit(&repo, &fake_bin, &fifo);
    assert!(
        !out.status.success(),
        "pre-commit must reject FIFO PII pattern file without hanging"
    );
}

#[test]
fn pre_commit_allows_clean_staged_change() {
    let tmp = TempDir::new("pc-clean");
    let (fake_bin, pii_file) = setup_fake_env(tmp.path());
    let repo = tmp.path().join("repo");
    init_git_repo(&repo);

    fs::write(repo.join("clean.txt"), "++benign_counter\n").expect("write clean");
    assert!(run_git(&repo, &["add", "clean.txt"]).status.success());

    let out = run_pre_commit(&repo, &fake_bin, &pii_file);
    assert!(
        out.status.success(),
        "pre-commit should allow clean commit; stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn pre_push_blocks_double_plus_prefixed_pii() {
    let tmp = TempDir::new("pp-double-plus");
    let (fake_bin, pii_file) = setup_fake_env(tmp.path());
    let repo = tmp.path().join("repo");
    init_git_repo(&repo);

    fs::write(repo.join("base.txt"), "base\n").expect("write base");
    assert!(run_git(&repo, &["add", "base.txt"]).status.success());
    assert!(run_git(&repo, &["commit", "-m", "base"]).status.success());
    let base_sha = String::from_utf8(run_git(&repo, &["rev-parse", "HEAD"]).stdout)
        .expect("utf8")
        .trim()
        .to_string();

    let leak = format!("++node.{}.{}\n", "ts", "net");
    fs::write(repo.join("base.txt"), leak).expect("write leak");
    assert!(run_git(&repo, &["add", "base.txt"]).status.success());
    assert!(
        run_git(&repo, &["commit", "-m", "add leak"])
            .status
            .success()
    );
    let head_sha = String::from_utf8(run_git(&repo, &["rev-parse", "HEAD"]).stdout)
        .expect("utf8")
        .trim()
        .to_string();

    let payload = format!("refs/heads/main {head_sha} refs/heads/main {base_sha}\n");
    let out = run_pre_push(&repo, &fake_bin, &pii_file, "origin", &payload);
    assert!(
        !out.status.success(),
        "pre-push must block +-prefixed PII lines; stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn pre_push_blocks_evil_merge_introducing_pii() {
    let tmp = TempDir::new("pp-evil-merge");
    let (fake_bin, pii_file) = setup_fake_env(tmp.path());
    let repo = tmp.path().join("repo");
    init_git_repo(&repo);

    fs::write(repo.join("a.txt"), "init\n").expect("write init");
    assert!(run_git(&repo, &["add", "a.txt"]).status.success());
    assert!(run_git(&repo, &["commit", "-m", "init"]).status.success());
    let base_sha = String::from_utf8(run_git(&repo, &["rev-parse", "HEAD"]).stdout)
        .expect("utf8")
        .trim()
        .to_string();

    assert!(run_git(&repo, &["checkout", "-b", "side"]).status.success());
    fs::write(repo.join("b.txt"), "side\n").expect("write side");
    assert!(run_git(&repo, &["add", "b.txt"]).status.success());
    assert!(run_git(&repo, &["commit", "-m", "side"]).status.success());

    assert!(run_git(&repo, &["checkout", "main"]).status.success());
    fs::write(repo.join("c.txt"), "main\n").expect("write main");
    assert!(run_git(&repo, &["add", "c.txt"]).status.success());
    assert!(run_git(&repo, &["commit", "-m", "main"]).status.success());

    assert!(
        run_git(&repo, &["merge", "--no-commit", "--no-ff", "side"])
            .status
            .success()
    );
    fs::write(repo.join("evil.txt"), "CORP_SECRET_TOKEN_XYZ\n").expect("write evil");
    assert!(run_git(&repo, &["add", "evil.txt"]).status.success());
    assert!(
        run_git(&repo, &["commit", "-m", "merge side"])
            .status
            .success()
    );
    let merge_sha = String::from_utf8(run_git(&repo, &["rev-parse", "HEAD"]).stdout)
        .expect("utf8")
        .trim()
        .to_string();

    let payload = format!("refs/heads/main {merge_sha} refs/heads/main {base_sha}\n");
    let out = run_pre_push(&repo, &fake_bin, &pii_file, "origin", &payload);
    assert!(
        !out.status.success(),
        "pre-push must catch PII introduced in a merge commit; stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn pre_push_blocks_fifo_pii_file_fail_closed() {
    let tmp = TempDir::new("pp-fifo");
    let (fake_bin, _) = setup_fake_env(tmp.path());
    let repo = tmp.path().join("repo");
    init_git_repo(&repo);

    let fifo = tmp.path().join("pii.fifo");
    assert!(
        Command::new("mkfifo")
            .arg(&fifo)
            .status()
            .expect("mkfifo")
            .success()
    );

    let out = run_pre_push(&repo, &fake_bin, &fifo, "origin", "");
    assert!(
        !out.status.success(),
        "pre-push must reject FIFO PII pattern file without hanging"
    );
}

#[test]
fn pre_commit_fails_closed_on_invalid_pii_regex() {
    let tmp = TempDir::new("pc-bad-regex");
    let (fake_bin, _) = setup_fake_env(tmp.path());
    let bad_pii = tmp.path().join("bad-pii.txt");
    fs::write(&bad_pii, "[unclosed\n").expect("write invalid regex");

    let repo = tmp.path().join("repo");
    init_git_repo(&repo);
    fs::write(repo.join("clean.txt"), "hello world\n").expect("write clean");
    assert!(run_git(&repo, &["add", "clean.txt"]).status.success());

    let out = run_pre_commit(&repo, &fake_bin, &bad_pii);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success(),
        "pre-commit must fail closed on invalid PII regex; stderr={stderr}"
    );
    assert!(
        stderr.contains("[pre-commit][BLOCK]"),
        "expected block diagnostic on stderr; stderr={stderr}"
    );
}

#[test]
fn pre_push_fails_closed_on_invalid_pii_regex() {
    let tmp = TempDir::new("pp-bad-regex");
    let (fake_bin, _) = setup_fake_env(tmp.path());
    let bad_pii = tmp.path().join("bad-pii.txt");
    fs::write(&bad_pii, "[unclosed\n").expect("write invalid regex");

    let repo = tmp.path().join("repo");
    init_git_repo(&repo);
    fs::write(repo.join("base.txt"), "base\n").expect("write base");
    assert!(run_git(&repo, &["add", "base.txt"]).status.success());
    assert!(run_git(&repo, &["commit", "-m", "base"]).status.success());
    let base_sha = String::from_utf8(run_git(&repo, &["rev-parse", "HEAD"]).stdout)
        .expect("utf8")
        .trim()
        .to_string();

    fs::write(repo.join("base.txt"), "clean update\n").expect("write update");
    assert!(run_git(&repo, &["add", "base.txt"]).status.success());
    assert!(run_git(&repo, &["commit", "-m", "clean"]).status.success());
    let head_sha = String::from_utf8(run_git(&repo, &["rev-parse", "HEAD"]).stdout)
        .expect("utf8")
        .trim()
        .to_string();

    let payload = format!("refs/heads/main {head_sha} refs/heads/main {base_sha}\n");
    let out = run_pre_push(&repo, &fake_bin, &bad_pii, "origin", &payload);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success(),
        "pre-push must fail closed on invalid PII regex; stderr={stderr}"
    );
    assert!(
        stderr.contains("[pre-push][BLOCK]"),
        "expected block diagnostic on stderr; stderr={stderr}"
    );
}

#[test]
fn hooks_strip_indented_comments_and_match_s_prefixed_patterns_portably() {
    let tmp = TempDir::new("hooks-posix-space");
    let (fake_bin, _) = setup_fake_env(tmp.path());
    let pii_file = tmp.path().join("pii-posix.txt");
    // Indented comments containing invalid regex syntax must be stripped via POSIX [[:space:]],
    // while valid patterns starting with 's' must remain active (regression for BSD grep `\s`).
    fs::write(
        &pii_file,
        "   # [unclosed indented comment\n\t# tabbed comment\n   \nsecret_corp_token\n",
    )
    .expect("write pii");

    let repo = tmp.path().join("repo");
    init_git_repo(&repo);

    fs::write(repo.join("base.txt"), "base\n").expect("write base");
    assert!(run_git(&repo, &["add", "base.txt"]).status.success());
    let pc_clean = run_pre_commit(&repo, &fake_bin, &pii_file);
    assert!(
        pc_clean.status.success(),
        "pre-commit must allow clean change with indented comments; stderr={}",
        String::from_utf8_lossy(&pc_clean.stderr)
    );
    assert!(run_git(&repo, &["commit", "-m", "base"]).status.success());
    let base_sha = String::from_utf8(run_git(&repo, &["rev-parse", "HEAD"]).stdout)
        .expect("utf8")
        .trim()
        .to_string();

    fs::write(repo.join("base.txt"), "still clean\n").expect("write clean2");
    assert!(run_git(&repo, &["add", "base.txt"]).status.success());
    assert!(run_git(&repo, &["commit", "-m", "clean2"]).status.success());
    let clean_sha = String::from_utf8(run_git(&repo, &["rev-parse", "HEAD"]).stdout)
        .expect("utf8")
        .trim()
        .to_string();
    let clean_payload = format!("refs/heads/main {clean_sha} refs/heads/main {base_sha}\n");
    let pp_clean = run_pre_push(&repo, &fake_bin, &pii_file, "origin", &clean_payload);
    assert!(
        pp_clean.status.success(),
        "pre-push must allow clean commit with indented comments; stderr={}",
        String::from_utf8_lossy(&pp_clean.stderr)
    );

    fs::write(repo.join("leak.txt"), "secret_corp_token\n").expect("write leak");
    assert!(run_git(&repo, &["add", "leak.txt"]).status.success());
    let pc_block = run_pre_commit(&repo, &fake_bin, &pii_file);
    assert!(
        !pc_block.status.success(),
        "pre-commit must block s-prefixed PII pattern"
    );
    assert!(run_git(&repo, &["commit", "-m", "leak"]).status.success());
    let leak_sha = String::from_utf8(run_git(&repo, &["rev-parse", "HEAD"]).stdout)
        .expect("utf8")
        .trim()
        .to_string();
    let leak_payload = format!("refs/heads/main {leak_sha} refs/heads/main {clean_sha}\n");
    let pp_block = run_pre_push(&repo, &fake_bin, &pii_file, "origin", &leak_payload);
    assert!(
        !pp_block.status.success(),
        "pre-push must block s-prefixed PII pattern"
    );
}

#[test]
fn hooks_avoid_gnu_only_backslash_s_and_process_substitution() {
    for rel in [".githooks/pre-commit", ".githooks/pre-push"] {
        let content = fs::read_to_string(repo_root().join(rel)).expect("read hook");
        assert!(
            !content.contains(r"\s"),
            "{rel} must use POSIX [[:space:]] instead of GNU-only \\s"
        );
        assert!(
            !content.contains("<("),
            "{rel} must use mktemp+trap instead of process substitution <(...)"
        );
    }
}

#[test]
fn lean_kernel_enforces_privilege_isolation_and_fail_closed() {
    let bin = repo_root().join(".lake/build/bin/policy-guard-lean");
    if !bin.is_file() {
        return;
    }

    // human-approved cannot bypass public commitPush without betterleaks (hard deny)
    let out = Command::new(&bin)
        .args([
            "--action",
            "commitPush",
            "--public",
            "--sanitized-passed",
            "--author-anonymous",
            "--human-approved",
            "--recoverable",
        ])
        .output()
        .expect("run lean binary");
    assert_eq!(out.status.code(), Some(1));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("\"decision\":\"deny\""), "stdout={stdout}");

    // human-approved cannot bypass deploy without betterleaks (hard deny)
    let out_deploy = Command::new(&bin)
        .args(["--action", "deploy", "--tests-passed", "--human-approved"])
        .output()
        .expect("run lean binary");
    assert_eq!(out_deploy.status.code(), Some(1));
    let stdout_deploy = String::from_utf8_lossy(&out_deploy.stdout);
    assert!(
        stdout_deploy.contains("\"decision\":\"deny\""),
        "stdout={stdout_deploy}"
    );

    // recoverable cannot bypass secretExport
    let out_secret = Command::new(&bin)
        .args(["--action", "secretExport", "--recoverable"])
        .output()
        .expect("run lean binary");
    assert_eq!(out_secret.status.code(), Some(1));
    let stdout_secret = String::from_utf8_lossy(&out_secret.stdout);
    assert!(
        stdout_secret.contains("\"decision\":\"force_ask\""),
        "stdout={stdout_secret}"
    );

    // creator-preflight masters/ writes hard-deny even with human approval or recoverable
    let out_master = Command::new(&bin)
        .args([
            "--action",
            "creatorMasterWrite",
            "--creator-preflight-project",
            "--masters-path-target",
            "--human-approved",
            "--recoverable",
        ])
        .output()
        .expect("run lean binary");
    assert_eq!(out_master.status.code(), Some(1));
    let stdout_master = String::from_utf8_lossy(&out_master.stdout);
    assert!(
        stdout_master.contains("\"decision\":\"deny\""),
        "stdout={stdout_master}"
    );
    assert!(
        stdout_master.contains("mastersReadOnly"),
        "stdout={stdout_master}"
    );

    // Without both creator-project scope and masters-path fact the action stays allowed
    let out_master_scope_missing = Command::new(&bin)
        .args(["--action", "creatorMasterWrite", "--masters-path-target"])
        .output()
        .expect("run lean binary");
    assert_eq!(out_master_scope_missing.status.code(), Some(0));
    let stdout_scope_missing = String::from_utf8_lossy(&out_master_scope_missing.stdout);
    assert!(
        stdout_scope_missing.contains("\"decision\":\"allow\""),
        "stdout={stdout_scope_missing}"
    );

    // unknown flag fails closed with exit code 2
    let out_bad = Command::new(&bin)
        .args(["--action", "readOnly", "--bogus-flag"])
        .output()
        .expect("run lean binary");
    assert_eq!(out_bad.status.code(), Some(2));
}
