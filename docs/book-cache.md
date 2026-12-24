# Verifying a Book cache

The Linux x86-64 cache is an optional starting point for a disposable checkout.
It contains Book module outputs from `.lake/build/lib/lean`. Obtain dependencies
separately. Treat compiled modules as executable code. Keep a clean independent
build for the final checks.

## Maintainer rollout

Leave repository variable `HTT_CACHE_MODE` unset to disable the build.
Set it to `pilot` and dispatch **Attested Book cache** on official main once.
Check storage, wall time, space at peak, signature verification, a clean build
on a second checkout and the amount of actual reuse. The pinned toolchain and
Mathlib lock must pass the existing checks. Revisit the pins when upgrading.

After the pilot, `publish` enables a run per main push. The workflow keeps
separate attempts for five days. Check Actions storage and build cost before
enabling. Unset the variable to stop new builds. Forks and PRs cannot publish
through this workflow. The signing job has no checkout and runs only after
the clean build, axiom audit and upload. The signature covers the archive.
The adjacent metadata and checksum help diagnose problems.

## Recipient checks

Use a recent GitHub CLI with the verification flags below. Choose a successful
run of `book-cache.yml` in the official repository for the exact main SHA, then
set RUN and ATTEMPT to the run ID and attempt number. Start on a clean, trusted
checkout of that main commit. Use a new directory for each download.

```bash
set -euo pipefail
repo=higher-category-formalization/higher-topos-theory
sha=$(git rev-parse HEAD)
tmp=$(mktemp -d)
gh run download "$RUN" -R "$repo" -D "$tmp" -n "htt-$sha-linux-x64-$ATTEMPT"
archive="$tmp/htt-$sha-linux-x64.tar.zst"
gh attestation verify "$archive" -R "$repo" \
  --signer-workflow "$repo/.github/workflows/book-cache.yml" \
  --source-ref refs/heads/main --source-digest "$sha" --deny-self-hosted-runners
tar --zstd -tf "$archive" | head -n 20 || exit 1
```

Stop on a missing attestation, a mismatch, unsupported flags or an unexpected
archive path. In a disposable Linux checkout with the same toolchain and locks,
extract the verified archive as an unprivileged user with
`tar --zstd --no-same-owner --no-same-permissions -xf "$archive"`. Run
`lake --wfail build` and `lake env lean tests/AxiomAudit.lean`. A mirror can
serve these exact bytes if the same verification succeeds. A checksum from
an unverified mirror alone gives no authentication. This procedure does not
retroactively authenticate earlier experimental archives.
