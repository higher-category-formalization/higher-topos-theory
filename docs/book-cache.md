# Verifying a Book cache

The Linux x86-64 cache is an optional starting point for a disposable checkout.
It contains Book module outputs from `.lake/build/lib/lean` and the generated
C files, optional bitcode and hashes from `.lake/build/ir`. Each module's
[Lake 4.36 trace](https://github.com/leanprover/lean4/blob/v4.36.0/src/lake/Lake/Build/ModuleArtifacts.lean)
determines the required files. Setup JSON, dependencies, tests and examples
stay out of the archive. Treat compiled modules as executable code. Keep a
clean independent build for the final checks.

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
checkout of that main commit. Prepare the pinned dependencies separately.
Start without Book outputs, alternative Book caches or symlinks under
`.lake/build`. Use a new private directory outside the checkout for each
download. Keep the archive unchanged between verification and extraction.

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
python3 -B -m ci.book_cache --check-archive "$archive"
tar --zstd --no-same-owner --no-same-permissions -xf "$archive"
lake --no-build --wfail build HigherToposTheory
lake --wfail build
lake env lean tests/AxiomAudit.lean
```

Stop on a missing attestation, a mismatch, unsupported flags or an unexpected
archive path. Run as an unprivileged user. The archive check verifies the
checkout, locks, resolved compiler and full member list against source paths
and trace records. Trust comes from the preceding attestation. A successful
`--no-build` probe demonstrates reuse on this checkout. Record any target
that needs rebuilding and investigate before rollout. Keep the separate
full build and audit even if the probe passes. A mirror can
serve these exact bytes if the same verification succeeds. A checksum from
an unverified mirror alone gives no authentication. This procedure does not
retroactively authenticate earlier experimental archives.
