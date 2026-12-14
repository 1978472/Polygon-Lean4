# Reproducibility

Use the repository root containing lakefile.toml. The only proof dependencies are the official Lean toolchain in lean-toolchain and the revisions in lake-manifest.json. The root Mathlib revision is f897ebcf72cd16f89ab4577d0c826cd14afaafc7 (v4.24.0). No Python package is needed for the build audit. Use Python 3.7+ and Git.

On a new machine use [Elan](https://github.com/leanprover/elan) or the matching official Lean binaries. Ensure lake, lean, curl, tar and python are available. Initial dependency and cache fetches require network access. On Windows run from PowerShell with the project as the current directory.

    .\check.ps1

On Linux or macOS with Elan and Python 3, or for manual inspection, run these commands. A full cache fetch uses more disk space than the selected imports in check.ps1.

    lake build proofwidgets:release
    lake exe cache get
    lake build
    python3 audit.py
    lake env lean --run Replay.lean

The audit runs lake build followed by lake env lean Audit.lean. Expect AUDIT PASS 96 and REPLAY PASS modules=24. To inspect a statement, use #print Polygon.main_inequality in a separate file importing Polygon. If editing the theorem set, review the changes before regenerating Audit.lean with python audit.py --generate.

## Troubleshooting

If ProofWidgets fails, run lake -v build proofwidgets:release, inspect the tag and GitHub release URL, then retry the cache. For this revision the proofwidgets commit corresponds to v0.0.74. Keep the manifest fixed. Do not regenerate dependencies against master. On Windows a short root path is preferable.

## Separate finite checks

From Verification in the release package, run the four Python scripts individually with assertions enabled. The measured baseline was Python 3.7.0 with SymPy 1.1.1 and mpmath 1.0.0. Use a separate environment. The crosscheck script skips local evidence-folder integrity checks when that folder is absent. No numerical script is called by the proof.

The supplied PDFs were printed from matching HTML using KaTeX 0.16.22 and Chrome. The editable .tex files share the same text and formulas. Use XeLaTeX with amsmath, amssymb and ctex for the Chinese manuscript. TeX pagination may differ. This release did not execute a TeX engine.

The optional GitHub Actions template is stored in ci/verify.yml. It is inactive in this release.
