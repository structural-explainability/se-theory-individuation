# Changelog

<!-- markdownlint-disable MD024 -->

All notable changes to this project will be documented in this file.

The format is based on **[Keep a Changelog](https://keepachangelog.com/en/1.1.0/)**
and this project adheres to **[Semantic Versioning](https://semver.org/spec/v2.0.0.html)**.

---

## [Unreleased]

### Changed

- Docs deployment calls one shared workflow in the organization's `.github`
  repository. It uses no caches, so that old files are never published.
- The release procedure links to the one that every theory shares. Releases no
  longer wait for the docs deployment.

---

## [0.6.0] - 2026-12-29

### Changed

- Updated `mathlib-mini` to v0.3.0, Neutral Substrate to v0.15.0, and Persistence
  to v0.11.0. Proofs in `BoundaryCompatibility` follow the new order of the
  `Generated` cases.
- Updated Lean to v4.37.1 in the library and `lint/`, with Batteries v4.37.0
  in `lint/`. Batteries has no v4.37.1 tag.
- The lint driver imports `Batteries.Linter` in place of the deprecated
  `Batteries.Tactic.Lint`, and no longer has a `module` header, which hid
  theorem proofs from the linters. The list of linters is unchanged. One of
  them, `unusedHavesSuffices`, finds nothing at present, because Batteries has
  turned its test off.
- Updated the shared project files with `pup-up`.
- Docs deployment uses no caches, so that old files are never published.
- The release procedure no longer waits for the docs deployment before tagging.

---

## [0.5.0] - 2026-12-27

### Added

- Leanguish pages on the documentation site, one for each Lean file,
  updated after every push.
- Introduction and recommended starting points for the Leanguish pages,
  in `reference/leanguish.toml`.

### Changed

- Uses Neutral Substrate v0.14.0 and Persistence v0.10.0.

---

## [0.4.0] - 2026-12-22

### Added

- **Refinery models** (`src/se_theory_individuation/models/refinery/`): the
  three-atom domain-change example as a partial domain, with eligibility as
  Refinery's existence (checked by se-formal-model-kit-java 0.2.0 or later;
  needs Java 25 or later).
  - **Theoretical finding:** statuses that depend on which atoms exist are
    expressible through `IND.DEF.WITHIN`; excluding a candidate atom whose bonds
    would cross a boundary follows from the existing `Within`, `Required`, and
    `Consistent` results (an argument, not a new Lean theorem).
  - **Computational evidence:** all ten tasks observed as predicted, with
    expected outcomes written before the first run. While the candidate's
    eligibility is open, a~c is undetermined; making it eligible makes a~c
    required; keeping a and c apart, or a boundary between them, propagates
    that the candidate is not eligible. Bounded evidence on one carrier.
  - **Consequence:** the Persistence open question on existence-relative status
    is resolved through `IND.DEF.WITHIN`. Domain eligibility remains the
    responsibility of Individuation; Persistence retains its fixed-carrier
    semantics.
  - Retrospective (domain observed) and prospective (domain chosen) readings use
    the same `Within` statuses.

### Changed

- Depends on se-theory-persistence `v0.8.0` (was `v0.7.0`). No Lean source changes were needed.

---

## [0.3.0] - 2026-12-19

### Highlights

- **Inclusion of atoms preserves, and does not reflect.** When the eligible
  domain grows, Required and Forbidden carry; when it shrinks, Consistent and
  Undetermined carry, all proved in Lean. Each other direction fails on as few
  as three atoms: adding one atom can make a pair required and cross a boundary
  that held among the original atoms.

### Added

- `SE.Individuation.Structural.DomainChange`: `Within`, with
  `required_within_mono`, `forbidden_within_mono`, `consistent_within_anti`,
  and `undetermined_within_anti`.
- `SETest.Individuation.DomainChange`: a three-atom example in which
  connectivity and consistency are not reflected from the larger domain.
- **Alloy model** (`src/se_theory_individuation/models/alloy/`):
  `domain_change.als` checks each status in both directions and brackets the
  smallest carrier for each failure. Checked by `se-formal-model-kit-java`.
- `ci-formal-models.yml`: checks the Alloy scenarios on push and pull request.

### Changed

- Updated supporting files.
- Standing rules moved from `DOUBTS.md` (Register 3, entries marked
  STANDING RULES) to a new `DECISIONS.md`, following the SE Research Doubts
  Standard: doubts record open questions, decisions record standing rules.
  Entries are renumbered `SR-001` onward; their text is unchanged, with
  Concern, Current Knowledge, and Standing Rules headed Context, Basis, and
  Rules. `DOUBTS.md` Register 3 now points to `DECISIONS.md`.

---

## [0.2.1] - 2026-10-30

### Updated

- Updated the Lean toolchain (see `lean-toolchain`).
- `rel.ps1`: added `lake clean`, `CITATION.cff` validation, and Markdown lint.
- `ci-lean.yml`: added `CITATION.cff` validation, SE manifest validation,
  Markdown lint, and cancellation of superseded runs on the same branch.
- `leanchecker` and the axiom audit are skipped in this repo because it
  depends on other SE theory packages. A source scan for `axiom`
  declarations and `native_decide` runs instead.

---

## [0.2.0] - 2026-10-26

### Changed

- updated description of limits
- updated manifest file
- updated status of CHEM-01 research contract
- Updated license notice.
- Added headers to Lean files.

---

## [0.1.1] - 2026-10-18

### Updated

- Documentation: filled the Individuation overview, dependency,
  coverage, and scope sections in the docs index and README.

---

## [0.1.0] - 2026-10-18

### Added

- Initial Lean 4 formalization of foundational individuation theory under `SE.Individuation`.
- Reference artifacts: `theory-reference.toml` and associated registries.

---

## Notes on versioning and releases

- We use **SemVer**:
  - **MAJOR** - breaking changes
  - **MINOR** - backward-compatible additions
  - **PATCH** - fixes, documentation, tooling
- Versions are driven by git tags.
- Tag `vX.Y.Z` to release.
- During `0.x` development, breaking formal-surface changes
  may occur in a **MINOR** release.

## Release Procedure (Required)

Every theory uses the same steps, so they are kept in one place:
[Release Procedure](https://github.com/structural-explainability/.github/blob/main/CONTRIBUTING.md#release-procedure-maintainers).

## Only As Needed (delete a tag)

```shell
git tag -d vX.Y.Z
git push origin :refs/tags/vX.Y.Z
```

## Links

[Unreleased]: https://github.com/structural-explainability/se-theory-individuation/compare/v0.6.0...HEAD
[0.6.0]: https://github.com/structural-explainability/se-theory-individuation/releases/tag/v0.6.0
[0.5.0]: https://github.com/structural-explainability/se-theory-individuation/releases/tag/v0.5.0
[0.4.0]: https://github.com/structural-explainability/se-theory-individuation/releases/tag/v0.4.0
[0.3.0]: https://github.com/structural-explainability/se-theory-individuation/releases/tag/v0.3.0
[0.2.1]: https://github.com/structural-explainability/se-theory-individuation/releases/tag/v0.2.1
[0.2.0]: https://github.com/structural-explainability/se-theory-individuation/releases/tag/v0.2.0
[0.1.1]: https://github.com/structural-explainability/se-theory-individuation/releases/tag/v0.1.1
[0.1.0]: https://github.com/structural-explainability/se-theory-individuation/releases/tag/v0.1.0
