# Verification record and review guide

## Weak PDE extension

The internal archive label v4 refers to the proof accompanying the first Hexagon submission. The extension adds 12 proof modules to the 113 modules from [633e72b](https://github.com/GamboaDd27/robin-triangle-isospectrality/commit/633e72b28e2f55cd4f2297d77fd301f651850c25). Version 2 revises the manuscript while retaining the original 113 proof modules and all certificate data. The local replay and exact arithmetic checks were repeated during preparation of this version. Their outputs matched the transcripts below.

| Local check | Result | Evidence |
| --- | --- | --- |
| Sequential build with warnings as errors | 125 project modules | [Build](weak-pde-build.txt) |
| Explicit theorem statements and transitive dependency checks | 25 declarations audited, only `propext`, `Classical.choice` and `Quot.sound` allowed | [Checks](CheckPhysical.lean) |
| Kernel replay against 40 direct external imports | 3,558 declarations read, zero project axioms, 47 named results confirmed | [Replay](weak-pde-replay.txt) |
| Omissions and additional module checks | Same 11 compiler helpers as v4, 15 modules checked with `leanchecker` | [Replay](weak-pde-replay.txt) |
| Exact numerical appendix | All eight witnesses passed again | [Arithmetic](source-run.txt) |

The local checks used Lean 4.37.0 and existing Mathlib dependencies. GitHub Actions runs the dependency installation, build and replay on a hosted runner. The local transcripts are evidence for this revision only. The status of a subsequent push is available in [Actions](https://github.com/GamboaDd27/robin-triangle-isospectrality/actions/workflows/lean-ci.yml).

### How to audit the claim

1. Read the ordinary-function equivalence and the explicit physical integrals in [CheckPhysical.lean](CheckPhysical.lean). The same file checks the area against Lebesgue measure and the three squared edge speeds against their Cartesian derivatives. Compare the quantifiers in `localized_pair` and `weak_pair`. These tests elaborate against the proved declarations and are outside the proof library.
2. Follow the [proof map](FORMALIZATION.md) from the smoothing estimates to the full physical domain. The main pair theorem and the identification of that domain are checked separately. An axiom report alone cannot tell whether a definition matches the intended mathematics.
3. Run the commands in [README.md](README.md). The replay script fails on missing statements, unexpected axiom dependencies in the audited declarations, new project axioms, or changes to the list of skipped helpers. It replays all eligible project declarations against their external dependencies using Lean's own kernel.

Two local negative controls exercised the new checks. Raising the requested fourth gap to `0.04828628` in a temporary statement failed type checking. Adding a temporary axiom to the dependency audit produced the expected rejection. Neither change is part of the proof sources.

## Archived v4 proof audit

The remaining sections describe the original checks during preparation of the article. The alternative computations use the same input data. They do not constitute outside peer review. This bundle retains the original transcripts and provides a new `SHA256SUMS` manifest covering the v2 files.

| Check | Recorded outcome | Evidence |
| --- | --- | --- |
| Fresh project compilation against available Lean/mathlib dependencies | All 113 Lean modules passed with warnings treated as errors | lean-run.txt |
| Axiom reports | 121 total. Nine have no dependencies and 112 use only propext, Classical.choice and Quot.sound | lean-run.txt |
| Kernel replay against external dependencies | 3,218 distinct declarations read, zero project axioms, 34 direct external imports, 22 named results confirmed | project-replay.txt |
| Explicit replay omissions | 11 generated implementation helpers, no theorems | replay-omissions.txt |
| Additional module checker | Ten selected modules passed | leanchecker.txt |
| Altered coefficient with original claimed products | Rejected as required | mutation-run.txt |
| Standard-library calculation from the manuscript source | All eight witnesses, band constants, slopes, separation and error bounds passed | source-run.txt |
| Direct polynomial antiderivatives | All eight records of 17 entries matched the literal Lean tables | local/compare-run.txt |
| Exact tensor quadrature | Residual and slope enclosures passed | local/adversary-run.txt |
| Additional rational inequalities | Fourth-mode and cube error bounds passed | local/check-run.txt |

Each source under Lean/ matched the source used to build its compiled file. The module names in the Lake configuration, the check script, the build log and the source tree agree. The project proof sources passed a scan for placeholders, added axioms, native decision calls and unsafe overrides. The independent checks of theorem types and kernel dependencies are more informative than this text scan alone.

Run the commands in README.md from a fresh extraction. To reproduce the deliberately invalid input test after compiling, run the following from Lean/.

```sh
lake env python3 ../mutation_test.py
```

This makes a temporary copy of CoeffA1.lean. It changes the constant numerator of p from 3214488931782080123563828049072 to 3214488931782080123563828049073. It requires a particular decision-procedure rejection, so a missing dependency or unrelated compiler error fails the test. Formatting the diagnostic for the intentionally false statement can consume several GiB. Run it separately from other large computations.

## What the archived replay establishes

After loading external imports, ReplayProject.lean verifies that none of the project modules belongs to that environment. It rejects added project axioms, passes the collected declarations to the Lean kernel replay facility and checks the named conclusions in the resulting environment. ListOmissions.lean inventories the declarations skipped by the replay facility. Ten are generated partial recursion implementations ending in `._unsafe_rec`. The other is the generated constructor-index helper `Robin.Poly.Region.ctorIdx._impl`. Logical definitions and theorem proofs are checked without these implementation helpers. A second tool, leanchecker, replays ten modules against their imports.

All these Lean checks rely on the Lean kernel and the external library environment. Replay does not provide a different proof assistant or a re-verification of mathlib. The prebuilt dependency environment was available locally. The network installation of the pinned toolchain and dependencies was not tested. None of the Python scripts participates in Lean proof checking.

## Numerical details worth inspecting

- The physical vertices are (0,0), (U,0) and (W,V). The diagonal conormal for unit edge parameter is (V,U−W). A second factor of √2 would be erroneous. The physical area is UV/2, while the reference-form divisor is UV.
- The coefficient at JSON position [i][j] is the numerator at sⁱtʲ with denominator 10³⁰. The arrays in Lean use row j and column i. The fields fx and fy are the two Cartesian flux components. The trial derivative is computed from c.
- For each witness, 18 bulk products and 6 products on each of three edges enter 17 reduced fields. Pairings are evaluated in exact integers. Edge lengths and their inverses are bounded separately. The first three rows use residual bounds of 4.3 × 10⁻⁶ at the centers before transport. Mode four uses 8.1 × 10⁻⁶.
- The fifth-mode lower bound is independent of the trial degree. The four-band estimate at 161.001 applies to the entire completed space after density. Form comparison gives the uniform lower bound 161 in the unit-parameter boxes.
- The gap lower bounds are 27, 27, 41 and 14. The linear part uses the signed columns ∂U of A, −∂U of B and −∂V of B. The inverse row-sum bound is 31.
- Exact arithmetic gives a uniform sup error at most 23803/10¹⁴. Multiplication by 31 gives 737893/10¹⁴, strictly less than 10⁻⁸. The resulting lower bound for the unit-parameter fourth difference is 241431351363/5000000000000, or 0.0482862702726.
- Only an existential point is certified. Rounding the centers or solving a floating-point problem at higher precision cannot replace the fixed point argument.

## Discovery and release

The numerical search and discovery programs were rerun with one BLAS thread, NumPy 2.3.5 and SciPy 1.17.0. They reproduced the printed centers and local/data.json in this environment. The supplied arrays determine all later checks. The pdfLaTeX submission archive contains only main.tex and pair.pdf. The manuscript compiles with shell escape disabled. Its rendered pages and extracted text agreed with the reviewed copy. The numerical appendix is part of the source file, outside the typeset text.

