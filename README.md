# The first three Robin eigenvalues do not determine a triangle

[![Lean verification](https://github.com/GamboaDd27/robin-triangle-isospectrality/actions/workflows/lean-ci.yml/badge.svg?branch=main)](https://github.com/GamboaDd27/robin-triangle-isospectrality/actions/workflows/lean-ci.yml)
![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0-blue)
![Manuscript CC BY 4.0](https://img.shields.io/badge/manuscript-CC%20BY%204.0-blue)

**David Fernando Gamboa Salazar**

A computer-assisted result in inverse spectral geometry, with a Lean 4 formalization of the positive-parameter Robin nonuniqueness theorem.

- **Preprint** — [The first three Robin eigenvalues do not determine a triangle (PDF)](paper/Robin-triangles-v4.pdf)
- **Hexagon Math** — `hexagon:2612.05669`, submitted December 21, 2026 ([Hexagon](https://hexagonmath.org/))
- **Main Lean theorem** — [`Robin.WeakModes.weak_pair`](Lean/SimpleModes.lean)
- **Technical documentation** — [formalization map](FORMALIZATION.md) · [verification record](AUDIT.md)

## Mathematical result

For every fixed positive Robin parameter $\alpha$, there exist a right scalene triangle $T_A$ and an acute scalene triangle $T_B$ such that

$$
\lambda_i(T_A;\alpha)=\lambda_i(T_B;\alpha),\qquad i=1,2,3.
$$

The two triangles are nonsimilar, their areas satisfy $|T_B|<|T_A|$, and their fourth eigenvalues satisfy

$$
\lambda_4(T_B;\alpha)-\lambda_4(T_A;\alpha)>0.04828627\,\alpha^2.
$$

The first four weak eigenspaces of each triangle are one-dimensional. A single perturbation in a closed three-dimensional cube of sup-norm radius $10^{-8}$ at unit parameter gives the pair for every positive parameter by dilation.

The Robin form on a triangle $T$ is

$$
a_{T,\alpha}(u,v)=\int_T \nabla u\cdot\nabla v
  +\alpha\int_{\partial T}uv.
$$

The eigenvalues are defined variationally, with the mass inner product given by integration of $uv$ over $T$. The result gives an exact nonuniqueness theorem for the first three eigenvalues, including a strictly certified fourth-eigenvalue separation.

## Lean formalization

The principal theorem is `Robin.WeakModes.weak_pair` in [Lean/SimpleModes.lean](Lean/SimpleModes.lean). It has no unproved analytic or numerical hypotheses. The theorem quantifies over all positive real Robin parameters.

The formulation uses three equivalent descriptions of the spectrum, with their agreement proved within Lean.

1. **Physical variational eigenvalues.** The min–max values are defined directly using ambient smooth trial families, Cartesian derivatives, physical area integration and actual edge lengths.
2. **Completed Sobolev form.** The project constructs the $H^1$-type Hilbert space as the closure of restricted smooth function-and-derivative triples. It proves the necessary trace estimates, polynomial density, injectivity of the mass map, compactness, spectral resolution and agreement of the min–max values.
3. **Weak eigenfunctions.** The project constructs mass-orthonormal eigenmodes and proves that a real number admits a nonzero weak solution exactly when it occurs on the ordered variational list. It proves that the first four weak eigenspaces on the constructed triangles are one-dimensional.

Lean indexes the first eigenvalue by zero.

| Verified component | Representative source |
| --- | --- |
| All 136 reduced polynomial moment identities and exact certificate calculations | [Tables.lean](Lean/Tables.lean), [Witnesses.lean](Lean/Witnesses.lean), [Products.lean](Lean/Products.lean) |
| Four-band estimate for all polynomial degrees and extension to the completed space | [CenterProof.lean](Lean/CenterProof.lean), [PositiveTheorem.lean](Lean/PositiveTheorem.lean) |
| Compact mass inclusion, min–max and spectral realization | [Rellich.lean](Lean/Rellich.lean), [CompactSystem.lean](Lean/CompactSystem.lean), [MinMax.lean](Lean/MinMax.lean) |
| Sobolev completion, traces and interior distributional derivatives | [SmoothJets.lean](Lean/SmoothJets.lean), [HOne.lean](Lean/HOne.lean), [WeakInterior.lean](Lean/WeakInterior.lean) |
| Residual estimates, uniform perturbation and exact fixed-point existence | [Quadratic.lean](Lean/Quadratic.lean), [Robustness.lean](Lean/Robustness.lean), [CubeFixed.lean](Lean/CubeFixed.lean) |
| Agreement with physical smooth-trial eigenvalues | [CartesianCore.lean](Lean/CartesianCore.lean), [CartesianEquality.lean](Lean/CartesianEquality.lean) |
| Weak eigenfunction completeness, nonuniqueness and simplicity | [WeakModes.lean](Lean/WeakModes.lean), [SimpleModes.lean](Lean/SimpleModes.lean) |

### Logical scope and limitations

The project proves the full positive-parameter claim for its explicitly defined variational spectrum and the weak eigenvalue problem on the smooth-core completion.

The usual converse characterization of $H^1(T)$ by all $L^2$ functions possessing $L^2$ distributional derivatives is discussed in §2.1 of the manuscript and remains outside Lean. The completed triples are proved to satisfy the interior distributional derivative identities. A separate strong unbounded-operator realization of the Robin Laplacian and corner regularity are also outside the formalization.

The theorem does not assert that the perturbation is unique, that the triangles have equal area, or that a corresponding result holds for negative Robin parameters. The numerical search proposes the finite certificate data. The mathematical proof checks those data and establishes the existence of an exact pair without trusting the floating-point search.

## Verification status

The archived release records the following checks.

| Check | Recorded result |
| --- | --- |
| Lean compilation with warnings treated as errors | 113 proof modules passed |
| Main theorem axiom dependencies | `propext`, `Classical.choice`, `Quot.sound` |
| Project kernel replay | 3,218 distinct declarations read, zero project axioms, 22 named results confirmed |
| Replay against project imports | 34 direct external imports |
| Replay omissions | 11 generated implementation helpers, no theorems omitted |
| Additional `leanchecker` checks | 10 selected modules passed |
| Exact arithmetic verification from the LaTeX source | All eight witnesses passed |

Recorded transcripts: [Lean compilation and theorem types](lean-run.txt), [project replay](project-replay.txt), [replay omissions](replay-omissions.txt), [module checker](leanchecker.txt) and [numerical source verification](source-run.txt).

The CI badge above reports the status of the GitHub Actions workflow on the main branch. The workflow checks the numerical appendix, installs the pinned dependencies, recompiles the Lean proof and runs the additional replay. A green badge therefore represents successful completion of those steps in CI. The archived runs used locally available dependencies. GitHub Actions tests the installation and verification on a fresh hosted runner.

All Lean checks rely on the Lean kernel, its ordinary foundational axioms, and imported Mathlib declarations. The replay uses the same kernel and does not independently re-verify Mathlib. Successful formal verification does not independently establish priority, peer review, or correspondence between every sentence in the manuscript and a formal theorem.

## Reproduce the proof

Requirements: Elan, Git, a POSIX shell, a 64-bit machine and access to the Lean and Mathlib dependencies. Both are pinned to **v4.37.0**.

From the repository root:

```sh
cd Lean
if [ ! -f lake-manifest.json ]; then
  lake update
fi
lake exe cache get
lake env sh check.sh
lake env sh ../replay.sh
```

The check script compiles in dependency order, uses a larger stack, treats warnings as errors and stops at the first failed module. The eight coefficient modules perform substantial exact integer calculations. Run the checks sequentially.

The expected final theorem is printed along with its axiom dependencies. The replay should finish with `Project replay succeeded`. For a full proof map and detailed audit, see [FORMALIZATION.md](FORMALIZATION.md) and [AUDIT.md](AUDIT.md).

### Reproduce the exact numerical checks

Run from the repository root with Python 3.11 or newer. This step requires only the standard library.

```sh
python3 -S verify_source.py
```

The script reads 24 polynomial arrays containing 24,840 integer coefficients directly from the manuscript source, checks them against the JSON data and verifies the residual, Rayleigh quotient, slope, band, inverse, separation and fixed-point bounds using exact arithmetic. Python is not part of the Lean proof-checking process.

For independent arithmetic implementations and certificate regeneration:

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python -m local.check
python -m local.compare_moments
python -m local.adversary
python -m local.make_polys regen
python -m local.make_identities regen
python -m local.export_moments > regen/Tables.lean
for f in regen/*.lean; do cmp "$f" "Lean/${f##*/}" || exit 1; done
```

The optional discovery scripts (`local/search.py` and `local/discover.py`) use floating-point computations to propose candidate data. Install `discovery-requirements.txt` separately to reproduce the search. Changes to certificate data require regeneration and full verification.

## Repository contents

| Path | Contents |
| --- | --- |
| `Lean/` | Proof sources, toolchain, Lake configuration and build script |
| `paper/` | Preprint PDF, LaTeX source and figure |
| `local/` | Exact certificate data, generation and alternative verification scripts |
| `verify_source.py` | Standalone exact arithmetic checker |
| `replay.sh` | Additional project replay, including the axiom inspection |
| `FORMALIZATION.md` | Paper-to-code map and formal statements |
| `AUDIT.md` | Verification history and review guide |
| `SHA256SUMS` | Integrity manifest for the original verification archive |

## Citation

David Fernando Gamboa Salazar. *The first three Robin eigenvalues do not determine a triangle*. Preprint, 2026. Hexagon identifier: `2612.05669`.

The manuscript is available under CC BY 4.0. The research, certificate development, Lean implementation and drafting used AI assistance extensively. The verification transcripts document checks made during preparation, and external mathematical review is welcome.
