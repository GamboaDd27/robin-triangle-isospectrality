# The first three Robin eigenvalues do not determine a triangle

[![Lean verification](https://github.com/GamboaDd27/robin-triangle-isospectrality/actions/workflows/lean-ci.yml/badge.svg?branch=main)](https://github.com/GamboaDd27/robin-triangle-isospectrality/actions/workflows/lean-ci.yml)
![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0-blue)
![Manuscript CC BY 4.0](https://img.shields.io/badge/manuscript-CC%20BY%204.0-blue)

**David Fernando Gamboa Salazar**

A computer-assisted result in inverse spectral geometry, with a Lean 4 formalization of the positive-parameter Robin nonuniqueness theorem.

- **Preprint** — [The first three Robin eigenvalues do not determine a triangle (PDF)](paper/Robin-Hexagon-v2.pdf)
- **Hexagon Math** — `hexagon:2612.05669`, version 2 manuscript prepared 22 December 2026 ([Hexagon](https://hexagonmath.org/))
- **Main Lean theorem** — [`Robin.PDE.weak_pair`](Lean/PhysicalSpectrum.lean)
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

The main theorem [`Robin.PDE.weak_pair`](Lean/PhysicalSpectrum.lean) takes a real parameter and a proof of $0<\alpha$. It produces the two triangles, the eigenvalue equalities, the strict fourth gap, simplicity and two systems of weak eigenfunctions. [`Robin.PDE.localized_pair`](Lean/PhysicalSpectrum.lean) puts the perturbation **before** the quantifier over $\alpha$.

**Which Sobolev space?** The domain is the full real $H^1(T)$ on the open triangle. [`represents_iff`](Lean/TriangleH1.lean) starts with three ordinary functions $f,g_x,g_y$ in $L^2(T)$ and the distributional identity

$$
\int_T (e_1 g_x+e_2 g_y)\varphi
 = -\int_T f\,\partial_e\varphi
 \qquad (\varphi\in C_c^\infty(T),\ e\in\mathbb R^2).
$$

It proves this is equivalent to having a unique representing triple in the formal domain. [`smooth_dense`](Lean/TriangleH1.lean) proves approximation of all three components at once. The proof extends the components by zero separately and keeps every test kernel inside the triangle. No zero boundary condition is imposed.

**Which equation?** [`solves_integral`](Lean/PhysicalRobin.lean) spells out the weak problem on the physical triangle. It uses all $v\in H^1(T)$ as tests and the [continuous traces](Lean/EdgeTrace.lean) in $L^2([0,1])$ on the three parametrized edges. Each boundary term carries the corresponding edge length. [`solves_smooth`](Lean/WeakEquation.lean) proves that testing against all ambient smooth restrictions gives the same equation. Compactly supported tests give $-\Delta u=\lambda u$ in distributions.

**Which spectrum?** [`eigen_eq`](Lean/PhysicalRobin.lean) identifies every physical min–max value with the smooth Cartesian trial formulation. [`weak_iff`](Lean/PhysicalSpectrum.lean) shows that a nonzero weak solution exists exactly at a listed eigenvalue. [`Modes.fourier`](Lean/MassBasis.lean) gives norm-convergent expansions for all of $L^2(T)$. The energy expansion holds on $H^1(T)$.

Lean indexes the first eigenvalue by zero.

| Verified component | Representative source |
| --- | --- |
| All 136 reduced polynomial moment identities and exact certificate calculations | [Tables.lean](Lean/Tables.lean), [Witnesses.lean](Lean/Witnesses.lean), [Products.lean](Lean/Products.lean) |
| Four-band estimate for all polynomial degrees and extension to the completed space | [CenterProof.lean](Lean/CenterProof.lean), [PositiveTheorem.lean](Lean/PositiveTheorem.lean) |
| Compact mass inclusion, min–max and spectral realization | [Rellich.lean](Lean/Rellich.lean), [CompactSystem.lean](Lean/CompactSystem.lean), [MinMax.lean](Lean/MinMax.lean) |
| Sobolev completion, traces and interior distributional derivatives | [SmoothJets.lean](Lean/SmoothJets.lean), [HOne.lean](Lean/HOne.lean), [WeakInterior.lean](Lean/WeakInterior.lean) |
| Residual estimates, uniform perturbation and exact fixed-point existence | [Quadratic.lean](Lean/Quadratic.lean), [Robustness.lean](Lean/Robustness.lean), [CubeFixed.lean](Lean/CubeFixed.lean) |
| Agreement with physical smooth-trial eigenvalues | [CartesianCore.lean](Lean/CartesianCore.lean), [CartesianEquality.lean](Lean/CartesianEquality.lean) |
| Converse Sobolev inclusion by inward smoothing | [DistributionalBridge.lean](Lean/DistributionalBridge.lean), [InteriorKernel.lean](Lean/InteriorKernel.lean), [MolliBound.lean](Lean/MolliBound.lean), [DistributionalDensity.lean](Lean/DistributionalDensity.lean) |
| Change of variables for maximal weak derivatives | [JetChange.lean](Lean/JetChange.lean), [WeakChange.lean](Lean/WeakChange.lean), [TriangleH1.lean](Lean/TriangleH1.lean) |
| Physical traces, weak equation and spectrum | [EdgeTrace.lean](Lean/EdgeTrace.lean), [PhysicalRobin.lean](Lean/PhysicalRobin.lean), [WeakEquation.lean](Lean/WeakEquation.lean), [PhysicalSpectrum.lean](Lean/PhysicalSpectrum.lean), [MassBasis.lean](Lean/MassBasis.lean) |

### Logical scope and limitations

Version 2 explains the identification of the full distributional domain in §2.1 and the formal weak PDE result in §8. Robin boundary conditions are understood in the weak form. A separate strong operator domain, pointwise normal derivatives and corner regularity remain outside the result.

The theorem does not assert that the perturbation is unique, that the triangles have equal area, or that a corresponding result holds for negative Robin parameters. The numerical search proposes the finite certificate data. The mathematical proof checks those data and establishes the existence of an exact pair without trusting the floating-point search.

## Verification status

The [workflow](.github/workflows/lean-ci.yml) runs the exact numerical checker and compares the 125 Lean proof files with the Lake roots and sequential build list. It recompiles them with warnings treated as errors, checks the [explicit theorem statements](CheckPhysical.lean), audits transitive axiom dependencies for 25 declarations and runs the project kernel replay. The allowed foundational axioms are `propext`, `Classical.choice` and `Quot.sound`.

The badge above follows GitHub Actions on `main`. Check the run for the exact commit you are citing. [AUDIT.md](AUDIT.md) distinguishes local checks of the extension from the archived 113-module verification record.

All Lean checks rely on the Lean kernel, its ordinary foundational axioms, and imported Mathlib declarations. The replay uses the same kernel and does not independently re-verify Mathlib. Successful formal verification does not independently establish priority, peer review, or correspondence between every sentence in the manuscript and a formal theorem.

## Reproduce the proof

Use Elan, Git, a POSIX shell and a 64-bit machine. Lean and Mathlib are pinned to **v4.37.0**.

Run these commands from the repository root.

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

The build prints the type and axiom dependencies of `Robin.PDE.weak_pair`. Look for `Project replay succeeded` followed by the selected module checks. For a full proof map and detailed audit, see [FORMALIZATION.md](FORMALIZATION.md) and [AUDIT.md](AUDIT.md).

### Reproduce the exact numerical checks

Run from the repository root with Python 3.11 or newer. This step requires only the standard library.

```sh
python3 -S verify_source.py
```

The script reads 24 polynomial arrays containing 24,840 integer coefficients directly from the manuscript source, checks them against the JSON data and verifies the residual, Rayleigh quotient, slope, band, inverse, separation and fixed-point bounds using exact arithmetic. Python is not part of the Lean proof-checking process.

The optional independent checks and certificate regeneration use the following commands.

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
| `CheckPhysical.lean` | Regression tests for theorem types, definitions and transitive axiom dependencies |
| `replay.sh` | Statement checks, omission audit, kernel replay and selected module checks |
| `FORMALIZATION.md` | Paper-to-code map and formal statements |
| `AUDIT.md` | Verification history and review guide |
| `SHA256SUMS` | Integrity manifest for this v2 verification bundle |
| `LEAN-SHA256SUMS` | Manifest of the 125 proof modules identified in §8.3 |

## Verify the v2 bundle

Run these commands at the extracted project root before building.

```sh
export LC_ALL=C
sha256sum -c SHA256SUMS
sha256sum Lean/*.lean | cmp - LEAN-SHA256SUMS
sha256sum LEAN-SHA256SUMS
```

The final digest is `55e50fc13c482bfb1e0aec3e120b83902e397eaf16396f089c9ed3985975535d`. On macOS use `shasum -a 256` in place of `sha256sum`.

## Citation

David Fernando Gamboa Salazar. *The first three Robin eigenvalues do not determine a triangle*. Preprint, 2026. Hexagon identifier: `2612.05669`.

The manuscript is available under CC BY 4.0. The research, certificate development, Lean implementation and drafting used AI assistance extensively. The verification transcripts document checks made during preparation, and external mathematical review is welcome.
