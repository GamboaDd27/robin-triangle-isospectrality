# Formal statement and proof map

## Start with the quantifiers

Read the final lines of lean-run.txt or open Lean/SimpleModes.lean at `Robin.WeakModes.weak_pair`. One vector x with sup norm at most 10⁻⁸ works for all positive α after the two charts are scaled by 1/α. The three components of x move the base of the right triangle, the base of the acute triangle and the height of the acute triangle. The angle and side tests allow every relabelling. The zero vector gives the printed centers. Its exact equality of the first three values is never asserted.

In Lean, **V** is a three-coordinate chart. The points are (0,0), (U,0), (W,V). The definition **Chart** in Path.lean asks for positive U,V and strict ordering of the three squared sides. The definitions **scalene**, **rightAngled**, **acute** and **similar** in TwoTriangles.lean use those squared lengths. Area is UV/2. The variable α is positive, fixed across the two triangles, and independent of position on all three edges. Index 0 is the first eigenvalue.

## Three ways to read the spectral conclusion

1. **Smooth trial families on the physical triangle.** In CartesianCore.lean, `Robin.Cartesian.levels` at index k collects strict upper bounds L realized by k+1 smooth real functions on the plane. Every linear combination whose coefficient vector has sup norm one must have positive physical mass, with energy strictly below L times that mass. The infimum is `eigenvalue`. The definition has no unspecified spectrum, infinite basis, quadrature or trace map. PhysicalIntegral.lean uses the two Cartesian derivatives and an iterated integral over 0 < y < V and Wy/V < x < Wy/V + U(1−y/V). The three edge terms use their actual speeds. Theorem `Robin.Cartesian.threshold` identifies the admissible set as an open upper ray. In particular its infimum is well defined for all indices on the charts in question.
2. **Completed H¹ form.** In SmoothJets.lean, `hOne` is the closed span of the restricted triples of ambient smooth functions and their two derivatives. Coordinates are represented by zero extension of the individual L² components, without differentiating the zero extension. The finite product norm is equivalent to the Hilbert sum norm. HOne.lean constructs a continuous linear equivalence with the polynomial graph completion and continuous traces that agree with usual restriction on smooth functions. RobinH1.lean takes the infimum over mass-orthonormal frames and includes the physical gradient and boundary lengths divided by UV. Theorem `Robin.Cartesian.sobolev_agreement` equates the two min–max values at every index.
3. **Actual weak solutions.** In WeakModes.lean, `Solves` is the Robin bilinear equation against every test function in H¹, written after the same affine substitution. Theorem `exists_modes` supplies mass-orthonormal weak eigenfunctions together with the Parseval and energy identities. Theorem `weak_iff` proves that a real number admits a nonzero solution exactly when it occurs on the ordered list. The predicate `Simple` includes a normalized solution and proves that every solution is a real scalar multiple of it. Theorem `uniform` in SimpleModes.lean proves this for both families and all first four indices, with the bounds in equation (11) and a cutoff of 161 α² from index 4 onwards.

## From the paper to the code

All module names in the table refer to files in Lean/ with the .lean extension.

| Paper | Where to look | What to check |
| --- | --- | --- |
| §1 | LocalPair, Path, Positive, TwoTriangles, MainResult, SimpleModes | Single perturbation, chart dilation, geometry, area and sign of the fourth difference |
| §2.1 | SmoothJets, TensorApprox, Primitives, JetLimit, SmoothDensity, TraceEstimate, HOne | Ambient derivatives, polynomial approximation, trace norm bound and agreement on smooth data |
| §§2.2–2.3 | Injective, Weighted, Jacobi, Degree, TailBound, Rellich, CompactBasis, CompactSystem, MinMax | Injective mass inclusion, finite-rank convergence, compact spectral resolution and min–max |
| §2.3 | PhysicalChart, PhysicalIntegral, DenseFrames, CartesianCore, CartesianEquality, WeakInterior, WeakModes | Change of variables, strict trial inequalities, density on a compact coefficient sphere, interior distributional derivatives and weak spectrum |
| §3 | AffineWeight, LinePolynomial, Endpoints, SectionLine, SliceData, SliceReal, BandIntegral, BandVariance, Shear, SliceBound, SliceEnergy, CenterProof | Vanishing affine weight, section derivatives, exact band integrals, side energy and all polynomial degrees |
| §§3–4 | CenterTest, Statement, PositiveTheorem, Green, WeakGreen, Wall, Bulk, Assembly | Density, fifth-mode exclusion, flux identity and normalization |
| §§5–6 | Deformation, Pullback, Transport, Isolation, Quadratic, Link, Robustness, Grid, CubeFixed | Uniform form error, dual residual, correct indexing, slope signs, cubical cancellation and fixed point |
| §7 | CoeffA1 through CoeffB4, IdentityA1 through IdentityB4, Packing, Convolution, Digits, Rows, Beta, Products, Derivatives, Integrals, Tables, Witnesses | 24 polynomials, 288 exact pairings, 136 reduced fields and separate edge-length enclosures |

## Logical scope

The former conditional statement `Robin.Simplex.fixed_positive` is an intermediate lemma. Its all-degree hypothesis is proved by `Robin.Section.all_degrees` and supplied explicitly in PositiveTheorem.lean. Theorems `Robin.Sobolev.nonuniqueness`, `Robin.Cartesian.nonuniqueness` and `Robin.WeakModes.weak_pair` have no unresolved analytic or numerical inputs. The simpler Cartesian and Sobolev versions share the same underlying proof.

The theorem is complete for the variational Robin spectrum on the stated charts. WeakInterior.lean proves the interior distributional derivative identities of each completed triple. The conventional converse that every L² function admitting two L² distributional derivatives on the open triangle is in the completion is explained in §2.1 of the paper. It is outside the Lean development and is unnecessary for the smooth-trial theorem or the weak equation on the completion. The project also makes no claim about a separate strong-operator realization, regularity at corners, uniqueness within the perturbation cube, equal areas, a negative parameter or precedence over other work.

