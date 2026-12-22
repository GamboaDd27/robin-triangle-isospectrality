#!/bin/sh
# Run in the Lean directory with mathlib available on LEAN_PATH (or via lake env).
set -eu
export LEAN_PATH=".:${LEAN_PATH:-}"
lean --version
for stem in Robin Estimates Path Endgame Spectral Conclusion LocalPair Quadratic Grid CubeFixed Strips Transport Isolation Certificate Variational Weak Deformation Pullback MinMax RobinForms Affine Positive Robustness Moments Tables Link Packing Weights Digits Convolution Rows Beta Products Derivatives Integrals CoeffA1 CoeffA2 CoeffA3 CoeffA4 CoeffB1 CoeffB2 CoeffB3 CoeffB4 IdentityA1 IdentityA2 IdentityA3 IdentityA4 IdentityB1 IdentityB2 IdentityB3 IdentityB4 Witnesses Ordering CompactBasis CompactSystem ClosedGraph Green TriangleGrad Domain Energy Moving WeakGreen Wall Bulk Slope Assembly Simplex GraphSpace Powers Construct Unbounded Multipliers Bubbles Injective Weighted Jacobi Degree TailBound Rellich CenterTest CenterBands AffineWeight Endpoints LinePolynomial Statement SectionLine SliceData SliceReal BandIntegral BandVariance Shear SliceBound SliceEnergy CenterProof PositiveTheorem TraceEstimate TensorApprox JetLimit Primitives SmoothDensity SmoothJets HOne RobinH1 TwoTriangles PhysicalChart PhysicalIntegral WeakInterior DenseFrames CartesianCore CartesianEquality MainResult WeakModes SimpleModes DistributionalBridge InteriorKernel MolliBound DistributionalDensity JetChange WeakChange TriangleH1 EdgeTrace PhysicalRobin WeakEquation PhysicalSpectrum MassBasis; do
  printf 'Checking %s.lean\n' "$stem"
  lean -j1 -s 65536 -DwarningAsError=true -o "$stem.olean" "$stem.lean"
done
