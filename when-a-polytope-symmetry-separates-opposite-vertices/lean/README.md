# Lean verification of the polytope construction

The final theorem `AntipodalPolytope.boundary_reduction` has conclusion
`¬ (type_of% @OMA.S_mo_223642.main)`. Its one input is a continuous
map on the boundary of the six-dimensional cross-polytope. The map must
agree pointwise with one of finitely many affine formulas, preserve the
boundary, move some point and satisfy
\(c^3(x)=x\) and \(c(-x)=-c^2(x)\) on that boundary.
The paper supplies this input by surgery and equivariant triangulation.
The Lean proof covers the passage from that input to a convex polytope
and a face-preserving permutation that separates an opposite pair.

## Build

Use Lean 4.33.1 in the OMA environment with the compiled statement module
`OMAStatements.S_mo_223642` on `LEAN_PATH`. From this directory in
PowerShell, place the current directory on the module path and compile
in dependency order.

```powershell
$env:LEAN_PATH = "$PWD;$env:LEAN_PATH"
lean -o FanGeometry.olean FanGeometry.lean
lean -o PLAction.olean PLAction.lean
lean -o FiniteTurn.olean FiniteTurn.lean
lean BoundaryAction.lean
```

Each file prints the axioms of its main theorem. The dependencies are `propext`,
`Classical.choice`, and `Quot.sound`. The statement appears only via
its type.

## Proof structure

1. `BoundaryAction.lean` extends the map along rays. Each formula
   \(Ax+b\) becomes \(Ax+\|x\|_1 b\), linear on each orthant.
2. `FiniteTurn.lean` proves that each coordinate of a continuous selection
   from finitely many linear forms is a difference of two finite maxima.
   A segment argument supplies a form above the selected value at one end
   and below it at the other. The sum of the absolute pairwise differences
   of the forms then corrects the coordinate to a convex function.
3. `PLAction.lean` builds an even polyhedral gauge from the finite maxima.
   A bound for the errors of linear extensions makes tight inequalities
   correspond exactly to triples of maximizing choices at
   \(x,c(x),c^2(x)\). The action cycles these triples.
4. `FanGeometry.lean` constructs the unit ball of the gauge as a finite
   convex hull. Tight inequalities describe all exposed faces. Radial
   normalization gives a face-preserving permutation of the vertices.
   Preservation of all opposite pairs would force every vertex to be
   fixed. Linearity on the cones over faces would then force the action
   to be trivial.

This route uses a gauge whose tight inequalities have the required
symmetries. The paper also proves simpliciality and existence of an
integral realization by a geometric refinement.
