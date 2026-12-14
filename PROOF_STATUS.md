# Proof map · 2026-12-14

**A — complete for the simple polygon model defined in Area.lean.** The main conclusions have no smoothness, cyclicity, Hessian sign or external geometric lemma as an input. Inspect the quantified statements in Main.lean and Sharpness.lean.

| Files | Checked content |
|---|---|
|Domain, Existence|Strict polygon domain, paired Minkowski bound, minor/major arc realization by an intermediate value argument|
|Geometry, Cyclic, Maximal|Two-edge square completion, arbitrary closed chains via induction, explicit circle points and exact area, independence of ordering|
|Simple, Area|Strict separation of circular half-open edges, shoelace sum, reflection, simple maximizer attaining the upper bound|
|Inverse, Smooth|Differentiation of radius-angle chart, trivial kernel including diameter, local C² inverse|
|Forms, Exterior, Angles, Weights|Affine interpolation, strict quadratic forms, tangent-addition comparison, fixed-parameter bound|
|Curvature, Positive|Uniform signed curvature and positivity of total weight for arbitrary finite types|
|Variation, Power, Path|First and second derivatives, angle-sum constraint, powered acceleration, sign along a transverse path|
|Segment, ChainMain, Main|Admissibility along segments, strict midpoint, scaling, equality in both directions, transfer to simple polygons|
|Sharp, Triangles, Sharpness|Real powers on the isosceles section, positive second derivative, strict violations, agreement with the polygon maximum, optimal range|

The extra coordinate model in Triangles.lean is eliminated by tri_area before counterexamples is stated for M. The Lean proof chooses interior points existentially. The paper gives explicit trisection points. The numerical tests are separate. No area integral or separate Jordan curve theorem is claimed.
