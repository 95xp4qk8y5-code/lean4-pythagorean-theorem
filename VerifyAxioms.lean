/-
  VerifyAxioms.lean

  Audits the axioms used by every main theorem in this repository.
  Run with: `lake env lean VerifyAxioms.lean`
-/

import Pythagorean

#print axioms Pythagorean.pythagorean_vectors
#print axioms Pythagorean.pythagorean_vectors_sub
#print axioms Pythagorean.pythagorean_right_triangle
#print axioms Pythagorean.pythagorean_converse
#print axioms Pythagorean.pythagorean_iff
#print axioms Pythagorean.pythagorean_square_rearrangement
#print axioms Pythagorean.Examples.triangle_3_4_5_pythagorean
#print axioms Pythagorean.Examples.tilted_rat_pythagorean
#print axioms Pythagorean.Examples.converse_proves_right_angle
