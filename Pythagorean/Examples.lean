/-
  Pythagorean/Examples.lean

  Concrete worked examples verified by Lean 4 using our general theorem:
  1. The classic 3-4-5 right triangle (integer coordinates).
  2. The 5-12-13 right triangle (shifted off the origin).
  3. A rotated, non-axis-aligned right triangle with exact rational coordinates (`Rat`).
  4. Applying the converse theorem to prove a right angle from squared side lengths alone.
-/

import Pythagorean.Plane

namespace Pythagorean.Examples

/-- Example 1: Classic 3-4-5 right triangle with right angle at the origin `(0, 0)`. -/
def A345 : Point2 Int := ⟨3, 0⟩
def B345 : Point2 Int := ⟨0, 0⟩
def C345 : Point2 Int := ⟨0, 4⟩

theorem triangle_3_4_5_right_angle : RightAngleAt A345 B345 C345 := by
  unfold RightAngleAt Orthogonal dot displacement A345 B345 C345
  decide

theorem triangle_3_4_5_pythagorean :
    distSq A345 C345 = distSq A345 B345 + distSq B345 C345 :=
  pythagorean_right_triangle A345 B345 C345 triangle_3_4_5_right_angle

theorem triangle_3_4_5_values :
    distSq A345 B345 = 9 ∧ distSq B345 C345 = 16 ∧ distSq A345 C345 = 25 := by
  decide

/-- Example 2: Classic 5-12-13 right triangle shifted to vertex `B = (2, -1)`. -/
def A51213 : Point2 Int := ⟨7, -1⟩
def B51213 : Point2 Int := ⟨2, -1⟩
def C51213 : Point2 Int := ⟨2, 11⟩

theorem triangle_5_12_13_right_angle : RightAngleAt A51213 B51213 C51213 := by
  unfold RightAngleAt Orthogonal dot displacement A51213 B51213 C51213
  decide

theorem triangle_5_12_13_pythagorean :
    distSq A51213 C51213 = distSq A51213 B51213 + distSq B51213 C51213 :=
  pythagorean_right_triangle A51213 B51213 C51213 triangle_5_12_13_right_angle

theorem triangle_5_12_13_hypotenuse : distSq A51213 C51213 = 169 := by
  decide

/-- Example 3: A tilted, non-axis-aligned right triangle over exact rationals (`Rat`).
Vertex `B = (1/2, 1)`, `A = (2, 3)`, `C = (-3/2, 5/2)`.
Leg vector `B -> A = (3/2, 2)` (squared length = `25/4`).
Leg vector `B -> C = (-2, 3/2)` (squared length = `25/4`).
Dot product: `(3/2)*(-2) + 2*(3/2) = -3 + 3 = 0`.
Hypotenuse squared: `25/4 + 25/4 = 25/2`. -/
def Atilted : Point2 Rat := ⟨2, 3⟩
def Btilted : Point2 Rat := ⟨Rat.divInt 1 2, 1⟩
def Ctilted : Point2 Rat := ⟨Rat.divInt (-3) 2, Rat.divInt 5 2⟩

theorem tilted_rat_right_angle : RightAngleAt Atilted Btilted Ctilted := by
  unfold RightAngleAt Orthogonal dot displacement Atilted Btilted Ctilted
  simp only [Rat.sub_def, Rat.add_def, Rat.mul_def]
  decide

theorem tilted_rat_pythagorean :
    distSq Atilted Ctilted = distSq Atilted Btilted + distSq Btilted Ctilted :=
  pythagorean_right_triangle Atilted Btilted Ctilted tilted_rat_right_angle

theorem tilted_rat_hypotenuse : distSq Atilted Ctilted = Rat.divInt 25 2 := by
  unfold distSq normSq dot displacement Atilted Ctilted
  simp only [Rat.sub_def, Rat.add_def, Rat.mul_def]
  decide

/-- Example 4: Applying the converse to verify a right angle from side lengths alone.
Points `(0, 0)`, `(1, 2)`, and `(-3, 4)` have squared side lengths 5, 20, and 25.
Because `5 + 20 = 25`, the converse theorem guarantees a right angle at `(1, 2)`. -/
def P0 : Point2 Int := ⟨0, 0⟩
def P1 : Point2 Int := ⟨1, 2⟩
def P2 : Point2 Int := ⟨-3, 4⟩

theorem converse_proves_right_angle : RightAngleAt P0 P1 P2 :=
  pythagorean_converse P0 P1 P2 (by decide)

end Pythagorean.Examples
