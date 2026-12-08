/-
  Pythagorean/Plane.lean

  Formalization of the 2D Euclidean plane, dot product, orthogonality,
  and the Pythagorean theorem (both forward and converse directions),
  plus the classical square-in-a-square geometric area rearrangement proof.
-/

import Pythagorean.Ring

namespace Pythagorean

/-- A 2D vector with coordinates `(x, y)` over a commutative ring `R`. -/
structure Vec2 (R : Type) where
  x : R
  y : R
  deriving Repr, DecidableEq

/-- A point in the 2D coordinate plane with coordinates `(x, y)`. -/
structure Point2 (R : Type) where
  x : R
  y : R
  deriving Repr, DecidableEq

section VectorGeometry

variable {R : Type} [CommRing R]

/-- Component-wise vector addition: `(x1, y1) + (x2, y2) = (x1 + x2, y1 + y2)`. -/
def Vec2.add (u v : Vec2 R) : Vec2 R :=
  ⟨u.x + v.x, u.y + v.y⟩

/-- Component-wise vector subtraction: `(x1, y1) - (x2, y2) = (x1 - x2, y1 - y2)`. -/
def Vec2.sub (u v : Vec2 R) : Vec2 R :=
  ⟨u.x - v.x, u.y - v.y⟩

/-- Displacement vector from point `P` to point `Q`: `Q - P = (Q.x - P.x, Q.y - P.y)`. -/
def displacement (P Q : Point2 R) : Vec2 R :=
  ⟨Q.x - P.x, Q.y - P.y⟩

/-- The Euclidean dot product (inner product) of two 2D vectors: `u · v = u.x * v.x + u.y * v.y`. -/
def dot (u v : Vec2 R) : R :=
  u.x * v.x + u.y * v.y

/-- The squared length (squared Euclidean norm) of a vector: `‖u‖² = u · u = u.x² + u.y²`. -/
def normSq (u : Vec2 R) : R :=
  dot u u

/-- The squared Euclidean distance between two points `P` and `Q`:
`distSq P Q = (Q.x - P.x)² + (Q.y - P.y)²`. -/
def distSq (P Q : Point2 R) : R :=
  normSq (displacement P Q)

/-- Two vectors are orthogonal (perpendicular) when their dot product is zero. -/
def Orthogonal (u v : Vec2 R) : Prop :=
  dot u v = 0

/-- A triangle `A B C` has a right angle at vertex `B` when the leg vectors
`B -> A` and `B -> C` are perpendicular. -/
def RightAngleAt (A B C : Point2 R) : Prop :=
  Orthogonal (displacement B A) (displacement B C)

/-! ### Step 1: Fundamental properties of the dot product -/

/-- Symmetry of the dot product: `u · v = v · u`. -/
theorem dot_comm (u v : Vec2 R) : dot u v = dot v u := by
  unfold dot
  rw [r_mul_comm u.x v.x, r_mul_comm u.y v.y]

/-- Left additivity of the dot product: `(u + v) · w = u · w + v · w`. -/
theorem dot_add_left (u v w : Vec2 R) :
    dot (Vec2.add u v) w = dot u w + dot v w := by
  unfold dot Vec2.add
  calc (u.x + v.x) * w.x + (u.y + v.y) * w.y
      = (u.x * w.x + v.x * w.x) + (u.y * w.y + v.y * w.y) := by
          rw [r_right_distrib, r_right_distrib]
    _ = (u.x * w.x + u.y * w.y) + (v.x * w.x + v.y * w.y) :=
          r_add_add_add_comm (u.x * w.x) (v.x * w.x) (u.y * w.y) (v.y * w.y)

/-- Right additivity of the dot product: `u · (v + w) = u · v + u · w`. -/
theorem dot_add_right (u v w : Vec2 R) :
    dot u (Vec2.add v w) = dot u v + dot u w := by
  rw [dot_comm, dot_add_left, dot_comm v u, dot_comm w u]

/-- Left subtractitivity of the dot product: `(u - v) · w = u · w - v · w`. -/
theorem dot_sub_left (u v w : Vec2 R) :
    dot (Vec2.sub u v) w = dot u w - dot v w := by
  unfold dot Vec2.sub
  calc (u.x - v.x) * w.x + (u.y - v.y) * w.y
      = (u.x * w.x - v.x * w.x) + (u.y * w.y - v.y * w.y) := by
          rw [r_sub_mul, r_sub_mul]
    _ = (u.x * w.x + -(v.x * w.x)) + (u.y * w.y + -(v.y * w.y)) := by
          rw [r_sub_eq_add_neg, r_sub_eq_add_neg]
    _ = (u.x * w.x + u.y * w.y) + (-(v.x * w.x) + -(v.y * w.y)) :=
          r_add_add_add_comm (u.x * w.x) (-(v.x * w.x)) (u.y * w.y) (-(v.y * w.y))
    _ = (u.x * w.x + u.y * w.y) + -(v.x * w.x + v.y * w.y) := by
          rw [← r_neg_add_distrib]
    _ = (u.x * w.x + u.y * w.y) - (v.x * w.x + v.y * w.y) :=
          (r_sub_eq_add_neg _ _).symm

/-- Right subtractitivity of the dot product: `u · (v - w) = u · v - u · w`. -/
theorem dot_sub_right (u v w : Vec2 R) :
    dot u (Vec2.sub v w) = dot u v - dot u w := by
  rw [dot_comm, dot_sub_left, dot_comm v u, dot_comm w u]

/-! ### Step 2: Expanding the squared length of a sum or difference of vectors -/

/-- The Law of Cosines in vector form (sum):
`‖u + v‖² = ‖u‖² + (u · v + u · v) + ‖v‖²`. -/
theorem normSq_add (u v : Vec2 R) :
    normSq (Vec2.add u v) = normSq u + (dot u v + dot u v) + normSq v := by
  unfold normSq
  calc dot (Vec2.add u v) (Vec2.add u v)
      = dot u (Vec2.add u v) + dot v (Vec2.add u v) := dot_add_left u v (Vec2.add u v)
    _ = (dot u u + dot u v) + (dot v u + dot v v) := by
          rw [dot_add_right u u v, dot_add_right v u v]
    _ = (dot u u + dot u v) + (dot u v + dot v v) := by
          rw [dot_comm v u]
    _ = ((dot u u + dot u v) + dot u v) + dot v v :=
          (r_add_assoc (dot u u + dot u v) (dot u v) (dot v v)).symm
    _ = (dot u u + (dot u v + dot u v)) + dot v v := by
          rw [r_add_assoc (dot u u) (dot u v) (dot u v)]

/-- The Law of Cosines in vector form (difference):
`‖u - v‖² = ‖u‖² + ‖v‖² - (u · v + u · v)`. -/
theorem normSq_sub (u v : Vec2 R) :
    normSq (Vec2.sub u v) = (normSq u + normSq v) - (dot u v + dot u v) := by
  unfold normSq
  calc dot (Vec2.sub u v) (Vec2.sub u v)
      = dot u (Vec2.sub u v) - dot v (Vec2.sub u v) := dot_sub_left u v (Vec2.sub u v)
    _ = (dot u u - dot u v) - (dot v u - dot v v) := by
          rw [dot_sub_right u u v, dot_sub_right v u v]
    _ = (dot u u - dot u v) - (dot u v - dot v v) := by
          rw [dot_comm v u]
    _ = (dot u u + -(dot u v)) + -(dot u v + -(dot v v)) := by
          rw [r_sub_eq_add_neg, r_sub_eq_add_neg, r_sub_eq_add_neg]
    _ = (dot u u + -(dot u v)) + (-(dot u v) + -(-(dot v v))) := by
          rw [r_neg_add_distrib]
    _ = (dot u u + -(dot u v)) + (-(dot u v) + dot v v) := by
          rw [r_neg_neg]
    _ = (dot u u + -(dot u v)) + (dot v v + -(dot u v)) := by
          rw [r_add_comm (-(dot u v)) (dot v v)]
    _ = (dot u u + dot v v) + (-(dot u v) + -(dot u v)) :=
          r_add_add_add_comm (dot u u) (-(dot u v)) (dot v v) (-(dot u v))
    _ = (dot u u + dot v v) + -(dot u v + dot u v) := by
          rw [← r_neg_add_distrib]
    _ = (dot u u + dot v v) - (dot u v + dot u v) :=
          (r_sub_eq_add_neg _ _).symm

/-! ### Step 3: Vector form of the Pythagorean Theorem -/

/-- **Pythagorean Theorem (Vector Sum Form):**
If two vectors `u` and `v` are perpendicular (`dot u v = 0`), then
`‖u + v‖² = ‖u‖² + ‖v‖²`. -/
theorem pythagorean_vectors (u v : Vec2 R) (h : Orthogonal u v) :
    normSq (Vec2.add u v) = normSq u + normSq v := by
  unfold Orthogonal at h
  calc normSq (Vec2.add u v)
      = normSq u + (dot u v + dot u v) + normSq v := normSq_add u v
    _ = normSq u + (0 + 0) + normSq v := by rw [h]
    _ = normSq u + 0 + normSq v := by rw [r_zero_add]
    _ = normSq u + normSq v := by rw [r_add_zero]

/-- **Pythagorean Theorem (Vector Difference Form):**
If two vectors `u` and `v` are perpendicular (`dot u v = 0`), then
`‖u - v‖² = ‖u‖² + ‖v‖²`. -/
theorem pythagorean_vectors_sub (u v : Vec2 R) (h : Orthogonal u v) :
    normSq (Vec2.sub u v) = normSq u + normSq v := by
  unfold Orthogonal at h
  calc normSq (Vec2.sub u v)
      = (normSq u + normSq v) - (dot u v + dot u v) := normSq_sub u v
    _ = (normSq u + normSq v) - (0 + 0) := by rw [h]
    _ = (normSq u + normSq v) - 0 := by rw [r_zero_add]
    _ = normSq u + normSq v := r_sub_zero (normSq u + normSq v)

/-! ### Step 4: Right-Triangle Coordinate Form and Converse -/

/-- Distance is symmetric: `distSq P Q = distSq Q P`. -/
theorem distSq_comm (P Q : Point2 R) : distSq P Q = distSq Q P := by
  unfold distSq normSq dot displacement
  have hx : Q.x - P.x = -(P.x - Q.x) := r_sub_rev P.x Q.x
  have hy : Q.y - P.y = -(P.y - Q.y) := r_sub_rev P.y Q.y
  rw [hx, hy, r_neg_mul_neg, r_neg_mul_neg]

/-- The hypotenuse vector `C - A` equals the difference of the two leg vectors `(C - B) - (A - B)`. -/
theorem displacement_triangle (A B C : Point2 R) :
    displacement A C = Vec2.sub (displacement B C) (displacement B A) := by
  unfold displacement Vec2.sub
  have hx : C.x - A.x = (C.x - B.x) - (A.x - B.x) := r_sub_eq_sub_sub_sub C.x B.x A.x
  have hy : C.y - A.y = (C.y - B.y) - (A.y - B.y) := r_sub_eq_sub_sub_sub C.y B.y A.y
  rw [hx, hy]

/-- **The Pythagorean Theorem for Right Triangles in the Euclidean Plane:**
For any three points `A`, `B`, `C` in the plane, if triangle `ABC` has a right angle at `B`,
then the square of the hypotenuse `AC` equals the sum of the squares of the legs `AB` and `BC`:

`distSq A C = distSq A B + distSq B C` (that is, `c² = a² + b²`). -/
theorem pythagorean_right_triangle (A B C : Point2 R) (hRight : RightAngleAt A B C) :
    distSq A C = distSq A B + distSq B C := by
  have hOrth : Orthogonal (displacement B C) (displacement B A) := by
    unfold Orthogonal
    rw [dot_comm]
    exact hRight
  calc distSq A C
      = normSq (displacement A C) := rfl
    _ = normSq (Vec2.sub (displacement B C) (displacement B A)) := by
          rw [displacement_triangle A B C]
    _ = normSq (displacement B C) + normSq (displacement B A) :=
          pythagorean_vectors_sub (displacement B C) (displacement B A) hOrth
    _ = normSq (displacement B A) + normSq (displacement B C) :=
          r_add_comm _ _
    _ = distSq B A + distSq B C := rfl
    _ = distSq A B + distSq B C := by
          rw [distSq_comm B A]

/-- **Converse of the Pythagorean Theorem:**
Over any ring where `a + a = 0` implies `a = 0` (such as `Int`, `Rat`, or `Real`),
if `distSq A C = distSq A B + distSq B C`, then the angle at `B` MUST be a right angle. -/
theorem pythagorean_converse [TwoCancel R] (A B C : Point2 R)
    (hPyth : distSq A C = distSq A B + distSq B C) :
    RightAngleAt A B C := by
  let u := displacement B A
  let v := displacement B C
  have hExpand : normSq (Vec2.sub v u) = (normSq v + normSq u) - (dot v u + dot v u) :=
    normSq_sub v u
  have hEq : normSq (Vec2.sub v u) = normSq v + normSq u := by
    calc normSq (Vec2.sub v u)
        = distSq A C := by rw [← displacement_triangle A B C]; rfl
      _ = distSq A B + distSq B C := hPyth
      _ = distSq B A + distSq B C := by rw [distSq_comm A B]
      _ = normSq u + normSq v := rfl
      _ = normSq v + normSq u := r_add_comm _ _
  have hSubZero : (normSq v + normSq u) + -(dot v u + dot v u) = (normSq v + normSq u) + 0 := by
    calc (normSq v + normSq u) + -(dot v u + dot v u)
        = (normSq v + normSq u) - (dot v u + dot v u) := (r_sub_eq_add_neg _ _).symm
      _ = normSq (Vec2.sub v u) := hExpand.symm
      _ = normSq v + normSq u := hEq
      _ = (normSq v + normSq u) + 0 := (r_add_zero _).symm
  have hNegZero : -(dot v u + dot v u) = 0 := r_add_left_cancel hSubZero
  have hTwoZero : dot v u + dot v u = 0 := by
    calc dot v u + dot v u
        = -(-(dot v u + dot v u)) := (r_neg_neg _).symm
      _ = -(0 : R) := by rw [hNegZero]
      _ = 0 := r_neg_zero
  have hDotVU : dot v u = 0 := TwoCancel.two_cancel (dot v u) hTwoZero
  unfold RightAngleAt Orthogonal
  rw [dot_comm]
  exact hDotVU

/-- **Complete Characterization (If and Only If):**
A triangle `ABC` has a right angle at `B` if and only if `distSq A C = distSq A B + distSq B C`. -/
theorem pythagorean_iff [TwoCancel R] (A B C : Point2 R) :
    RightAngleAt A B C ↔ distSq A C = distSq A B + distSq B C :=
  ⟨pythagorean_right_triangle A B C, pythagorean_converse A B C⟩

/-! ### Step 5: Classical Square-in-a-Square Rearrangement Proof -/

/-- **Classical Geometric Rearrangement Proof (Zhoubi Suanjing / Bhaskara):**
Place four congruent copies of a right triangle (legs `a, b`, hypotenuse `c`) inside a
large square of side `a + b` so that their hypotenuses form an inner tilted square of area `c²`.
The total area of the four triangles is `4 * (ab / 2) = ab + ab`.
Equating the outer square's area `(a + b)²` with the sum of its five pieces `(ab + ab) + c²`
immediately yields `a² + b² = c²`. -/
theorem pythagorean_square_rearrangement (a b c : R)
    (hArea : (a + b) * (a + b) = (a * b + a * b) + c * c) :
    a * a + b * b = c * c := by
  have hExpanded : (a * b + a * b) + (a * a + b * b) = (a * b + a * b) + c * c := by
    calc (a * b + a * b) + (a * a + b * b)
        = (a * a + (a * b + a * b)) + b * b := by
            rw [r_add_comm (a * b + a * b) (a * a + b * b),
                r_add_assoc (a * a) (b * b) (a * b + a * b),
                r_add_comm (b * b) (a * b + a * b),
                ← r_add_assoc (a * a) (a * b + a * b) (b * b)]
      _ = (a + b) * (a + b) := (r_sq_add a b).symm
      _ = (a * b + a * b) + c * c := hArea
  exact r_add_left_cancel hExpanded

end VectorGeometry

end Pythagorean
