/-
  Pythagorean/Ring.lean

  Minimal commutative ring interface built on Lean 4's core library (no Mathlib required).
  These are the standard high-school algebra laws for addition, subtraction, and multiplication.
  Working over any `CommRing R` makes the Pythagorean theorem polymorphic across integers,
  exact rational coordinates (`Rat`), and any real-number or field implementation that satisfies
  the same arithmetic laws.
-/

namespace Pythagorean

/-- A commutative ring captures the familiar laws of high-school arithmetic:
addition, subtraction, negation, multiplication, 0, and 1. -/
class CommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  sub : R → R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_neg_cancel : ∀ a : R, add a (neg a) = zero
  sub_eq_add_neg : ∀ a b : R, sub a b = add a (neg b)
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

instance [CommRing R] : Zero R := ⟨CommRing.zero⟩
instance [CommRing R] : One R := ⟨CommRing.one⟩
instance [CommRing R] : Add R := ⟨CommRing.add⟩
instance [CommRing R] : Neg R := ⟨CommRing.neg⟩
instance [CommRing R] : Sub R := ⟨CommRing.sub⟩
instance [CommRing R] : Mul R := ⟨CommRing.mul⟩

/-- A ring has `TwoCancel` when `a + a = 0` forces `a = 0` (equivalently, `2 ≠ 0`
with no zero divisors of 2). This holds in `Int`, `Rat`, and `Real`, and is the
exact condition needed for the converse of the Pythagorean theorem. -/
class TwoCancel (R : Type) [CommRing R] where
  two_cancel : ∀ a : R, a + a = 0 → a = 0

section RingLemmas

variable {R : Type} [CommRing R]

theorem r_add_assoc (a b c : R) : (a + b) + c = a + (b + c) :=
  CommRing.add_assoc a b c

theorem r_add_comm (a b : R) : a + b = b + a :=
  CommRing.add_comm a b

theorem r_zero_add (a : R) : (0 : R) + a = a :=
  CommRing.zero_add a

theorem r_add_zero (a : R) : a + 0 = a := by
  rw [r_add_comm, r_zero_add]

theorem r_add_neg (a : R) : a + (-a) = 0 :=
  CommRing.add_neg_cancel a

theorem r_neg_add (a : R) : (-a) + a = 0 := by
  rw [r_add_comm, r_add_neg]

theorem r_sub_eq_add_neg (a b : R) : a - b = a + (-b) :=
  CommRing.sub_eq_add_neg a b

theorem r_mul_assoc (a b c : R) : (a * b) * c = a * (b * c) :=
  CommRing.mul_assoc a b c

theorem r_mul_comm (a b : R) : a * b = b * a :=
  CommRing.mul_comm a b

theorem r_one_mul (a : R) : (1 : R) * a = a :=
  CommRing.one_mul a

theorem r_mul_one (a : R) : a * 1 = a := by
  rw [r_mul_comm, r_one_mul]

theorem r_left_distrib (a b c : R) : a * (b + c) = a * b + a * c :=
  CommRing.left_distrib a b c

theorem r_right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [r_mul_comm, r_left_distrib, r_mul_comm c a, r_mul_comm c b]

/-- Left cancellation for addition: if `c + a = c + b`, then `a = b`. -/
theorem r_add_left_cancel {a b c : R} (h : c + a = c + b) : a = b := by
  calc a = 0 + a := (r_zero_add a).symm
    _ = ((-c) + c) + a := by rw [r_neg_add]
    _ = (-c) + (c + a) := r_add_assoc (-c) c a
    _ = (-c) + (c + b) := by rw [h]
    _ = ((-c) + c) + b := (r_add_assoc (-c) c b).symm
    _ = 0 + b := by rw [r_neg_add]
    _ = b := r_zero_add b

/-- Right cancellation for addition: if `a + c = b + c`, then `a = b`. -/
theorem r_add_right_cancel {a b c : R} (h : a + c = b + c) : a = b := by
  apply r_add_left_cancel (c := c)
  rw [r_add_comm c a, r_add_comm c b]
  exact h

/-- Multiplying anything by 0 on the right gives 0. -/
theorem r_mul_zero (a : R) : a * 0 = 0 := by
  apply r_add_left_cancel (c := a * 0)
  calc a * 0 + a * 0 = a * (0 + 0) := (r_left_distrib a 0 0).symm
    _ = a * 0 := by rw [r_zero_add]
    _ = a * 0 + 0 := (r_add_zero (a * 0)).symm

/-- Multiplying anything by 0 on the left gives 0. -/
theorem r_zero_mul (a : R) : (0 : R) * a = 0 := by
  rw [r_mul_comm, r_mul_zero]

/-- Negation distributes over addition: `-(a + b) = (-a) + (-b)`. -/
theorem r_neg_add_distrib (a b : R) : -(a + b) = (-a) + (-b) := by
  apply r_add_left_cancel (c := a + b)
  calc (a + b) + -(a + b) = 0 := r_add_neg (a + b)
    _ = 0 + 0 := (r_zero_add 0).symm
    _ = (a + (-a)) + (b + (-b)) := by rw [r_add_neg a, r_add_neg b]
    _ = a + ((-a) + (b + (-b))) := r_add_assoc a (-a) (b + (-b))
    _ = a + (((-a) + b) + (-b)) := by rw [r_add_assoc (-a) b (-b)]
    _ = a + ((b + (-a)) + (-b)) := by rw [r_add_comm (-a) b]
    _ = a + (b + ((-a) + (-b))) := by rw [r_add_assoc b (-a) (-b)]
    _ = (a + b) + ((-a) + (-b)) := (r_add_assoc a b ((-a) + (-b))).symm

/-- Double negation cancels: `-(-a) = a`. -/
theorem r_neg_neg (a : R) : -(-a) = a := by
  apply r_add_left_cancel (c := -a)
  rw [r_add_neg, r_neg_add]

/-- Negating zero gives zero: `-0 = 0`. -/
theorem r_neg_zero : -(0 : R) = 0 := by
  apply r_add_left_cancel (c := (0 : R))
  rw [r_add_neg, r_zero_add]

/-- `a * (-b) = -(a * b)`. -/
theorem r_mul_neg (a b : R) : a * (-b) = -(a * b) := by
  apply r_add_left_cancel (c := a * b)
  calc a * b + a * (-b) = a * (b + (-b)) := (r_left_distrib a b (-b)).symm
    _ = a * 0 := by rw [r_add_neg]
    _ = 0 := r_mul_zero a
    _ = a * b + -(a * b) := (r_add_neg (a * b)).symm

/-- `(-a) * b = -(a * b)`. -/
theorem r_neg_mul (a b : R) : (-a) * b = -(a * b) := by
  rw [r_mul_comm, r_mul_neg, r_mul_comm]

/-- `(-a) * (-b) = a * b`. -/
theorem r_neg_mul_neg (a b : R) : (-a) * (-b) = a * b := by
  rw [r_neg_mul, r_mul_neg, r_neg_neg]

/-- `a - a = 0`. -/
theorem r_sub_self (a : R) : a - a = 0 := by
  rw [r_sub_eq_add_neg, r_add_neg]

/-- `a - 0 = a`. -/
theorem r_sub_zero (a : R) : a - 0 = a := by
  rw [r_sub_eq_add_neg, r_neg_zero, r_add_zero]

/-- `a * (b - c) = a * b - a * c`. -/
theorem r_mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [r_sub_eq_add_neg, r_left_distrib, r_mul_neg, ← r_sub_eq_add_neg]

/-- `(a - b) * c = a * c - b * c`. -/
theorem r_sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [r_mul_comm, r_mul_sub, r_mul_comm c a, r_mul_comm c b]

/-- Reordering a 4-term sum: `(a + b) + (c + d) = (a + c) + (b + d)`. -/
theorem r_add_add_add_comm (a b c d : R) : (a + b) + (c + d) = (a + c) + (b + d) := by
  calc (a + b) + (c + d) = a + (b + (c + d)) := r_add_assoc a b (c + d)
    _ = a + ((b + c) + d) := by rw [r_add_assoc b c d]
    _ = a + ((c + b) + d) := by rw [r_add_comm b c]
    _ = a + (c + (b + d)) := by rw [r_add_assoc c b d]
    _ = (a + c) + (b + d) := (r_add_assoc a c (b + d)).symm

/-- Triangle difference identity: `a - c = (a - b) - (c - b)`. -/
theorem r_sub_eq_sub_sub_sub (a b c : R) : a - c = (a - b) - (c - b) := by
  symm
  calc (a - b) - (c - b)
      = (a + (-b)) + -(c + (-b)) := by rw [r_sub_eq_add_neg, r_sub_eq_add_neg, r_sub_eq_add_neg]
    _ = (a + (-b)) + ((-c) + (-(-b))) := by rw [r_neg_add_distrib]
    _ = (a + (-b)) + ((-c) + b) := by rw [r_neg_neg]
    _ = (a + (-c)) + ((-b) + b) := r_add_add_add_comm a (-b) (-c) b
    _ = (a + (-c)) + 0 := by rw [r_neg_add]
    _ = a + (-c) := r_add_zero (a + (-c))
    _ = a - c := (r_sub_eq_add_neg a c).symm

/-- Reversing subtraction negates the result: `b - a = -(a - b)`. -/
theorem r_sub_rev (a b : R) : b - a = -(a - b) := by
  symm
  calc -(a - b) = -(a + (-b)) := by rw [r_sub_eq_add_neg]
    _ = (-a) + (-(-b)) := r_neg_add_distrib a (-b)
    _ = (-a) + b := by rw [r_neg_neg]
    _ = b + (-a) := r_add_comm (-a) b
    _ = b - a := (r_sub_eq_add_neg b a).symm

/-- Squaring a sum: `(a + b) * (a + b) = a * a + (a * b + a * b) + b * b`. -/
theorem r_sq_add (a b : R) :
    (a + b) * (a + b) = a * a + (a * b + a * b) + b * b := by
  calc (a + b) * (a + b)
      = a * (a + b) + b * (a + b) := r_right_distrib a b (a + b)
    _ = (a * a + a * b) + (b * a + b * b) := by rw [r_left_distrib, r_left_distrib]
    _ = (a * a + a * b) + (a * b + b * b) := by rw [r_mul_comm b a]
    _ = ((a * a + a * b) + a * b) + b * b := (r_add_assoc (a * a + a * b) (a * b) (b * b)).symm
    _ = (a * a + (a * b + a * b)) + b * b := by rw [r_add_assoc (a * a) (a * b) (a * b)]

end RingLemmas

/-- Concrete instance for integers (`Int`). -/
instance : CommRing Int where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  sub := (· - ·)
  mul := (· * ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg_cancel := Int.add_right_neg
  sub_eq_add_neg := fun _ _ => Int.sub_eq_add_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

instance : TwoCancel Int where
  two_cancel a h := by omega

/-- Concrete instance for exact rational numbers (`Rat`). -/
instance : CommRing Rat where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  sub := (· - ·)
  mul := (· * ·)
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  zero_add := Rat.zero_add
  add_neg_cancel := Rat.add_neg_cancel
  sub_eq_add_neg := Rat.sub_eq_add_neg
  mul_assoc := Rat.mul_assoc
  mul_comm := Rat.mul_comm
  one_mul := Rat.one_mul
  left_distrib := Rat.mul_add

instance : TwoCancel Rat where
  two_cancel a h := by
    have h11 : (1 : Rat) + 1 = 2 := by
      rw [Rat.add_def]
      decide
    have hmul : (2 : Rat) * a = 0 := by
      rw [← h11, Rat.add_mul, Rat.one_mul]
      exact h
    cases Rat.mul_eq_zero.mp hmul with
    | inl h20 => exact absurd h20 (by decide)
    | inr ha => exact ha

end Pythagorean
