# The Pythagorean Theorem in Lean 4, Explained for Humans

A self-contained, zero-dependency Lean 4 formalization of the Pythagorean theorem (both the forward theorem and its converse, plus the classical square-in-a-square area proof), paired with a plain-English walkthrough and a beginner's guide to how Lean works.

Every algebraic and geometric step is written out explicitly without calling a pre-built library theorem or hiding steps behind black-box automation. The core theorems compile with zero errors, zero `sorry`, and zero axioms of any kind.

---

## Versions and How to Verify

- **Lean version:** `Lean 4.36.0` (`leanprover/lean4:v4.36.0`, pinned in `lean-toolchain`)
- **Lake version:** `5.0.0-src+611c117` (bundled with Lean 4.36.0)
- **Mathlib version:** None. This project uses only the Lean 4.36.0 standard library (`Init`), so there are no external downloads and a full clean build finishes in a few seconds.

To clone, build, and verify both compilation and axioms locally:

```bash
git clone https://github.com/95xp4qk8y5-code/lean4-pythagorean-theorem.git
cd lean4-pythagorean-theorem
lake build
lake env lean VerifyAxioms.lean
```

Expected output from `lake env lean VerifyAxioms.lean`:

```text
'Pythagorean.pythagorean_vectors' does not depend on any axioms
'Pythagorean.pythagorean_vectors_sub' does not depend on any axioms
'Pythagorean.pythagorean_right_triangle' does not depend on any axioms
'Pythagorean.pythagorean_converse' does not depend on any axioms
'Pythagorean.pythagorean_iff' does not depend on any axioms
'Pythagorean.pythagorean_square_rearrangement' does not depend on any axioms
'Pythagorean.Examples.triangle_3_4_5_pythagorean' depends on axioms: [propext]
'Pythagorean.Examples.tilted_rat_pythagorean' depends on axioms: [propext, Classical.choice, Quot.sound]
'Pythagorean.Examples.converse_proves_right_angle' depends on axioms: [propext, Quot.sound]
```

Every general theorem in `Pythagorean/Plane.lean` depends on no axioms at all, and the concrete `Int` / `Rat` checks in `Pythagorean/Examples.lean` use only Lean's built-in foundations (no `sorryAx` and no custom axioms).

### Repository Layout

| File | Contents |
| :--- | :--- |
| `lean-toolchain` | Pins `leanprover/lean4:v4.36.0` |
| `lakefile.toml` | Lake build configuration for library `Pythagorean` |
| `Pythagorean/Ring.lean` | Minimal `CommRing` and `TwoCancel` interfaces (high-school algebra rules) plus instances for `Int` and `Rat` |
| `Pythagorean/Plane.lean` | 2D vectors, points, dot product, orthogonality, `pythagorean_vectors`, `pythagorean_right_triangle`, `pythagorean_converse`, `pythagorean_iff`, and `pythagorean_square_rearrangement` |
| `Pythagorean/Examples.lean` | Verified 3-4-5, shifted 5-12-13, tilted rational (`Rat`), and converse right-angle examples |
| `VerifyAxioms.lean` | Prints `#print axioms` for every theorem |

---

## 1. What We Prove

Take any three points `A`, `B`, and `C` in the 2D coordinate plane:

```text
       C (x_C, y_C)
       |\
       | \
       |  \  hypotenuse c = dist(A, C)
 leg b |   \
       |    \
       |_____\
       B (90 deg)   A (x_A, y_A)
          leg a
```

Instead of carrying square roots around, we work with **squared lengths**:
- For a displacement vector `u = (u.x, u.y)`, its dot product with `v = (v.x, v.y)` is `dot u v = u.x * v.x + u.y * v.y`.
- Its squared length is `normSq u = dot u u = u.x^2 + u.y^2`.
- The squared distance between points `P` and `Q` is `distSq P Q = (Q.x - P.x)^2 + (Q.y - P.y)^2`.
- Two vectors `u` and `v` meet at a right angle (`Orthogonal u v`) when `dot u v = 0`.
- Triangle `ABC` has a right angle at `B` (`RightAngleAt A B C`) when the two leg vectors `B -> A` and `B -> C` are perpendicular.

Because the proof only needs addition, subtraction, multiplication, and their standard commutative-ring laws (`Pythagorean/Ring.lean`), our main theorems work over **any commutative ring `R`** (integers, exact fractions `Rat`, or any real-number field):

1. **Forward Pythagorean theorem (`pythagorean_right_triangle`):**
   If `RightAngleAt A B C`, then `distSq A C = distSq A B + distSq B C` (that is, `c^2 = a^2 + b^2`).
2. **Converse (`pythagorean_converse` and `pythagorean_iff`):**
   Whenever `a + a = 0` implies `a = 0` (which holds in `Int`, `Rat`, and `Real`), `distSq A C = distSq A B + distSq B C` holds **if and only if** the angle at `B` is a right angle.
3. **Square-in-a-square area proof (`pythagorean_square_rearrangement`):**
   The classic geometric dissection where four copies of a right triangle surround a tilted square of area `c^2` inside an outer square of side `a + b`.

---

## 2. Plain-English Walkthrough Mapped to the Lean Code

You only need high-school algebra and coordinates to follow every step below. Each numbered step corresponds directly to a theorem in `Pythagorean/Plane.lean`.

### Step 1: Teach Lean what coordinates, distances, and right angles mean
- **Math idea:** A vector `u = (x, y)` represents an arrow on graph paper. The dot product `u · v = u.x * v.x + u.y * v.y` measures how much two arrows point in the same direction; it equals `0` precisely when they meet at 90 degrees. The dot product of a vector with itself, `u · u = u.x^2 + u.y^2`, is its squared length.
- **In Lean (`Pythagorean/Plane.lean`):**
  - `structure Vec2` and `structure Point2` define `(x, y)` pairs.
  - `displacement P Q` computes the arrow `Q - P = (Q.x - P.x, Q.y - P.y)`.
  - `dot`, `normSq`, `distSq`, `Orthogonal`, and `RightAngleAt` translate those formulas directly into Lean definitions.

### Step 2: Prove that the dot product obeys the familiar foil / distributive rules
- **Math idea:** Before expanding `(u - v) · (u - v)` just like `(x - y)^2` in high-school algebra, we must verify that the dot product is symmetric (`u · v = v · u`) and distributes over vector addition and subtraction:
  - `(u + v) · w = u · w + v · w`
  - `(u - v) · w = u · w - v · w`
- **In Lean (`Pythagorean/Plane.lean`):**
  - `dot_comm` swaps `u.x * v.x` to `v.x * u.x` and `u.y * v.y` to `v.y * u.y` using multiplication commutativity (`r_mul_comm`).
  - `dot_add_left` and `dot_sub_left` expand `(u.x +/- v.x) * w.x + (u.y +/- v.y) * w.y` using distributivity (`r_right_distrib`, `r_sub_mul`) and regroup the four terms (`r_add_add_add_comm`).
  - `dot_add_right` and `dot_sub_right` follow immediately from `dot_comm` and the left versions.

### Step 3: Expand the squared length of `u - v` (the vector Law of Cosines)
- **Math idea:** Just like `(x - y)^2 = x^2 + y^2 - 2xy`, for any two vectors `u` and `v`:
  ```text
  ‖u - v‖^2 = (u - v) · (u - v)
            = u · (u - v) - v · (u - v)
            = (u · u - u · v) - (v · u - v · v)
            = (u · u + v · v) - (u · v + u · v)
            = (‖u‖^2 + ‖v‖^2) - 2(u · v)
  ```
  Notice the cross term `-2(u · v)`. In trigonometry, `u · v = ‖u‖ ‖v‖ cos(theta)`, so this single identity is the Law of Cosines in disguise.
- **In Lean (`Pythagorean/Plane.lean`):**
  - `normSq_sub` writes that exact chain inside a `calc` block, justifying every equals sign with `dot_sub_left`, `dot_sub_right`, `dot_comm`, and sign rules (`r_neg_add_distrib`, `r_neg_neg`).
  - `normSq_add` proves the matching sum version `‖u + v‖^2 = ‖u‖^2 + 2(u · v) + ‖v‖^2`.

### Step 4: Plug in the right-angle condition `u · v = 0`
- **Math idea:** When `u` and `v` are perpendicular, `u · v = 0`, so the cross term `u · v + u · v = 0 + 0 = 0` disappears completely:
  ```text
  ‖u - v‖^2 = (‖u‖^2 + ‖v‖^2) - (0 + 0) = ‖u‖^2 + ‖v‖^2
  ```
- **In Lean (`Pythagorean/Plane.lean`):**
  - `pythagorean_vectors_sub` starts from `normSq_sub u v`, substitutes the hypothesis `h : dot u v = 0` via `rw [h]`, reduces `0 + 0` to `0`, and drops `- 0`.
  - `pythagorean_vectors` proves the same result for `u + v`.

### Step 5: Connect vectors back to the three corners `A`, `B`, `C` of a triangle
- **Math idea:** Call the two legs starting from the right-angle corner `B`:
  - `u = B -> A = A - B`
  - `v = B -> C = C - B`
  How do you walk from `A` straight to `C` along the hypotenuse? Walk backward from `A` to `B` (`-u`), then forward from `B` to `C` (`+v`). In coordinates, `C - A = (C - B) - (A - B) = v - u`.
  Because `B` has a right angle, `u · v = 0` (and by symmetry `v · u = 0`). Applying Step 4 to `v - u` gives:
  ```text
  distSq A C = ‖v - u‖^2 = ‖v‖^2 + ‖u‖^2 = ‖u‖^2 + ‖v‖^2 = distSq A B + distSq B C
  ```
- **In Lean (`Pythagorean/Plane.lean`):**
  - `displacement_triangle` proves the coordinate identity `C - A = (C - B) - (A - B)` using `r_sub_eq_sub_sub_sub`.
  - `distSq_comm` proves `distSq B A = distSq A B` (reversing an arrow negates both coordinates, and `(-x)*(-x) = x*x`).
  - `pythagorean_right_triangle` chains `displacement_triangle`, `pythagorean_vectors_sub`, `r_add_comm`, and `distSq_comm` in one readable `calc` block.

### Step 6: Run the algebra backward for the Converse
- **Math idea:** Suppose `distSq A C = distSq A B + distSq B C`. Comparing that with `‖v - u‖^2 = (‖v‖^2 + ‖u‖^2) - 2(v · u)` lets us cancel `‖v‖^2 + ‖u‖^2` from both sides, leaving `-(v · u + v · u) = 0`, hence `v · u + v · u = 0`. Since `2` is non-zero (in `Int`, `Rat`, or `Real`), `v · u = 0`, which means the angle at `B` is 90 degrees.
- **In Lean (`Pythagorean/Plane.lean`):**
  - `pythagorean_converse` executes that cancellation step by step using `r_add_left_cancel`, `r_neg_neg`, and `TwoCancel.two_cancel`.
  - `pythagorean_iff` packages both directions into a single `↔` theorem.

### Bonus: The Classical Square-in-a-Square Proof
```text
+-------+-----------+
| \     |         / |
|  \ c  |       /   |  Four right triangles (legs a, b; hypotenuse c)
| b \   |  c  /  a  |  arranged inside a big square of side (a + b).
|    \  |   /       |
|  a  \ | /    b    |  Big square area:      (a + b)^2 = a^2 + 2ab + b^2
|      \|/          |  Sum of 5 pieces:      4*(ab/2) + c^2 = 2ab + c^2
+-------+-----------+  Cancel 2ab:           a^2 + b^2 = c^2
```
- **In Lean (`Pythagorean/Plane.lean`):** `pythagorean_square_rearrangement` takes `(a + b) * (a + b) = (a * b + a * b) + c * c`, expands the left side via `r_sq_add`, regroups terms, and applies `r_add_left_cancel` to conclude `a * a + b * b = c * c`.

---

## 3. How Lean Works (Beginner's Guide)

### What is a proof assistant?
A **proof assistant** (or interactive theorem prover) is a programming language whose compiler checks mathematical logic, not just program syntax. In an ordinary language like Python or C++, you test a claim on a few sample inputs and hope you did not miss an edge case. In Lean, you write a proof that covers **every** possible input (infinitely many triangles at once), and Lean mathematically verifies that every logical step follows from accepted rules.

### Types and propositions (the Curry-Howard correspondence)
Lean is built on **dependent type theory**, where mathematics and programming are the same mechanism:
- Every value has a **type**: `3 : Int` means "`3` is an integer", and `A345 : Point2 Int` means "`A345` is a 2D integer point".
- A mathematical statement (a **proposition**) is itself a special kind of type (living in `Prop`).
- A **proof** of a statement `P` is simply a value (term) whose type is `P`.

When Lean sees:
```lean
theorem pythagorean_right_triangle (A B C : Point2 R) (hRight : RightAngleAt A B C) :
    distSq A C = distSq A B + distSq B C := ...
```
it reads this as a function signature: "Given any points `A`, `B`, `C` and any proof `hRight` that the angle at `B` is 90 degrees, produce a proof that `distSq A C = distSq A B + distSq B C`." If the body fails to produce a value of that exact type, the code refuses to compile.

### Tactics and `calc` mode
Writing raw proof terms by hand can feel like writing assembly code. Instead, Lean lets you enter **tactic mode** with the keyword `by`. Tactics are small, interactive proof-building commands that transform your remaining goal step by step:
- `unfold dot` replaces a definition with its formula.
- `rw [h]` rewrites one side of an equation using an already-proved equality `h`.
- `calc` lets you write a human-readable chain of equations `A = B := reason1`, `_ = C := reason2`, just like a textbook derivation.
- `decide` asks Lean to evaluate a finite, decidable check (like `3 * 0 + 0 * 4 = 0`) by direct computation.

Behind the scenes, tactics do **not** bypass logic. They merely assemble an underlying proof term automatically.

### The kernel: why you can trust the check
No matter how complex the tactics, macros, or AI tools used to search for a proof, everything must ultimately pass through Lean's **trusted kernel**. The kernel is a small, carefully audited type-checker written in C++. It ignores how you found the proof; it checks only the final proof term against the core rules of dependent type theory.

Two safeguards make cheating impossible:
1. If you leave an unfinished hole with `sorry`, Lean inserts a special axiom `sorryAx` and warns you loudly.
2. Running `#print axioms MyTheorem` asks the kernel to report every foundational assumption a theorem relies on, all the way down through every helper lemma it called.

### What is Mathlib?
**Mathlib** (`mathlib4`) is Lean 4's massive, community-maintained open-source library of formalized mathematics. It contains millions of lines of code covering algebra, real and complex analysis, topology, number theory, probability, and Euclidean geometry, plus powerful tactics like `ring`, `linarith`, and `simp`.

In this repository, we intentionally built the proof **without** Mathlib so that every ring law and geometric step is visible right in front of the reader and builds in seconds. In larger research projects, mathematicians import Mathlib so they can build on top of hundreds of thousands of already-verified theorems instead of re-proving basic algebra from scratch.

---

## 4. Where Lean Is Used Beyond Textbook Geometry

Formalizing the Pythagorean theorem is a warm-up; the exact same kernel checks much larger systems across mathematics, industry, and AI:

- **Research mathematics formalization:** Mathematicians use Lean and Mathlib to verify subtle, cutting-edge proofs where human refereeing is difficult. Milestones include Peter Scholze's **Liquid Tensor Experiment** (verifying a foundational theorem in condensed mathematics), Terence Tao and collaborators' formalization of the **Polynomial Freiman-Ruzsa (PFR) conjecture**, and the ongoing community effort led by Kevin Buzzard to formalize **Fermat's Last Theorem**.
- **Software and hardware verification:** Engineers use Lean to prove that critical code and circuit designs obey strict safety properties. For example, **AWS** wrote a formal specification and security proofs in Lean for its **Cedar** authorization policy language, and hardware teams verify floating-point units, RISC-V/ARM instruction semantics (such as AWS's **LNSym** symbolic simulator for Armv8 cryptography), and compiler optimizations.
- **Cryptography:** Subtle off-by-one bugs or edge cases in elliptic curves, zero-knowledge (ZK) circuits, and post-quantum primitives can break security completely. Lean is used to verify finite-field arithmetic, hash and signature implementations, and zkVM constraint systems so that security claims hold for all inputs, not just test vectors.
- **AI theorem proving and neuro-symbolic reasoning:** Because Lean's kernel gives an exact, incorruptible pass/fail signal, Lean has become the primary benchmark environment for mathematical AI systems (including Google DeepMind's **AlphaProof**, which reached silver-medal level on International Mathematical Olympiad problems, as well as open models like **DeepSeek-Prover** and **Goedel-Prover**). An AI model can propose thousands of candidate proof steps, and Lean filters out every hallucination automatically.
- **Education and teaching:** Interactive games like the **Natural Number Game** (built on Lean 4) and university proof courses use Lean so students get instant, line-by-line feedback on whether a proof is logically airtight, turning abstract proof-writing into an interactive puzzle.
