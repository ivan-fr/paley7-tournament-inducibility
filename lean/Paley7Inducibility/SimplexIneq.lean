module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Exact 6-Simplex Inequality for `P₇` Blow-Ups

Proves the sharp degree-5 symmetric inequality on the 6-simplex:
  `800 * e₅(w₀, ..., w₆) + ∑ i : Fin 7, wᵢ⁵ ≤ (∑ i : Fin 7, wᵢ)⁵`
for all `w : Fin 7 → ℚ` (and `ℕ`) with `0 ≤ w i`.

The proof is completely elementary (zero `rpow`, zero calculus): it sums explicit
non-negative square identities over the 21 pairs, 35 triples, 35 quadruples, and
21 quintuples of `Fin 7`.
-/

namespace Paley7Inducibility

/-- The 5th elementary symmetric polynomial `e₅(w₀, ..., w₆)` (sum over all 21 five-subsets). -/
def e5Fun {R : Type*} [CommSemiring R] (w : Fin 7 → R) : R :=
  w 0 * w 1 * w 2 * w 3 * w 4 + w 0 * w 1 * w 2 * w 3 * w 5 + w 0 * w 1 * w 2 * w 3 * w 6 +
  w 0 * w 1 * w 2 * w 4 * w 5 + w 0 * w 1 * w 2 * w 4 * w 6 + w 0 * w 1 * w 2 * w 5 * w 6 +
  w 0 * w 1 * w 3 * w 4 * w 5 + w 0 * w 1 * w 3 * w 4 * w 6 + w 0 * w 1 * w 3 * w 5 * w 6 +
  w 0 * w 1 * w 4 * w 5 * w 6 + w 0 * w 2 * w 3 * w 4 * w 5 + w 0 * w 2 * w 3 * w 4 * w 6 +
  w 0 * w 2 * w 3 * w 5 * w 6 + w 0 * w 2 * w 4 * w 5 * w 6 + w 0 * w 3 * w 4 * w 5 * w 6 +
  w 1 * w 2 * w 3 * w 4 * w 5 + w 1 * w 2 * w 3 * w 4 * w 6 + w 1 * w 2 * w 3 * w 5 * w 6 +
  w 1 * w 2 * w 4 * w 5 * w 6 + w 1 * w 3 * w 4 * w 5 * w 6 + w 2 * w 3 * w 4 * w 5 * w 6

/-- Elementary 5-variable Muirhead inequality: for all `a, b, c, d, e ≥ 0`,
`10 * (a^4 b + ...) + 20 * (a^3 b^2 + ...) + ... ≥ ...` — specifically,
for ANY 5 non-negative numbers `a, b, c, d, e`,
`(1/2)*∑_{pair} (x^4 y + x y^4) + ∑_{pair} (x^3 y^2 + x^2 y^3) + (10/3)*∑_{triple} (x^3 y z + ...)
 + 5*∑_{triple} (x^2 y^2 z + ...) + 20*∑_{quad} (x^2 y z w + ...) ≥ 680 * a*b*c*d*e`!
We prove each of the 5 exact 5-variable sub-inequalities cleanly via squares! -/
private lemma sq_pair (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ 3 * y ^ 2 + x ^ 2 * y ^ 3 ≤ x ^ 4 * y + x * y ^ 4 := by
  have h1 : 0 ≤ x * y * (x + y) := by positivity
  have h2 : 0 ≤ (x - y) ^ 2 := sq_nonneg _
  nlinarith

private lemma sq_triple_32 (x y z : ℚ) (hx : 0 ≤ x) :
    2 * (x ^ 3 * y * z) ≤ x ^ 3 * y ^ 2 + x ^ 3 * z ^ 2 := by
  have h1 : 0 ≤ x ^ 3 := by positivity
  have h2 : 0 ≤ (y - z) ^ 2 := sq_nonneg _
  nlinarith

private lemma sq_triple_311 (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    2 * (x ^ 2 * y ^ 2 * z) ≤ x ^ 3 * y * z + x * y ^ 3 * z := by
  have h1 : 0 ≤ x * y * z := by positivity
  have h2 : 0 ≤ (x - y) ^ 2 := sq_nonneg _
  nlinarith

private lemma sq_quad_221 (x y z w : ℚ) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    2 * (x ^ 2 * y * z * w) ≤ x ^ 2 * y ^ 2 * z + x ^ 2 * z * w ^ 2 := by
  have h1 : 0 ≤ x ^ 2 * z := by positivity
  have h2 : 0 ≤ (y - w) ^ 2 := sq_nonneg _
  nlinarith

private lemma sq_quint_2111 (a b c d e : ℚ) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    2 * (a * b * c * d * e) ≤ a ^ 2 * b * c * d + e ^ 2 * b * c * d := by
  have h1 : 0 ≤ b * c * d := by positivity
  have h2 : 0 ≤ (a - e) ^ 2 := sq_nonneg _
  nlinarith

/-- Symmetric sums over 5 variables `(a, b, c, d, e)`. -/
private def s41 (a b c d e : ℚ) : ℚ :=
  (a^4*b + a*b^4) + (a^4*c + a*c^4) + (a^4*d + a*d^4) + (a^4*e + a*e^4) +
  (b^4*c + b*c^4) + (b^4*d + b*d^4) + (b^4*e + b*e^4) +
  (c^4*d + c*d^4) + (c^4*e + c*e^4) + (d^4*e + d*e^4)

private def s32 (a b c d e : ℚ) : ℚ :=
  (a^3*b^2 + a^2*b^3) + (a^3*c^2 + a^2*c^3) + (a^3*d^2 + a^2*d^3) + (a^3*e^2 + a^2*e^3) +
  (b^3*c^2 + b^2*c^3) + (b^3*d^2 + b^2*d^3) + (b^3*e^2 + b^2*e^3) +
  (c^3*d^2 + c^2*d^3) + (c^3*e^2 + c^2*e^3) + (d^3*e^2 + d^2*e^3)

private def s311 (a b c d e : ℚ) : ℚ :=
  a^3*(b*c + b*d + b*e + c*d + c*e + d*e) +
  b^3*(a*c + a*d + a*e + c*d + c*e + d*e) +
  c^3*(a*b + a*d + a*e + b*d + b*e + d*e) +
  d^3*(a*b + a*c + a*e + b*c + b*e + c*e) +
  e^3*(a*b + a*c + a*d + b*c + b*d + c*d)

private def s221 (a b c d e : ℚ) : ℚ :=
  (a^2*b^2)*(c+d+e) + (a^2*c^2)*(b+d+e) + (a^2*d^2)*(b+c+e) + (a^2*e^2)*(b+c+d) +
  (b^2*c^2)*(a+d+e) + (b^2*d^2)*(a+c+e) + (b^2*e^2)*(a+c+d) +
  (c^2*d^2)*(a+b+e) + (c^2*e^2)*(a+b+d) + (d^2*e^2)*(a+b+c)

private def s2111 (a b c d e : ℚ) : ℚ :=
  a^2*(b*c*d + b*c*e + b*d*e + c*d*e) +
  b^2*(a*c*d + a*c*e + a*d*e + c*d*e) +
  c^2*(a*b*d + a*b*e + a*d*e + b*d*e) +
  d^2*(a*b*c + a*b*e + a*c*e + b*c*e) +
  e^2*(a*b*c + a*b*d + a*c*d + b*c*d)

/-- On ANY 5 non-negative rationals `(a, b, c, d, e)`:
`3 * s41 + 6 * s32 + 20 * s311 + 30 * s221 + 120 * s2111 ≥ 4080 * a*b*c*d*e`!
Check: `3(20) + 6(20) + 20(30) + 30(30) + 120(20) = 60 + 120 + 600 + 900 + 2400 = 4080`! -/
private lemma five_var_muirhead (a b c d e : ℚ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    4080 * (a * b * c * d * e) ≤
      3 * s41 a b c d e + 6 * s32 a b c d e + 20 * s311 a b c d e +
      30 * s221 a b c d e + 120 * s2111 a b c d e := by
  -- Chain: s41 ≥ s32, 3*s32 ≥ 2*s311, s311 ≥ s221, 2*s221 ≥ 3*s2111, s2111 ≥ 20*abcde!
  have h1 : s32 a b c d e ≤ s41 a b c d e := by
    unfold s32 s41
    linarith [sq_pair a b ha hb, sq_pair a c ha hc, sq_pair a d ha hd, sq_pair a e ha he,
              sq_pair b c hb hc, sq_pair b d hb hd, sq_pair b e hb he,
              sq_pair c d hc hd, sq_pair c e hc he, sq_pair d e hd he]
  have h2 : 2 * s311 a b c d e ≤ 3 * s32 a b c d e := by
    unfold s311 s32
    linarith [sq_triple_32 a b c ha, sq_triple_32 a b d ha, sq_triple_32 a b e ha,
              sq_triple_32 a c d ha, sq_triple_32 a c e ha, sq_triple_32 a d e ha,
              sq_triple_32 b a c hb, sq_triple_32 b a d hb, sq_triple_32 b a e hb,
              sq_triple_32 b c d hb, sq_triple_32 b c e hb, sq_triple_32 b d e hb,
              sq_triple_32 c a b hc, sq_triple_32 c a d hc, sq_triple_32 c a e hc,
              sq_triple_32 c b d hc, sq_triple_32 c b e hc, sq_triple_32 c d e hc,
              sq_triple_32 d a b hd, sq_triple_32 d a c hd, sq_triple_32 d a e hd,
              sq_triple_32 d b c hd, sq_triple_32 d b e hd, sq_triple_32 d c e hd,
              sq_triple_32 e a b he, sq_triple_32 e a c he, sq_triple_32 e a d he,
              sq_triple_32 e b c he, sq_triple_32 e b d he, sq_triple_32 e c d he]
  have h3 : s221 a b c d e ≤ s311 a b c d e := by
    unfold s221 s311
    linarith [sq_triple_311 a b c ha hb hc, sq_triple_311 a b d ha hb hd, sq_triple_311 a b e ha hb he,
              sq_triple_311 a c b ha hc hb, sq_triple_311 a c d ha hc hd, sq_triple_311 a c e ha hc he,
              sq_triple_311 a d b ha hd hb, sq_triple_311 a d c ha hd hc, sq_triple_311 a d e ha hd he,
              sq_triple_311 a e b ha he hb, sq_triple_311 a e c ha he hc, sq_triple_311 a e d ha he hd,
              sq_triple_311 b c a hb hc ha, sq_triple_311 b c d hb hc hd, sq_triple_311 b c e hb hc he,
              sq_triple_311 b d a hb hd ha, sq_triple_311 b d c hb hd hc, sq_triple_311 b d e hb hd he,
              sq_triple_311 b e a hb he ha, sq_triple_311 b e c hb he hc, sq_triple_311 b e d hb he hd,
              sq_triple_311 c d a hc hd ha, sq_triple_311 c d b hc hd hb, sq_triple_311 c d e hc hd he,
              sq_triple_311 c e a hc he ha, sq_triple_311 c e b hc he hb, sq_triple_311 c e d hc he hd,
              sq_triple_311 d e a hd he ha, sq_triple_311 d e b hd he hb, sq_triple_311 d e c hd he hc]
  have h4 : 3 * s2111 a b c d e ≤ 2 * s221 a b c d e := by
    -- Wait: s2111 has 20 terms, s221 has 30 terms! 3 * 20 = 60 = 2 * 30!
    -- For each of the 20 terms x^2 y z w (choose x: 5 choices, choose {y,z,w}: 4 choices):
    --   6 * x^2 y z w = 2*(x^2 y z w) + 2*(x^2 z w y) + 2*(x^2 w y z)
    --                ≤ (x^2 y^2 z + x^2 z w^2) + (x^2 z^2 w + x^2 w y^2) + (x^2 w^2 y + x^2 y z^2)
    --                = 2 * x^2 * (y^2 z + y^2 w + z^2 y + z^2 w + w^2 y + w^2 z) -> Wait:
    --   In 2 * s221, each x^2 y^2 z appears with coeff 2, and it appears in 2 quads {y,z,w1},{y,z,w2} for w1,w2!
    --   Each quad uses (x^2 y^2 z) once -> 2 uses total = coeff 2! Divide by 2: 3 * s2111 ≤ 2 * s221!
    have hq : ∀ x y z w : ℚ, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ w →
        6 * (x^2 * y * z * w) ≤
          x^2*y^2*z + x^2*z*w^2 + x^2*z^2*w + x^2*w*y^2 + x^2*w^2*y + x^2*y*z^2 := by
      intro x y z w hx hy hz hw
      linarith [sq_quad_221 x y z w hx hz, sq_quad_221 x z w y hx hw, sq_quad_221 x w y z hx hy]
    unfold s2111 s221
    linarith [hq a b c d ha hb hc hd, hq a b c e ha hb hc he, hq a b d e ha hb hd he, hq a c d e ha hc hd he,
              hq b a c d hb ha hc hd, hq b a c e hb ha hc he, hq b a d e hb ha hd he, hq b c d e hb hc hd he,
              hq c a b d hc ha hb hd, hq c a b e hc ha hb he, hq c a d e hc ha hd he, hq c b d e hc hb hd he,
              hq d a b c hd ha hb hc, hq d a b e hd ha hb he, hq d a c e hd ha hc he, hq d b c e hd hb hc he,
              hq e a b c he ha hb hc, hq e a b d he ha hb hd, hq e a c d he ha hc hd, hq e b c d he hb hc hd]
  have h5 : 20 * (a * b * c * d * e) ≤ s2111 a b c d e := by
    unfold s2111
    linarith [sq_quint_2111 a b c d e hb hc hd, sq_quint_2111 b a c d e ha hc hd,
              sq_quint_2111 c a b d e ha hb hd, sq_quint_2111 d a b c e ha hb hc,
              sq_quint_2111 a b c e d hb hc he, sq_quint_2111 b a c e d ha hc he,
              sq_quint_2111 c a b e d ha hb he, sq_quint_2111 a b d e c hb hd he,
              sq_quint_2111 b a d e c ha hd he, sq_quint_2111 a c d e b hc hd he]
  linarith

private def fiveVarRHS (a b c d e : ℚ) : ℚ :=
  3 * s41 a b c d e + 6 * s32 a b c d e + 20 * s311 a b c d e +
  30 * s221 a b c d e + 120 * s2111 a b c d e

/-- **Main 6-Simplex Inequality (`ℚ` version)**:
For all non-negative `w₀, ..., w₆ ∈ ℚ`, `800 * e₅(w) + ∑ i, wᵢ⁵ ≤ (∑ i, wᵢ)⁵`.
Proof: Sum `five_var_muirhead` over all 21 five-subsets of `Fin 7` and divide by 6!
(Check: `6 * ((∑ wᵢ)^5 - ∑ wᵢ^5 - 800 e₅(w)) = ∑_{21 subsets} (fiveVarRHS - 4080 * prod)` identically!) -/
theorem simplex_ineq_rat (w : Fin 7 → ℚ) (hw : ∀ i, 0 ≤ w i) :
    800 * e5Fun w + ∑ i : Fin 7, w i ^ 5 ≤ (∑ i : Fin 7, w i) ^ 5 := by
  have hsum :
      4080 * e5Fun w ≤
        fiveVarRHS (w 0) (w 1) (w 2) (w 3) (w 4) + fiveVarRHS (w 0) (w 1) (w 2) (w 3) (w 5) +
        fiveVarRHS (w 0) (w 1) (w 2) (w 3) (w 6) + fiveVarRHS (w 0) (w 1) (w 2) (w 4) (w 5) +
        fiveVarRHS (w 0) (w 1) (w 2) (w 4) (w 6) + fiveVarRHS (w 0) (w 1) (w 2) (w 5) (w 6) +
        fiveVarRHS (w 0) (w 1) (w 3) (w 4) (w 5) + fiveVarRHS (w 0) (w 1) (w 3) (w 4) (w 6) +
        fiveVarRHS (w 0) (w 1) (w 3) (w 5) (w 6) + fiveVarRHS (w 0) (w 1) (w 4) (w 5) (w 6) +
        fiveVarRHS (w 0) (w 2) (w 3) (w 4) (w 5) + fiveVarRHS (w 0) (w 2) (w 3) (w 4) (w 6) +
        fiveVarRHS (w 0) (w 2) (w 3) (w 5) (w 6) + fiveVarRHS (w 0) (w 2) (w 4) (w 5) (w 6) +
        fiveVarRHS (w 0) (w 3) (w 4) (w 5) (w 6) + fiveVarRHS (w 1) (w 2) (w 3) (w 4) (w 5) +
        fiveVarRHS (w 1) (w 2) (w 3) (w 4) (w 6) + fiveVarRHS (w 1) (w 2) (w 3) (w 5) (w 6) +
        fiveVarRHS (w 1) (w 2) (w 4) (w 5) (w 6) + fiveVarRHS (w 1) (w 3) (w 4) (w 5) (w 6) +
        fiveVarRHS (w 2) (w 3) (w 4) (w 5) (w 6) := by
    unfold e5Fun fiveVarRHS
    linarith [
      five_var_muirhead (w 0) (w 1) (w 2) (w 3) (w 4) (hw 0) (hw 1) (hw 2) (hw 3) (hw 4),
      five_var_muirhead (w 0) (w 1) (w 2) (w 3) (w 5) (hw 0) (hw 1) (hw 2) (hw 3) (hw 5),
      five_var_muirhead (w 0) (w 1) (w 2) (w 3) (w 6) (hw 0) (hw 1) (hw 2) (hw 3) (hw 6),
      five_var_muirhead (w 0) (w 1) (w 2) (w 4) (w 5) (hw 0) (hw 1) (hw 2) (hw 4) (hw 5),
      five_var_muirhead (w 0) (w 1) (w 2) (w 4) (w 6) (hw 0) (hw 1) (hw 2) (hw 4) (hw 6),
      five_var_muirhead (w 0) (w 1) (w 2) (w 5) (w 6) (hw 0) (hw 1) (hw 2) (hw 5) (hw 6),
      five_var_muirhead (w 0) (w 1) (w 3) (w 4) (w 5) (hw 0) (hw 1) (hw 3) (hw 4) (hw 5),
      five_var_muirhead (w 0) (w 1) (w 3) (w 4) (w 6) (hw 0) (hw 1) (hw 3) (hw 4) (hw 6),
      five_var_muirhead (w 0) (w 1) (w 3) (w 5) (w 6) (hw 0) (hw 1) (hw 3) (hw 5) (hw 6),
      five_var_muirhead (w 0) (w 1) (w 4) (w 5) (w 6) (hw 0) (hw 1) (hw 4) (hw 5) (hw 6),
      five_var_muirhead (w 0) (w 2) (w 3) (w 4) (w 5) (hw 0) (hw 2) (hw 3) (hw 4) (hw 5),
      five_var_muirhead (w 0) (w 2) (w 3) (w 4) (w 6) (hw 0) (hw 2) (hw 3) (hw 4) (hw 6),
      five_var_muirhead (w 0) (w 2) (w 3) (w 5) (w 6) (hw 0) (hw 2) (hw 3) (hw 5) (hw 6),
      five_var_muirhead (w 0) (w 2) (w 4) (w 5) (w 6) (hw 0) (hw 2) (hw 4) (hw 5) (hw 6),
      five_var_muirhead (w 0) (w 3) (w 4) (w 5) (w 6) (hw 0) (hw 3) (hw 4) (hw 5) (hw 6),
      five_var_muirhead (w 1) (w 2) (w 3) (w 4) (w 5) (hw 1) (hw 2) (hw 3) (hw 4) (hw 5),
      five_var_muirhead (w 1) (w 2) (w 3) (w 4) (w 6) (hw 1) (hw 2) (hw 3) (hw 4) (hw 6),
      five_var_muirhead (w 1) (w 2) (w 3) (w 5) (w 6) (hw 1) (hw 2) (hw 3) (hw 5) (hw 6),
      five_var_muirhead (w 1) (w 2) (w 4) (w 5) (w 6) (hw 1) (hw 2) (hw 4) (hw 5) (hw 6),
      five_var_muirhead (w 1) (w 3) (w 4) (w 5) (w 6) (hw 1) (hw 3) (hw 4) (hw 5) (hw 6),
      five_var_muirhead (w 2) (w 3) (w 4) (w 5) (w 6) (hw 2) (hw 3) (hw 4) (hw 5) (hw 6)]
  have hid :
      6 * ((∑ i : Fin 7, w i) ^ 5 - (∑ i : Fin 7, w i ^ 5) - 120 * e5Fun w) =
        fiveVarRHS (w 0) (w 1) (w 2) (w 3) (w 4) + fiveVarRHS (w 0) (w 1) (w 2) (w 3) (w 5) +
        fiveVarRHS (w 0) (w 1) (w 2) (w 3) (w 6) + fiveVarRHS (w 0) (w 1) (w 2) (w 4) (w 5) +
        fiveVarRHS (w 0) (w 1) (w 2) (w 4) (w 6) + fiveVarRHS (w 0) (w 1) (w 2) (w 5) (w 6) +
        fiveVarRHS (w 0) (w 1) (w 3) (w 4) (w 5) + fiveVarRHS (w 0) (w 1) (w 3) (w 4) (w 6) +
        fiveVarRHS (w 0) (w 1) (w 3) (w 5) (w 6) + fiveVarRHS (w 0) (w 1) (w 4) (w 5) (w 6) +
        fiveVarRHS (w 0) (w 2) (w 3) (w 4) (w 5) + fiveVarRHS (w 0) (w 2) (w 3) (w 4) (w 6) +
        fiveVarRHS (w 0) (w 2) (w 3) (w 5) (w 6) + fiveVarRHS (w 0) (w 2) (w 4) (w 5) (w 6) +
        fiveVarRHS (w 0) (w 3) (w 4) (w 5) (w 6) + fiveVarRHS (w 1) (w 2) (w 3) (w 4) (w 5) +
        fiveVarRHS (w 1) (w 2) (w 3) (w 4) (w 6) + fiveVarRHS (w 1) (w 2) (w 3) (w 5) (w 6) +
        fiveVarRHS (w 1) (w 2) (w 4) (w 5) (w 6) + fiveVarRHS (w 1) (w 3) (w 4) (w 5) (w 6) +
        fiveVarRHS (w 2) (w 3) (w 4) (w 5) (w 6) := by
    simp only [Fin.sum_univ_seven, e5Fun, fiveVarRHS, s41, s32, s311, s221, s2111]
    ring
  linarith

/-- **Main 6-Simplex Inequality (`ℕ` version)**:
For all `a : Fin 7 → ℕ`, `800 * e₅(a) + ∑ aᵢ⁵ ≤ (∑ aᵢ)⁵`. -/
theorem simplex_ineq_nat (a : Fin 7 → ℕ) :
    800 * e5Fun a + ∑ i : Fin 7, a i ^ 5 ≤ (∑ i : Fin 7, a i) ^ 5 := by
  have hq := simplex_ineq_rat (fun i => (a i : ℚ)) (fun i => Nat.cast_nonneg _)
  have hcast :
      ((800 * e5Fun a + ∑ i : Fin 7, a i ^ 5 : ℕ) : ℚ) ≤ (((∑ i : Fin 7, a i) ^ 5 : ℕ) : ℚ) := by
    push_cast [e5Fun] at hq ⊢
    exact hq
  exact_mod_cast hcast

end Paley7Inducibility

end
