module

public import Paley7Inducibility.Defs
public import Mathlib.Data.Real.Sqrt
public import Mathlib.Tactic

@[expose] public section

/-!
# Pure-Integer 7D Degree-2 Bernstein Verification Engine

Implements fast, zero-allocation pure-kernel `Int` evaluators for the 25
degree-2 Bernstein boxes covering `[0, 1]^7`, together with complete
unconditional soundness proofs in `ℝ` (pure-kernel `decide`, exact integer
arithmetic, zero floats).

## Common Scaling
For a box `∏_{j=0}^6 [A_j / K, B_j / K]` (`0 ≤ A_j ≤ B_j ≤ K`), clearing
denominators by `S = 16 * K^4` makes every univariate Bernstein-2 coefficient
and every 7D multiquadratic coefficient an exact `Int`.
-/

namespace Paley7Inducibility.Bernstein

/-- Exact integer ceiling of `max_{x ∈ [0,1]} (x * A + (1 - x) * B + x * (1 - x) * C)` (for `C ≥ 0`). -/
@[inline] def ceilMaxQuad01 (A B C : Int) : Int :=
  let d := if A ≥ B then A - B else B - A
  if C ≤ 0 || d ≥ C then
    if A ≥ B then A else B
  else
    let num := 2 * C * (A + B) + C * C + d * d
    (num + 4 * C - 1) / (4 * C)

/-- Soundness of `ceilMaxQuad01` over `ℝ`: for all `x ∈ [0, 1]` and `C ≥ 0`,
`x * A + (1 - x) * B + x * (1 - x) * C ≤ ceilMaxQuad01 A B C`. -/
lemma quad01_le_ceilMaxQuad01 (A B C : Int) (hC : 0 ≤ C) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x * (A : ℝ) + (1 - x) * (B : ℝ) + x * (1 - x) * (C : ℝ) ≤ (ceilMaxQuad01 A B C : ℝ) := by
  unfold ceilMaxQuad01
  dsimp only
  by_cases hC0 : C ≤ 0
  · have hCeq : C = 0 := le_antisymm hC0 hC
    subst hCeq
    simp only [le_refl, decide_true, Bool.true_or, ↓reduceIte, Int.cast_zero, mul_zero, add_zero]
    split_ifs with hAB
    · have hAB' : (B : ℝ) ≤ (A : ℝ) := by exact_mod_cast hAB
      nlinarith
    · have hBA' : (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast (le_of_not_ge hAB)
      nlinarith
  · have hCpos : 0 < C := lt_of_not_ge hC0
    have hCposR : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hCpos
    let d : Int := if A ≥ B then A - B else B - A
    by_cases hd : d ≥ C
    · have hcond : (decide (C ≤ 0) || decide (d ≥ C)) = true := by simp [hd]
      simp only [d] at hcond hd
      simp only [hcond, ↓reduceIte]
      split_ifs with hAB
      · simp only [hAB, ↓reduceIte] at hd
        have hdR : (C : ℝ) ≤ (A : ℝ) - (B : ℝ) := by exact_mod_cast hd
        have h1 : x * (C : ℝ) ≤ (A : ℝ) - (B : ℝ) := by nlinarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr h1)]
      · simp only [hAB, ↓reduceIte] at hd
        have hdR : (C : ℝ) ≤ (B : ℝ) - (A : ℝ) := by exact_mod_cast hd
        have h1 : (1 - x) * (C : ℝ) ≤ (B : ℝ) - (A : ℝ) := by nlinarith
        nlinarith [mul_nonneg hx0 (sub_nonneg.mpr h1)]
    · have hcond : (decide (C ≤ 0) || decide (d ≥ C)) = false := by simp [hC0, hd]
      simp only [d] at hcond hd
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      have hsq : (2 * (C : ℝ) * x - ((A : ℝ) - (B : ℝ) + (C : ℝ))) ^ 2 ≥ 0 := sq_nonneg _
      have hd2 : (d : ℝ) ^ 2 = ((A : ℝ) - (B : ℝ)) ^ 2 := by
        dsimp [d]; split_ifs <;> push_cast <;> ring
      have hquad : 4 * (C : ℝ) * (x * (A : ℝ) + (1 - x) * (B : ℝ) + x * (1 - x) * (C : ℝ)) ≤
          2 * (C : ℝ) * ((A : ℝ) + (B : ℝ)) + (C : ℝ) ^ 2 + (d : ℝ) ^ 2 := by
        rw [hd2]; linarith
      have hnum_le : 2 * C * (A + B) + C * C + d * d ≤
          4 * C * ((2 * C * (A + B) + C * C + d * d + 4 * C - 1) / (4 * C)) := by
        have h4C : 0 < 4 * C := by omega
        have hmod := Int.emod_lt_of_pos (2 * C * (A + B) + C * C + d * d + 4 * C - 1) h4C
        have hdiv := Int.mul_ediv_add_emod (2 * C * (A + B) + C * C + d * d + 4 * C - 1) (4 * C)
        nlinarith
      have hnum_leR : 2 * (C : ℝ) * ((A : ℝ) + (B : ℝ)) + (C : ℝ) ^ 2 + (d : ℝ) ^ 2 ≤
          4 * (C : ℝ) * (((2 * C * (A + B) + C * C + d * d + 4 * C - 1) / (4 * C) : Int) : ℝ) := by
        have hcast : ((2 * C * (A + B) + C * C + d * d : Int) : ℝ) ≤
            ((4 * C * ((2 * C * (A + B) + C * C + d * d + 4 * C - 1) / (4 * C)) : Int) : ℝ) := by
          exact_mod_cast hnum_le
        push_cast at hcast
        linarith [show (C : ℝ) * (C : ℝ) = (C : ℝ) ^ 2 by ring, show (d : ℝ) * (d : ℝ) = (d : ℝ) ^ 2 by ring]
      nlinarith

/-- Univariate degree-2 Bernstein basis polynomials on `[0, 1]`. -/
def bern2 : Fin 3 → ℝ → ℝ
  | 0, t => (1 - t) ^ 2
  | 1, t => 2 * t * (1 - t)
  | 2, t => t ^ 2

lemma bern2_nonneg (k : Fin 3) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ bern2 k t := by
  fin_cases k <;> simp [bern2] <;> nlinarith

lemma bern2_sum_one (t : ℝ) : ∑ k : Fin 3, bern2 k t = 1 := by
  rw [Fin.sum_univ_three]; simp [bern2]; ring

/-- Scaled integer univariate Bernstein-2 coefficients for interval `[A/K, B/K]`. -/
@[inline] def uP (A B : Int) : Fin 3 → Int
  | 0 => 2 * A
  | 1 => A + B
  | 2 => 2 * B

@[inline] def uQ (K A B : Int) : Fin 3 → Int
  | 0 => 2 * (K - A)
  | 1 => 2 * K - A - B
  | 2 => 2 * (K - B)

@[inline] def uPQ (K A B : Int) : Fin 3 → Int
  | 0 => 2 * A * (K - A)
  | 1 => A * (K - B) + B * (K - A)
  | 2 => 2 * B * (K - B)

@[inline] def uP2Q (K A B : Int) : Fin 3 → Int
  | 0 => 2 * A * A * (K - A)
  | 1 => A * A * (K - B) + B * B * (K - A)
  | 2 => 2 * B * B * (K - B)

@[inline] def uPQ2 (K A B : Int) : Fin 3 → Int
  | 0 => 2 * A * (K - A) * (K - A)
  | 1 => A * (K - B) * (K - B) + B * (K - A) * (K - A)
  | 2 => 2 * B * (K - B) * (K - B)

lemma uP_repr {K A B : Int} {p t : ℝ} (hK : (0 : ℝ) < K)
    (hp : p = (1 - t) * ((A : ℝ) / K) + t * ((B : ℝ) / K)) :
    (2 * (K : ℝ)) * p = ∑ k : Fin 3, bern2 k t * (uP A B k : ℝ) := by
  rw [Fin.sum_univ_three]; simp only [bern2, uP]; push_cast; rw [hp]; field_simp [ne_of_gt hK]; ring

lemma uQ_repr {K A B : Int} {p t : ℝ} (hK : (0 : ℝ) < K)
    (hp : p = (1 - t) * ((A : ℝ) / K) + t * ((B : ℝ) / K)) :
    (2 * (K : ℝ)) * (1 - p) = ∑ k : Fin 3, bern2 k t * (uQ K A B k : ℝ) := by
  rw [Fin.sum_univ_three]; simp only [bern2, uQ]; push_cast; rw [hp]; field_simp [ne_of_gt hK]; ring

lemma uPQ_repr {K A B : Int} {p t : ℝ} (hK : (0 : ℝ) < K)
    (hp : p = (1 - t) * ((A : ℝ) / K) + t * ((B : ℝ) / K)) :
    (2 * (K : ℝ) ^ 2) * (p * (1 - p)) = ∑ k : Fin 3, bern2 k t * (uPQ K A B k : ℝ) := by
  rw [Fin.sum_univ_three]; simp only [bern2, uPQ]; push_cast; rw [hp]; field_simp [ne_of_gt hK]; ring

lemma uP2Q_ub {K A B : Int} {p t : ℝ} (hK : (0 : ℝ) < K) (hA0 : 0 ≤ A) (hAB : A ≤ B) (hBK : B ≤ K)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hp : p = (1 - t) * ((A : ℝ) / K) + t * ((B : ℝ) / K)) :
    (2 * (K : ℝ) ^ 3) * (p ^ 2 * (1 - p)) ≤ ∑ k : Fin 3, bern2 k t * (uP2Q K A B k : ℝ) := by
  have h1 : (2 * (K : ℝ) ^ 3) * (((((A : ℝ) / K) + ((B : ℝ) / K)) * p - ((A : ℝ) / K) * ((B : ℝ) / K)) * (1 - p)) =
      ∑ k : Fin 3, bern2 k t * (uP2Q K A B k : ℝ) := by
    rw [Fin.sum_univ_three]; simp only [bern2, uP2Q]; push_cast; rw [hp]; field_simp [ne_of_gt hK]; ring
  rw [← h1]
  have hA' : (0 : ℝ) ≤ A := by exact_mod_cast hA0
  have hAB' : (A : ℝ) ≤ B := by exact_mod_cast hAB
  have hBK' : (B : ℝ) ≤ K := by exact_mod_cast hBK
  have hpa : (A : ℝ) / K ≤ p := by rw [hp]; nlinarith [div_le_div_of_nonneg_right hAB' (le_of_lt hK)]
  have hpb : p ≤ (B : ℝ) / K := by rw [hp]; nlinarith [div_le_div_of_nonneg_right hAB' (le_of_lt hK)]
  have hp1 : p ≤ 1 := le_trans hpb ((div_le_one hK).mpr hBK')
  have hsec : p ^ 2 ≤ ((A : ℝ) / K + (B : ℝ) / K) * p - ((A : ℝ) / K) * ((B : ℝ) / K) := by nlinarith
  have hK3 : 0 ≤ 2 * (K : ℝ) ^ 3 := by positivity
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsec (by linarith)) hK3

lemma uPQ2_ub {K A B : Int} {p t : ℝ} (hK : (0 : ℝ) < K) (hA0 : 0 ≤ A) (hAB : A ≤ B) (hBK : B ≤ K)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hp : p = (1 - t) * ((A : ℝ) / K) + t * ((B : ℝ) / K)) :
    (2 * (K : ℝ) ^ 3) * (p * (1 - p) ^ 2) ≤ ∑ k : Fin 3, bern2 k t * (uPQ2 K A B k : ℝ) := by
  have h1 : (2 * (K : ℝ) ^ 3) * (p * ((((1 - (B : ℝ) / K) + (1 - (A : ℝ) / K)) * (1 - p) - (1 - (B : ℝ) / K) * (1 - (A : ℝ) / K)))) =
      ∑ k : Fin 3, bern2 k t * (uPQ2 K A B k : ℝ) := by
    rw [Fin.sum_univ_three]; simp only [bern2, uPQ2]; push_cast; rw [hp]; field_simp [ne_of_gt hK]; ring
  rw [← h1]
  have hA' : (0 : ℝ) ≤ A := by exact_mod_cast hA0
  have hAB' : (A : ℝ) ≤ B := by exact_mod_cast hAB
  have hBK' : (B : ℝ) ≤ K := by exact_mod_cast hBK
  have hpa : (A : ℝ) / K ≤ p := by rw [hp]; nlinarith [div_le_div_of_nonneg_right hAB' (le_of_lt hK)]
  have hpb : p ≤ (B : ℝ) / K := by rw [hp]; nlinarith [div_le_div_of_nonneg_right hAB' (le_of_lt hK)]
  have hp0 : 0 ≤ p := le_trans (div_nonneg hA' (le_of_lt hK)) hpa
  have hsec : (1 - p) ^ 2 ≤ ((1 - (B : ℝ) / K) + (1 - (A : ℝ) / K)) * (1 - p) - (1 - (B : ℝ) / K) * (1 - (A : ℝ) / K) := by nlinarith
  have hK3 : 0 ≤ 2 * (K : ℝ) ^ 3 := by positivity
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsec hp0) hK3

/-- Non-negativity of `uP, uQ, uPQ, uP2Q, uPQ2` on valid intervals `0 ≤ A ≤ B ≤ K`. -/
lemma uP_nonneg {A B : Int} (hA : 0 ≤ A) (hAB : A ≤ B) (k : Fin 3) : 0 ≤ uP A B k := by
  fin_cases k <;> simp [uP] <;> omega

lemma uQ_nonneg {K A B : Int} (hAB : A ≤ B) (hBK : B ≤ K) (k : Fin 3) : 0 ≤ uQ K A B k := by
  fin_cases k <;> simp [uQ] <;> omega

lemma uPQ_nonneg {K A B : Int} (hA : 0 ≤ A) (hAB : A ≤ B) (hBK : B ≤ K) (k : Fin 3) : 0 ≤ uPQ K A B k := by
  fin_cases k <;> simp [uPQ] <;> nlinarith

lemma uP2Q_nonneg {K A B : Int} (hA : 0 ≤ A) (hAB : A ≤ B) (hBK : B ≤ K) (k : Fin 3) : 0 ≤ uP2Q K A B k := by
  have hB : 0 ≤ B := by omega
  have hKA : 0 ≤ K - A := by omega
  have hKB : 0 ≤ K - B := by omega
  fin_cases k <;> simp only [uP2Q] <;> positivity

lemma uPQ2_nonneg {K A B : Int} (hA : 0 ≤ A) (hAB : A ≤ B) (hBK : B ≤ K) (k : Fin 3) : 0 ≤ uPQ2 K A B k := by
  have hB : 0 ≤ B := by omega
  have hKA : 0 ≤ K - A := by omega
  have hKB : 0 ≤ K - B := by omega
  fin_cases k <;> simp only [uPQ2] <;> positivity

/-- 7D tensor-product Bernstein-2 weight `∏_{j=0}^6 B_{ks j}(t_j)`. -/
def bern7 (t : Fin 7 → ℝ) (ks : Fin 7 → Fin 3) : ℝ :=
  ∏ j : Fin 7, bern2 (ks j) (t j)

lemma bern7_nonneg {t : Fin 7 → ℝ} (ht0 : ∀ j, 0 ≤ t j) (ht1 : ∀ j, t j ≤ 1) (ks : Fin 7 → Fin 3) :
    0 ≤ bern7 t ks :=
  Finset.prod_nonneg fun j _ => bern2_nonneg (ks j) (ht0 j) (ht1 j)

lemma bern7_sum_one (t : Fin 7 → ℝ) : ∑ ks : Fin 7 → Fin 3, bern7 t ks = 1 := by
  unfold bern7
  rw [← Fintype.prod_sum (fun j k => bern2 k (t j))]
  exact Finset.prod_eq_one fun j _ => bern2_sum_one (t j)

/-- Generic 7D multilinear Bernstein expansion: for any subset `S : Finset (Fin 7)` and
per-coordinate values `c : Fin 7 → Fin 3 → ℝ`, the product of univariate Bernstein sums over `S`
equals the single 7D Bernstein expectation. -/
lemma bern7_prod_expand (t : Fin 7 → ℝ) (S : Finset (Fin 7)) (c : Fin 7 → Fin 3 → ℝ) :
    (∏ j ∈ S, ∑ k : Fin 3, bern2 k (t j) * c j k) =
      ∑ ks : Fin 7 → Fin 3, bern7 t ks * (∏ j ∈ S, c j (ks j)) := by
  let g : Fin 7 → Fin 3 → ℝ := fun j k => bern2 k (t j) * (if j ∈ S then c j k else 1)
  have h1 : (∏ j : Fin 7, ∑ k : Fin 3, g j k) = ∏ j ∈ S, ∑ k : Fin 3, bern2 k (t j) * c j k := by
    rw [← Finset.prod_subset (Finset.subset_univ S)]
    · refine Finset.prod_congr rfl fun j hj => Finset.sum_congr rfl fun k _ => by simp [g, hj]
    · intro j _ hj
      simp only [g, hj, ↓reduceIte, mul_one]
      exact bern2_sum_one (t j)
  rw [← h1, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun ks _ => ?_
  unfold bern7
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.prod_subset (Finset.subset_univ S)]
  · exact Finset.prod_congr rfl fun j hj => by simp [hj]
  · intro j _ hj; simp [hj]

/-- Specification of a 7D rational box `∏_{j=0}^6 [A_j / K, B_j / K]`. -/
structure BoxSpec where
  K : Int
  A0 : Int
  B0 : Int
  A1 : Int
  B1 : Int
  A2 : Int
  B2 : Int
  A3 : Int
  B3 : Int
  A4 : Int
  B4 : Int
  A5 : Int
  B5 : Int
  A6 : Int
  B6 : Int

def BoxSpec.A (b : BoxSpec) : Fin 7 → Int
  | 0 => b.A0 | 1 => b.A1 | 2 => b.A2 | 3 => b.A3 | 4 => b.A4 | 5 => b.A5 | 6 => b.A6

def BoxSpec.B (b : BoxSpec) : Fin 7 → Int
  | 0 => b.B0 | 1 => b.B1 | 2 => b.B2 | 3 => b.B3 | 4 => b.B4 | 5 => b.B5 | 6 => b.B6

def BoxSpec.valid (b : BoxSpec) : Prop :=
  0 < b.K ∧ ∀ j : Fin 7, 0 ≤ b.A j ∧ b.A j ≤ b.B j ∧ b.B j ≤ b.K

def BoxSpec.mem (b : BoxSpec) (p : Fin 7 → ℝ) : Prop :=
  ∀ j : Fin 7, (b.A j : ℝ) / (b.K : ℝ) ≤ p j ∧ p j ≤ (b.B j : ℝ) / (b.K : ℝ)

lemma BoxSpec.exists_params {b : BoxSpec} (hv : b.valid) {p : Fin 7 → ℝ} (hp : b.mem p) :
    ∃ t : Fin 7 → ℝ, (∀ j, 0 ≤ t j ∧ t j ≤ 1) ∧
      ∀ j, p j = (1 - t j) * ((b.A j : ℝ) / b.K) + t j * ((b.B j : ℝ) / b.K) := by
  have hK : (0 : ℝ) < b.K := by exact_mod_cast hv.1
  let t : Fin 7 → ℝ := fun j =>
    if b.A j = b.B j then 0
    else (p j - (b.A j : ℝ) / b.K) / ((b.B j : ℝ) / b.K - (b.A j : ℝ) / b.K)
  refine ⟨t, fun j => ?_, fun j => ?_⟩
  · dsimp [t]; split_ifs with h
    · exact ⟨le_refl 0, by norm_num⟩
    · have hlt : (b.A j : ℝ) < b.B j := by
        have hle := (hv.2 j).2.1
        exact_mod_cast lt_of_le_of_ne hle h
      have hden : 0 < (b.B j : ℝ) / b.K - (b.A j : ℝ) / b.K := by
        rw [← sub_div]; exact div_pos (sub_pos.mpr hlt) hK
      exact ⟨div_nonneg (sub_nonneg.mpr (hp j).1) (le_of_lt hden),
             (div_le_one hden).mpr (sub_le_sub_right (hp j).2 _)⟩
  · dsimp [t]; split_ifs with h
    · have h1 := (hp j).1; have h2 := (hp j).2
      rw [h] at h1 ⊢; linarith
    · have hlt : (b.A j : ℝ) < b.B j := by
        have hle := (hv.2 j).2.1
        exact_mod_cast lt_of_le_of_ne hle h
      have hden : (b.B j : ℝ) / b.K - (b.A j : ℝ) / b.K ≠ 0 := by
        rw [← sub_div]; exact ne_of_gt (div_pos (sub_pos.mpr hlt) hK)
      field_simp [hden]; ring

/-- Helper: 3-way loop over `Fin 3` with zero allocation. -/
@[inline] def all3 (f : Fin 3 → Bool) : Bool := f 0 && f 1 && f 2

lemma all3_iff (f : Fin 3 → Bool) : all3 f = true ↔ ∀ k : Fin 3, f k = true := by
  unfold all3
  constructor
  · intro h k; simp only [Bool.and_eq_true] at h
    fin_cases k
    · exact h.1.1
    · exact h.1.2
    · exact h.2
  · intro h; simp [h 0, h 1, h 2]

/-- 7D loop over all `3^7 = 2187` multi-indices `ks : Fin 7 → Fin 3`. -/
def all3_7 (f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Bool) : Bool :=
  all3 fun k0 => all3 fun k1 => all3 fun k2 => all3 fun k3 =>
    all3 fun k4 => all3 fun k5 => all3 fun k6 => f k0 k1 k2 k3 k4 k5 k6

lemma all3_7_iff (f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Bool) :
    all3_7 f = true ↔ ∀ ks : Fin 7 → Fin 3, f (ks 0) (ks 1) (ks 2) (ks 3) (ks 4) (ks 5) (ks 6) = true := by
  unfold all3_7
  simp only [all3_iff]
  constructor
  · intro h ks; exact h (ks 0) (ks 1) (ks 2) (ks 3) (ks 4) (ks 5) (ks 6)
  · intro h k0 k1 k2 k3 k4 k5 k6
    let ks : Fin 7 → Fin 3 := ![k0, k1, k2, k3, k4, k5, k6]
    simpa [ks] using h ks

/-! ### Exact Straight-Line Integer Point Evaluators (Pass 1, Shells, Cubes) -/

/-- Exact Pass-1 point check at a single 7D Bernstein multi-index (common denominator `S = 16 * K^4`):
verifies `f0Den * F_FULL(1/7) ≤ f0Num * S` and `max_k (7^3 dF/dw_k(1/7)) ≤ m1Max * S`. -/
def checkPass1Pt (K f0Num f0Den m1Max : Int)
    (p0 p1 p2 p3 p4 p5 p6 q0 q1 q2 q3 q4 q5 q6
     pq0 pq1 pq2 pq3 pq4 pq5 pq6
     p2q0 p2q1 p2q2 p2q3 p2q4 p2q5 p2q6
     pq20 pq21 pq22 pq23 pq24 pq25 pq26 : Int) : Bool :=
  let S : Int := 16 * K * K * K * K
  let K2 : Int := K * K
  let qd0 : Int := 24 * (q0 * p1 * q2 * q3 + p0 * q1 * p2 * q3 + p0 * p1 * q2 * p3)
  let qd1 : Int := 24 * (p0 * p1 * q2 * q4 + p0 * q1 * p2 * q4 + p0 * q1 * q2 * p4)
  let qd2 : Int := 24 * (p0 * p1 * q2 * q5 + p0 * q1 * q2 * p5 + q0 * p1 * q2 * p5)
  let qd3 : Int := 24 * (p0 * q1 * q2 * q6 + q0 * p1 * q2 * p6 + p0 * q1 * p2 * p6)
  let qd4 : Int := 24 * (p0 * q1 * q3 * q4 + p0 * p1 * p3 * q4 + q0 * q1 * p3 * p4)
  let qd5 : Int := 24 * (q0 * q1 * p3 * q5 + p0 * p1 * p3 * q5 + q0 * p1 * q3 * p5)
  let qd6 : Int := 24 * (p0 * q1 * q3 * p6 + q0 * p1 * q3 * p6 + q0 * q1 * p3 * p6)
  let qd7 : Int := 24 * (p0 * p1 * q4 * q5 + q0 * q1 * p4 * q5 + p0 * q1 * p4 * p5)
  let qd8 : Int := 24 * (p0 * q1 * p4 * q6 + p0 * q1 * q4 * p6 + q0 * q1 * p4 * p6)
  let qd9 : Int := 24 * (p0 * q1 * p5 * q6 + q0 * q1 * q5 * p6 + q0 * p1 * p5 * p6)
  let qd10 : Int := 24 * (p0 * p2 * q3 * q4 + p0 * q2 * p3 * q4 + q0 * p2 * p3 * q4)
  let qd11 : Int := 24 * (p0 * q2 * p3 * q5 + q0 * q2 * q3 * p5 + q0 * p2 * p3 * p5)
  let qd12 : Int := 24 * (q0 * p2 * p3 * q6 + q0 * q2 * q3 * p6 + p0 * p2 * q3 * p6)
  let qd13 : Int := 24 * (p0 * q2 * q4 * q5 + q0 * p2 * q4 * p5 + p0 * q2 * p4 * p5)
  let qd14 : Int := 24 * (q0 * p2 * q4 * q6 + p0 * q2 * p4 * q6 + p0 * p2 * q4 * p6)
  let qd15 : Int := 24 * (p0 * q2 * p5 * q6 + q0 * p2 * p5 * q6 + q0 * q2 * p5 * p6)
  let qd16 : Int := 24 * (p0 * p3 * q4 * q5 + q0 * p3 * p4 * q5 + q0 * p3 * q4 * p5)
  let qd17 : Int := 24 * (q0 * p3 * q4 * q6 + p0 * q3 * q4 * p6 + q0 * p3 * p4 * p6)
  let qd18 : Int := 24 * (q0 * p3 * p5 * q6 + q0 * p3 * q5 * p6 + q0 * q3 * p5 * p6)
  let qd19 : Int := 24 * (q0 * q4 * p5 * q6 + p0 * p4 * p5 * q6 + q0 * p4 * q5 * p6)
  let qd20 : Int := 24 * (q1 * p2 * q3 * q4 + p1 * q2 * p3 * q4 + p1 * p2 * q3 * p4)
  let qd21 : Int := 24 * (p1 * p2 * q3 * q5 + p1 * q2 * p3 * q5 + p1 * q2 * q3 * p5)
  let qd22 : Int := 24 * (p1 * p2 * q3 * q6 + p1 * q2 * q3 * p6 + q1 * p2 * q3 * p6)
  let qd23 : Int := 24 * (p1 * q2 * q4 * q5 + p1 * p2 * p4 * q5 + q1 * q2 * p4 * p5)
  let qd24 : Int := 24 * (q1 * q2 * p4 * q6 + p1 * p2 * p4 * q6 + q1 * p2 * q4 * p6)
  let qd25 : Int := 24 * (p1 * p2 * q5 * q6 + q1 * q2 * p5 * q6 + p1 * q2 * p5 * p6)
  let qd26 : Int := 24 * (p1 * p3 * q4 * q5 + p1 * q3 * p4 * q5 + q1 * p3 * p4 * q5)
  let qd27 : Int := 24 * (p1 * q3 * p4 * q6 + q1 * q3 * q4 * p6 + q1 * p3 * p4 * p6)
  let qd28 : Int := 24 * (p1 * q3 * q5 * q6 + q1 * p3 * q5 * p6 + p1 * q3 * p5 * p6)
  let qd29 : Int := 24 * (p1 * p4 * q5 * q6 + q1 * p4 * p5 * q6 + q1 * p4 * q5 * p6)
  let qd30 : Int := 24 * (q2 * p3 * q4 * q5 + p2 * q3 * p4 * q5 + p2 * p3 * q4 * p5)
  let qd31 : Int := 24 * (p2 * p3 * q4 * q6 + p2 * q3 * p4 * q6 + p2 * q3 * q4 * p6)
  let qd32 : Int := 24 * (p2 * q3 * q5 * q6 + p2 * p3 * p5 * q6 + q2 * q3 * p5 * p6)
  let qd33 : Int := 24 * (p2 * p4 * q5 * q6 + p2 * q4 * p5 * q6 + q2 * p4 * p5 * q6)
  let qd34 : Int := 24 * (q3 * p4 * q5 * q6 + p3 * q4 * p5 * q6 + p3 * p4 * q5 * p6)
  let d4 : Int := qd0 + qd1 + qd2 + qd3 + qd4 + qd5 + qd6 + qd7 + qd8 + qd9 + qd10 + qd11 + qd12 + qd13 + qd14 + qd15 + qd16 + qd17 + qd18 + qd19 + qd20 + qd21 + qd22 + qd23 + qd24 + qd25 + qd26 + qd27 + qd28 + qd29 + qd30 + qd31 + qd32 + qd33 + qd34
  let d4k0 : Int := qd0 + qd1 + qd2 + qd3 + qd4 + qd5 + qd6 + qd7 + qd8 + qd9 + qd10 + qd11 + qd12 + qd13 + qd14 + qd15 + qd16 + qd17 + qd18 + qd19
  let d4k1 : Int := qd0 + qd1 + qd2 + qd3 + qd4 + qd5 + qd6 + qd7 + qd8 + qd9 + qd20 + qd21 + qd22 + qd23 + qd24 + qd25 + qd26 + qd27 + qd28 + qd29
  let d4k2 : Int := qd0 + qd1 + qd2 + qd3 + qd10 + qd11 + qd12 + qd13 + qd14 + qd15 + qd20 + qd21 + qd22 + qd23 + qd24 + qd25 + qd30 + qd31 + qd32 + qd33
  let d4k3 : Int := qd0 + qd4 + qd5 + qd6 + qd10 + qd11 + qd12 + qd16 + qd17 + qd18 + qd20 + qd21 + qd22 + qd26 + qd27 + qd28 + qd30 + qd31 + qd32 + qd34
  let d4k4 : Int := qd1 + qd4 + qd7 + qd8 + qd10 + qd13 + qd14 + qd16 + qd17 + qd19 + qd20 + qd23 + qd24 + qd26 + qd27 + qd29 + qd30 + qd31 + qd33 + qd34
  let d4k5 : Int := qd2 + qd5 + qd7 + qd9 + qd11 + qd13 + qd15 + qd16 + qd18 + qd19 + qd21 + qd23 + qd25 + qd26 + qd28 + qd29 + qd30 + qd32 + qd33 + qd34
  let d4k6 : Int := qd3 + qd6 + qd8 + qd9 + qd12 + qd14 + qd15 + qd17 + qd18 + qd19 + qd22 + qd24 + qd25 + qd27 + qd28 + qd29 + qd31 + qd32 + qd33 + qd34
  let f40 : Int := 32 * K2 * (pq0 + pq1 + pq2 + pq3 + pq4 + pq5 + pq6)
  let ta_0_0 : Int := 48 * pq0 * q1 * q3
  let ta_0_1 : Int := 48 * pq0 * p1 * p3
  let ta_0_2 : Int := 48 * pq0 * q1 * q5
  let ta_0_3 : Int := 48 * pq0 * p1 * p5
  let ta_0_4 : Int := 48 * pq0 * q2 * q3
  let ta_0_5 : Int := 48 * pq0 * p2 * p3
  let ta_0_6 : Int := 48 * pq0 * q2 * q6
  let ta_0_7 : Int := 48 * pq0 * p2 * p6
  let ta_0_8 : Int := 48 * pq0 * q4 * q5
  let ta_0_9 : Int := 48 * pq0 * p4 * p5
  let ta_0_10 : Int := 48 * pq0 * q4 * q6
  let ta_0_11 : Int := 48 * pq0 * p4 * p6
  let ar0 : Int := ta_0_0 + ta_0_1 + ta_0_2 + ta_0_3 + ta_0_4 + ta_0_5 + ta_0_6 + ta_0_7 + ta_0_8 + ta_0_9 + ta_0_10 + ta_0_11
  let tb_0_0 : Int := 48 * pq0 * q1 * p3
  let tb_0_1 : Int := 48 * pq0 * q1 * p5
  let tb_0_2 : Int := 48 * pq0 * q2 * p3
  let tb_0_3 : Int := 48 * pq0 * q2 * p6
  let tb_0_4 : Int := 48 * pq0 * q4 * p5
  let tb_0_5 : Int := 48 * pq0 * q4 * p6
  let br0 : Int := tb_0_0 + tb_0_1 + tb_0_2 + tb_0_3 + tb_0_4 + tb_0_5
  let tc_0_1 : Int := 96 * p2q0 * q1
  let tc_0_2 : Int := 96 * p2q0 * q2
  let tc_0_3 : Int := 96 * pq20 * p3
  let tc_0_4 : Int := 96 * p2q0 * q4
  let tc_0_5 : Int := 96 * pq20 * p5
  let tc_0_6 : Int := 96 * pq20 * p6
  let cr0 : Int := tc_0_1 + tc_0_2 + tc_0_3 + tc_0_4 + tc_0_5 + tc_0_6
  let ta_1_0 : Int := 48 * pq1 * q0 * q3
  let ta_1_1 : Int := 48 * pq1 * p0 * p3
  let ta_1_2 : Int := 48 * pq1 * q0 * q5
  let ta_1_3 : Int := 48 * pq1 * p0 * p5
  let ta_1_4 : Int := 48 * pq1 * q2 * q4
  let ta_1_5 : Int := 48 * pq1 * p2 * p4
  let ta_1_6 : Int := 48 * pq1 * q2 * q6
  let ta_1_7 : Int := 48 * pq1 * p2 * p6
  let ta_1_8 : Int := 48 * pq1 * q3 * q4
  let ta_1_9 : Int := 48 * pq1 * p3 * p4
  let ta_1_10 : Int := 48 * pq1 * q5 * q6
  let ta_1_11 : Int := 48 * pq1 * p5 * p6
  let ar1 : Int := ta_1_0 + ta_1_1 + ta_1_2 + ta_1_3 + ta_1_4 + ta_1_5 + ta_1_6 + ta_1_7 + ta_1_8 + ta_1_9 + ta_1_10 + ta_1_11
  let tb_1_0 : Int := 48 * pq1 * p0 * q3
  let tb_1_1 : Int := 48 * pq1 * p0 * q5
  let tb_1_2 : Int := 48 * pq1 * q2 * p4
  let tb_1_3 : Int := 48 * pq1 * q2 * p6
  let tb_1_4 : Int := 48 * pq1 * q3 * p4
  let tb_1_5 : Int := 48 * pq1 * q5 * p6
  let br1 : Int := tb_1_0 + tb_1_1 + tb_1_2 + tb_1_3 + tb_1_4 + tb_1_5
  let tc_1_0 : Int := 96 * pq21 * p0
  let tc_1_2 : Int := 96 * p2q1 * q2
  let tc_1_3 : Int := 96 * p2q1 * q3
  let tc_1_4 : Int := 96 * pq21 * p4
  let tc_1_5 : Int := 96 * p2q1 * q5
  let tc_1_6 : Int := 96 * pq21 * p6
  let cr1 : Int := tc_1_0 + tc_1_2 + tc_1_3 + tc_1_4 + tc_1_5 + tc_1_6
  let ta_2_0 : Int := 48 * pq2 * q0 * q3
  let ta_2_1 : Int := 48 * pq2 * p0 * p3
  let ta_2_2 : Int := 48 * pq2 * q0 * q6
  let ta_2_3 : Int := 48 * pq2 * p0 * p6
  let ta_2_4 : Int := 48 * pq2 * q1 * q4
  let ta_2_5 : Int := 48 * pq2 * p1 * p4
  let ta_2_6 : Int := 48 * pq2 * q1 * q6
  let ta_2_7 : Int := 48 * pq2 * p1 * p6
  let ta_2_8 : Int := 48 * pq2 * q3 * q5
  let ta_2_9 : Int := 48 * pq2 * p3 * p5
  let ta_2_10 : Int := 48 * pq2 * q4 * q5
  let ta_2_11 : Int := 48 * pq2 * p4 * p5
  let ar2 : Int := ta_2_0 + ta_2_1 + ta_2_2 + ta_2_3 + ta_2_4 + ta_2_5 + ta_2_6 + ta_2_7 + ta_2_8 + ta_2_9 + ta_2_10 + ta_2_11
  let tb_2_0 : Int := 48 * pq2 * p0 * q3
  let tb_2_1 : Int := 48 * pq2 * p0 * q6
  let tb_2_2 : Int := 48 * pq2 * p1 * q4
  let tb_2_3 : Int := 48 * pq2 * p1 * q6
  let tb_2_4 : Int := 48 * pq2 * q3 * p5
  let tb_2_5 : Int := 48 * pq2 * q4 * p5
  let br2 : Int := tb_2_0 + tb_2_1 + tb_2_2 + tb_2_3 + tb_2_4 + tb_2_5
  let tc_2_0 : Int := 96 * pq22 * p0
  let tc_2_1 : Int := 96 * pq22 * p1
  let tc_2_3 : Int := 96 * p2q2 * q3
  let tc_2_4 : Int := 96 * p2q2 * q4
  let tc_2_5 : Int := 96 * pq22 * p5
  let tc_2_6 : Int := 96 * p2q2 * q6
  let cr2 : Int := tc_2_0 + tc_2_1 + tc_2_3 + tc_2_4 + tc_2_5 + tc_2_6
  let ta_3_0 : Int := 48 * pq3 * q0 * q1
  let ta_3_1 : Int := 48 * pq3 * p0 * p1
  let ta_3_2 : Int := 48 * pq3 * q0 * q2
  let ta_3_3 : Int := 48 * pq3 * p0 * p2
  let ta_3_4 : Int := 48 * pq3 * q1 * q4
  let ta_3_5 : Int := 48 * pq3 * p1 * p4
  let ta_3_6 : Int := 48 * pq3 * q2 * q5
  let ta_3_7 : Int := 48 * pq3 * p2 * p5
  let ta_3_8 : Int := 48 * pq3 * q4 * q6
  let ta_3_9 : Int := 48 * pq3 * p4 * p6
  let ta_3_10 : Int := 48 * pq3 * q5 * q6
  let ta_3_11 : Int := 48 * pq3 * p5 * p6
  let ar3 : Int := ta_3_0 + ta_3_1 + ta_3_2 + ta_3_3 + ta_3_4 + ta_3_5 + ta_3_6 + ta_3_7 + ta_3_8 + ta_3_9 + ta_3_10 + ta_3_11
  let tb_3_0 : Int := 48 * pq3 * q0 * p1
  let tb_3_1 : Int := 48 * pq3 * q0 * p2
  let tb_3_2 : Int := 48 * pq3 * p1 * q4
  let tb_3_3 : Int := 48 * pq3 * p2 * q5
  let tb_3_4 : Int := 48 * pq3 * q4 * p6
  let tb_3_5 : Int := 48 * pq3 * q5 * p6
  let br3 : Int := tb_3_0 + tb_3_1 + tb_3_2 + tb_3_3 + tb_3_4 + tb_3_5
  let tc_3_0 : Int := 96 * p2q3 * q0
  let tc_3_1 : Int := 96 * pq23 * p1
  let tc_3_2 : Int := 96 * pq23 * p2
  let tc_3_4 : Int := 96 * p2q3 * q4
  let tc_3_5 : Int := 96 * p2q3 * q5
  let tc_3_6 : Int := 96 * pq23 * p6
  let cr3 : Int := tc_3_0 + tc_3_1 + tc_3_2 + tc_3_4 + tc_3_5 + tc_3_6
  let ta_4_0 : Int := 48 * pq4 * q0 * q5
  let ta_4_1 : Int := 48 * pq4 * p0 * p5
  let ta_4_2 : Int := 48 * pq4 * q0 * q6
  let ta_4_3 : Int := 48 * pq4 * p0 * p6
  let ta_4_4 : Int := 48 * pq4 * q1 * q2
  let ta_4_5 : Int := 48 * pq4 * p1 * p2
  let ta_4_6 : Int := 48 * pq4 * q1 * q3
  let ta_4_7 : Int := 48 * pq4 * p1 * p3
  let ta_4_8 : Int := 48 * pq4 * q2 * q5
  let ta_4_9 : Int := 48 * pq4 * p2 * p5
  let ta_4_10 : Int := 48 * pq4 * q3 * q6
  let ta_4_11 : Int := 48 * pq4 * p3 * p6
  let ar4 : Int := ta_4_0 + ta_4_1 + ta_4_2 + ta_4_3 + ta_4_4 + ta_4_5 + ta_4_6 + ta_4_7 + ta_4_8 + ta_4_9 + ta_4_10 + ta_4_11
  let tb_4_0 : Int := 48 * pq4 * p0 * q5
  let tb_4_1 : Int := 48 * pq4 * p0 * q6
  let tb_4_2 : Int := 48 * pq4 * q1 * p2
  let tb_4_3 : Int := 48 * pq4 * q1 * p3
  let tb_4_4 : Int := 48 * pq4 * p2 * q5
  let tb_4_5 : Int := 48 * pq4 * p3 * q6
  let br4 : Int := tb_4_0 + tb_4_1 + tb_4_2 + tb_4_3 + tb_4_4 + tb_4_5
  let tc_4_0 : Int := 96 * pq24 * p0
  let tc_4_1 : Int := 96 * p2q4 * q1
  let tc_4_2 : Int := 96 * pq24 * p2
  let tc_4_3 : Int := 96 * pq24 * p3
  let tc_4_5 : Int := 96 * p2q4 * q5
  let tc_4_6 : Int := 96 * p2q4 * q6
  let cr4 : Int := tc_4_0 + tc_4_1 + tc_4_2 + tc_4_3 + tc_4_5 + tc_4_6
  let ta_5_0 : Int := 48 * pq5 * q0 * q1
  let ta_5_1 : Int := 48 * pq5 * p0 * p1
  let ta_5_2 : Int := 48 * pq5 * q0 * q4
  let ta_5_3 : Int := 48 * pq5 * p0 * p4
  let ta_5_4 : Int := 48 * pq5 * q1 * q6
  let ta_5_5 : Int := 48 * pq5 * p1 * p6
  let ta_5_6 : Int := 48 * pq5 * q2 * q3
  let ta_5_7 : Int := 48 * pq5 * p2 * p3
  let ta_5_8 : Int := 48 * pq5 * q2 * q4
  let ta_5_9 : Int := 48 * pq5 * p2 * p4
  let ta_5_10 : Int := 48 * pq5 * q3 * q6
  let ta_5_11 : Int := 48 * pq5 * p3 * p6
  let ar5 : Int := ta_5_0 + ta_5_1 + ta_5_2 + ta_5_3 + ta_5_4 + ta_5_5 + ta_5_6 + ta_5_7 + ta_5_8 + ta_5_9 + ta_5_10 + ta_5_11
  let tb_5_0 : Int := 48 * pq5 * q0 * p1
  let tb_5_1 : Int := 48 * pq5 * q0 * p4
  let tb_5_2 : Int := 48 * pq5 * p1 * q6
  let tb_5_3 : Int := 48 * pq5 * q2 * p3
  let tb_5_4 : Int := 48 * pq5 * q2 * p4
  let tb_5_5 : Int := 48 * pq5 * p3 * q6
  let br5 : Int := tb_5_0 + tb_5_1 + tb_5_2 + tb_5_3 + tb_5_4 + tb_5_5
  let tc_5_0 : Int := 96 * p2q5 * q0
  let tc_5_1 : Int := 96 * pq25 * p1
  let tc_5_2 : Int := 96 * p2q5 * q2
  let tc_5_3 : Int := 96 * pq25 * p3
  let tc_5_4 : Int := 96 * pq25 * p4
  let tc_5_6 : Int := 96 * p2q5 * q6
  let cr5 : Int := tc_5_0 + tc_5_1 + tc_5_2 + tc_5_3 + tc_5_4 + tc_5_6
  let ta_6_0 : Int := 48 * pq6 * q0 * q2
  let ta_6_1 : Int := 48 * pq6 * p0 * p2
  let ta_6_2 : Int := 48 * pq6 * q0 * q4
  let ta_6_3 : Int := 48 * pq6 * p0 * p4
  let ta_6_4 : Int := 48 * pq6 * q1 * q2
  let ta_6_5 : Int := 48 * pq6 * p1 * p2
  let ta_6_6 : Int := 48 * pq6 * q1 * q5
  let ta_6_7 : Int := 48 * pq6 * p1 * p5
  let ta_6_8 : Int := 48 * pq6 * q3 * q4
  let ta_6_9 : Int := 48 * pq6 * p3 * p4
  let ta_6_10 : Int := 48 * pq6 * q3 * q5
  let ta_6_11 : Int := 48 * pq6 * p3 * p5
  let ar6 : Int := ta_6_0 + ta_6_1 + ta_6_2 + ta_6_3 + ta_6_4 + ta_6_5 + ta_6_6 + ta_6_7 + ta_6_8 + ta_6_9 + ta_6_10 + ta_6_11
  let tb_6_0 : Int := 48 * pq6 * q0 * p2
  let tb_6_1 : Int := 48 * pq6 * q0 * p4
  let tb_6_2 : Int := 48 * pq6 * q1 * p2
  let tb_6_3 : Int := 48 * pq6 * q1 * p5
  let tb_6_4 : Int := 48 * pq6 * q3 * p4
  let tb_6_5 : Int := 48 * pq6 * q3 * p5
  let br6 : Int := tb_6_0 + tb_6_1 + tb_6_2 + tb_6_3 + tb_6_4 + tb_6_5
  let tc_6_0 : Int := 96 * p2q6 * q0
  let tc_6_1 : Int := 96 * p2q6 * q1
  let tc_6_2 : Int := 96 * pq26 * p2
  let tc_6_3 : Int := 96 * p2q6 * q3
  let tc_6_4 : Int := 96 * pq26 * p4
  let tc_6_5 : Int := 96 * pq26 * p5
  let cr6 : Int := tc_6_0 + tc_6_1 + tc_6_2 + tc_6_3 + tc_6_4 + tc_6_5
  let mq_0_0 : Int := ceilMaxQuad01 (2 * ta_0_0 + 2 * ta_0_1 + 2 * ta_0_2 + 2 * ta_0_3 + 2 * ta_0_4 + 2 * ta_0_5 + 2 * ta_0_6 + 2 * ta_0_7 + 2 * ta_0_8 + 2 * ta_0_9 + 2 * ta_0_10 + 2 * ta_0_11) (2 * tb_0_0 + 2 * tb_0_1 + 2 * tb_0_2 + 2 * tb_0_3 + 2 * tb_0_4 + 2 * tb_0_5) (3 * tc_0_1 + 3 * tc_0_2 + 3 * tc_0_3 + 3 * tc_0_4 + 3 * tc_0_5 + 3 * tc_0_6)
  let mq_0_1 : Int := ceilMaxQuad01 (ta_1_0 + ta_1_1 + ta_1_2 + ta_1_3) (tb_1_0 + tb_1_1) (tc_1_0)
  let mq_0_2 : Int := ceilMaxQuad01 (ta_2_0 + ta_2_1 + ta_2_2 + ta_2_3) (tb_2_0 + tb_2_1) (tc_2_0)
  let mq_0_3 : Int := ceilMaxQuad01 (ta_3_0 + ta_3_1 + ta_3_2 + ta_3_3) (tb_3_0 + tb_3_1) (tc_3_0)
  let mq_0_4 : Int := ceilMaxQuad01 (ta_4_0 + ta_4_1 + ta_4_2 + ta_4_3) (tb_4_0 + tb_4_1) (tc_4_0)
  let mq_0_5 : Int := ceilMaxQuad01 (ta_5_0 + ta_5_1 + ta_5_2 + ta_5_3) (tb_5_0 + tb_5_1) (tc_5_0)
  let mq_0_6 : Int := ceilMaxQuad01 (ta_6_0 + ta_6_1 + ta_6_2 + ta_6_3) (tb_6_0 + tb_6_1) (tc_6_0)
  let mq_1_0 : Int := ceilMaxQuad01 (ta_0_0 + ta_0_1 + ta_0_2 + ta_0_3) (tb_0_0 + tb_0_1) (tc_0_1)
  let mq_1_1 : Int := ceilMaxQuad01 (2 * ta_1_0 + 2 * ta_1_1 + 2 * ta_1_2 + 2 * ta_1_3 + 2 * ta_1_4 + 2 * ta_1_5 + 2 * ta_1_6 + 2 * ta_1_7 + 2 * ta_1_8 + 2 * ta_1_9 + 2 * ta_1_10 + 2 * ta_1_11) (2 * tb_1_0 + 2 * tb_1_1 + 2 * tb_1_2 + 2 * tb_1_3 + 2 * tb_1_4 + 2 * tb_1_5) (3 * tc_1_0 + 3 * tc_1_2 + 3 * tc_1_3 + 3 * tc_1_4 + 3 * tc_1_5 + 3 * tc_1_6)
  let mq_1_2 : Int := ceilMaxQuad01 (ta_2_4 + ta_2_5 + ta_2_6 + ta_2_7) (tb_2_2 + tb_2_3) (tc_2_1)
  let mq_1_3 : Int := ceilMaxQuad01 (ta_3_0 + ta_3_1 + ta_3_4 + ta_3_5) (tb_3_0 + tb_3_2) (tc_3_1)
  let mq_1_4 : Int := ceilMaxQuad01 (ta_4_4 + ta_4_5 + ta_4_6 + ta_4_7) (tb_4_2 + tb_4_3) (tc_4_1)
  let mq_1_5 : Int := ceilMaxQuad01 (ta_5_0 + ta_5_1 + ta_5_4 + ta_5_5) (tb_5_0 + tb_5_2) (tc_5_1)
  let mq_1_6 : Int := ceilMaxQuad01 (ta_6_4 + ta_6_5 + ta_6_6 + ta_6_7) (tb_6_2 + tb_6_3) (tc_6_1)
  let mq_2_0 : Int := ceilMaxQuad01 (ta_0_4 + ta_0_5 + ta_0_6 + ta_0_7) (tb_0_2 + tb_0_3) (tc_0_2)
  let mq_2_1 : Int := ceilMaxQuad01 (ta_1_4 + ta_1_5 + ta_1_6 + ta_1_7) (tb_1_2 + tb_1_3) (tc_1_2)
  let mq_2_2 : Int := ceilMaxQuad01 (2 * ta_2_0 + 2 * ta_2_1 + 2 * ta_2_2 + 2 * ta_2_3 + 2 * ta_2_4 + 2 * ta_2_5 + 2 * ta_2_6 + 2 * ta_2_7 + 2 * ta_2_8 + 2 * ta_2_9 + 2 * ta_2_10 + 2 * ta_2_11) (2 * tb_2_0 + 2 * tb_2_1 + 2 * tb_2_2 + 2 * tb_2_3 + 2 * tb_2_4 + 2 * tb_2_5) (3 * tc_2_0 + 3 * tc_2_1 + 3 * tc_2_3 + 3 * tc_2_4 + 3 * tc_2_5 + 3 * tc_2_6)
  let mq_2_3 : Int := ceilMaxQuad01 (ta_3_2 + ta_3_3 + ta_3_6 + ta_3_7) (tb_3_1 + tb_3_3) (tc_3_2)
  let mq_2_4 : Int := ceilMaxQuad01 (ta_4_4 + ta_4_5 + ta_4_8 + ta_4_9) (tb_4_2 + tb_4_4) (tc_4_2)
  let mq_2_5 : Int := ceilMaxQuad01 (ta_5_6 + ta_5_7 + ta_5_8 + ta_5_9) (tb_5_3 + tb_5_4) (tc_5_2)
  let mq_2_6 : Int := ceilMaxQuad01 (ta_6_0 + ta_6_1 + ta_6_4 + ta_6_5) (tb_6_0 + tb_6_2) (tc_6_2)
  let mq_3_0 : Int := ceilMaxQuad01 (ta_0_0 + ta_0_1 + ta_0_4 + ta_0_5) (tb_0_0 + tb_0_2) (tc_0_3)
  let mq_3_1 : Int := ceilMaxQuad01 (ta_1_0 + ta_1_1 + ta_1_8 + ta_1_9) (tb_1_0 + tb_1_4) (tc_1_3)
  let mq_3_2 : Int := ceilMaxQuad01 (ta_2_0 + ta_2_1 + ta_2_8 + ta_2_9) (tb_2_0 + tb_2_4) (tc_2_3)
  let mq_3_3 : Int := ceilMaxQuad01 (2 * ta_3_0 + 2 * ta_3_1 + 2 * ta_3_2 + 2 * ta_3_3 + 2 * ta_3_4 + 2 * ta_3_5 + 2 * ta_3_6 + 2 * ta_3_7 + 2 * ta_3_8 + 2 * ta_3_9 + 2 * ta_3_10 + 2 * ta_3_11) (2 * tb_3_0 + 2 * tb_3_1 + 2 * tb_3_2 + 2 * tb_3_3 + 2 * tb_3_4 + 2 * tb_3_5) (3 * tc_3_0 + 3 * tc_3_1 + 3 * tc_3_2 + 3 * tc_3_4 + 3 * tc_3_5 + 3 * tc_3_6)
  let mq_3_4 : Int := ceilMaxQuad01 (ta_4_6 + ta_4_7 + ta_4_10 + ta_4_11) (tb_4_3 + tb_4_5) (tc_4_3)
  let mq_3_5 : Int := ceilMaxQuad01 (ta_5_6 + ta_5_7 + ta_5_10 + ta_5_11) (tb_5_3 + tb_5_5) (tc_5_3)
  let mq_3_6 : Int := ceilMaxQuad01 (ta_6_8 + ta_6_9 + ta_6_10 + ta_6_11) (tb_6_4 + tb_6_5) (tc_6_3)
  let mq_4_0 : Int := ceilMaxQuad01 (ta_0_8 + ta_0_9 + ta_0_10 + ta_0_11) (tb_0_4 + tb_0_5) (tc_0_4)
  let mq_4_1 : Int := ceilMaxQuad01 (ta_1_4 + ta_1_5 + ta_1_8 + ta_1_9) (tb_1_2 + tb_1_4) (tc_1_4)
  let mq_4_2 : Int := ceilMaxQuad01 (ta_2_4 + ta_2_5 + ta_2_10 + ta_2_11) (tb_2_2 + tb_2_5) (tc_2_4)
  let mq_4_3 : Int := ceilMaxQuad01 (ta_3_4 + ta_3_5 + ta_3_8 + ta_3_9) (tb_3_2 + tb_3_4) (tc_3_4)
  let mq_4_4 : Int := ceilMaxQuad01 (2 * ta_4_0 + 2 * ta_4_1 + 2 * ta_4_2 + 2 * ta_4_3 + 2 * ta_4_4 + 2 * ta_4_5 + 2 * ta_4_6 + 2 * ta_4_7 + 2 * ta_4_8 + 2 * ta_4_9 + 2 * ta_4_10 + 2 * ta_4_11) (2 * tb_4_0 + 2 * tb_4_1 + 2 * tb_4_2 + 2 * tb_4_3 + 2 * tb_4_4 + 2 * tb_4_5) (3 * tc_4_0 + 3 * tc_4_1 + 3 * tc_4_2 + 3 * tc_4_3 + 3 * tc_4_5 + 3 * tc_4_6)
  let mq_4_5 : Int := ceilMaxQuad01 (ta_5_2 + ta_5_3 + ta_5_8 + ta_5_9) (tb_5_1 + tb_5_4) (tc_5_4)
  let mq_4_6 : Int := ceilMaxQuad01 (ta_6_2 + ta_6_3 + ta_6_8 + ta_6_9) (tb_6_1 + tb_6_4) (tc_6_4)
  let mq_5_0 : Int := ceilMaxQuad01 (ta_0_2 + ta_0_3 + ta_0_8 + ta_0_9) (tb_0_1 + tb_0_4) (tc_0_5)
  let mq_5_1 : Int := ceilMaxQuad01 (ta_1_2 + ta_1_3 + ta_1_10 + ta_1_11) (tb_1_1 + tb_1_5) (tc_1_5)
  let mq_5_2 : Int := ceilMaxQuad01 (ta_2_8 + ta_2_9 + ta_2_10 + ta_2_11) (tb_2_4 + tb_2_5) (tc_2_5)
  let mq_5_3 : Int := ceilMaxQuad01 (ta_3_6 + ta_3_7 + ta_3_10 + ta_3_11) (tb_3_3 + tb_3_5) (tc_3_5)
  let mq_5_4 : Int := ceilMaxQuad01 (ta_4_0 + ta_4_1 + ta_4_8 + ta_4_9) (tb_4_0 + tb_4_4) (tc_4_5)
  let mq_5_5 : Int := ceilMaxQuad01 (2 * ta_5_0 + 2 * ta_5_1 + 2 * ta_5_2 + 2 * ta_5_3 + 2 * ta_5_4 + 2 * ta_5_5 + 2 * ta_5_6 + 2 * ta_5_7 + 2 * ta_5_8 + 2 * ta_5_9 + 2 * ta_5_10 + 2 * ta_5_11) (2 * tb_5_0 + 2 * tb_5_1 + 2 * tb_5_2 + 2 * tb_5_3 + 2 * tb_5_4 + 2 * tb_5_5) (3 * tc_5_0 + 3 * tc_5_1 + 3 * tc_5_2 + 3 * tc_5_3 + 3 * tc_5_4 + 3 * tc_5_6)
  let mq_5_6 : Int := ceilMaxQuad01 (ta_6_6 + ta_6_7 + ta_6_10 + ta_6_11) (tb_6_3 + tb_6_5) (tc_6_5)
  let mq_6_0 : Int := ceilMaxQuad01 (ta_0_6 + ta_0_7 + ta_0_10 + ta_0_11) (tb_0_3 + tb_0_5) (tc_0_6)
  let mq_6_1 : Int := ceilMaxQuad01 (ta_1_6 + ta_1_7 + ta_1_10 + ta_1_11) (tb_1_3 + tb_1_5) (tc_1_6)
  let mq_6_2 : Int := ceilMaxQuad01 (ta_2_2 + ta_2_3 + ta_2_6 + ta_2_7) (tb_2_1 + tb_2_3) (tc_2_6)
  let mq_6_3 : Int := ceilMaxQuad01 (ta_3_8 + ta_3_9 + ta_3_10 + ta_3_11) (tb_3_4 + tb_3_5) (tc_3_6)
  let mq_6_4 : Int := ceilMaxQuad01 (ta_4_2 + ta_4_3 + ta_4_10 + ta_4_11) (tb_4_1 + tb_4_5) (tc_4_6)
  let mq_6_5 : Int := ceilMaxQuad01 (ta_5_4 + ta_5_5 + ta_5_10 + ta_5_11) (tb_5_2 + tb_5_5) (tc_5_6)
  let mq_6_6 : Int := ceilMaxQuad01 (2 * ta_6_0 + 2 * ta_6_1 + 2 * ta_6_2 + 2 * ta_6_3 + 2 * ta_6_4 + 2 * ta_6_5 + 2 * ta_6_6 + 2 * ta_6_7 + 2 * ta_6_8 + 2 * ta_6_9 + 2 * ta_6_10 + 2 * ta_6_11) (2 * tb_6_0 + 2 * tb_6_1 + 2 * tb_6_2 + 2 * tb_6_3 + 2 * tb_6_4 + 2 * tb_6_5) (3 * tc_6_0 + 3 * tc_6_1 + 3 * tc_6_2 + 3 * tc_6_3 + 3 * tc_6_4 + 3 * tc_6_5)
  let f0 : Int := d4 + f40 +
    ceilMaxQuad01 ar0 br0 cr0 + ceilMaxQuad01 ar1 br1 cr1 + ceilMaxQuad01 ar2 br2 cr2 +
    ceilMaxQuad01 ar3 br3 cr3 + ceilMaxQuad01 ar4 br4 cr4 + ceilMaxQuad01 ar5 br5 cr5 +
    ceilMaxQuad01 ar6 br6 cr6
  let m0 : Int := d4k0 + 128 * K2 * pq0 + mq_0_0 + mq_0_1 + mq_0_2 + mq_0_3 + mq_0_4 + mq_0_5 + mq_0_6
  let m1 : Int := d4k1 + 128 * K2 * pq1 + mq_1_0 + mq_1_1 + mq_1_2 + mq_1_3 + mq_1_4 + mq_1_5 + mq_1_6
  let m2 : Int := d4k2 + 128 * K2 * pq2 + mq_2_0 + mq_2_1 + mq_2_2 + mq_2_3 + mq_2_4 + mq_2_5 + mq_2_6
  let m3 : Int := d4k3 + 128 * K2 * pq3 + mq_3_0 + mq_3_1 + mq_3_2 + mq_3_3 + mq_3_4 + mq_3_5 + mq_3_6
  let m4 : Int := d4k4 + 128 * K2 * pq4 + mq_4_0 + mq_4_1 + mq_4_2 + mq_4_3 + mq_4_4 + mq_4_5 + mq_4_6
  let m5 : Int := d4k5 + 128 * K2 * pq5 + mq_5_0 + mq_5_1 + mq_5_2 + mq_5_3 + mq_5_4 + mq_5_5 + mq_5_6
  let m6 : Int := d4k6 + 128 * K2 * pq6 + mq_6_0 + mq_6_1 + mq_6_2 + mq_6_3 + mq_6_4 + mq_6_5 + mq_6_6
  let mLim : Int := m1Max * S
  decide (f0Den * f0 ≤ f0Num * S) &&
  decide (m0 ≤ mLim) && decide (m1 ≤ mLim) && decide (m2 ≤ mLim) &&
  decide (m3 ≤ mLim) && decide (m4 ≤ mLim) && decide (m5 ≤ mLim) && decide (m6 ≤ mLim)

/-- Exact `G_w` point core returning `(G17, M_d4, M_rep, F40, c14, s2_196, BS_2K)` in scale `S = 16 * K^4`. -/
def evalGwCore (K : Int)
    (p0 p1 p2 p3 p4 p5 p6 q0 q1 q2 q3 q4 q5 q6
     pq0 pq1 pq2 pq3 pq4 pq5 pq6
     p2q0 p2q1 p2q2 p2q3 p2q4 p2q5 p2q6
     pq20 pq21 pq22 pq23 pq24 pq25 pq26 : Int) : Int × Int × Int × Int × Int × Int × Int :=
  let S : Int := 16 * K * K * K * K
  let K2 : Int := K * K
  let bs2K : Int := q1 + q2 + p3 + q4 + p5 + p6
  let qd0 : Int := 24 * (q0 * p1 * q2 * q3 + p0 * q1 * p2 * q3 + p0 * p1 * q2 * p3)
  let qd1 : Int := 24 * (p0 * p1 * q2 * q4 + p0 * q1 * p2 * q4 + p0 * q1 * q2 * p4)
  let qd2 : Int := 24 * (p0 * p1 * q2 * q5 + p0 * q1 * q2 * p5 + q0 * p1 * q2 * p5)
  let qd3 : Int := 24 * (p0 * q1 * q2 * q6 + q0 * p1 * q2 * p6 + p0 * q1 * p2 * p6)
  let qd4 : Int := 24 * (p0 * q1 * q3 * q4 + p0 * p1 * p3 * q4 + q0 * q1 * p3 * p4)
  let qd5 : Int := 24 * (q0 * q1 * p3 * q5 + p0 * p1 * p3 * q5 + q0 * p1 * q3 * p5)
  let qd6 : Int := 24 * (p0 * q1 * q3 * p6 + q0 * p1 * q3 * p6 + q0 * q1 * p3 * p6)
  let qd7 : Int := 24 * (p0 * p1 * q4 * q5 + q0 * q1 * p4 * q5 + p0 * q1 * p4 * p5)
  let qd8 : Int := 24 * (p0 * q1 * p4 * q6 + p0 * q1 * q4 * p6 + q0 * q1 * p4 * p6)
  let qd9 : Int := 24 * (p0 * q1 * p5 * q6 + q0 * q1 * q5 * p6 + q0 * p1 * p5 * p6)
  let qd10 : Int := 24 * (p0 * p2 * q3 * q4 + p0 * q2 * p3 * q4 + q0 * p2 * p3 * q4)
  let qd11 : Int := 24 * (p0 * q2 * p3 * q5 + q0 * q2 * q3 * p5 + q0 * p2 * p3 * p5)
  let qd12 : Int := 24 * (q0 * p2 * p3 * q6 + q0 * q2 * q3 * p6 + p0 * p2 * q3 * p6)
  let qd13 : Int := 24 * (p0 * q2 * q4 * q5 + q0 * p2 * q4 * p5 + p0 * q2 * p4 * p5)
  let qd14 : Int := 24 * (q0 * p2 * q4 * q6 + p0 * q2 * p4 * q6 + p0 * p2 * q4 * p6)
  let qd15 : Int := 24 * (p0 * q2 * p5 * q6 + q0 * p2 * p5 * q6 + q0 * q2 * p5 * p6)
  let qd16 : Int := 24 * (p0 * p3 * q4 * q5 + q0 * p3 * p4 * q5 + q0 * p3 * q4 * p5)
  let qd17 : Int := 24 * (q0 * p3 * q4 * q6 + p0 * q3 * q4 * p6 + q0 * p3 * p4 * p6)
  let qd18 : Int := 24 * (q0 * p3 * p5 * q6 + q0 * p3 * q5 * p6 + q0 * q3 * p5 * p6)
  let qd19 : Int := 24 * (q0 * q4 * p5 * q6 + p0 * p4 * p5 * q6 + q0 * p4 * q5 * p6)
  let qd20 : Int := 24 * (q1 * p2 * q3 * q4 + p1 * q2 * p3 * q4 + p1 * p2 * q3 * p4)
  let qd21 : Int := 24 * (p1 * p2 * q3 * q5 + p1 * q2 * p3 * q5 + p1 * q2 * q3 * p5)
  let qd22 : Int := 24 * (p1 * p2 * q3 * q6 + p1 * q2 * q3 * p6 + q1 * p2 * q3 * p6)
  let qd23 : Int := 24 * (p1 * q2 * q4 * q5 + p1 * p2 * p4 * q5 + q1 * q2 * p4 * p5)
  let qd24 : Int := 24 * (q1 * q2 * p4 * q6 + p1 * p2 * p4 * q6 + q1 * p2 * q4 * p6)
  let qd25 : Int := 24 * (p1 * p2 * q5 * q6 + q1 * q2 * p5 * q6 + p1 * q2 * p5 * p6)
  let qd26 : Int := 24 * (p1 * p3 * q4 * q5 + p1 * q3 * p4 * q5 + q1 * p3 * p4 * q5)
  let qd27 : Int := 24 * (p1 * q3 * p4 * q6 + q1 * q3 * q4 * p6 + q1 * p3 * p4 * p6)
  let qd28 : Int := 24 * (p1 * q3 * q5 * q6 + q1 * p3 * q5 * p6 + p1 * q3 * p5 * p6)
  let qd29 : Int := 24 * (p1 * p4 * q5 * q6 + q1 * p4 * p5 * q6 + q1 * p4 * q5 * p6)
  let qd30 : Int := 24 * (q2 * p3 * q4 * q5 + p2 * q3 * p4 * q5 + p2 * p3 * q4 * p5)
  let qd31 : Int := 24 * (p2 * p3 * q4 * q6 + p2 * q3 * p4 * q6 + p2 * q3 * q4 * p6)
  let qd32 : Int := 24 * (p2 * q3 * q5 * q6 + p2 * p3 * p5 * q6 + q2 * q3 * p5 * p6)
  let qd33 : Int := 24 * (p2 * p4 * q5 * q6 + p2 * q4 * p5 * q6 + q2 * p4 * p5 * q6)
  let qd34 : Int := 24 * (q3 * p4 * q5 * q6 + p3 * q4 * p5 * q6 + p3 * p4 * q5 * p6)
  let posD4 : Int := qd0 + qd1 + qd2 + qd3 + qd4 + qd5 + qd6 + qd7 + qd8 + qd9 + qd10 + qd11 + qd12 + qd13 + qd14 + qd15 + qd16 + qd17 + qd18 + qd19
  let qNo0Sum : Int := qd20 + qd21 + qd22 + qd23 + qd24 + qd25 + qd26 + qd27 + qd28 + qd29 + qd30 + qd31 + qd32 + qd33 + qd34
  let negD4 : Int := 360 * S - qNo0Sum
  let d4 : Int := posD4 - negD4
  let d4k0 : Int := (qd0 + qd1 + qd2 + qd3 + qd4 + qd5 + qd6 + qd7 + qd8 + qd9 + qd10 + qd11 + qd12 + qd13 + qd14 + qd15 + qd16 + qd17 + qd18 + qd19)
  let d4k1 : Int := (qd0 + qd1 + qd2 + qd3 + qd4 + qd5 + qd6 + qd7 + qd8 + qd9 + qd20 + qd21 + qd22 + qd23 + qd24 + qd25 + qd26 + qd27 + qd28 + qd29) - 240 * S
  let d4k2 : Int := (qd0 + qd1 + qd2 + qd3 + qd10 + qd11 + qd12 + qd13 + qd14 + qd15 + qd20 + qd21 + qd22 + qd23 + qd24 + qd25 + qd30 + qd31 + qd32 + qd33) - 240 * S
  let d4k3 : Int := (qd0 + qd4 + qd5 + qd6 + qd10 + qd11 + qd12 + qd16 + qd17 + qd18 + qd20 + qd21 + qd22 + qd26 + qd27 + qd28 + qd30 + qd31 + qd32 + qd34) - 240 * S
  let d4k4 : Int := (qd1 + qd4 + qd7 + qd8 + qd10 + qd13 + qd14 + qd16 + qd17 + qd19 + qd20 + qd23 + qd24 + qd26 + qd27 + qd29 + qd30 + qd31 + qd33 + qd34) - 240 * S
  let d4k5 : Int := (qd2 + qd5 + qd7 + qd9 + qd11 + qd13 + qd15 + qd16 + qd18 + qd19 + qd21 + qd23 + qd25 + qd26 + qd28 + qd29 + qd30 + qd32 + qd33 + qd34) - 240 * S
  let d4k6 : Int := (qd3 + qd6 + qd8 + qd9 + qd12 + qd14 + qd15 + qd17 + qd18 + qd19 + qd22 + qd24 + qd25 + qd27 + qd28 + qd29 + qd31 + qd32 + qd33 + qd34) - 240 * S
  let f40 : Int := 32 * K2 * (pq1 + pq2 + pq3 + pq4 + pq5 + pq6)
  let ta_0_0 : Int := 48 * pq0 * q1 * q3
  let ta_0_1 : Int := 48 * pq0 * p1 * p3
  let ta_0_2 : Int := 48 * pq0 * q1 * q5
  let ta_0_3 : Int := 48 * pq0 * p1 * p5
  let ta_0_4 : Int := 48 * pq0 * q2 * q3
  let ta_0_5 : Int := 48 * pq0 * p2 * p3
  let ta_0_6 : Int := 48 * pq0 * q2 * q6
  let ta_0_7 : Int := 48 * pq0 * p2 * p6
  let ta_0_8 : Int := 48 * pq0 * q4 * q5
  let ta_0_9 : Int := 48 * pq0 * p4 * p5
  let ta_0_10 : Int := 48 * pq0 * q4 * q6
  let ta_0_11 : Int := 48 * pq0 * p4 * p6
  let ar0 : Int := ta_0_0 + ta_0_1 + ta_0_2 + ta_0_3 + ta_0_4 + ta_0_5 + ta_0_6 + ta_0_7 + ta_0_8 + ta_0_9 + ta_0_10 + ta_0_11
  let tb_0_0 : Int := 48 * pq0 * q1 * p3
  let tb_0_1 : Int := 48 * pq0 * q1 * p5
  let tb_0_2 : Int := 48 * pq0 * q2 * p3
  let tb_0_3 : Int := 48 * pq0 * q2 * p6
  let tb_0_4 : Int := 48 * pq0 * q4 * p5
  let tb_0_5 : Int := 48 * pq0 * q4 * p6
  let br0 : Int := tb_0_0 + tb_0_1 + tb_0_2 + tb_0_3 + tb_0_4 + tb_0_5
  let tc_0_1 : Int := 96 * p2q0 * q1
  let tc_0_2 : Int := 96 * p2q0 * q2
  let tc_0_3 : Int := 96 * pq20 * p3
  let tc_0_4 : Int := 96 * p2q0 * q4
  let tc_0_5 : Int := 96 * pq20 * p5
  let tc_0_6 : Int := 96 * pq20 * p6
  let cr0 : Int := tc_0_1 + tc_0_2 + tc_0_3 + tc_0_4 + tc_0_5 + tc_0_6
  let ta_1_0 : Int := 48 * pq1 * q0 * q3
  let ta_1_1 : Int := 48 * pq1 * p0 * p3
  let ta_1_2 : Int := 48 * pq1 * q0 * q5
  let ta_1_3 : Int := 48 * pq1 * p0 * p5
  let ta_1_4 : Int := 48 * pq1 * q2 * q4
  let ta_1_5 : Int := 48 * pq1 * p2 * p4
  let ta_1_6 : Int := 48 * pq1 * q2 * q6
  let ta_1_7 : Int := 48 * pq1 * p2 * p6
  let ta_1_8 : Int := 48 * pq1 * q3 * q4
  let ta_1_9 : Int := 48 * pq1 * p3 * p4
  let ta_1_10 : Int := 48 * pq1 * q5 * q6
  let ta_1_11 : Int := 48 * pq1 * p5 * p6
  let ar1 : Int := ta_1_0 + ta_1_1 + ta_1_2 + ta_1_3 + ta_1_4 + ta_1_5 + ta_1_6 + ta_1_7 + ta_1_8 + ta_1_9 + ta_1_10 + ta_1_11
  let tb_1_0 : Int := 48 * pq1 * p0 * q3
  let tb_1_1 : Int := 48 * pq1 * p0 * q5
  let tb_1_2 : Int := 48 * pq1 * q2 * p4
  let tb_1_3 : Int := 48 * pq1 * q2 * p6
  let tb_1_4 : Int := 48 * pq1 * q3 * p4
  let tb_1_5 : Int := 48 * pq1 * q5 * p6
  let br1 : Int := tb_1_0 + tb_1_1 + tb_1_2 + tb_1_3 + tb_1_4 + tb_1_5
  let tc_1_0 : Int := 96 * pq21 * p0
  let tc_1_2 : Int := 96 * p2q1 * q2
  let tc_1_3 : Int := 96 * p2q1 * q3
  let tc_1_4 : Int := 96 * pq21 * p4
  let tc_1_5 : Int := 96 * p2q1 * q5
  let tc_1_6 : Int := 96 * pq21 * p6
  let cr1 : Int := tc_1_0 + tc_1_2 + tc_1_3 + tc_1_4 + tc_1_5 + tc_1_6
  let ta_2_0 : Int := 48 * pq2 * q0 * q3
  let ta_2_1 : Int := 48 * pq2 * p0 * p3
  let ta_2_2 : Int := 48 * pq2 * q0 * q6
  let ta_2_3 : Int := 48 * pq2 * p0 * p6
  let ta_2_4 : Int := 48 * pq2 * q1 * q4
  let ta_2_5 : Int := 48 * pq2 * p1 * p4
  let ta_2_6 : Int := 48 * pq2 * q1 * q6
  let ta_2_7 : Int := 48 * pq2 * p1 * p6
  let ta_2_8 : Int := 48 * pq2 * q3 * q5
  let ta_2_9 : Int := 48 * pq2 * p3 * p5
  let ta_2_10 : Int := 48 * pq2 * q4 * q5
  let ta_2_11 : Int := 48 * pq2 * p4 * p5
  let ar2 : Int := ta_2_0 + ta_2_1 + ta_2_2 + ta_2_3 + ta_2_4 + ta_2_5 + ta_2_6 + ta_2_7 + ta_2_8 + ta_2_9 + ta_2_10 + ta_2_11
  let tb_2_0 : Int := 48 * pq2 * p0 * q3
  let tb_2_1 : Int := 48 * pq2 * p0 * q6
  let tb_2_2 : Int := 48 * pq2 * p1 * q4
  let tb_2_3 : Int := 48 * pq2 * p1 * q6
  let tb_2_4 : Int := 48 * pq2 * q3 * p5
  let tb_2_5 : Int := 48 * pq2 * q4 * p5
  let br2 : Int := tb_2_0 + tb_2_1 + tb_2_2 + tb_2_3 + tb_2_4 + tb_2_5
  let tc_2_0 : Int := 96 * pq22 * p0
  let tc_2_1 : Int := 96 * pq22 * p1
  let tc_2_3 : Int := 96 * p2q2 * q3
  let tc_2_4 : Int := 96 * p2q2 * q4
  let tc_2_5 : Int := 96 * pq22 * p5
  let tc_2_6 : Int := 96 * p2q2 * q6
  let cr2 : Int := tc_2_0 + tc_2_1 + tc_2_3 + tc_2_4 + tc_2_5 + tc_2_6
  let ta_3_0 : Int := 48 * pq3 * q0 * q1
  let ta_3_1 : Int := 48 * pq3 * p0 * p1
  let ta_3_2 : Int := 48 * pq3 * q0 * q2
  let ta_3_3 : Int := 48 * pq3 * p0 * p2
  let ta_3_4 : Int := 48 * pq3 * q1 * q4
  let ta_3_5 : Int := 48 * pq3 * p1 * p4
  let ta_3_6 : Int := 48 * pq3 * q2 * q5
  let ta_3_7 : Int := 48 * pq3 * p2 * p5
  let ta_3_8 : Int := 48 * pq3 * q4 * q6
  let ta_3_9 : Int := 48 * pq3 * p4 * p6
  let ta_3_10 : Int := 48 * pq3 * q5 * q6
  let ta_3_11 : Int := 48 * pq3 * p5 * p6
  let ar3 : Int := ta_3_0 + ta_3_1 + ta_3_2 + ta_3_3 + ta_3_4 + ta_3_5 + ta_3_6 + ta_3_7 + ta_3_8 + ta_3_9 + ta_3_10 + ta_3_11
  let tb_3_0 : Int := 48 * pq3 * q0 * p1
  let tb_3_1 : Int := 48 * pq3 * q0 * p2
  let tb_3_2 : Int := 48 * pq3 * p1 * q4
  let tb_3_3 : Int := 48 * pq3 * p2 * q5
  let tb_3_4 : Int := 48 * pq3 * q4 * p6
  let tb_3_5 : Int := 48 * pq3 * q5 * p6
  let br3 : Int := tb_3_0 + tb_3_1 + tb_3_2 + tb_3_3 + tb_3_4 + tb_3_5
  let tc_3_0 : Int := 96 * p2q3 * q0
  let tc_3_1 : Int := 96 * pq23 * p1
  let tc_3_2 : Int := 96 * pq23 * p2
  let tc_3_4 : Int := 96 * p2q3 * q4
  let tc_3_5 : Int := 96 * p2q3 * q5
  let tc_3_6 : Int := 96 * pq23 * p6
  let cr3 : Int := tc_3_0 + tc_3_1 + tc_3_2 + tc_3_4 + tc_3_5 + tc_3_6
  let ta_4_0 : Int := 48 * pq4 * q0 * q5
  let ta_4_1 : Int := 48 * pq4 * p0 * p5
  let ta_4_2 : Int := 48 * pq4 * q0 * q6
  let ta_4_3 : Int := 48 * pq4 * p0 * p6
  let ta_4_4 : Int := 48 * pq4 * q1 * q2
  let ta_4_5 : Int := 48 * pq4 * p1 * p2
  let ta_4_6 : Int := 48 * pq4 * q1 * q3
  let ta_4_7 : Int := 48 * pq4 * p1 * p3
  let ta_4_8 : Int := 48 * pq4 * q2 * q5
  let ta_4_9 : Int := 48 * pq4 * p2 * p5
  let ta_4_10 : Int := 48 * pq4 * q3 * q6
  let ta_4_11 : Int := 48 * pq4 * p3 * p6
  let ar4 : Int := ta_4_0 + ta_4_1 + ta_4_2 + ta_4_3 + ta_4_4 + ta_4_5 + ta_4_6 + ta_4_7 + ta_4_8 + ta_4_9 + ta_4_10 + ta_4_11
  let tb_4_0 : Int := 48 * pq4 * p0 * q5
  let tb_4_1 : Int := 48 * pq4 * p0 * q6
  let tb_4_2 : Int := 48 * pq4 * q1 * p2
  let tb_4_3 : Int := 48 * pq4 * q1 * p3
  let tb_4_4 : Int := 48 * pq4 * p2 * q5
  let tb_4_5 : Int := 48 * pq4 * p3 * q6
  let br4 : Int := tb_4_0 + tb_4_1 + tb_4_2 + tb_4_3 + tb_4_4 + tb_4_5
  let tc_4_0 : Int := 96 * pq24 * p0
  let tc_4_1 : Int := 96 * p2q4 * q1
  let tc_4_2 : Int := 96 * pq24 * p2
  let tc_4_3 : Int := 96 * pq24 * p3
  let tc_4_5 : Int := 96 * p2q4 * q5
  let tc_4_6 : Int := 96 * p2q4 * q6
  let cr4 : Int := tc_4_0 + tc_4_1 + tc_4_2 + tc_4_3 + tc_4_5 + tc_4_6
  let ta_5_0 : Int := 48 * pq5 * q0 * q1
  let ta_5_1 : Int := 48 * pq5 * p0 * p1
  let ta_5_2 : Int := 48 * pq5 * q0 * q4
  let ta_5_3 : Int := 48 * pq5 * p0 * p4
  let ta_5_4 : Int := 48 * pq5 * q1 * q6
  let ta_5_5 : Int := 48 * pq5 * p1 * p6
  let ta_5_6 : Int := 48 * pq5 * q2 * q3
  let ta_5_7 : Int := 48 * pq5 * p2 * p3
  let ta_5_8 : Int := 48 * pq5 * q2 * q4
  let ta_5_9 : Int := 48 * pq5 * p2 * p4
  let ta_5_10 : Int := 48 * pq5 * q3 * q6
  let ta_5_11 : Int := 48 * pq5 * p3 * p6
  let ar5 : Int := ta_5_0 + ta_5_1 + ta_5_2 + ta_5_3 + ta_5_4 + ta_5_5 + ta_5_6 + ta_5_7 + ta_5_8 + ta_5_9 + ta_5_10 + ta_5_11
  let tb_5_0 : Int := 48 * pq5 * q0 * p1
  let tb_5_1 : Int := 48 * pq5 * q0 * p4
  let tb_5_2 : Int := 48 * pq5 * p1 * q6
  let tb_5_3 : Int := 48 * pq5 * q2 * p3
  let tb_5_4 : Int := 48 * pq5 * q2 * p4
  let tb_5_5 : Int := 48 * pq5 * p3 * q6
  let br5 : Int := tb_5_0 + tb_5_1 + tb_5_2 + tb_5_3 + tb_5_4 + tb_5_5
  let tc_5_0 : Int := 96 * p2q5 * q0
  let tc_5_1 : Int := 96 * pq25 * p1
  let tc_5_2 : Int := 96 * p2q5 * q2
  let tc_5_3 : Int := 96 * pq25 * p3
  let tc_5_4 : Int := 96 * pq25 * p4
  let tc_5_6 : Int := 96 * p2q5 * q6
  let cr5 : Int := tc_5_0 + tc_5_1 + tc_5_2 + tc_5_3 + tc_5_4 + tc_5_6
  let ta_6_0 : Int := 48 * pq6 * q0 * q2
  let ta_6_1 : Int := 48 * pq6 * p0 * p2
  let ta_6_2 : Int := 48 * pq6 * q0 * q4
  let ta_6_3 : Int := 48 * pq6 * p0 * p4
  let ta_6_4 : Int := 48 * pq6 * q1 * q2
  let ta_6_5 : Int := 48 * pq6 * p1 * p2
  let ta_6_6 : Int := 48 * pq6 * q1 * q5
  let ta_6_7 : Int := 48 * pq6 * p1 * p5
  let ta_6_8 : Int := 48 * pq6 * q3 * q4
  let ta_6_9 : Int := 48 * pq6 * p3 * p4
  let ta_6_10 : Int := 48 * pq6 * q3 * q5
  let ta_6_11 : Int := 48 * pq6 * p3 * p5
  let ar6 : Int := ta_6_0 + ta_6_1 + ta_6_2 + ta_6_3 + ta_6_4 + ta_6_5 + ta_6_6 + ta_6_7 + ta_6_8 + ta_6_9 + ta_6_10 + ta_6_11
  let tb_6_0 : Int := 48 * pq6 * q0 * p2
  let tb_6_1 : Int := 48 * pq6 * q0 * p4
  let tb_6_2 : Int := 48 * pq6 * q1 * p2
  let tb_6_3 : Int := 48 * pq6 * q1 * p5
  let tb_6_4 : Int := 48 * pq6 * q3 * p4
  let tb_6_5 : Int := 48 * pq6 * q3 * p5
  let br6 : Int := tb_6_0 + tb_6_1 + tb_6_2 + tb_6_3 + tb_6_4 + tb_6_5
  let tc_6_0 : Int := 96 * p2q6 * q0
  let tc_6_1 : Int := 96 * p2q6 * q1
  let tc_6_2 : Int := 96 * pq26 * p2
  let tc_6_3 : Int := 96 * p2q6 * q3
  let tc_6_4 : Int := 96 * pq26 * p4
  let tc_6_5 : Int := 96 * pq26 * p5
  let cr6 : Int := tc_6_0 + tc_6_1 + tc_6_2 + tc_6_3 + tc_6_4 + tc_6_5
  let mq_0_0 : Int := ceilMaxQuad01 (2 * ta_0_0 + 2 * ta_0_1 + 2 * ta_0_2 + 2 * ta_0_3 + 2 * ta_0_4 + 2 * ta_0_5 + 2 * ta_0_6 + 2 * ta_0_7 + 2 * ta_0_8 + 2 * ta_0_9 + 2 * ta_0_10 + 2 * ta_0_11) (2 * tb_0_0 + 2 * tb_0_1 + 2 * tb_0_2 + 2 * tb_0_3 + 2 * tb_0_4 + 2 * tb_0_5) (3 * tc_0_1 + 3 * tc_0_2 + 3 * tc_0_3 + 3 * tc_0_4 + 3 * tc_0_5 + 3 * tc_0_6)
  let mq_0_1 : Int := ceilMaxQuad01 (ta_1_0 + ta_1_1 + ta_1_2 + ta_1_3) (tb_1_0 + tb_1_1) (tc_1_0)
  let mq_0_2 : Int := ceilMaxQuad01 (ta_2_0 + ta_2_1 + ta_2_2 + ta_2_3) (tb_2_0 + tb_2_1) (tc_2_0)
  let mq_0_3 : Int := ceilMaxQuad01 (ta_3_0 + ta_3_1 + ta_3_2 + ta_3_3) (tb_3_0 + tb_3_1) (tc_3_0)
  let mq_0_4 : Int := ceilMaxQuad01 (ta_4_0 + ta_4_1 + ta_4_2 + ta_4_3) (tb_4_0 + tb_4_1) (tc_4_0)
  let mq_0_5 : Int := ceilMaxQuad01 (ta_5_0 + ta_5_1 + ta_5_2 + ta_5_3) (tb_5_0 + tb_5_1) (tc_5_0)
  let mq_0_6 : Int := ceilMaxQuad01 (ta_6_0 + ta_6_1 + ta_6_2 + ta_6_3) (tb_6_0 + tb_6_1) (tc_6_0)
  let mq_1_0 : Int := ceilMaxQuad01 (ta_0_0 + ta_0_1 + ta_0_2 + ta_0_3) (tb_0_0 + tb_0_1) (tc_0_1)
  let mq_1_1 : Int := ceilMaxQuad01 (2 * ta_1_0 + 2 * ta_1_1 + 2 * ta_1_2 + 2 * ta_1_3 + 2 * ta_1_4 + 2 * ta_1_5 + 2 * ta_1_6 + 2 * ta_1_7 + 2 * ta_1_8 + 2 * ta_1_9 + 2 * ta_1_10 + 2 * ta_1_11) (2 * tb_1_0 + 2 * tb_1_1 + 2 * tb_1_2 + 2 * tb_1_3 + 2 * tb_1_4 + 2 * tb_1_5) (3 * tc_1_0 + 3 * tc_1_2 + 3 * tc_1_3 + 3 * tc_1_4 + 3 * tc_1_5 + 3 * tc_1_6)
  let mq_1_2 : Int := ceilMaxQuad01 (ta_2_4 + ta_2_5 + ta_2_6 + ta_2_7) (tb_2_2 + tb_2_3) (tc_2_1)
  let mq_1_3 : Int := ceilMaxQuad01 (ta_3_0 + ta_3_1 + ta_3_4 + ta_3_5) (tb_3_0 + tb_3_2) (tc_3_1)
  let mq_1_4 : Int := ceilMaxQuad01 (ta_4_4 + ta_4_5 + ta_4_6 + ta_4_7) (tb_4_2 + tb_4_3) (tc_4_1)
  let mq_1_5 : Int := ceilMaxQuad01 (ta_5_0 + ta_5_1 + ta_5_4 + ta_5_5) (tb_5_0 + tb_5_2) (tc_5_1)
  let mq_1_6 : Int := ceilMaxQuad01 (ta_6_4 + ta_6_5 + ta_6_6 + ta_6_7) (tb_6_2 + tb_6_3) (tc_6_1)
  let mq_2_0 : Int := ceilMaxQuad01 (ta_0_4 + ta_0_5 + ta_0_6 + ta_0_7) (tb_0_2 + tb_0_3) (tc_0_2)
  let mq_2_1 : Int := ceilMaxQuad01 (ta_1_4 + ta_1_5 + ta_1_6 + ta_1_7) (tb_1_2 + tb_1_3) (tc_1_2)
  let mq_2_2 : Int := ceilMaxQuad01 (2 * ta_2_0 + 2 * ta_2_1 + 2 * ta_2_2 + 2 * ta_2_3 + 2 * ta_2_4 + 2 * ta_2_5 + 2 * ta_2_6 + 2 * ta_2_7 + 2 * ta_2_8 + 2 * ta_2_9 + 2 * ta_2_10 + 2 * ta_2_11) (2 * tb_2_0 + 2 * tb_2_1 + 2 * tb_2_2 + 2 * tb_2_3 + 2 * tb_2_4 + 2 * tb_2_5) (3 * tc_2_0 + 3 * tc_2_1 + 3 * tc_2_3 + 3 * tc_2_4 + 3 * tc_2_5 + 3 * tc_2_6)
  let mq_2_3 : Int := ceilMaxQuad01 (ta_3_2 + ta_3_3 + ta_3_6 + ta_3_7) (tb_3_1 + tb_3_3) (tc_3_2)
  let mq_2_4 : Int := ceilMaxQuad01 (ta_4_4 + ta_4_5 + ta_4_8 + ta_4_9) (tb_4_2 + tb_4_4) (tc_4_2)
  let mq_2_5 : Int := ceilMaxQuad01 (ta_5_6 + ta_5_7 + ta_5_8 + ta_5_9) (tb_5_3 + tb_5_4) (tc_5_2)
  let mq_2_6 : Int := ceilMaxQuad01 (ta_6_0 + ta_6_1 + ta_6_4 + ta_6_5) (tb_6_0 + tb_6_2) (tc_6_2)
  let mq_3_0 : Int := ceilMaxQuad01 (ta_0_0 + ta_0_1 + ta_0_4 + ta_0_5) (tb_0_0 + tb_0_2) (tc_0_3)
  let mq_3_1 : Int := ceilMaxQuad01 (ta_1_0 + ta_1_1 + ta_1_8 + ta_1_9) (tb_1_0 + tb_1_4) (tc_1_3)
  let mq_3_2 : Int := ceilMaxQuad01 (ta_2_0 + ta_2_1 + ta_2_8 + ta_2_9) (tb_2_0 + tb_2_4) (tc_2_3)
  let mq_3_3 : Int := ceilMaxQuad01 (2 * ta_3_0 + 2 * ta_3_1 + 2 * ta_3_2 + 2 * ta_3_3 + 2 * ta_3_4 + 2 * ta_3_5 + 2 * ta_3_6 + 2 * ta_3_7 + 2 * ta_3_8 + 2 * ta_3_9 + 2 * ta_3_10 + 2 * ta_3_11) (2 * tb_3_0 + 2 * tb_3_1 + 2 * tb_3_2 + 2 * tb_3_3 + 2 * tb_3_4 + 2 * tb_3_5) (3 * tc_3_0 + 3 * tc_3_1 + 3 * tc_3_2 + 3 * tc_3_4 + 3 * tc_3_5 + 3 * tc_3_6)
  let mq_3_4 : Int := ceilMaxQuad01 (ta_4_6 + ta_4_7 + ta_4_10 + ta_4_11) (tb_4_3 + tb_4_5) (tc_4_3)
  let mq_3_5 : Int := ceilMaxQuad01 (ta_5_6 + ta_5_7 + ta_5_10 + ta_5_11) (tb_5_3 + tb_5_5) (tc_5_3)
  let mq_3_6 : Int := ceilMaxQuad01 (ta_6_8 + ta_6_9 + ta_6_10 + ta_6_11) (tb_6_4 + tb_6_5) (tc_6_3)
  let mq_4_0 : Int := ceilMaxQuad01 (ta_0_8 + ta_0_9 + ta_0_10 + ta_0_11) (tb_0_4 + tb_0_5) (tc_0_4)
  let mq_4_1 : Int := ceilMaxQuad01 (ta_1_4 + ta_1_5 + ta_1_8 + ta_1_9) (tb_1_2 + tb_1_4) (tc_1_4)
  let mq_4_2 : Int := ceilMaxQuad01 (ta_2_4 + ta_2_5 + ta_2_10 + ta_2_11) (tb_2_2 + tb_2_5) (tc_2_4)
  let mq_4_3 : Int := ceilMaxQuad01 (ta_3_4 + ta_3_5 + ta_3_8 + ta_3_9) (tb_3_2 + tb_3_4) (tc_3_4)
  let mq_4_4 : Int := ceilMaxQuad01 (2 * ta_4_0 + 2 * ta_4_1 + 2 * ta_4_2 + 2 * ta_4_3 + 2 * ta_4_4 + 2 * ta_4_5 + 2 * ta_4_6 + 2 * ta_4_7 + 2 * ta_4_8 + 2 * ta_4_9 + 2 * ta_4_10 + 2 * ta_4_11) (2 * tb_4_0 + 2 * tb_4_1 + 2 * tb_4_2 + 2 * tb_4_3 + 2 * tb_4_4 + 2 * tb_4_5) (3 * tc_4_0 + 3 * tc_4_1 + 3 * tc_4_2 + 3 * tc_4_3 + 3 * tc_4_5 + 3 * tc_4_6)
  let mq_4_5 : Int := ceilMaxQuad01 (ta_5_2 + ta_5_3 + ta_5_8 + ta_5_9) (tb_5_1 + tb_5_4) (tc_5_4)
  let mq_4_6 : Int := ceilMaxQuad01 (ta_6_2 + ta_6_3 + ta_6_8 + ta_6_9) (tb_6_1 + tb_6_4) (tc_6_4)
  let mq_5_0 : Int := ceilMaxQuad01 (ta_0_2 + ta_0_3 + ta_0_8 + ta_0_9) (tb_0_1 + tb_0_4) (tc_0_5)
  let mq_5_1 : Int := ceilMaxQuad01 (ta_1_2 + ta_1_3 + ta_1_10 + ta_1_11) (tb_1_1 + tb_1_5) (tc_1_5)
  let mq_5_2 : Int := ceilMaxQuad01 (ta_2_8 + ta_2_9 + ta_2_10 + ta_2_11) (tb_2_4 + tb_2_5) (tc_2_5)
  let mq_5_3 : Int := ceilMaxQuad01 (ta_3_6 + ta_3_7 + ta_3_10 + ta_3_11) (tb_3_3 + tb_3_5) (tc_3_5)
  let mq_5_4 : Int := ceilMaxQuad01 (ta_4_0 + ta_4_1 + ta_4_8 + ta_4_9) (tb_4_0 + tb_4_4) (tc_4_5)
  let mq_5_5 : Int := ceilMaxQuad01 (2 * ta_5_0 + 2 * ta_5_1 + 2 * ta_5_2 + 2 * ta_5_3 + 2 * ta_5_4 + 2 * ta_5_5 + 2 * ta_5_6 + 2 * ta_5_7 + 2 * ta_5_8 + 2 * ta_5_9 + 2 * ta_5_10 + 2 * ta_5_11) (2 * tb_5_0 + 2 * tb_5_1 + 2 * tb_5_2 + 2 * tb_5_3 + 2 * tb_5_4 + 2 * tb_5_5) (3 * tc_5_0 + 3 * tc_5_1 + 3 * tc_5_2 + 3 * tc_5_3 + 3 * tc_5_4 + 3 * tc_5_6)
  let mq_5_6 : Int := ceilMaxQuad01 (ta_6_6 + ta_6_7 + ta_6_10 + ta_6_11) (tb_6_3 + tb_6_5) (tc_6_5)
  let mq_6_0 : Int := ceilMaxQuad01 (ta_0_6 + ta_0_7 + ta_0_10 + ta_0_11) (tb_0_3 + tb_0_5) (tc_0_6)
  let mq_6_1 : Int := ceilMaxQuad01 (ta_1_6 + ta_1_7 + ta_1_10 + ta_1_11) (tb_1_3 + tb_1_5) (tc_1_6)
  let mq_6_2 : Int := ceilMaxQuad01 (ta_2_2 + ta_2_3 + ta_2_6 + ta_2_7) (tb_2_1 + tb_2_3) (tc_2_6)
  let mq_6_3 : Int := ceilMaxQuad01 (ta_3_8 + ta_3_9 + ta_3_10 + ta_3_11) (tb_3_4 + tb_3_5) (tc_3_6)
  let mq_6_4 : Int := ceilMaxQuad01 (ta_4_2 + ta_4_3 + ta_4_10 + ta_4_11) (tb_4_1 + tb_4_5) (tc_4_6)
  let mq_6_5 : Int := ceilMaxQuad01 (ta_5_4 + ta_5_5 + ta_5_10 + ta_5_11) (tb_5_2 + tb_5_5) (tc_5_6)
  let mq_6_6 : Int := ceilMaxQuad01 (2 * ta_6_0 + 2 * ta_6_1 + 2 * ta_6_2 + 2 * ta_6_3 + 2 * ta_6_4 + 2 * ta_6_5 + 2 * ta_6_6 + 2 * ta_6_7 + 2 * ta_6_8 + 2 * ta_6_9 + 2 * ta_6_10 + 2 * ta_6_11) (2 * tb_6_0 + 2 * tb_6_1 + 2 * tb_6_2 + 2 * tb_6_3 + 2 * tb_6_4 + 2 * tb_6_5) (3 * tc_6_0 + 3 * tc_6_1 + 3 * tc_6_2 + 3 * tc_6_3 + 3 * tc_6_4 + 3 * tc_6_5)
  let mRep : Int := f40 +
    ceilMaxQuad01 ar0 br0 cr0 + ceilMaxQuad01 ar1 br1 cr1 + ceilMaxQuad01 ar2 br2 cr2 +
    ceilMaxQuad01 ar3 br3 cr3 + ceilMaxQuad01 ar4 br4 cr4 + ceilMaxQuad01 ar5 br5 cr5 +
    ceilMaxQuad01 ar6 br6 cr6
  let g17 : Int := d4 + mRep
  let mD4 : Int := negD4 + posD4
  let hu0 : Int := d4k0 + mq_0_0 + mq_0_1 + mq_0_2 + mq_0_3 + mq_0_4 + mq_0_5 + mq_0_6
  let hu1 : Int := d4k1 + 128 * K2 * pq1 + mq_1_0 + mq_1_1 + mq_1_2 + mq_1_3 + mq_1_4 + mq_1_5 + mq_1_6
  let hu2 : Int := d4k2 + 128 * K2 * pq2 + mq_2_0 + mq_2_1 + mq_2_2 + mq_2_3 + mq_2_4 + mq_2_5 + mq_2_6
  let hu3 : Int := d4k3 + 128 * K2 * pq3 + mq_3_0 + mq_3_1 + mq_3_2 + mq_3_3 + mq_3_4 + mq_3_5 + mq_3_6
  let hu4 : Int := d4k4 + 128 * K2 * pq4 + mq_4_0 + mq_4_1 + mq_4_2 + mq_4_3 + mq_4_4 + mq_4_5 + mq_4_6
  let hu5 : Int := d4k5 + 128 * K2 * pq5 + mq_5_0 + mq_5_1 + mq_5_2 + mq_5_3 + mq_5_4 + mq_5_5 + mq_5_6
  let hu6 : Int := d4k6 + 128 * K2 * pq6 + mq_6_0 + mq_6_1 + mq_6_2 + mq_6_3 + mq_6_4 + mq_6_5 + mq_6_6
  let c14 : Int := (hu0 + d4k0) + (hu1 + d4k1) + (hu2 + d4k2) + (hu3 + d4k3) +
                   (hu4 + d4k4) + (hu5 + d4k5) + (hu6 + d4k6)
  let rSq (hu hl : Int) : Int :=
    let a1 := (14 * hu - c14).natAbs
    let a2 := (14 * hl - c14).natAbs
    let r : Int := if a1 ≥ a2 then a1 else a2
    r * r
  let s2 : Int := rSq hu0 d4k0 + rSq hu1 d4k1 + rSq hu2 d4k2 + rSq hu3 d4k3 +
                  rSq hu4 d4k4 + rSq hu5 d4k5 + rSq hu6 d4k6
  (g17, mD4, mRep, f40, c14, s2, bs2K)

/-- Pure-Int AM-GM simplex check on `V` (`8*eb + 50*ea + 140*bal ≤ 1/30`, trivial `8*ea`, `-1/2401` margin). -/
@[inline] def checkShellVCore (K : Int) (res : Int × Int × Int × Int × Int × Int × Int) : Bool :=
  let (g17, mD4, mRep, f40, c14, s2, bs2K) := res
  let S : Int := 16 * K * K * K * K
  let qI : Int := 98 * mD4 + 245 * mRep + 75 * f40
  let eI2 : Int := (c14.natAbs : Int) + 9130 * bs2K * (8 * K * K * K)
  let t1 : Int := (Nat.sqrt ((4200 * s2 / 16).toNat) : Int) + 1
  let m0a : Int := eI2 / 480 + 1
  let m0b : Int := (19208 * S) / 1500 + 1
  let m0 : Int := if m0a ≥ m0b then m0a else m0b
  let t2raw : Int := 4200 * m0 - qI
  let t2 : Int := if t2raw ≥ 1 then t2raw else 1
  let chk (t : Int) : Bool :=
    decide (16 * t * (480 * (g17 + S) + eI2) + 480 * s2 ≤ 0) &&
    decide (16 * t * (1500 * (g17 + S) + 19208 * S) + 1500 * s2 ≤ 0) &&
    decide (16 * t * (4200 * (g17 + S) + qI + t) + 4200 * s2 ≤ 0)
  chk t1 || chk t2

/-- Pure-Int 2-endpoint check for `Shell [1/8, 1/4]` on `A` (`eb = 0`, `-G_w ≥ (13 - 270*DA)/2401`). -/
@[inline] def checkShellACore (K : Int) (res : Int × Int × Int × Int × Int × Int × Int) : Bool :=
  let (g17, mD4, mRep, f40, _c14, s2, _bs2K) := res
  let S : Int := 16 * K * K * K * K
  let qI : Int := 98 * mD4 + 245 * mRep + 75 * f40
  let lhs : Int := -3600 * g17 - qI - 30600 * S
  decide (-g17 ≥ 13 * S) && decide (lhs ≥ 0) && decide (lhs * lhs ≥ 900 * s2)

/-- Pure-Int 2-endpoint check for `Shell [1/10, 1/8]` on `A` (`eb = 0`, `-G_w ≥ (108/10 - 255*DA)/2401`). -/
@[inline] def checkShellA10Core (K : Int) (res : Int × Int × Int × Int × Int × Int × Int) : Bool :=
  let (g17, mD4, mRep, f40, _c14, s2, _bs2K) := res
  let S : Int := 16 * K * K * K * K
  let qI : Int := 98 * mD4 + 245 * mRep + 75 * f40
  let lhs : Int := -3600 * g17 - qI - 23580 * S
  decide (-10 * g17 ≥ 108 * S) && decide (lhs ≥ 0) && decide (lhs * lhs ≥ 900 * s2)

/-- Pure-Int 4-corner slope check for `Cube [0, 1/h]^6`: `-G_w ≥ (s0 - sD*D - sE*eb) * B_S / 2401`
on `[0, 1/60] × [0, 1/240]`. -/
@[inline] def checkCubeCorner (K s0 sD sE dN dD eN eD : Int)
    (g17 qI c14Abs bsS s2 : Int) : Bool :=
  let L : Int := 2 * dD * dD * eD
  let lhs : Int := -g17 * L - qI * (2 * dN * dN * eD) - c14Abs * (dD * dD * eN) -
    bsS * (s0 * L - sD * (2 * dN * dD * eD) - sE * (2 * dD * dD * eN))
  let rhsFac : Int := dN * dD * eD
  decide (lhs ≥ 0) && decide (lhs * lhs ≥ rhsFac * rhsFac * s2)

@[inline] def checkCubeCore (K s0 sD sE : Int) (res : Int × Int × Int × Int × Int × Int × Int) : Bool :=
  let (g17, mD4, mRep, f40, c14, s2, bs2K) := res
  if bs2K == 0 then true
  else
    let qI : Int := 98 * mD4 + 245 * mRep + 75 * f40
    let c14Abs : Int := (c14.natAbs : Int)
    let bsS : Int := bs2K * (8 * K * K * K)
    checkCubeCorner K s0 sD sE 0 60 0 240 g17 qI c14Abs bsS s2 &&
    checkCubeCorner K s0 sD sE 1 60 0 240 g17 qI c14Abs bsS s2 &&
    checkCubeCorner K s0 sD sE 0 60 1 240 g17 qI c14Abs bsS s2 &&
    checkCubeCorner K s0 sD sE 1 60 1 240 g17 qI c14Abs bsS s2

/-- Box-level pure-kernel checkers over all `3^7 = 2187` multi-indices. -/
def checkPass1Box (b : BoxSpec) (f0Num f0Den m1Max : Int) : Bool :=
  all3_7 fun k0 k1 k2 k3 k4 k5 k6 =>
    checkPass1Pt b.K f0Num f0Den m1Max
      (uP b.A0 b.B0 k0) (uP b.A1 b.B1 k1) (uP b.A2 b.B2 k2) (uP b.A3 b.B3 k3)
      (uP b.A4 b.B4 k4) (uP b.A5 b.B5 k5) (uP b.A6 b.B6 k6)
      (uQ b.K b.A0 b.B0 k0) (uQ b.K b.A1 b.B1 k1) (uQ b.K b.A2 b.B2 k2) (uQ b.K b.A3 b.B3 k3)
      (uQ b.K b.A4 b.B4 k4) (uQ b.K b.A5 b.B5 k5) (uQ b.K b.A6 b.B6 k6)
      (uPQ b.K b.A0 b.B0 k0) (uPQ b.K b.A1 b.B1 k1) (uPQ b.K b.A2 b.B2 k2) (uPQ b.K b.A3 b.B3 k3)
      (uPQ b.K b.A4 b.B4 k4) (uPQ b.K b.A5 b.B5 k5) (uPQ b.K b.A6 b.B6 k6)
      (uP2Q b.K b.A0 b.B0 k0) (uP2Q b.K b.A1 b.B1 k1) (uP2Q b.K b.A2 b.B2 k2) (uP2Q b.K b.A3 b.B3 k3)
      (uP2Q b.K b.A4 b.B4 k4) (uP2Q b.K b.A5 b.B5 k5) (uP2Q b.K b.A6 b.B6 k6)
      (uPQ2 b.K b.A0 b.B0 k0) (uPQ2 b.K b.A1 b.B1 k1) (uPQ2 b.K b.A2 b.B2 k2) (uPQ2 b.K b.A3 b.B3 k3)
      (uPQ2 b.K b.A4 b.B4 k4) (uPQ2 b.K b.A5 b.B5 k5) (uPQ2 b.K b.A6 b.B6 k6)

def checkShellVBox (b : BoxSpec) : Bool :=
  all3_7 fun k0 k1 k2 k3 k4 k5 k6 =>
    checkShellVCore b.K (evalGwCore b.K
      (uP b.A0 b.B0 k0) (uP b.A1 b.B1 k1) (uP b.A2 b.B2 k2) (uP b.A3 b.B3 k3)
      (uP b.A4 b.B4 k4) (uP b.A5 b.B5 k5) (uP b.A6 b.B6 k6)
      (uQ b.K b.A0 b.B0 k0) (uQ b.K b.A1 b.B1 k1) (uQ b.K b.A2 b.B2 k2) (uQ b.K b.A3 b.B3 k3)
      (uQ b.K b.A4 b.B4 k4) (uQ b.K b.A5 b.B5 k5) (uQ b.K b.A6 b.B6 k6)
      (uPQ b.K b.A0 b.B0 k0) (uPQ b.K b.A1 b.B1 k1) (uPQ b.K b.A2 b.B2 k2) (uPQ b.K b.A3 b.B3 k3)
      (uPQ b.K b.A4 b.B4 k4) (uPQ b.K b.A5 b.B5 k5) (uPQ b.K b.A6 b.B6 k6)
      (uP2Q b.K b.A0 b.B0 k0) (uP2Q b.K b.A1 b.B1 k1) (uP2Q b.K b.A2 b.B2 k2) (uP2Q b.K b.A3 b.B3 k3)
      (uP2Q b.K b.A4 b.B4 k4) (uP2Q b.K b.A5 b.B5 k5) (uP2Q b.K b.A6 b.B6 k6)
      (uPQ2 b.K b.A0 b.B0 k0) (uPQ2 b.K b.A1 b.B1 k1) (uPQ2 b.K b.A2 b.B2 k2) (uPQ2 b.K b.A3 b.B3 k3)
      (uPQ2 b.K b.A4 b.B4 k4) (uPQ2 b.K b.A5 b.B5 k5) (uPQ2 b.K b.A6 b.B6 k6))

def checkShellABox (b : BoxSpec) : Bool :=
  all3_7 fun k0 k1 k2 k3 k4 k5 k6 =>
    checkShellACore b.K (evalGwCore b.K
      (uP b.A0 b.B0 k0) (uP b.A1 b.B1 k1) (uP b.A2 b.B2 k2) (uP b.A3 b.B3 k3)
      (uP b.A4 b.B4 k4) (uP b.A5 b.B5 k5) (uP b.A6 b.B6 k6)
      (uQ b.K b.A0 b.B0 k0) (uQ b.K b.A1 b.B1 k1) (uQ b.K b.A2 b.B2 k2) (uQ b.K b.A3 b.B3 k3)
      (uQ b.K b.A4 b.B4 k4) (uQ b.K b.A5 b.B5 k5) (uQ b.K b.A6 b.B6 k6)
      (uPQ b.K b.A0 b.B0 k0) (uPQ b.K b.A1 b.B1 k1) (uPQ b.K b.A2 b.B2 k2) (uPQ b.K b.A3 b.B3 k3)
      (uPQ b.K b.A4 b.B4 k4) (uPQ b.K b.A5 b.B5 k5) (uPQ b.K b.A6 b.B6 k6)
      (uP2Q b.K b.A0 b.B0 k0) (uP2Q b.K b.A1 b.B1 k1) (uP2Q b.K b.A2 b.B2 k2) (uP2Q b.K b.A3 b.B3 k3)
      (uP2Q b.K b.A4 b.B4 k4) (uP2Q b.K b.A5 b.B5 k5) (uP2Q b.K b.A6 b.B6 k6)
      (uPQ2 b.K b.A0 b.B0 k0) (uPQ2 b.K b.A1 b.B1 k1) (uPQ2 b.K b.A2 b.B2 k2) (uPQ2 b.K b.A3 b.B3 k3)
      (uPQ2 b.K b.A4 b.B4 k4) (uPQ2 b.K b.A5 b.B5 k5) (uPQ2 b.K b.A6 b.B6 k6))

def checkShellA10Box (b : BoxSpec) : Bool :=
  all3_7 fun k0 k1 k2 k3 k4 k5 k6 =>
    checkShellA10Core b.K (evalGwCore b.K
      (uP b.A0 b.B0 k0) (uP b.A1 b.B1 k1) (uP b.A2 b.B2 k2) (uP b.A3 b.B3 k3)
      (uP b.A4 b.B4 k4) (uP b.A5 b.B5 k5) (uP b.A6 b.B6 k6)
      (uQ b.K b.A0 b.B0 k0) (uQ b.K b.A1 b.B1 k1) (uQ b.K b.A2 b.B2 k2) (uQ b.K b.A3 b.B3 k3)
      (uQ b.K b.A4 b.B4 k4) (uQ b.K b.A5 b.B5 k5) (uQ b.K b.A6 b.B6 k6)
      (uPQ b.K b.A0 b.B0 k0) (uPQ b.K b.A1 b.B1 k1) (uPQ b.K b.A2 b.B2 k2) (uPQ b.K b.A3 b.B3 k3)
      (uPQ b.K b.A4 b.B4 k4) (uPQ b.K b.A5 b.B5 k5) (uPQ b.K b.A6 b.B6 k6)
      (uP2Q b.K b.A0 b.B0 k0) (uP2Q b.K b.A1 b.B1 k1) (uP2Q b.K b.A2 b.B2 k2) (uP2Q b.K b.A3 b.B3 k3)
      (uP2Q b.K b.A4 b.B4 k4) (uP2Q b.K b.A5 b.B5 k5) (uP2Q b.K b.A6 b.B6 k6)
      (uPQ2 b.K b.A0 b.B0 k0) (uPQ2 b.K b.A1 b.B1 k1) (uPQ2 b.K b.A2 b.B2 k2) (uPQ2 b.K b.A3 b.B3 k3)
      (uPQ2 b.K b.A4 b.B4 k4) (uPQ2 b.K b.A5 b.B5 k5) (uPQ2 b.K b.A6 b.B6 k6))

def checkCubeBox (b : BoxSpec) (s0 sD sE : Int) : Bool :=
  all3_7 fun k0 k1 k2 k3 k4 k5 k6 =>
    checkCubeCore b.K s0 sD sE (evalGwCore b.K
      (uP b.A0 b.B0 k0) (uP b.A1 b.B1 k1) (uP b.A2 b.B2 k2) (uP b.A3 b.B3 k3)
      (uP b.A4 b.B4 k4) (uP b.A5 b.B5 k5) (uP b.A6 b.B6 k6)
      (uQ b.K b.A0 b.B0 k0) (uQ b.K b.A1 b.B1 k1) (uQ b.K b.A2 b.B2 k2) (uQ b.K b.A3 b.B3 k3)
      (uQ b.K b.A4 b.B4 k4) (uQ b.K b.A5 b.B5 k5) (uQ b.K b.A6 b.B6 k6)
      (uPQ b.K b.A0 b.B0 k0) (uPQ b.K b.A1 b.B1 k1) (uPQ b.K b.A2 b.B2 k2) (uPQ b.K b.A3 b.B3 k3)
      (uPQ b.K b.A4 b.B4 k4) (uPQ b.K b.A5 b.B5 k5) (uPQ b.K b.A6 b.B6 k6)
      (uP2Q b.K b.A0 b.B0 k0) (uP2Q b.K b.A1 b.B1 k1) (uP2Q b.K b.A2 b.B2 k2) (uP2Q b.K b.A3 b.B3 k3)
      (uP2Q b.K b.A4 b.B4 k4) (uP2Q b.K b.A5 b.B5 k5) (uP2Q b.K b.A6 b.B6 k6)
      (uPQ2 b.K b.A0 b.B0 k0) (uPQ2 b.K b.A1 b.B1 k1) (uPQ2 b.K b.A2 b.B2 k2) (uPQ2 b.K b.A3 b.B3 k3)
      (uPQ2 b.K b.A4 b.B4 k4) (uPQ2 b.K b.A5 b.B5 k5) (uPQ2 b.K b.A6 b.B6 k6))

end Paley7Inducibility.Bernstein

end
