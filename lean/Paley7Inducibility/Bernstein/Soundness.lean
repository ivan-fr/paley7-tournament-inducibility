import Paley7Inducibility.Bernstein.Engine
import Mathlib.Tactic

/-!
# Soundness Bridge for Pure-Integer 7D Bernstein Checkers

Proves the four unconditional soundness theorems connecting the pure-kernel `Int`
checkers in `Bernstein.Engine` to exact polynomial bounds over `ℝ`:
1. `checkPass1Box_sound`
2. `checkShellVBox_sound`
3. `checkShellABox_sound`
4. `checkCubeBox_sound`
-/

namespace Paley7Inducibility.Bernstein

set_option maxRecDepth 4000

/-- Exact list of the 35 4-subsets `(a, b, c, d)` of `Fin 7` with their 3 `T₁₁`-good 4-bit masks. -/
def d4Specs : List (Fin 7 × Fin 7 × Fin 7 × Fin 7 × Nat × Nat × Nat) := [
  (0, 1, 2, 3, 2, 5, 11),
  (0, 1, 2, 4, 3, 5, 9),
  (0, 1, 2, 5, 3, 9, 10),
  (0, 1, 2, 6, 1, 10, 13),
  (0, 1, 3, 4, 1, 7, 12),
  (0, 1, 3, 5, 4, 7, 10),
  (0, 1, 3, 6, 9, 10, 12),
  (0, 1, 4, 5, 3, 4, 13),
  (0, 1, 4, 6, 5, 9, 12),
  (0, 1, 5, 6, 5, 8, 14),
  (0, 2, 3, 4, 3, 5, 6),
  (0, 2, 3, 5, 5, 8, 14),
  (0, 2, 3, 6, 6, 8, 11),
  (0, 2, 4, 5, 1, 10, 13),
  (0, 2, 4, 6, 2, 5, 11),
  (0, 2, 5, 6, 5, 6, 12),
  (0, 3, 4, 5, 3, 6, 10),
  (0, 3, 4, 6, 2, 9, 14),
  (0, 3, 5, 6, 6, 10, 12),
  (0, 4, 5, 6, 4, 7, 10),
  (1, 2, 3, 4, 2, 5, 11),
  (1, 2, 3, 5, 3, 5, 9),
  (1, 2, 3, 6, 3, 9, 10),
  (1, 2, 4, 5, 1, 7, 12),
  (1, 2, 4, 6, 4, 7, 10),
  (1, 2, 5, 6, 3, 4, 13),
  (1, 3, 4, 5, 3, 5, 6),
  (1, 3, 4, 6, 5, 8, 14),
  (1, 3, 5, 6, 1, 10, 13),
  (1, 4, 5, 6, 3, 6, 10),
  (2, 3, 4, 5, 2, 5, 11),
  (2, 3, 4, 6, 3, 5, 9),
  (2, 3, 5, 6, 1, 7, 12),
  (2, 4, 5, 6, 3, 5, 6),
  (3, 4, 5, 6, 2, 5, 11)
]

/-- Exact list of the 84 active `(r, a, b, ba, bb)` triples for Type `2-1-1` (`u₁ → u₂`, weight `x_r`). -/
def t211ASpecs : List (Fin 7 × Fin 7 × Fin 7 × Bool × Bool) := [
  (0, 1, 3, false, false),
  (0, 1, 3, true, true),
  (0, 1, 5, false, false),
  (0, 1, 5, true, true),
  (0, 2, 3, false, false),
  (0, 2, 3, true, true),
  (0, 2, 6, false, false),
  (0, 2, 6, true, true),
  (0, 4, 5, false, false),
  (0, 4, 5, true, true),
  (0, 4, 6, false, false),
  (0, 4, 6, true, true),
  (1, 0, 3, false, false),
  (1, 0, 3, true, true),
  (1, 0, 5, false, false),
  (1, 0, 5, true, true),
  (1, 2, 4, false, false),
  (1, 2, 4, true, true),
  (1, 2, 6, false, false),
  (1, 2, 6, true, true),
  (1, 3, 4, false, false),
  (1, 3, 4, true, true),
  (1, 5, 6, false, false),
  (1, 5, 6, true, true),
  (2, 0, 3, false, false),
  (2, 0, 3, true, true),
  (2, 0, 6, false, false),
  (2, 0, 6, true, true),
  (2, 1, 4, false, false),
  (2, 1, 4, true, true),
  (2, 1, 6, false, false),
  (2, 1, 6, true, true),
  (2, 3, 5, false, false),
  (2, 3, 5, true, true),
  (2, 4, 5, false, false),
  (2, 4, 5, true, true),
  (3, 0, 1, false, false),
  (3, 0, 1, true, true),
  (3, 0, 2, false, false),
  (3, 0, 2, true, true),
  (3, 1, 4, false, false),
  (3, 1, 4, true, true),
  (3, 2, 5, false, false),
  (3, 2, 5, true, true),
  (3, 4, 6, false, false),
  (3, 4, 6, true, true),
  (3, 5, 6, false, false),
  (3, 5, 6, true, true),
  (4, 0, 5, false, false),
  (4, 0, 5, true, true),
  (4, 0, 6, false, false),
  (4, 0, 6, true, true),
  (4, 1, 2, false, false),
  (4, 1, 2, true, true),
  (4, 1, 3, false, false),
  (4, 1, 3, true, true),
  (4, 2, 5, false, false),
  (4, 2, 5, true, true),
  (4, 3, 6, false, false),
  (4, 3, 6, true, true),
  (5, 0, 1, false, false),
  (5, 0, 1, true, true),
  (5, 0, 4, false, false),
  (5, 0, 4, true, true),
  (5, 1, 6, false, false),
  (5, 1, 6, true, true),
  (5, 2, 3, false, false),
  (5, 2, 3, true, true),
  (5, 2, 4, false, false),
  (5, 2, 4, true, true),
  (5, 3, 6, false, false),
  (5, 3, 6, true, true),
  (6, 0, 2, false, false),
  (6, 0, 2, true, true),
  (6, 0, 4, false, false),
  (6, 0, 4, true, true),
  (6, 1, 2, false, false),
  (6, 1, 2, true, true),
  (6, 1, 5, false, false),
  (6, 1, 5, true, true),
  (6, 3, 4, false, false),
  (6, 3, 4, true, true),
  (6, 3, 5, false, false),
  (6, 3, 5, true, true)
]

/-- Exact list of the 42 active `(r, a, b, ba, bb)` triples for Type `2-1-1` (`u₂ → u₁`, weight `1 - x_r`). -/
def t211BSpecs : List (Fin 7 × Fin 7 × Fin 7 × Bool × Bool) := [
  (0, 1, 3, false, true),
  (0, 1, 5, false, true),
  (0, 2, 3, false, true),
  (0, 2, 6, false, true),
  (0, 4, 5, false, true),
  (0, 4, 6, false, true),
  (1, 0, 3, true, false),
  (1, 0, 5, true, false),
  (1, 2, 4, false, true),
  (1, 2, 6, false, true),
  (1, 3, 4, false, true),
  (1, 5, 6, false, true),
  (2, 0, 3, true, false),
  (2, 0, 6, true, false),
  (2, 1, 4, true, false),
  (2, 1, 6, true, false),
  (2, 3, 5, false, true),
  (2, 4, 5, false, true),
  (3, 0, 1, false, true),
  (3, 0, 2, false, true),
  (3, 1, 4, true, false),
  (3, 2, 5, true, false),
  (3, 4, 6, false, true),
  (3, 5, 6, false, true),
  (4, 0, 5, true, false),
  (4, 0, 6, true, false),
  (4, 1, 2, false, true),
  (4, 1, 3, false, true),
  (4, 2, 5, true, false),
  (4, 3, 6, true, false),
  (5, 0, 1, false, true),
  (5, 0, 4, false, true),
  (5, 1, 6, true, false),
  (5, 2, 3, false, true),
  (5, 2, 4, false, true),
  (5, 3, 6, true, false),
  (6, 0, 2, false, true),
  (6, 0, 4, false, true),
  (6, 1, 2, false, true),
  (6, 1, 5, false, true),
  (6, 3, 4, false, true),
  (6, 3, 5, false, true)
]

lemma d4Specs_distinct :
    ∀ s ∈ d4Specs,
      let (a, b, c, d, _, _, _) := s
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  decide

lemma t211ASpecs_distinct :
    ∀ s ∈ t211ASpecs,
      let (r, a, b, _, _) := s
      r ≠ a ∧ r ≠ b ∧ a ≠ b := by
  decide

lemma t211BSpecs_distinct :
    ∀ s ∈ t211BSpecs,
      let (r, a, b, _, _) := s
      r ≠ a ∧ r ≠ b ∧ a ≠ b := by
  decide

/-- Fast concrete evaluation table for `P7.adj i j` on `Fin 7`. -/
lemma p7_adj_table :
  (P7.adj 0 0 = false) ∧
  (P7.adj 0 1 = true) ∧
  (P7.adj 0 2 = true) ∧
  (P7.adj 0 3 = false) ∧
  (P7.adj 0 4 = true) ∧
  (P7.adj 0 5 = false) ∧
  (P7.adj 0 6 = false) ∧
  (P7.adj 1 0 = false) ∧
  (P7.adj 1 1 = false) ∧
  (P7.adj 1 2 = true) ∧
  (P7.adj 1 3 = true) ∧
  (P7.adj 1 4 = false) ∧
  (P7.adj 1 5 = true) ∧
  (P7.adj 1 6 = false) ∧
  (P7.adj 2 0 = false) ∧
  (P7.adj 2 1 = false) ∧
  (P7.adj 2 2 = false) ∧
  (P7.adj 2 3 = true) ∧
  (P7.adj 2 4 = true) ∧
  (P7.adj 2 5 = false) ∧
  (P7.adj 2 6 = true) ∧
  (P7.adj 3 0 = true) ∧
  (P7.adj 3 1 = false) ∧
  (P7.adj 3 2 = false) ∧
  (P7.adj 3 3 = false) ∧
  (P7.adj 3 4 = true) ∧
  (P7.adj 3 5 = true) ∧
  (P7.adj 3 6 = false) ∧
  (P7.adj 4 0 = false) ∧
  (P7.adj 4 1 = true) ∧
  (P7.adj 4 2 = false) ∧
  (P7.adj 4 3 = false) ∧
  (P7.adj 4 4 = false) ∧
  (P7.adj 4 5 = true) ∧
  (P7.adj 4 6 = true) ∧
  (P7.adj 5 0 = true) ∧
  (P7.adj 5 1 = false) ∧
  (P7.adj 5 2 = true) ∧
  (P7.adj 5 3 = false) ∧
  (P7.adj 5 4 = false) ∧
  (P7.adj 5 5 = false) ∧
  (P7.adj 5 6 = true) ∧
  (P7.adj 6 0 = true) ∧
  (P7.adj 6 1 = true) ∧
  (P7.adj 6 2 = false) ∧
  (P7.adj 6 3 = true) ∧
  (P7.adj 6 4 = false) ∧
  (P7.adj 6 5 = false) ∧
  (P7.adj 6 6 = false) := by
  decide

/-- Sum of `P₇`-deviation fractions `B_S(p) = ∑_{j=1}^6 q_j` around part `0`. -/
def bsSum (p : Fin 7 → ℝ) : ℝ :=
  (1 - p 1) + (1 - p 2) + p 3 + (1 - p 4) + p 5 + p 6

@[inline] def bitFacR (p : Fin 7 → ℝ) (j : Fin 7) (bit : Bool) : ℝ :=
  if bit then p j else 1 - p j

@[inline] def maskFac4R (p : Fin 7 → ℝ) (a b c d : Fin 7) (m : Nat) : ℝ :=
  bitFacR p a ((m &&& 1) != 0) * bitFacR p b (((m >>> 1) &&& 1) != 0) *
  bitFacR p c (((m >>> 2) &&& 1) != 0) * bitFacR p d (((m >>> 3) &&& 1) != 0)

@[inline] def bitFacI (p q : Fin 7 → Int) (j : Fin 7) (bit : Bool) : Int :=
  if bit then p j else q j

@[inline] def maskFac4I (p q : Fin 7 → Int) (a b c d : Fin 7) (m : Nat) : Int :=
  bitFacI p q a ((m &&& 1) != 0) * bitFacI p q b (((m >>> 1) &&& 1) != 0) *
  bitFacI p q c (((m >>> 2) &&& 1) != 0) * bitFacI p q d (((m >>> 3) &&& 1) != 0)

/-- Exact 5-type upper bound polynomial `F_FULL(w, p, x)` (`d_{T11}(v) / (n^4/24) ≤ polyFull w p x`). -/
def polyFull (w p x : Fin 7 → ℝ) : ℝ :=
  (d4Specs.map fun (a, b, c, d, g0, g1, g2) =>
    24 * w a * w b * w c * w d * (maskFac4R p a b c d g0 + maskFac4R p a b c d g1 + maskFac4R p a b c d g2)).sum +
  (∑ r : Fin 7, 4 * w r ^ 4 * p r * (1 - p r)) +
  (t211ASpecs.map fun (r, a, b, ba, bb) =>
    24 * w r ^ 2 * w a * w b * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b bb * x r).sum +
  (t211BSpecs.map fun (r, a, b, ba, bb) =>
    24 * w r ^ 2 * w a * w b * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b bb * (1 - x r)).sum +
  (∑ r : Fin 7, ∑ r2 : Fin 7, if r2 = r then 0 else
    24 * w r ^ 3 * w r2 *
      (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) *
      (x r * (1 - x r)))

/-- Exact 5-type single-vertex reorientation difference polynomial `G_reor(w, p, x)` around part `0`. -/
def polyReor (w p x : Fin 7 → ℝ) : ℝ :=
  (d4Specs.map fun (a, b, c, d, g0, g1, g2) =>
    let gsum := maskFac4R p a b c d g0 + maskFac4R p a b c d g1 + maskFac4R p a b c d g2
    if a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 then
      24 * w a * w b * w c * w d * (gsum - 1)
    else
      24 * w a * w b * w c * w d * gsum).sum +
  (∑ r : Fin 7, if r = 0 then 0 else 4 * w r ^ 4 * p r * (1 - p r)) +
  (t211ASpecs.map fun (r, a, b, ba, bb) =>
    24 * w r ^ 2 * w a * w b * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b bb * x r).sum +
  (t211BSpecs.map fun (r, a, b, ba, bb) =>
    24 * w r ^ 2 * w a * w b * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b bb * (1 - x r)).sum +
  (∑ r : Fin 7, ∑ r2 : Fin 7, if r2 = r then 0 else
    24 * w r ^ 3 * w r2 *
      (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) *
      (x r * (1 - x r)))

/-! ### Elementary Multilinear Degree-4 Weight Perturbation Lemmas -/

lemma prod4_pos_perturb {d1 d2 d3 d4 D : ℝ}
    (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) (h3 : 0 ≤ d3) (h4 : 0 ≤ d4)
    (h1D : d1 ≤ D) (h2D : d2 ≤ D) (h3D : d3 ≤ D) (h4D : d4 ≤ D) :
    (1/7 + d1) * (1/7 + d2) * (1/7 + d3) * (1/7 + d4) - (1/7 : ℝ) ^ 4 ≤
      (1/7 : ℝ) ^ 3 * (d1 + d2 + d3 + d4) *
        (1 + (21/2) * D + 49 * D ^ 2 + (343/4) * D ^ 3) := by
  have hD : 0 ≤ D := le_trans h1 h1D
  have he2 : d1*d2 + d1*d3 + d1*d4 + d2*d3 + d2*d4 + d3*d4 ≤ (3/2) * D * (d1 + d2 + d3 + d4) := by nlinarith
  have he3 : d1*d2*d3 + d1*d2*d4 + d1*d3*d4 + d2*d3*d4 ≤ D ^ 2 * (d1 + d2 + d3 + d4) := by
    have h12 : d1 * d2 ≤ D ^ 2 := by rw [sq]; exact mul_le_mul h1D h2D h2 hD
    have h13 : d1 * d3 ≤ D ^ 2 := by rw [sq]; exact mul_le_mul h1D h3D h3 hD
    have h23 : d2 * d3 ≤ D ^ 2 := by rw [sq]; exact mul_le_mul h2D h3D h3 hD
    have h24 : d2 * d4 ≤ D ^ 2 := by rw [sq]; exact mul_le_mul h2D h4D h4 hD
    nlinarith
  have he4 : d1*d2*d3*d4 ≤ (1/4) * D ^ 3 * (d1 + d2 + d3 + d4) := by
    have h12 : d1 * d2 ≤ D ^ 2 := by rw [sq]; exact mul_le_mul h1D h2D h2 hD
    have h13 : d1 * d3 ≤ D ^ 2 := by rw [sq]; exact mul_le_mul h1D h3D h3 hD
    have h23 : d2 * d3 ≤ D ^ 2 := by rw [sq]; exact mul_le_mul h2D h3D h3 hD
    have h123 : d1 * d2 * d3 ≤ D ^ 3 := by nlinarith [mul_le_mul h12 h3D h3 (sq_nonneg D)]
    have h124 : d1 * d2 * d4 ≤ D ^ 3 := by nlinarith [mul_le_mul h12 h4D h4 (sq_nonneg D)]
    have h134 : d1 * d3 * d4 ≤ D ^ 3 := by nlinarith [mul_le_mul h13 h4D h4 (sq_nonneg D)]
    have h234 : d2 * d3 * d4 ≤ D ^ 3 := by nlinarith [mul_le_mul h23 h4D h4 (sq_nonneg D)]
    nlinarith
  nlinarith

lemma sum_pos_dev_le {w : Fin 7 → ℝ} {bal : ℝ} (hsum : ∑ i : Fin 7, w i ≤ 1)
    (hbal : ∑ i : Fin 7, (w i - 1 / 7) ^ 2 = bal) :
    (∑ i : Fin 7, max 0 (w i - 1 / 7)) ≤ (131 / 100 : ℝ) * Real.sqrt bal := by
  let Spos : Finset (Fin 7) := Finset.univ.filter (fun i => 0 < w i - 1 / 7)
  have hSpos_eq : ∑ i : Fin 7, max 0 (w i - 1 / 7) = ∑ i ∈ Spos, (w i - 1 / 7) := by
    rw [← Finset.sum_subset (Finset.subset_univ Spos)]
    · refine Finset.sum_congr rfl fun i hi => max_eq_right (le_of_lt (Finset.mem_filter.mp hi).2)
    · intro i _ hi
      exact max_eq_left (not_lt.mp fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  rw [hSpos_eq]
  have hcard_lt : Spos.card ≤ 6 := by
    by_contra h7
    have hcard7 : Spos.card = 7 := by
      have hle : Spos.card ≤ 7 := by simpa using Finset.card_le_univ Spos
      omega
    have huniv : Spos = Finset.univ := Finset.eq_univ_of_card Spos (by simpa using hcard7)
    have hgt : 0 < ∑ i : Fin 7, (w i - 1 / 7) := by
      rw [← huniv]; exact Finset.sum_pos (fun i hi => (Finset.mem_filter.mp hi).2) (Finset.card_pos.mp (by omega))
    have hle0 : ∑ i : Fin 7, (w i - 1 / 7) ≤ 0 := by rw [Finset.sum_sub_distrib]; norm_num; linarith
    linarith
  have hsum_neg : (∑ i ∈ Spos, (w i - 1 / 7)) ≤ ∑ i ∈ Finset.univ \ Spos, (1 / 7 - w i) := by
    have hsplit : (∑ i ∈ Spos, (w i - 1 / 7)) + (∑ i ∈ Finset.univ \ Spos, (w i - 1 / 7)) =
        ∑ i : Fin 7, (w i - 1 / 7) := by rw [add_comm]; exact Finset.sum_sdiff (Finset.subset_univ Spos)
    have hle0 : ∑ i : Fin 7, (w i - 1 / 7) ≤ 0 := by rw [Finset.sum_sub_distrib]; norm_num; linarith
    have hneg : ∑ i ∈ Finset.univ \ Spos, (1 / 7 - w i) = -(∑ i ∈ Finset.univ \ Spos, (w i - 1 / 7)) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hcs_pos : (∑ i ∈ Spos, (w i - 1 / 7)) ^ 2 ≤ (Spos.card : ℝ) * ∑ i ∈ Spos, (w i - 1 / 7) ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Spos (fun _ => (1 : ℝ)) (fun i => w i - 1 / 7)
  have hcs_neg : (∑ i ∈ Finset.univ \ Spos, (1 / 7 - w i)) ^ 2 ≤
      ((Finset.univ \ Spos).card : ℝ) * ∑ i ∈ Finset.univ \ Spos, (w i - 1 / 7) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ \ Spos) (fun _ => (1 : ℝ)) (fun i => 1 / 7 - w i)
    have h1 : (∑ i ∈ Finset.univ \ Spos, (1 : ℝ) * (1 / 7 - w i)) = ∑ i ∈ Finset.univ \ Spos, (1 / 7 - w i) :=
      Finset.sum_congr rfl fun i _ => one_mul _
    have h2 : (∑ i ∈ Finset.univ \ Spos, (1 : ℝ) ^ 2) = ((Finset.univ \ Spos).card : ℝ) := by simp
    have h3 : (∑ i ∈ Finset.univ \ Spos, (1 / 7 - w i) ^ 2) = ∑ i ∈ Finset.univ \ Spos, (w i - 1 / 7) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [h1, h2, h3] at h
    exact h
  have hbal_split : (∑ i ∈ Spos, (w i - 1 / 7) ^ 2) + (∑ i ∈ Finset.univ \ Spos, (w i - 1 / 7) ^ 2) = bal := by
    rw [← hbal, add_comm]; exact Finset.sum_sdiff (Finset.subset_univ Spos)
  have hS_nn : 0 ≤ ∑ i ∈ Spos, (w i - 1 / 7) := Finset.sum_nonneg fun i hi => le_of_lt (Finset.mem_filter.mp hi).2
  have hcard_comp : (Finset.univ \ Spos).card = 7 - Spos.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Spos), Finset.card_univ, Fintype.card_fin]
  have hbal_nn : 0 ≤ bal := hbal ▸ Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsq_bound : (∑ i ∈ Spos, (w i - 1 / 7)) ^ 2 ≤ (12 / 7 : ℝ) * bal := by
    by_cases h0 : Spos.card = 0
    · rw [Finset.card_eq_zero.mp h0]; simp; positivity
    · have hc1 : 1 ≤ Spos.card := Nat.pos_of_ne_zero h0
      have hprod_le : (Spos.card : ℝ) * ((7 - Spos.card : ℕ) : ℝ) ≤ 12 := by
        have : Spos.card * (7 - Spos.card) ≤ 12 := by interval_cases Spos.card <;> decide
        exact_mod_cast this
      have hS2_le_neg : (∑ i ∈ Spos, (w i - 1 / 7)) ^ 2 ≤
          ((7 - Spos.card : ℕ) : ℝ) * ∑ i ∈ Finset.univ \ Spos, (w i - 1 / 7) ^ 2 := by
        rw [← hcard_comp]; exact le_trans (pow_le_pow_left₀ hS_nn hsum_neg 2) hcs_neg
      have hsum7 : ((7 - Spos.card : ℕ) : ℝ) + (Spos.card : ℝ) = 7 := by
        have : (7 - Spos.card) + Spos.card = 7 := by omega
        exact_mod_cast this
      nlinarith
  have h127 : (12 / 7 : ℝ) ≤ (131 / 100 : ℝ) ^ 2 := by norm_num
  have hsq2 : (∑ i ∈ Spos, (w i - 1 / 7)) ^ 2 ≤ ((131 / 100 : ℝ) * Real.sqrt bal) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hbal_nn]; nlinarith
  have hrhs_nn : 0 ≤ (131 / 100 : ℝ) * Real.sqrt bal := by positivity
  nlinarith [sq_nonneg ((∑ i ∈ Spos, (w i - 1 / 7)) - (131 / 100 : ℝ) * Real.sqrt bal)]

lemma prod4_taylor_bound {d1 d2 d3 d4 D C_e2 C_tot : ℝ} (hD0 : 0 ≤ D) (hD : D ≤ 1 / 60)
    (hd1 : |d1| ≤ D) (hd2 : |d2| ≤ D) (hd3 : |d3| ≤ D) (hd4 : |d4| ≤ D)
    (he2 : |d1*d2 + d1*d3 + d1*d4 + d2*d3 + d2*d4 + d3*d4| ≤ C_e2 * D ^ 2)
    (hC : 49 * C_e2 + 343 * (4 * (1 / 60)) + 2401 * (1 / 3600) ≤ C_tot) :
    |(1/7 + d1) * (1/7 + d2) * (1/7 + d3) * (1/7 + d4) - (1/7 : ℝ) ^ 4 -
      (1/7 : ℝ) ^ 3 * (d1 + d2 + d3 + d4)| ≤ (C_tot / 2401 : ℝ) * D ^ 2 := by
  have hprod3 : ∀ a b c : ℝ, |a| ≤ D → |b| ≤ D → |c| ≤ D → |a * b * c| ≤ D ^ 3 := by
    intro a b c ha hb hc; rw [abs_mul, abs_mul]
    have h1 : |a| * |b| ≤ D ^ 2 := by nlinarith [abs_nonneg a, abs_nonneg b]
    nlinarith [abs_nonneg c, mul_le_mul h1 hc (abs_nonneg c) (sq_nonneg D)]
  have he3 : |d1*d2*d3 + d1*d2*d4 + d1*d3*d4 + d2*d3*d4| ≤ 4 * D ^ 3 := by
    have t1 := abs_add_le (d1*d2*d3 + d1*d2*d4 + d1*d3*d4) (d2*d3*d4)
    have t2 := abs_add_le (d1*d2*d3 + d1*d2*d4) (d1*d3*d4)
    have t3 := abs_add_le (d1*d2*d3) (d1*d2*d4)
    linarith [hprod3 d1 d2 d3 hd1 hd2 hd3, hprod3 d1 d2 d4 hd1 hd2 hd4,
              hprod3 d1 d3 d4 hd1 hd3 hd4, hprod3 d2 d3 d4 hd2 hd3 hd4]
  have he4 : |d1*d2*d3*d4| ≤ D ^ 4 := by
    rw [abs_mul]; nlinarith [abs_nonneg d4, mul_le_mul (hprod3 d1 d2 d3 hd1 hd2 hd3) hd4 (abs_nonneg d4) (pow_nonneg hD0 3)]
  have hexp : (1/7 + d1) * (1/7 + d2) * (1/7 + d3) * (1/7 + d4) - (1/7 : ℝ) ^ 4 -
      (1/7 : ℝ) ^ 3 * (d1 + d2 + d3 + d4) =
      (1/49) * (d1*d2 + d1*d3 + d1*d4 + d2*d3 + d2*d4 + d3*d4) +
      (1/7) * (d1*d2*d3 + d1*d2*d4 + d1*d3*d4 + d2*d3*d4) + d1*d2*d3*d4 := by ring
  rw [hexp]
  have t1 := abs_add_le ((1/49 : ℝ) * (d1*d2 + d1*d3 + d1*d4 + d2*d3 + d2*d4 + d3*d4) +
    (1/7) * (d1*d2*d3 + d1*d2*d4 + d1*d3*d4 + d2*d3*d4)) (d1*d2*d3*d4)
  have t2 := abs_add_le ((1/49 : ℝ) * (d1*d2 + d1*d3 + d1*d4 + d2*d3 + d2*d4 + d3*d4))
    ((1/7 : ℝ) * (d1*d2*d3 + d1*d2*d4 + d1*d3*d4 + d2*d3*d4))
  rw [abs_mul, abs_mul, show |(1/49 : ℝ)| = 1/49 by norm_num, show |(1/7 : ℝ)| = 1/7 by norm_num] at t2
  have hD3 : D ^ 3 ≤ (1 / 60 : ℝ) * D ^ 2 := by nlinarith [sq_nonneg D]
  have hD4 : D ^ 4 ≤ (1 / 3600 : ℝ) * D ^ 2 := by nlinarith [sq_nonneg D]
  have hCD := mul_le_mul_of_nonneg_right hC (sq_nonneg D)
  nlinarith [sq_nonneg D]

lemma prod4_taylor_distinct {d1 d2 d3 d4 D : ℝ} (hD0 : 0 ≤ D) (hD : D ≤ 1 / 60)
    (hsum2 : d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + d4 ^ 2 ≤ D ^ 2) :
    |(1/7 + d1) * (1/7 + d2) * (1/7 + d3) * (1/7 + d4) - (1/7 : ℝ) ^ 4 -
      (1/7 : ℝ) ^ 3 * (d1 + d2 + d3 + d4)| ≤ (98 / 2401 : ℝ) * D ^ 2 := by
  have hd1 : |d1| ≤ D := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg d1, sq_nonneg d2, sq_nonneg d3, sq_nonneg d4]
  have hd2 : |d2| ≤ D := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg d1, sq_nonneg d2, sq_nonneg d3, sq_nonneg d4]
  have hd3 : |d3| ≤ D := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg d1, sq_nonneg d2, sq_nonneg d3, sq_nonneg d4]
  have hd4 : |d4| ≤ D := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg d1, sq_nonneg d2, sq_nonneg d3, sq_nonneg d4]
  have he2 : |d1*d2 + d1*d3 + d1*d4 + d2*d3 + d2*d4 + d3*d4| ≤ (3/2) * D ^ 2 := by
    have hab : ∀ a b : ℝ, |a * b| ≤ (a^2 + b^2) / 2 := fun a b => by
      rw [abs_mul]; nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
    have t1 := abs_add_le (d1*d2 + d1*d3 + d1*d4 + d2*d3 + d2*d4) (d3*d4)
    have t2 := abs_add_le (d1*d2 + d1*d3 + d1*d4 + d2*d3) (d2*d4)
    have t3 := abs_add_le (d1*d2 + d1*d3 + d1*d4) (d2*d3)
    have t4 := abs_add_le (d1*d2 + d1*d3) (d1*d4)
    have t5 := abs_add_le (d1*d2) (d1*d3)
    linarith [hab d1 d2, hab d1 d3, hab d1 d4, hab d2 d3, hab d2 d4, hab d3 d4]
  exact prod4_taylor_bound hD0 hD hd1 hd2 hd3 hd4 he2 (by norm_num)

lemma prod4_taylor_211 {dr da db D : ℝ} (hD0 : 0 ≤ D) (hD : D ≤ 1 / 60)
    (hsum2 : dr ^ 2 + da ^ 2 + db ^ 2 ≤ D ^ 2) :
    |(1/7 + dr) * (1/7 + dr) * (1/7 + da) * (1/7 + db) - (1/7 : ℝ) ^ 4 -
      (1/7 : ℝ) ^ 3 * (dr + dr + da + db)| ≤ (245 / 2401 : ℝ) * D ^ 2 := by
  have hdr : |dr| ≤ D := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg dr, sq_nonneg da, sq_nonneg db]
  have hda : |da| ≤ D := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg dr, sq_nonneg da, sq_nonneg db]
  have hdb : |db| ≤ D := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg dr, sq_nonneg da, sq_nonneg db]
  have he2 : |dr*dr + dr*da + dr*db + dr*da + dr*db + da*db| ≤ (9/2) * D ^ 2 := by
    have hab : ∀ a b : ℝ, |a * b| ≤ (a^2 + b^2) / 2 := fun a b => by
      rw [abs_mul]; nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
    have h1 : dr*dr + dr*da + dr*db + dr*da + dr*db + da*db = dr^2 + 2*(dr*da) + 2*(dr*db) + da*db := by ring
    rw [h1]
    have t1 := abs_add_le (dr^2 + 2*(dr*da) + 2*(dr*db)) (da*db)
    have t2 := abs_add_le (dr^2 + 2*(dr*da)) (2*(dr*db))
    have t3 := abs_add_le (dr^2) (2*(dr*da))
    have h2a : |2 * (dr * da)| = 2 * |dr * da| := by rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    have h2b : |2 * (dr * db)| = 2 * |dr * db| := by rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    rw [h2b] at t2
    rw [h2a, abs_of_nonneg (sq_nonneg dr)] at t3
    linarith [hab dr da, hab dr db, hab da db, sq_nonneg dr, sq_nonneg da, sq_nonneg db, sq_nonneg D]
  exact prod4_taylor_bound hD0 hD hdr hdr hda hdb he2 (by norm_num)

lemma prod4_taylor_31 {dr ds D : ℝ} (hD0 : 0 ≤ D) (hD : D ≤ 1 / 60)
    (hsum2 : dr ^ 2 + ds ^ 2 ≤ D ^ 2) :
    |(1/7 + dr) * (1/7 + dr) * (1/7 + dr) * (1/7 + ds) - (1/7 : ℝ) ^ 4 -
      (1/7 : ℝ) ^ 3 * (dr + dr + dr + ds)| ≤ (245 / 2401 : ℝ) * D ^ 2 := by
  have hdr : |dr| ≤ D := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg dr, sq_nonneg ds]
  have hds : |ds| ≤ D := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg dr, sq_nonneg ds]
  have he2 : |dr*dr + dr*dr + dr*ds + dr*dr + dr*ds + dr*ds| ≤ (9/2) * D ^ 2 := by
    have hab : |dr * ds| ≤ (dr^2 + ds^2) / 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|dr| - |ds|), sq_abs dr, sq_abs ds]
    have h1 : dr*dr + dr*dr + dr*ds + dr*dr + dr*ds + dr*ds = 3*dr^2 + 3*(dr*ds) := by ring
    rw [h1]
    have t1 := abs_add_le (3*dr^2) (3*(dr*ds))
    have h3sq : |3 * dr ^ 2| = 3 * dr ^ 2 := abs_of_nonneg (by positivity)
    have h3s : |3 * (dr * ds)| = 3 * |dr * ds| := by rw [abs_mul, show |(3 : ℝ)| = 3 by norm_num]
    rw [h3sq, h3s] at t1
    linarith [sq_nonneg dr, sq_nonneg ds, sq_nonneg D]
  exact prod4_taylor_bound hD0 hD hdr hdr hdr hds he2 (by norm_num)

lemma prod4_taylor_40 {dr D : ℝ} (hD0 : 0 ≤ D) (hD : D ≤ 1 / 60) (hsum2 : dr ^ 2 ≤ D ^ 2) :
    |(1/7 + dr) * (1/7 + dr) * (1/7 + dr) * (1/7 + dr) - (1/7 : ℝ) ^ 4 -
      (1/7 : ℝ) ^ 3 * (dr + dr + dr + dr)| ≤ (320 / 2401 : ℝ) * D ^ 2 := by
  have hdr : |dr| ≤ D := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg dr]
  have he2 : |dr*dr + dr*dr + dr*dr + dr*dr + dr*dr + dr*dr| ≤ 6 * D ^ 2 := by
    have h1 : dr*dr + dr*dr + dr*dr + dr*dr + dr*dr + dr*dr = 6 * dr ^ 2 := by ring
    rw [h1, abs_of_nonneg (by positivity)]; nlinarith
  exact prod4_taylor_bound hD0 hD hdr hdr hdr hdr he2 (by norm_num)

/-! ### 7D Bernstein Expansion of Every Monomial Shape -/

section BernsteinExpand

variable (b : BoxSpec)

@[inline] def bP (ks : Fin 7 → Fin 3) (j : Fin 7) : Int := uP (b.A j) (b.B j) (ks j)
@[inline] def bQ (ks : Fin 7 → Fin 3) (j : Fin 7) : Int := uQ b.K (b.A j) (b.B j) (ks j)
@[inline] def bPQ (ks : Fin 7 → Fin 3) (j : Fin 7) : Int := uPQ b.K (b.A j) (b.B j) (ks j)
@[inline] def bP2Q (ks : Fin 7 → Fin 3) (j : Fin 7) : Int := uP2Q b.K (b.A j) (b.B j) (ks j)
@[inline] def bPQ2 (ks : Fin 7 → Fin 3) (j : Fin 7) : Int := uPQ2 b.K (b.A j) (b.B j) (ks j)

lemma bern7_bitFac_repr (hv : b.valid) {p t : Fin 7 → ℝ}
    (hp : ∀ j, p j = (1 - t j) * ((b.A j : ℝ) / b.K) + t j * ((b.B j : ℝ) / b.K))
    (j : Fin 7) (bit : Bool) :
    (2 * (b.K : ℝ)) * bitFacR p j bit =
      ∑ k : Fin 3, bern2 k (t j) * (if bit then (uP (b.A j) (b.B j) k : ℝ) else (uQ b.K (b.A j) (b.B j) k : ℝ)) := by
  have hK : (0 : ℝ) < b.K := by exact_mod_cast hv.1
  cases bit
  · simpa [bitFacR] using uQ_repr hK (hp j)
  · simpa [bitFacR] using uP_repr hK (hp j)

lemma bern7_maskFac4 (hv : b.valid) {p t : Fin 7 → ℝ}
    (hp : ∀ j, p j = (1 - t j) * ((b.A j : ℝ) / b.K) + t j * ((b.B j : ℝ) / b.K))
    {a b_ c d : Fin 7} (hab : a ≠ b_) (hac : a ≠ c) (had : a ≠ d) (hbc : b_ ≠ c) (hbd : b_ ≠ d) (hcd : c ≠ d)
    (m : Nat) :
    (16 * (b.K : ℝ) ^ 4) * maskFac4R p a b_ c d m =
      ∑ ks : Fin 7 → Fin 3, bern7 t ks * (maskFac4I (bP b ks) (bQ b ks) a b_ c d m : ℝ) := by
  let S : Finset (Fin 7) := {a, b_, c, d}
  let bitOf (j : Fin 7) : Bool :=
    if j = a then ((m &&& 1) != 0)
    else if j = b_ then (((m >>> 1) &&& 1) != 0)
    else if j = c then (((m >>> 2) &&& 1) != 0)
    else (((m >>> 3) &&& 1) != 0)
  let cF : Fin 7 → Fin 3 → ℝ := fun j k =>
    if bitOf j then (uP (b.A j) (b.B j) k : ℝ) else (uQ b.K (b.A j) (b.B j) k : ℝ)
  have hS : (∏ j ∈ S, ∑ k : Fin 3, bern2 k (t j) * cF j k) = (16 * (b.K : ℝ) ^ 4) * maskFac4R p a b_ c d m := by
    simp only [S, Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert, Finset.mem_singleton,
      hab, hac, had, hbc, hbd, hcd, or_self, not_false_eq_true]
    rw [← bern7_bitFac_repr b hv hp a (bitOf a),
        ← bern7_bitFac_repr b hv hp b_ (bitOf b_),
        ← bern7_bitFac_repr b hv hp c (bitOf c),
        ← bern7_bitFac_repr b hv hp d (bitOf d)]
    simp only [bitOf, maskFac4R, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm, ↓reduceIte]
    ring
  rw [← hS, bern7_prod_expand]
  refine Finset.sum_congr rfl fun ks _ => ?_
  congr 1
  simp only [S, Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert, Finset.mem_singleton,
    hab, hac, had, hbc, hbd, hcd, or_self, not_false_eq_true, cF, bitOf,
    hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm, ↓reduceIte,
    maskFac4I, bitFacI, bP, bQ]
  split_ifs <;> push_cast <;> ring

lemma bern7_pq_expand (hv : b.valid) {p t : Fin 7 → ℝ}
    (hp : ∀ j, p j = (1 - t j) * ((b.A j : ℝ) / b.K) + t j * ((b.B j : ℝ) / b.K)) (r : Fin 7) :
    (16 * (b.K : ℝ) ^ 4) * (p r * (1 - p r)) =
      ∑ ks : Fin 7 → Fin 3, bern7 t ks * ((8 * b.K ^ 2 * bPQ b ks r : Int) : ℝ) := by
  have hK : (0 : ℝ) < b.K := by exact_mod_cast hv.1
  have h1 := bern7_prod_expand t {r} (fun j k => (uPQ b.K (b.A j) (b.B j) k : ℝ))
  simp only [Finset.prod_singleton] at h1
  rw [← uPQ_repr hK (hp r)] at h1
  have hmul : (16 * (b.K : ℝ) ^ 4) * (p r * (1 - p r)) = (8 * (b.K : ℝ) ^ 2) * ((2 * (b.K : ℝ) ^ 2) * (p r * (1 - p r))) := by ring
  rw [hmul, h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ks _ => ?_
  simp only [bPQ]; push_cast; ring

lemma bern7_t211_expand (hv : b.valid) {p t : Fin 7 → ℝ}
    (hp : ∀ j, p j = (1 - t j) * ((b.A j : ℝ) / b.K) + t j * ((b.B j : ℝ) / b.K))
    {r a b_ : Fin 7} (hra : r ≠ a) (hrb : r ≠ b_) (hab : a ≠ b_) (ba bb : Bool) :
    (16 * (b.K : ℝ) ^ 4) * (p r * (1 - p r) * bitFacR p a ba * bitFacR p b_ bb) =
      ∑ ks : Fin 7 → Fin 3, bern7 t ks * ((2 * bPQ b ks r * bitFacI (bP b ks) (bQ b ks) a ba * bitFacI (bP b ks) (bQ b ks) b_ bb : Int) : ℝ) := by
  have hK : (0 : ℝ) < b.K := by exact_mod_cast hv.1
  let cF : Fin 7 → Fin 3 → ℝ := fun j k =>
    if j = r then (uPQ b.K (b.A j) (b.B j) k : ℝ)
    else if j = a then (if ba then (uP (b.A j) (b.B j) k : ℝ) else (uQ b.K (b.A j) (b.B j) k : ℝ))
    else (if bb then (uP (b.A j) (b.B j) k : ℝ) else (uQ b.K (b.A j) (b.B j) k : ℝ))
  have h1 := bern7_prod_expand t {r, a, b_} cF
  simp only [Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert, Finset.mem_singleton,
    hra, hrb, hab, or_self, not_false_eq_true] at h1
  have hlhs : (∑ k : Fin 3, bern2 k (t r) * cF r k) *
      ((∑ k : Fin 3, bern2 k (t a) * cF a k) * (∑ k : Fin 3, bern2 k (t b_) * cF b_ k)) =
      (8 * (b.K : ℝ) ^ 4) * (p r * (1 - p r) * bitFacR p a ba * bitFacR p b_ bb) := by
    have hr' : ∑ k : Fin 3, bern2 k (t r) * cF r k = (2 * (b.K : ℝ) ^ 2) * (p r * (1 - p r)) := by
      simpa [cF] using (uPQ_repr hK (hp r)).symm
    have ha' : ∑ k : Fin 3, bern2 k (t a) * cF a k = (2 * (b.K : ℝ)) * bitFacR p a ba := by
      simpa [cF, hra.symm] using (bern7_bitFac_repr b hv hp a ba).symm
    have hb' : ∑ k : Fin 3, bern2 k (t b_) * cF b_ k = (2 * (b.K : ℝ)) * bitFacR p b_ bb := by
      simpa [cF, hrb.symm, hab.symm] using (bern7_bitFac_repr b hv hp b_ bb).symm
    rw [hr', ha', hb']; ring
  rw [hlhs] at h1
  have h2 : (16 * (b.K : ℝ) ^ 4) * (p r * (1 - p r) * bitFacR p a ba * bitFacR p b_ bb) =
      2 * ((8 * (b.K : ℝ) ^ 4) * (p r * (1 - p r) * bitFacR p a ba * bitFacR p b_ bb)) := by ring
  rw [h2, h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ks _ => ?_
  simp only [cF, hra.symm, hrb.symm, hab.symm, ↓reduceIte, bitFacI, bP, bQ, bPQ]
  split_ifs <;> push_cast <;> ring

lemma bern7_cr_ub (hv : b.valid) {p t : Fin 7 → ℝ}
    (ht0 : ∀ j, 0 ≤ t j) (ht1 : ∀ j, t j ≤ 1)
    (hp : ∀ j, p j = (1 - t j) * ((b.A j : ℝ) / b.K) + t j * ((b.B j : ℝ) / b.K))
    {r r2 : Fin 7} (hne : r2 ≠ r) :
    (16 * (b.K : ℝ) ^ 4) *
      (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) ≤
      ∑ ks : Fin 7 → Fin 3, bern7 t ks *
        ((4 * (if P7.adj r r2 then bP2Q b ks r * bQ b ks r2 else bPQ2 b ks r * bP b ks r2) : Int) : ℝ) := by
  have hK : (0 : ℝ) < b.K := by exact_mod_cast hv.1
  have hr2_range : 0 ≤ p r2 ∧ p r2 ≤ 1 := by
    have hA := (hv.2 r2).1; have hAB := (hv.2 r2).2.1; have hBK := (hv.2 r2).2.2
    have hA' : (0 : ℝ) ≤ b.A r2 := by exact_mod_cast hA
    have hAB' : (b.A r2 : ℝ) ≤ b.B r2 := by exact_mod_cast hAB
    have hBK' : (b.B r2 : ℝ) ≤ b.K := by exact_mod_cast hBK
    have h1 : 0 ≤ (b.A r2 : ℝ) / b.K := div_nonneg hA' (le_of_lt hK)
    have h2 : (b.B r2 : ℝ) / b.K ≤ 1 := (div_le_one hK).mpr hBK'
    have h3 : (b.A r2 : ℝ) / b.K ≤ (b.B r2 : ℝ) / b.K := div_le_div_of_nonneg_right hAB' (le_of_lt hK)
    rw [hp r2]; constructor <;> nlinarith [ht0 r2, ht1 r2]
  let cF : Fin 7 → Fin 3 → ℝ := fun j k =>
    if j = r then (if P7.adj r r2 then (uP2Q b.K (b.A r) (b.B r) k : ℝ) else (uPQ2 b.K (b.A r) (b.B r) k : ℝ))
    else (if P7.adj r r2 then (uQ b.K (b.A r2) (b.B r2) k : ℝ) else (uP (b.A r2) (b.B r2) k : ℝ))
  have hexp := bern7_prod_expand t {r, r2} cF
  simp only [Finset.prod_insert, Finset.prod_singleton, Finset.mem_singleton, hne.symm, not_false_eq_true] at hexp
  have hr_ub : (2 * (b.K : ℝ) ^ 3) * (if P7.adj r r2 then p r ^ 2 * (1 - p r) else p r * (1 - p r) ^ 2) ≤
      ∑ k : Fin 3, bern2 k (t r) * cF r k := by
    have hv_r := hv.2 r
    by_cases hadj : P7.adj r r2 = true
    · simpa [cF, hadj] using uP2Q_ub hK hv_r.1 hv_r.2.1 hv_r.2.2 (ht0 r) (ht1 r) (hp r)
    · simpa [cF, hadj] using uPQ2_ub hK hv_r.1 hv_r.2.1 hv_r.2.2 (ht0 r) (ht1 r) (hp r)
  have hr2_eq : (2 * (b.K : ℝ)) * (if P7.adj r r2 then 1 - p r2 else p r2) =
      ∑ k : Fin 3, bern2 k (t r2) * cF r2 k := by
    by_cases hadj : P7.adj r r2 = true
    · simpa [cF, hne, hadj] using uQ_repr hK (hp r2)
    · simpa [cF, hne, hadj] using uP_repr hK (hp r2)
  have hr2_nn : 0 ≤ (2 * (b.K : ℝ)) * (if P7.adj r r2 then 1 - p r2 else p r2) := by
    split_ifs <;> nlinarith [hr2_range.1, hr2_range.2]
  have hmul_le : (4 * (b.K : ℝ) ^ 4) *
      (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) ≤
      (∑ k : Fin 3, bern2 k (t r) * cF r k) * (∑ k : Fin 3, bern2 k (t r2) * cF r2 k) := by
    rw [← hr2_eq]
    have hrew : (4 * (b.K : ℝ) ^ 4) *
        (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) =
        ((2 * (b.K : ℝ) ^ 3) * (if P7.adj r r2 then p r ^ 2 * (1 - p r) else p r * (1 - p r) ^ 2)) *
        ((2 * (b.K : ℝ)) * (if P7.adj r r2 then 1 - p r2 else p r2)) := by split_ifs <;> ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hr_ub hr2_nn
  rw [hexp] at hmul_le
  have h4 : (16 * (b.K : ℝ) ^ 4) *
      (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) =
      4 * ((4 * (b.K : ℝ) ^ 4) *
        (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2)) := by ring
  rw [h4]
  calc _ ≤ 4 * ∑ ks : Fin 7 → Fin 3, bern7 t ks * (cF r (ks r) * cF r2 (ks r2)) := by linarith
    _ = ∑ ks : Fin 7 → Fin 3, bern7 t ks *
          ((4 * (if P7.adj r r2 then bP2Q b ks r * bQ b ks r2 else bPQ2 b ks r * bP b ks r2) : Int) : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ks _ => ?_
        simp only [cF, hne, ↓reduceIte, bP2Q, bPQ2, bP, bQ]
        split_ifs <;> push_cast <;> ring

lemma bern7_bsSum_expand (hv : b.valid) {p t : Fin 7 → ℝ}
    (hp : ∀ j, p j = (1 - t j) * ((b.A j : ℝ) / b.K) + t j * ((b.B j : ℝ) / b.K)) :
    (2 * (b.K : ℝ)) * bsSum p =
      ∑ ks : Fin 7 → Fin 3, bern7 t ks * ((bQ b ks 1 + bQ b ks 2 + bP b ks 3 + bQ b ks 4 + bP b ks 5 + bP b ks 6 : Int) : ℝ) := by
  have hK : (0 : ℝ) < b.K := by exact_mod_cast hv.1
  have h1 : ∀ j : Fin 7, (2 * (b.K : ℝ)) * p j = ∑ ks : Fin 7 → Fin 3, bern7 t ks * (bP b ks j : ℝ) := by
    intro j; have := bern7_prod_expand t {j} (fun i k => (uP (b.A i) (b.B i) k : ℝ))
    simp only [Finset.prod_singleton] at this; rw [← uP_repr hK (hp j)] at this; exact this
  have h2 : ∀ j : Fin 7, (2 * (b.K : ℝ)) * (1 - p j) = ∑ ks : Fin 7 → Fin 3, bern7 t ks * (bQ b ks j : ℝ) := by
    intro j; have := bern7_prod_expand t {j} (fun i k => (uQ b.K (b.A i) (b.B i) k : ℝ))
    simp only [Finset.prod_singleton] at this; rw [← uQ_repr hK (hp j)] at this; exact this
  unfold bsSum
  have hl : (2 * (b.K : ℝ)) * ((1 - p 1) + (1 - p 2) + p 3 + (1 - p 4) + p 5 + p 6) =
      (2 * (b.K : ℝ)) * (1 - p 1) + (2 * (b.K : ℝ)) * (1 - p 2) + (2 * (b.K : ℝ)) * p 3 +
      (2 * (b.K : ℝ)) * (1 - p 4) + (2 * (b.K : ℝ)) * p 5 + (2 * (b.K : ℝ)) * p 6 := by ring
  rw [hl, h2 1, h2 2, h1 3, h2 4, h1 5, h1 6]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ks _ => ?_
  push_cast; ring

end BernsteinExpand

/-! ### List-Form Integer Point Evaluators Matching `Engine.lean` -/

def d4IntL (p q : Fin 7 → Int) : Int :=
  (d4Specs.map fun (a, b, c, d, g0, g1, g2) =>
    24 * (maskFac4I p q a b c d g0 + maskFac4I p q a b c d g1 + maskFac4I p q a b c d g2)).sum

def d4kIntL (p q : Fin 7 → Int) (k : Fin 7) : Int :=
  (d4Specs.map fun (a, b, c, d, g0, g1, g2) =>
    if k = a ∨ k = b ∨ k = c ∨ k = d then
      24 * (maskFac4I p q a b c d g0 + maskFac4I p q a b c d g1 + maskFac4I p q a b c d g2)
    else 0).sum

def d4ReorIntL (S : Int) (p q : Fin 7 → Int) : Int :=
  (d4Specs.map fun (a, b, c, d, g0, g1, g2) =>
    let qv := 24 * (maskFac4I p q a b c d g0 + maskFac4I p q a b c d g1 + maskFac4I p q a b c d g2)
    if a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 then qv - 24 * S else qv).sum

def mD4ReorIntL (S : Int) (p q : Fin 7 → Int) : Int :=
  (d4Specs.map fun (a, b, c, d, g0, g1, g2) =>
    let qv := 24 * (maskFac4I p q a b c d g0 + maskFac4I p q a b c d g1 + maskFac4I p q a b c d g2)
    if a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 then 24 * S - qv else qv).sum

def d4kReorIntL (S : Int) (p q : Fin 7 → Int) (k : Fin 7) : Int :=
  (d4Specs.map fun (a, b, c, d, g0, g1, g2) =>
    if k = a ∨ k = b ∨ k = c ∨ k = d then
      let qv := 24 * (maskFac4I p q a b c d g0 + maskFac4I p q a b c d g1 + maskFac4I p q a b c d g2)
      if a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 then qv - 24 * S else qv
    else 0).sum

def arIntL (p q pq : Fin 7 → Int) (r : Fin 7) : Int :=
  (t211ASpecs.map fun (r', a, b, ba, bb) =>
    if r' = r then 48 * pq r' * bitFacI p q a ba * bitFacI p q b bb else 0).sum

def brIntL (p q pq : Fin 7 → Int) (r : Fin 7) : Int :=
  (t211BSpecs.map fun (r', a, b, ba, bb) =>
    if r' = r then 48 * pq r' * bitFacI p q a ba * bitFacI p q b bb else 0).sum

def crIntL (p q p2q pq2 : Fin 7 → Int) (r : Fin 7) : Int :=
  ∑ r2 : Fin 7, if r2 = r then 0 else
    96 * (if P7.adj r r2 then p2q r * q r2 else pq2 r * p r2)

def arkIntL (p q pq : Fin 7 → Int) (k r : Fin 7) : Int :=
  (t211ASpecs.map fun (r', a, b, ba, bb) =>
    if r' = r then
      let m : Int := (if r' = k then 2 else 0) + (if a = k then 1 else 0) + (if b = k then 1 else 0)
      m * (48 * pq r' * bitFacI p q a ba * bitFacI p q b bb)
    else 0).sum

def brkIntL (p q pq : Fin 7 → Int) (k r : Fin 7) : Int :=
  (t211BSpecs.map fun (r', a, b, ba, bb) =>
    if r' = r then
      let m : Int := (if r' = k then 2 else 0) + (if a = k then 1 else 0) + (if b = k then 1 else 0)
      m * (48 * pq r' * bitFacI p q a ba * bitFacI p q b bb)
    else 0).sum

def crkIntL (p q p2q pq2 : Fin 7 → Int) (k r : Fin 7) : Int :=
  ∑ r2 : Fin 7, if r2 = r then 0 else
    let m : Int := (if r = k then 3 else 0) + (if r2 = k then 1 else 0)
    m * (96 * (if P7.adj r r2 then p2q r * q r2 else pq2 r * p r2))

lemma crIntL_nonneg {p q p2q pq2 : Fin 7 → Int}
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j) (hp2q : ∀ j, 0 ≤ p2q j) (hpq2 : ∀ j, 0 ≤ pq2 j) (r : Fin 7) :
    0 ≤ crIntL p q p2q pq2 r := by
  unfold crIntL; refine Finset.sum_nonneg fun r2 _ => ?_
  split_ifs <;> nlinarith [hp r2, hq r2, hp2q r, hpq2 r]

lemma crkIntL_nonneg {p q p2q pq2 : Fin 7 → Int}
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j) (hp2q : ∀ j, 0 ≤ p2q j) (hpq2 : ∀ j, 0 ≤ pq2 j) (k r : Fin 7) :
    0 ≤ crkIntL p q p2q pq2 k r := by
  unfold crkIntL; refine Finset.sum_nonneg fun r2 _ => ?_
  split_ifs <;> nlinarith [hp r2, hq r2, hp2q r, hpq2 r]

lemma sum_maskFac4R (p : Fin 7 → ℝ) (a b_ c d : Fin 7) :
    ∑ m : Fin 16, maskFac4R p a b_ c d m.val = 1 := by
  have h16 : ∑ m : Fin 16, maskFac4R p a b_ c d m.val =
      maskFac4R p a b_ c d 0 + maskFac4R p a b_ c d 1 + maskFac4R p a b_ c d 2 + maskFac4R p a b_ c d 3 +
      maskFac4R p a b_ c d 4 + maskFac4R p a b_ c d 5 + maskFac4R p a b_ c d 6 + maskFac4R p a b_ c d 7 +
      maskFac4R p a b_ c d 8 + maskFac4R p a b_ c d 9 + maskFac4R p a b_ c d 10 + maskFac4R p a b_ c d 11 +
      maskFac4R p a b_ c d 12 + maskFac4R p a b_ c d 13 + maskFac4R p a b_ c d 14 + maskFac4R p a b_ c d 15 := by
    simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]; rfl
  rw [h16]
  change (1 - p a) * (1 - p b_) * (1 - p c) * (1 - p d) +
         p a * (1 - p b_) * (1 - p c) * (1 - p d) +
         (1 - p a) * p b_ * (1 - p c) * (1 - p d) +
         p a * p b_ * (1 - p c) * (1 - p d) +
         (1 - p a) * (1 - p b_) * p c * (1 - p d) +
         p a * (1 - p b_) * p c * (1 - p d) +
         (1 - p a) * p b_ * p c * (1 - p d) +
         p a * p b_ * p c * (1 - p d) +
         (1 - p a) * (1 - p b_) * (1 - p c) * p d +
         p a * (1 - p b_) * (1 - p c) * p d +
         (1 - p a) * p b_ * (1 - p c) * p d +
         p a * p b_ * (1 - p c) * p d +
         (1 - p a) * (1 - p b_) * p c * p d +
         p a * (1 - p b_) * p c * p d +
         (1 - p a) * p b_ * p c * p d +
         p a * p b_ * p c * p d = 1
  ring

lemma sum_maskFac4I (p q : Fin 7 → Int) (a b_ c d : Fin 7) :
    ∑ m : Fin 16, maskFac4I p q a b_ c d m.val =
      (p a + q a) * (p b_ + q b_) * (p c + q c) * (p d + q d) := by
  have h16 : ∑ m : Fin 16, maskFac4I p q a b_ c d m.val =
      maskFac4I p q a b_ c d 0 + maskFac4I p q a b_ c d 1 + maskFac4I p q a b_ c d 2 + maskFac4I p q a b_ c d 3 +
      maskFac4I p q a b_ c d 4 + maskFac4I p q a b_ c d 5 + maskFac4I p q a b_ c d 6 + maskFac4I p q a b_ c d 7 +
      maskFac4I p q a b_ c d 8 + maskFac4I p q a b_ c d 9 + maskFac4I p q a b_ c d 10 + maskFac4I p q a b_ c d 11 +
      maskFac4I p q a b_ c d 12 + maskFac4I p q a b_ c d 13 + maskFac4I p q a b_ c d 14 + maskFac4I p q a b_ c d 15 := by
    simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]; rfl
  rw [h16]
  change q a * q b_ * q c * q d + p a * q b_ * q c * q d + q a * p b_ * q c * q d + p a * p b_ * q c * q d +
         q a * q b_ * p c * q d + p a * q b_ * p c * q d + q a * p b_ * p c * q d + p a * p b_ * p c * q d +
         q a * q b_ * q c * p d + p a * q b_ * q c * p d + q a * p b_ * q c * p d + p a * p b_ * q c * p d +
         q a * q b_ * p c * p d + p a * q b_ * p c * p d + q a * p b_ * p c * p d + p a * p b_ * p c * p d = _
  ring

lemma maskFac4I_0 (p q : Fin 7 → Int) (a b c d : Fin 7) : maskFac4I p q a b c d 0 = q a * q b * q c * q d := rfl
lemma maskFac4I_1 (p q : Fin 7 → Int) (a b c d : Fin 7) : maskFac4I p q a b c d 1 = p a * q b * q c * q d := rfl
lemma maskFac4I_2 (p q : Fin 7 → Int) (a b c d : Fin 7) : maskFac4I p q a b c d 2 = q a * p b * q c * q d := rfl
lemma maskFac4I_3 (p q : Fin 7 → Int) (a b c d : Fin 7) : maskFac4I p q a b c d 3 = p a * p b * q c * q d := rfl
lemma maskFac4I_4 (p q : Fin 7 → Int) (a b c d : Fin 7) : maskFac4I p q a b c d 4 = q a * q b * p c * q d := rfl
lemma maskFac4I_5 (p q : Fin 7 → Int) (a b c d : Fin 7) : maskFac4I p q a b c d 5 = p a * q b * p c * q d := rfl
lemma maskFac4I_6 (p q : Fin 7 → Int) (a b c d : Fin 7) : maskFac4I p q a b c d 6 = q a * p b * p c * q d := rfl
lemma maskFac4I_7 (p q : Fin 7 → Int) (a b c d : Fin 7) : maskFac4I p q a b c d 7 = p a * p b * p c * q d := rfl
lemma maskFac4I_8 (p q : Fin 7 → Int) (a b c d : Fin 7) : maskFac4I p q a b c d 8 = q a * q b * q c * p d := rfl
lemma maskFac4I_9 (p q : Fin 7 → Int) (a b c d : Fin 7) : maskFac4I p q a b c d 9 = p a * q b * q c * p d := rfl
lemma maskFac4I_10 (p q : Fin 7 → Int) (a b c d : Fin 7) : maskFac4I p q a b c d 10 = q a * p b * q c * p d := rfl
lemma maskFac4I_11 (p q : Fin 7 → Int) (a b c d : Fin 7) : maskFac4I p q a b c d 11 = p a * p b * q c * p d := rfl
lemma maskFac4I_12 (p q : Fin 7 → Int) (a b c d : Fin 7) : maskFac4I p q a b c d 12 = q a * q b * p c * p d := rfl
lemma maskFac4I_13 (p q : Fin 7 → Int) (a b c d : Fin 7) : maskFac4I p q a b c d 13 = p a * q b * p c * p d := rfl
lemma maskFac4I_14 (p q : Fin 7 → Int) (a b c d : Fin 7) : maskFac4I p q a b c d 14 = q a * p b * p c * p d := rfl
lemma maskFac4I_15 (p q : Fin 7 → Int) (a b c d : Fin 7) : maskFac4I p q a b c d 15 = p a * p b * p c * p d := rfl
lemma bitFacI_true (p q : Fin 7 → Int) (j : Fin 7) : bitFacI p q j true = p j := rfl
lemma bitFacI_false (p q : Fin 7 → Int) (j : Fin 7) : bitFacI p q j false = q j := rfl

private lemma fin7_cases : ∀ k : Fin 7,
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by decide

private lemma fin3_cases : ∀ k : Fin 3,
    k = 0 ∨ k = 1 ∨ k = 2 := by decide

/-! ### Exact Algebraic Equivalence Between `Engine.lean` Straight-Line Evaluators and `List` Sums -/

lemma d4IntL_eq_straight (p q : Fin 7 → Int) :
    d4IntL p q = 24 * (q 0 * p 1 * q 2 * q 3 + p 0 * q 1 * p 2 * q 3 + p 0 * p 1 * q 2 * p 3) + 24 * (p 0 * p 1 * q 2 * q 4 + p 0 * q 1 * p 2 * q 4 + p 0 * q 1 * q 2 * p 4) + 24 * (p 0 * p 1 * q 2 * q 5 + p 0 * q 1 * q 2 * p 5 + q 0 * p 1 * q 2 * p 5) + 24 * (p 0 * q 1 * q 2 * q 6 + q 0 * p 1 * q 2 * p 6 + p 0 * q 1 * p 2 * p 6) + 24 * (p 0 * q 1 * q 3 * q 4 + p 0 * p 1 * p 3 * q 4 + q 0 * q 1 * p 3 * p 4) + 24 * (q 0 * q 1 * p 3 * q 5 + p 0 * p 1 * p 3 * q 5 + q 0 * p 1 * q 3 * p 5) + 24 * (p 0 * q 1 * q 3 * p 6 + q 0 * p 1 * q 3 * p 6 + q 0 * q 1 * p 3 * p 6) + 24 * (p 0 * p 1 * q 4 * q 5 + q 0 * q 1 * p 4 * q 5 + p 0 * q 1 * p 4 * p 5) + 24 * (p 0 * q 1 * p 4 * q 6 + p 0 * q 1 * q 4 * p 6 + q 0 * q 1 * p 4 * p 6) + 24 * (p 0 * q 1 * p 5 * q 6 + q 0 * q 1 * q 5 * p 6 + q 0 * p 1 * p 5 * p 6) + 24 * (p 0 * p 2 * q 3 * q 4 + p 0 * q 2 * p 3 * q 4 + q 0 * p 2 * p 3 * q 4) + 24 * (p 0 * q 2 * p 3 * q 5 + q 0 * q 2 * q 3 * p 5 + q 0 * p 2 * p 3 * p 5) + 24 * (q 0 * p 2 * p 3 * q 6 + q 0 * q 2 * q 3 * p 6 + p 0 * p 2 * q 3 * p 6) + 24 * (p 0 * q 2 * q 4 * q 5 + q 0 * p 2 * q 4 * p 5 + p 0 * q 2 * p 4 * p 5) + 24 * (q 0 * p 2 * q 4 * q 6 + p 0 * q 2 * p 4 * q 6 + p 0 * p 2 * q 4 * p 6) + 24 * (p 0 * q 2 * p 5 * q 6 + q 0 * p 2 * p 5 * q 6 + q 0 * q 2 * p 5 * p 6) + 24 * (p 0 * p 3 * q 4 * q 5 + q 0 * p 3 * p 4 * q 5 + q 0 * p 3 * q 4 * p 5) + 24 * (q 0 * p 3 * q 4 * q 6 + p 0 * q 3 * q 4 * p 6 + q 0 * p 3 * p 4 * p 6) + 24 * (q 0 * p 3 * p 5 * q 6 + q 0 * p 3 * q 5 * p 6 + q 0 * q 3 * p 5 * p 6) + 24 * (q 0 * q 4 * p 5 * q 6 + p 0 * p 4 * p 5 * q 6 + q 0 * p 4 * q 5 * p 6) + 24 * (q 1 * p 2 * q 3 * q 4 + p 1 * q 2 * p 3 * q 4 + p 1 * p 2 * q 3 * p 4) + 24 * (p 1 * p 2 * q 3 * q 5 + p 1 * q 2 * p 3 * q 5 + p 1 * q 2 * q 3 * p 5) + 24 * (p 1 * p 2 * q 3 * q 6 + p 1 * q 2 * q 3 * p 6 + q 1 * p 2 * q 3 * p 6) + 24 * (p 1 * q 2 * q 4 * q 5 + p 1 * p 2 * p 4 * q 5 + q 1 * q 2 * p 4 * p 5) + 24 * (q 1 * q 2 * p 4 * q 6 + p 1 * p 2 * p 4 * q 6 + q 1 * p 2 * q 4 * p 6) + 24 * (p 1 * p 2 * q 5 * q 6 + q 1 * q 2 * p 5 * q 6 + p 1 * q 2 * p 5 * p 6) + 24 * (p 1 * p 3 * q 4 * q 5 + p 1 * q 3 * p 4 * q 5 + q 1 * p 3 * p 4 * q 5) + 24 * (p 1 * q 3 * p 4 * q 6 + q 1 * q 3 * q 4 * p 6 + q 1 * p 3 * p 4 * p 6) + 24 * (p 1 * q 3 * q 5 * q 6 + q 1 * p 3 * q 5 * p 6 + p 1 * q 3 * p 5 * p 6) + 24 * (p 1 * p 4 * q 5 * q 6 + q 1 * p 4 * p 5 * q 6 + q 1 * p 4 * q 5 * p 6) + 24 * (q 2 * p 3 * q 4 * q 5 + p 2 * q 3 * p 4 * q 5 + p 2 * p 3 * q 4 * p 5) + 24 * (p 2 * p 3 * q 4 * q 6 + p 2 * q 3 * p 4 * q 6 + p 2 * q 3 * q 4 * p 6) + 24 * (p 2 * q 3 * q 5 * q 6 + p 2 * p 3 * p 5 * q 6 + q 2 * q 3 * p 5 * p 6) + 24 * (p 2 * p 4 * q 5 * q 6 + p 2 * q 4 * p 5 * q 6 + q 2 * p 4 * p 5 * q 6) + 24 * (q 3 * p 4 * q 5 * q 6 + p 3 * q 4 * p 5 * q 6 + p 3 * p 4 * q 5 * p 6) := by
  simp only [d4IntL, d4Specs, maskFac4I, bitFacI, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, zero_add]
  abel

set_option maxHeartbeats 1600000 in
lemma d4kIntL_eq_straight (p q : Fin 7 → Int) (k : Fin 7) :
    d4kIntL p q k = match k with
      | 0 => 24 * (q 0 * p 1 * q 2 * q 3 + p 0 * q 1 * p 2 * q 3 + p 0 * p 1 * q 2 * p 3) + 24 * (p 0 * p 1 * q 2 * q 4 + p 0 * q 1 * p 2 * q 4 + p 0 * q 1 * q 2 * p 4) + 24 * (p 0 * p 1 * q 2 * q 5 + p 0 * q 1 * q 2 * p 5 + q 0 * p 1 * q 2 * p 5) + 24 * (p 0 * q 1 * q 2 * q 6 + q 0 * p 1 * q 2 * p 6 + p 0 * q 1 * p 2 * p 6) + 24 * (p 0 * q 1 * q 3 * q 4 + p 0 * p 1 * p 3 * q 4 + q 0 * q 1 * p 3 * p 4) + 24 * (q 0 * q 1 * p 3 * q 5 + p 0 * p 1 * p 3 * q 5 + q 0 * p 1 * q 3 * p 5) + 24 * (p 0 * q 1 * q 3 * p 6 + q 0 * p 1 * q 3 * p 6 + q 0 * q 1 * p 3 * p 6) + 24 * (p 0 * p 1 * q 4 * q 5 + q 0 * q 1 * p 4 * q 5 + p 0 * q 1 * p 4 * p 5) + 24 * (p 0 * q 1 * p 4 * q 6 + p 0 * q 1 * q 4 * p 6 + q 0 * q 1 * p 4 * p 6) + 24 * (p 0 * q 1 * p 5 * q 6 + q 0 * q 1 * q 5 * p 6 + q 0 * p 1 * p 5 * p 6) + 24 * (p 0 * p 2 * q 3 * q 4 + p 0 * q 2 * p 3 * q 4 + q 0 * p 2 * p 3 * q 4) + 24 * (p 0 * q 2 * p 3 * q 5 + q 0 * q 2 * q 3 * p 5 + q 0 * p 2 * p 3 * p 5) + 24 * (q 0 * p 2 * p 3 * q 6 + q 0 * q 2 * q 3 * p 6 + p 0 * p 2 * q 3 * p 6) + 24 * (p 0 * q 2 * q 4 * q 5 + q 0 * p 2 * q 4 * p 5 + p 0 * q 2 * p 4 * p 5) + 24 * (q 0 * p 2 * q 4 * q 6 + p 0 * q 2 * p 4 * q 6 + p 0 * p 2 * q 4 * p 6) + 24 * (p 0 * q 2 * p 5 * q 6 + q 0 * p 2 * p 5 * q 6 + q 0 * q 2 * p 5 * p 6) + 24 * (p 0 * p 3 * q 4 * q 5 + q 0 * p 3 * p 4 * q 5 + q 0 * p 3 * q 4 * p 5) + 24 * (q 0 * p 3 * q 4 * q 6 + p 0 * q 3 * q 4 * p 6 + q 0 * p 3 * p 4 * p 6) + 24 * (q 0 * p 3 * p 5 * q 6 + q 0 * p 3 * q 5 * p 6 + q 0 * q 3 * p 5 * p 6) + 24 * (q 0 * q 4 * p 5 * q 6 + p 0 * p 4 * p 5 * q 6 + q 0 * p 4 * q 5 * p 6)
      | 1 => 24 * (q 0 * p 1 * q 2 * q 3 + p 0 * q 1 * p 2 * q 3 + p 0 * p 1 * q 2 * p 3) + 24 * (p 0 * p 1 * q 2 * q 4 + p 0 * q 1 * p 2 * q 4 + p 0 * q 1 * q 2 * p 4) + 24 * (p 0 * p 1 * q 2 * q 5 + p 0 * q 1 * q 2 * p 5 + q 0 * p 1 * q 2 * p 5) + 24 * (p 0 * q 1 * q 2 * q 6 + q 0 * p 1 * q 2 * p 6 + p 0 * q 1 * p 2 * p 6) + 24 * (p 0 * q 1 * q 3 * q 4 + p 0 * p 1 * p 3 * q 4 + q 0 * q 1 * p 3 * p 4) + 24 * (q 0 * q 1 * p 3 * q 5 + p 0 * p 1 * p 3 * q 5 + q 0 * p 1 * q 3 * p 5) + 24 * (p 0 * q 1 * q 3 * p 6 + q 0 * p 1 * q 3 * p 6 + q 0 * q 1 * p 3 * p 6) + 24 * (p 0 * p 1 * q 4 * q 5 + q 0 * q 1 * p 4 * q 5 + p 0 * q 1 * p 4 * p 5) + 24 * (p 0 * q 1 * p 4 * q 6 + p 0 * q 1 * q 4 * p 6 + q 0 * q 1 * p 4 * p 6) + 24 * (p 0 * q 1 * p 5 * q 6 + q 0 * q 1 * q 5 * p 6 + q 0 * p 1 * p 5 * p 6) + 24 * (q 1 * p 2 * q 3 * q 4 + p 1 * q 2 * p 3 * q 4 + p 1 * p 2 * q 3 * p 4) + 24 * (p 1 * p 2 * q 3 * q 5 + p 1 * q 2 * p 3 * q 5 + p 1 * q 2 * q 3 * p 5) + 24 * (p 1 * p 2 * q 3 * q 6 + p 1 * q 2 * q 3 * p 6 + q 1 * p 2 * q 3 * p 6) + 24 * (p 1 * q 2 * q 4 * q 5 + p 1 * p 2 * p 4 * q 5 + q 1 * q 2 * p 4 * p 5) + 24 * (q 1 * q 2 * p 4 * q 6 + p 1 * p 2 * p 4 * q 6 + q 1 * p 2 * q 4 * p 6) + 24 * (p 1 * p 2 * q 5 * q 6 + q 1 * q 2 * p 5 * q 6 + p 1 * q 2 * p 5 * p 6) + 24 * (p 1 * p 3 * q 4 * q 5 + p 1 * q 3 * p 4 * q 5 + q 1 * p 3 * p 4 * q 5) + 24 * (p 1 * q 3 * p 4 * q 6 + q 1 * q 3 * q 4 * p 6 + q 1 * p 3 * p 4 * p 6) + 24 * (p 1 * q 3 * q 5 * q 6 + q 1 * p 3 * q 5 * p 6 + p 1 * q 3 * p 5 * p 6) + 24 * (p 1 * p 4 * q 5 * q 6 + q 1 * p 4 * p 5 * q 6 + q 1 * p 4 * q 5 * p 6)
      | 2 => 24 * (q 0 * p 1 * q 2 * q 3 + p 0 * q 1 * p 2 * q 3 + p 0 * p 1 * q 2 * p 3) + 24 * (p 0 * p 1 * q 2 * q 4 + p 0 * q 1 * p 2 * q 4 + p 0 * q 1 * q 2 * p 4) + 24 * (p 0 * p 1 * q 2 * q 5 + p 0 * q 1 * q 2 * p 5 + q 0 * p 1 * q 2 * p 5) + 24 * (p 0 * q 1 * q 2 * q 6 + q 0 * p 1 * q 2 * p 6 + p 0 * q 1 * p 2 * p 6) + 24 * (p 0 * p 2 * q 3 * q 4 + p 0 * q 2 * p 3 * q 4 + q 0 * p 2 * p 3 * q 4) + 24 * (p 0 * q 2 * p 3 * q 5 + q 0 * q 2 * q 3 * p 5 + q 0 * p 2 * p 3 * p 5) + 24 * (q 0 * p 2 * p 3 * q 6 + q 0 * q 2 * q 3 * p 6 + p 0 * p 2 * q 3 * p 6) + 24 * (p 0 * q 2 * q 4 * q 5 + q 0 * p 2 * q 4 * p 5 + p 0 * q 2 * p 4 * p 5) + 24 * (q 0 * p 2 * q 4 * q 6 + p 0 * q 2 * p 4 * q 6 + p 0 * p 2 * q 4 * p 6) + 24 * (p 0 * q 2 * p 5 * q 6 + q 0 * p 2 * p 5 * q 6 + q 0 * q 2 * p 5 * p 6) + 24 * (q 1 * p 2 * q 3 * q 4 + p 1 * q 2 * p 3 * q 4 + p 1 * p 2 * q 3 * p 4) + 24 * (p 1 * p 2 * q 3 * q 5 + p 1 * q 2 * p 3 * q 5 + p 1 * q 2 * q 3 * p 5) + 24 * (p 1 * p 2 * q 3 * q 6 + p 1 * q 2 * q 3 * p 6 + q 1 * p 2 * q 3 * p 6) + 24 * (p 1 * q 2 * q 4 * q 5 + p 1 * p 2 * p 4 * q 5 + q 1 * q 2 * p 4 * p 5) + 24 * (q 1 * q 2 * p 4 * q 6 + p 1 * p 2 * p 4 * q 6 + q 1 * p 2 * q 4 * p 6) + 24 * (p 1 * p 2 * q 5 * q 6 + q 1 * q 2 * p 5 * q 6 + p 1 * q 2 * p 5 * p 6) + 24 * (q 2 * p 3 * q 4 * q 5 + p 2 * q 3 * p 4 * q 5 + p 2 * p 3 * q 4 * p 5) + 24 * (p 2 * p 3 * q 4 * q 6 + p 2 * q 3 * p 4 * q 6 + p 2 * q 3 * q 4 * p 6) + 24 * (p 2 * q 3 * q 5 * q 6 + p 2 * p 3 * p 5 * q 6 + q 2 * q 3 * p 5 * p 6) + 24 * (p 2 * p 4 * q 5 * q 6 + p 2 * q 4 * p 5 * q 6 + q 2 * p 4 * p 5 * q 6)
      | 3 => 24 * (q 0 * p 1 * q 2 * q 3 + p 0 * q 1 * p 2 * q 3 + p 0 * p 1 * q 2 * p 3) + 24 * (p 0 * q 1 * q 3 * q 4 + p 0 * p 1 * p 3 * q 4 + q 0 * q 1 * p 3 * p 4) + 24 * (q 0 * q 1 * p 3 * q 5 + p 0 * p 1 * p 3 * q 5 + q 0 * p 1 * q 3 * p 5) + 24 * (p 0 * q 1 * q 3 * p 6 + q 0 * p 1 * q 3 * p 6 + q 0 * q 1 * p 3 * p 6) + 24 * (p 0 * p 2 * q 3 * q 4 + p 0 * q 2 * p 3 * q 4 + q 0 * p 2 * p 3 * q 4) + 24 * (p 0 * q 2 * p 3 * q 5 + q 0 * q 2 * q 3 * p 5 + q 0 * p 2 * p 3 * p 5) + 24 * (q 0 * p 2 * p 3 * q 6 + q 0 * q 2 * q 3 * p 6 + p 0 * p 2 * q 3 * p 6) + 24 * (p 0 * p 3 * q 4 * q 5 + q 0 * p 3 * p 4 * q 5 + q 0 * p 3 * q 4 * p 5) + 24 * (q 0 * p 3 * q 4 * q 6 + p 0 * q 3 * q 4 * p 6 + q 0 * p 3 * p 4 * p 6) + 24 * (q 0 * p 3 * p 5 * q 6 + q 0 * p 3 * q 5 * p 6 + q 0 * q 3 * p 5 * p 6) + 24 * (q 1 * p 2 * q 3 * q 4 + p 1 * q 2 * p 3 * q 4 + p 1 * p 2 * q 3 * p 4) + 24 * (p 1 * p 2 * q 3 * q 5 + p 1 * q 2 * p 3 * q 5 + p 1 * q 2 * q 3 * p 5) + 24 * (p 1 * p 2 * q 3 * q 6 + p 1 * q 2 * q 3 * p 6 + q 1 * p 2 * q 3 * p 6) + 24 * (p 1 * p 3 * q 4 * q 5 + p 1 * q 3 * p 4 * q 5 + q 1 * p 3 * p 4 * q 5) + 24 * (p 1 * q 3 * p 4 * q 6 + q 1 * q 3 * q 4 * p 6 + q 1 * p 3 * p 4 * p 6) + 24 * (p 1 * q 3 * q 5 * q 6 + q 1 * p 3 * q 5 * p 6 + p 1 * q 3 * p 5 * p 6) + 24 * (q 2 * p 3 * q 4 * q 5 + p 2 * q 3 * p 4 * q 5 + p 2 * p 3 * q 4 * p 5) + 24 * (p 2 * p 3 * q 4 * q 6 + p 2 * q 3 * p 4 * q 6 + p 2 * q 3 * q 4 * p 6) + 24 * (p 2 * q 3 * q 5 * q 6 + p 2 * p 3 * p 5 * q 6 + q 2 * q 3 * p 5 * p 6) + 24 * (q 3 * p 4 * q 5 * q 6 + p 3 * q 4 * p 5 * q 6 + p 3 * p 4 * q 5 * p 6)
      | 4 => 24 * (p 0 * p 1 * q 2 * q 4 + p 0 * q 1 * p 2 * q 4 + p 0 * q 1 * q 2 * p 4) + 24 * (p 0 * q 1 * q 3 * q 4 + p 0 * p 1 * p 3 * q 4 + q 0 * q 1 * p 3 * p 4) + 24 * (p 0 * p 1 * q 4 * q 5 + q 0 * q 1 * p 4 * q 5 + p 0 * q 1 * p 4 * p 5) + 24 * (p 0 * q 1 * p 4 * q 6 + p 0 * q 1 * q 4 * p 6 + q 0 * q 1 * p 4 * p 6) + 24 * (p 0 * p 2 * q 3 * q 4 + p 0 * q 2 * p 3 * q 4 + q 0 * p 2 * p 3 * q 4) + 24 * (p 0 * q 2 * q 4 * q 5 + q 0 * p 2 * q 4 * p 5 + p 0 * q 2 * p 4 * p 5) + 24 * (q 0 * p 2 * q 4 * q 6 + p 0 * q 2 * p 4 * q 6 + p 0 * p 2 * q 4 * p 6) + 24 * (p 0 * p 3 * q 4 * q 5 + q 0 * p 3 * p 4 * q 5 + q 0 * p 3 * q 4 * p 5) + 24 * (q 0 * p 3 * q 4 * q 6 + p 0 * q 3 * q 4 * p 6 + q 0 * p 3 * p 4 * p 6) + 24 * (q 0 * q 4 * p 5 * q 6 + p 0 * p 4 * p 5 * q 6 + q 0 * p 4 * q 5 * p 6) + 24 * (q 1 * p 2 * q 3 * q 4 + p 1 * q 2 * p 3 * q 4 + p 1 * p 2 * q 3 * p 4) + 24 * (p 1 * q 2 * q 4 * q 5 + p 1 * p 2 * p 4 * q 5 + q 1 * q 2 * p 4 * p 5) + 24 * (q 1 * q 2 * p 4 * q 6 + p 1 * p 2 * p 4 * q 6 + q 1 * p 2 * q 4 * p 6) + 24 * (p 1 * p 3 * q 4 * q 5 + p 1 * q 3 * p 4 * q 5 + q 1 * p 3 * p 4 * q 5) + 24 * (p 1 * q 3 * p 4 * q 6 + q 1 * q 3 * q 4 * p 6 + q 1 * p 3 * p 4 * p 6) + 24 * (p 1 * p 4 * q 5 * q 6 + q 1 * p 4 * p 5 * q 6 + q 1 * p 4 * q 5 * p 6) + 24 * (q 2 * p 3 * q 4 * q 5 + p 2 * q 3 * p 4 * q 5 + p 2 * p 3 * q 4 * p 5) + 24 * (p 2 * p 3 * q 4 * q 6 + p 2 * q 3 * p 4 * q 6 + p 2 * q 3 * q 4 * p 6) + 24 * (p 2 * p 4 * q 5 * q 6 + p 2 * q 4 * p 5 * q 6 + q 2 * p 4 * p 5 * q 6) + 24 * (q 3 * p 4 * q 5 * q 6 + p 3 * q 4 * p 5 * q 6 + p 3 * p 4 * q 5 * p 6)
      | 5 => 24 * (p 0 * p 1 * q 2 * q 5 + p 0 * q 1 * q 2 * p 5 + q 0 * p 1 * q 2 * p 5) + 24 * (q 0 * q 1 * p 3 * q 5 + p 0 * p 1 * p 3 * q 5 + q 0 * p 1 * q 3 * p 5) + 24 * (p 0 * p 1 * q 4 * q 5 + q 0 * q 1 * p 4 * q 5 + p 0 * q 1 * p 4 * p 5) + 24 * (p 0 * q 1 * p 5 * q 6 + q 0 * q 1 * q 5 * p 6 + q 0 * p 1 * p 5 * p 6) + 24 * (p 0 * q 2 * p 3 * q 5 + q 0 * q 2 * q 3 * p 5 + q 0 * p 2 * p 3 * p 5) + 24 * (p 0 * q 2 * q 4 * q 5 + q 0 * p 2 * q 4 * p 5 + p 0 * q 2 * p 4 * p 5) + 24 * (p 0 * q 2 * p 5 * q 6 + q 0 * p 2 * p 5 * q 6 + q 0 * q 2 * p 5 * p 6) + 24 * (p 0 * p 3 * q 4 * q 5 + q 0 * p 3 * p 4 * q 5 + q 0 * p 3 * q 4 * p 5) + 24 * (q 0 * p 3 * p 5 * q 6 + q 0 * p 3 * q 5 * p 6 + q 0 * q 3 * p 5 * p 6) + 24 * (q 0 * q 4 * p 5 * q 6 + p 0 * p 4 * p 5 * q 6 + q 0 * p 4 * q 5 * p 6) + 24 * (p 1 * p 2 * q 3 * q 5 + p 1 * q 2 * p 3 * q 5 + p 1 * q 2 * q 3 * p 5) + 24 * (p 1 * q 2 * q 4 * q 5 + p 1 * p 2 * p 4 * q 5 + q 1 * q 2 * p 4 * p 5) + 24 * (p 1 * p 2 * q 5 * q 6 + q 1 * q 2 * p 5 * q 6 + p 1 * q 2 * p 5 * p 6) + 24 * (p 1 * p 3 * q 4 * q 5 + p 1 * q 3 * p 4 * q 5 + q 1 * p 3 * p 4 * q 5) + 24 * (p 1 * q 3 * q 5 * q 6 + q 1 * p 3 * q 5 * p 6 + p 1 * q 3 * p 5 * p 6) + 24 * (p 1 * p 4 * q 5 * q 6 + q 1 * p 4 * p 5 * q 6 + q 1 * p 4 * q 5 * p 6) + 24 * (q 2 * p 3 * q 4 * q 5 + p 2 * q 3 * p 4 * q 5 + p 2 * p 3 * q 4 * p 5) + 24 * (p 2 * q 3 * q 5 * q 6 + p 2 * p 3 * p 5 * q 6 + q 2 * q 3 * p 5 * p 6) + 24 * (p 2 * p 4 * q 5 * q 6 + p 2 * q 4 * p 5 * q 6 + q 2 * p 4 * p 5 * q 6) + 24 * (q 3 * p 4 * q 5 * q 6 + p 3 * q 4 * p 5 * q 6 + p 3 * p 4 * q 5 * p 6)
      | 6 => 24 * (p 0 * q 1 * q 2 * q 6 + q 0 * p 1 * q 2 * p 6 + p 0 * q 1 * p 2 * p 6) + 24 * (p 0 * q 1 * q 3 * p 6 + q 0 * p 1 * q 3 * p 6 + q 0 * q 1 * p 3 * p 6) + 24 * (p 0 * q 1 * p 4 * q 6 + p 0 * q 1 * q 4 * p 6 + q 0 * q 1 * p 4 * p 6) + 24 * (p 0 * q 1 * p 5 * q 6 + q 0 * q 1 * q 5 * p 6 + q 0 * p 1 * p 5 * p 6) + 24 * (q 0 * p 2 * p 3 * q 6 + q 0 * q 2 * q 3 * p 6 + p 0 * p 2 * q 3 * p 6) + 24 * (q 0 * p 2 * q 4 * q 6 + p 0 * q 2 * p 4 * q 6 + p 0 * p 2 * q 4 * p 6) + 24 * (p 0 * q 2 * p 5 * q 6 + q 0 * p 2 * p 5 * q 6 + q 0 * q 2 * p 5 * p 6) + 24 * (q 0 * p 3 * q 4 * q 6 + p 0 * q 3 * q 4 * p 6 + q 0 * p 3 * p 4 * p 6) + 24 * (q 0 * p 3 * p 5 * q 6 + q 0 * p 3 * q 5 * p 6 + q 0 * q 3 * p 5 * p 6) + 24 * (q 0 * q 4 * p 5 * q 6 + p 0 * p 4 * p 5 * q 6 + q 0 * p 4 * q 5 * p 6) + 24 * (p 1 * p 2 * q 3 * q 6 + p 1 * q 2 * q 3 * p 6 + q 1 * p 2 * q 3 * p 6) + 24 * (q 1 * q 2 * p 4 * q 6 + p 1 * p 2 * p 4 * q 6 + q 1 * p 2 * q 4 * p 6) + 24 * (p 1 * p 2 * q 5 * q 6 + q 1 * q 2 * p 5 * q 6 + p 1 * q 2 * p 5 * p 6) + 24 * (p 1 * q 3 * p 4 * q 6 + q 1 * q 3 * q 4 * p 6 + q 1 * p 3 * p 4 * p 6) + 24 * (p 1 * q 3 * q 5 * q 6 + q 1 * p 3 * q 5 * p 6 + p 1 * q 3 * p 5 * p 6) + 24 * (p 1 * p 4 * q 5 * q 6 + q 1 * p 4 * p 5 * q 6 + q 1 * p 4 * q 5 * p 6) + 24 * (p 2 * p 3 * q 4 * q 6 + p 2 * q 3 * p 4 * q 6 + p 2 * q 3 * q 4 * p 6) + 24 * (p 2 * q 3 * q 5 * q 6 + p 2 * p 3 * p 5 * q 6 + q 2 * q 3 * p 5 * p 6) + 24 * (p 2 * p 4 * q 5 * q 6 + p 2 * q 4 * p 5 * q 6 + q 2 * p 4 * p 5 * q 6) + 24 * (q 3 * p 4 * q 5 * q 6 + p 3 * q 4 * p 5 * q 6 + p 3 * p 4 * q 5 * p 6) := by
  rcases fin7_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [d4kIntL, d4Specs,
      maskFac4I_0, maskFac4I_1, maskFac4I_2, maskFac4I_3, maskFac4I_4, maskFac4I_5, maskFac4I_6, maskFac4I_7,
      maskFac4I_8, maskFac4I_9, maskFac4I_10, maskFac4I_11, maskFac4I_12, maskFac4I_13, maskFac4I_14, maskFac4I_15,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, eq_self, Fin.reduceEq,
      or_self, or_true, true_or, or_false, false_or, ↓reduceIte, Int.add_zero, Int.zero_add, add_zero, zero_add]
    try linarith

set_option maxHeartbeats 1600000 in
lemma d4ReorIntL_eq_straight (S : Int) (p q : Fin 7 → Int) :
    d4ReorIntL S p q = (24 * (q 0 * p 1 * q 2 * q 3 + p 0 * q 1 * p 2 * q 3 + p 0 * p 1 * q 2 * p 3) + 24 * (p 0 * p 1 * q 2 * q 4 + p 0 * q 1 * p 2 * q 4 + p 0 * q 1 * q 2 * p 4) + 24 * (p 0 * p 1 * q 2 * q 5 + p 0 * q 1 * q 2 * p 5 + q 0 * p 1 * q 2 * p 5) + 24 * (p 0 * q 1 * q 2 * q 6 + q 0 * p 1 * q 2 * p 6 + p 0 * q 1 * p 2 * p 6) + 24 * (p 0 * q 1 * q 3 * q 4 + p 0 * p 1 * p 3 * q 4 + q 0 * q 1 * p 3 * p 4) + 24 * (q 0 * q 1 * p 3 * q 5 + p 0 * p 1 * p 3 * q 5 + q 0 * p 1 * q 3 * p 5) + 24 * (p 0 * q 1 * q 3 * p 6 + q 0 * p 1 * q 3 * p 6 + q 0 * q 1 * p 3 * p 6) + 24 * (p 0 * p 1 * q 4 * q 5 + q 0 * q 1 * p 4 * q 5 + p 0 * q 1 * p 4 * p 5) + 24 * (p 0 * q 1 * p 4 * q 6 + p 0 * q 1 * q 4 * p 6 + q 0 * q 1 * p 4 * p 6) + 24 * (p 0 * q 1 * p 5 * q 6 + q 0 * q 1 * q 5 * p 6 + q 0 * p 1 * p 5 * p 6) + 24 * (p 0 * p 2 * q 3 * q 4 + p 0 * q 2 * p 3 * q 4 + q 0 * p 2 * p 3 * q 4) + 24 * (p 0 * q 2 * p 3 * q 5 + q 0 * q 2 * q 3 * p 5 + q 0 * p 2 * p 3 * p 5) + 24 * (q 0 * p 2 * p 3 * q 6 + q 0 * q 2 * q 3 * p 6 + p 0 * p 2 * q 3 * p 6) + 24 * (p 0 * q 2 * q 4 * q 5 + q 0 * p 2 * q 4 * p 5 + p 0 * q 2 * p 4 * p 5) + 24 * (q 0 * p 2 * q 4 * q 6 + p 0 * q 2 * p 4 * q 6 + p 0 * p 2 * q 4 * p 6) + 24 * (p 0 * q 2 * p 5 * q 6 + q 0 * p 2 * p 5 * q 6 + q 0 * q 2 * p 5 * p 6) + 24 * (p 0 * p 3 * q 4 * q 5 + q 0 * p 3 * p 4 * q 5 + q 0 * p 3 * q 4 * p 5) + 24 * (q 0 * p 3 * q 4 * q 6 + p 0 * q 3 * q 4 * p 6 + q 0 * p 3 * p 4 * p 6) + 24 * (q 0 * p 3 * p 5 * q 6 + q 0 * p 3 * q 5 * p 6 + q 0 * q 3 * p 5 * p 6) + 24 * (q 0 * q 4 * p 5 * q 6 + p 0 * p 4 * p 5 * q 6 + q 0 * p 4 * q 5 * p 6)) - (360 * S - (24 * (q 1 * p 2 * q 3 * q 4 + p 1 * q 2 * p 3 * q 4 + p 1 * p 2 * q 3 * p 4) + 24 * (p 1 * p 2 * q 3 * q 5 + p 1 * q 2 * p 3 * q 5 + p 1 * q 2 * q 3 * p 5) + 24 * (p 1 * p 2 * q 3 * q 6 + p 1 * q 2 * q 3 * p 6 + q 1 * p 2 * q 3 * p 6) + 24 * (p 1 * q 2 * q 4 * q 5 + p 1 * p 2 * p 4 * q 5 + q 1 * q 2 * p 4 * p 5) + 24 * (q 1 * q 2 * p 4 * q 6 + p 1 * p 2 * p 4 * q 6 + q 1 * p 2 * q 4 * p 6) + 24 * (p 1 * p 2 * q 5 * q 6 + q 1 * q 2 * p 5 * q 6 + p 1 * q 2 * p 5 * p 6) + 24 * (p 1 * p 3 * q 4 * q 5 + p 1 * q 3 * p 4 * q 5 + q 1 * p 3 * p 4 * q 5) + 24 * (p 1 * q 3 * p 4 * q 6 + q 1 * q 3 * q 4 * p 6 + q 1 * p 3 * p 4 * p 6) + 24 * (p 1 * q 3 * q 5 * q 6 + q 1 * p 3 * q 5 * p 6 + p 1 * q 3 * p 5 * p 6) + 24 * (p 1 * p 4 * q 5 * q 6 + q 1 * p 4 * p 5 * q 6 + q 1 * p 4 * q 5 * p 6) + 24 * (q 2 * p 3 * q 4 * q 5 + p 2 * q 3 * p 4 * q 5 + p 2 * p 3 * q 4 * p 5) + 24 * (p 2 * p 3 * q 4 * q 6 + p 2 * q 3 * p 4 * q 6 + p 2 * q 3 * q 4 * p 6) + 24 * (p 2 * q 3 * q 5 * q 6 + p 2 * p 3 * p 5 * q 6 + q 2 * q 3 * p 5 * p 6) + 24 * (p 2 * p 4 * q 5 * q 6 + p 2 * q 4 * p 5 * q 6 + q 2 * p 4 * p 5 * q 6) + 24 * (q 3 * p 4 * q 5 * q 6 + p 3 * q 4 * p 5 * q 6 + p 3 * p 4 * q 5 * p 6))) := by
  simp only [d4ReorIntL, d4Specs,
    maskFac4I_0, maskFac4I_1, maskFac4I_2, maskFac4I_3, maskFac4I_4, maskFac4I_5, maskFac4I_6, maskFac4I_7,
    maskFac4I_8, maskFac4I_9, maskFac4I_10, maskFac4I_11, maskFac4I_12, maskFac4I_13, maskFac4I_14, maskFac4I_15,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    ne_eq, eq_self, Fin.reduceEq, not_true_eq_false, not_false_eq_true,
    and_self, and_true, true_and, and_false, false_and, ↓reduceIte, Int.add_zero, Int.zero_add, add_zero, zero_add]
  linarith

set_option maxHeartbeats 1600000 in
lemma mD4ReorIntL_eq_straight (S : Int) (p q : Fin 7 → Int) :
    mD4ReorIntL S p q = (360 * S - (24 * (q 1 * p 2 * q 3 * q 4 + p 1 * q 2 * p 3 * q 4 + p 1 * p 2 * q 3 * p 4) + 24 * (p 1 * p 2 * q 3 * q 5 + p 1 * q 2 * p 3 * q 5 + p 1 * q 2 * q 3 * p 5) + 24 * (p 1 * p 2 * q 3 * q 6 + p 1 * q 2 * q 3 * p 6 + q 1 * p 2 * q 3 * p 6) + 24 * (p 1 * q 2 * q 4 * q 5 + p 1 * p 2 * p 4 * q 5 + q 1 * q 2 * p 4 * p 5) + 24 * (q 1 * q 2 * p 4 * q 6 + p 1 * p 2 * p 4 * q 6 + q 1 * p 2 * q 4 * p 6) + 24 * (p 1 * p 2 * q 5 * q 6 + q 1 * q 2 * p 5 * q 6 + p 1 * q 2 * p 5 * p 6) + 24 * (p 1 * p 3 * q 4 * q 5 + p 1 * q 3 * p 4 * q 5 + q 1 * p 3 * p 4 * q 5) + 24 * (p 1 * q 3 * p 4 * q 6 + q 1 * q 3 * q 4 * p 6 + q 1 * p 3 * p 4 * p 6) + 24 * (p 1 * q 3 * q 5 * q 6 + q 1 * p 3 * q 5 * p 6 + p 1 * q 3 * p 5 * p 6) + 24 * (p 1 * p 4 * q 5 * q 6 + q 1 * p 4 * p 5 * q 6 + q 1 * p 4 * q 5 * p 6) + 24 * (q 2 * p 3 * q 4 * q 5 + p 2 * q 3 * p 4 * q 5 + p 2 * p 3 * q 4 * p 5) + 24 * (p 2 * p 3 * q 4 * q 6 + p 2 * q 3 * p 4 * q 6 + p 2 * q 3 * q 4 * p 6) + 24 * (p 2 * q 3 * q 5 * q 6 + p 2 * p 3 * p 5 * q 6 + q 2 * q 3 * p 5 * p 6) + 24 * (p 2 * p 4 * q 5 * q 6 + p 2 * q 4 * p 5 * q 6 + q 2 * p 4 * p 5 * q 6) + 24 * (q 3 * p 4 * q 5 * q 6 + p 3 * q 4 * p 5 * q 6 + p 3 * p 4 * q 5 * p 6))) + (24 * (q 0 * p 1 * q 2 * q 3 + p 0 * q 1 * p 2 * q 3 + p 0 * p 1 * q 2 * p 3) + 24 * (p 0 * p 1 * q 2 * q 4 + p 0 * q 1 * p 2 * q 4 + p 0 * q 1 * q 2 * p 4) + 24 * (p 0 * p 1 * q 2 * q 5 + p 0 * q 1 * q 2 * p 5 + q 0 * p 1 * q 2 * p 5) + 24 * (p 0 * q 1 * q 2 * q 6 + q 0 * p 1 * q 2 * p 6 + p 0 * q 1 * p 2 * p 6) + 24 * (p 0 * q 1 * q 3 * q 4 + p 0 * p 1 * p 3 * q 4 + q 0 * q 1 * p 3 * p 4) + 24 * (q 0 * q 1 * p 3 * q 5 + p 0 * p 1 * p 3 * q 5 + q 0 * p 1 * q 3 * p 5) + 24 * (p 0 * q 1 * q 3 * p 6 + q 0 * p 1 * q 3 * p 6 + q 0 * q 1 * p 3 * p 6) + 24 * (p 0 * p 1 * q 4 * q 5 + q 0 * q 1 * p 4 * q 5 + p 0 * q 1 * p 4 * p 5) + 24 * (p 0 * q 1 * p 4 * q 6 + p 0 * q 1 * q 4 * p 6 + q 0 * q 1 * p 4 * p 6) + 24 * (p 0 * q 1 * p 5 * q 6 + q 0 * q 1 * q 5 * p 6 + q 0 * p 1 * p 5 * p 6) + 24 * (p 0 * p 2 * q 3 * q 4 + p 0 * q 2 * p 3 * q 4 + q 0 * p 2 * p 3 * q 4) + 24 * (p 0 * q 2 * p 3 * q 5 + q 0 * q 2 * q 3 * p 5 + q 0 * p 2 * p 3 * p 5) + 24 * (q 0 * p 2 * p 3 * q 6 + q 0 * q 2 * q 3 * p 6 + p 0 * p 2 * q 3 * p 6) + 24 * (p 0 * q 2 * q 4 * q 5 + q 0 * p 2 * q 4 * p 5 + p 0 * q 2 * p 4 * p 5) + 24 * (q 0 * p 2 * q 4 * q 6 + p 0 * q 2 * p 4 * q 6 + p 0 * p 2 * q 4 * p 6) + 24 * (p 0 * q 2 * p 5 * q 6 + q 0 * p 2 * p 5 * q 6 + q 0 * q 2 * p 5 * p 6) + 24 * (p 0 * p 3 * q 4 * q 5 + q 0 * p 3 * p 4 * q 5 + q 0 * p 3 * q 4 * p 5) + 24 * (q 0 * p 3 * q 4 * q 6 + p 0 * q 3 * q 4 * p 6 + q 0 * p 3 * p 4 * p 6) + 24 * (q 0 * p 3 * p 5 * q 6 + q 0 * p 3 * q 5 * p 6 + q 0 * q 3 * p 5 * p 6) + 24 * (q 0 * q 4 * p 5 * q 6 + p 0 * p 4 * p 5 * q 6 + q 0 * p 4 * q 5 * p 6)) := by
  simp only [mD4ReorIntL, d4Specs,
    maskFac4I_0, maskFac4I_1, maskFac4I_2, maskFac4I_3, maskFac4I_4, maskFac4I_5, maskFac4I_6, maskFac4I_7,
    maskFac4I_8, maskFac4I_9, maskFac4I_10, maskFac4I_11, maskFac4I_12, maskFac4I_13, maskFac4I_14, maskFac4I_15,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    ne_eq, eq_self, Fin.reduceEq, not_true_eq_false, not_false_eq_true,
    and_self, and_true, true_and, and_false, false_and, ↓reduceIte, Int.add_zero, Int.zero_add, add_zero, zero_add]
  linarith

set_option maxHeartbeats 1600000 in
lemma d4kReorIntL_eq_straight (S : Int) (p q : Fin 7 → Int) (k : Fin 7) :
    d4kReorIntL S p q k = match k with
      | 0 => (24 * (q 0 * p 1 * q 2 * q 3 + p 0 * q 1 * p 2 * q 3 + p 0 * p 1 * q 2 * p 3) + 24 * (p 0 * p 1 * q 2 * q 4 + p 0 * q 1 * p 2 * q 4 + p 0 * q 1 * q 2 * p 4) + 24 * (p 0 * p 1 * q 2 * q 5 + p 0 * q 1 * q 2 * p 5 + q 0 * p 1 * q 2 * p 5) + 24 * (p 0 * q 1 * q 2 * q 6 + q 0 * p 1 * q 2 * p 6 + p 0 * q 1 * p 2 * p 6) + 24 * (p 0 * q 1 * q 3 * q 4 + p 0 * p 1 * p 3 * q 4 + q 0 * q 1 * p 3 * p 4) + 24 * (q 0 * q 1 * p 3 * q 5 + p 0 * p 1 * p 3 * q 5 + q 0 * p 1 * q 3 * p 5) + 24 * (p 0 * q 1 * q 3 * p 6 + q 0 * p 1 * q 3 * p 6 + q 0 * q 1 * p 3 * p 6) + 24 * (p 0 * p 1 * q 4 * q 5 + q 0 * q 1 * p 4 * q 5 + p 0 * q 1 * p 4 * p 5) + 24 * (p 0 * q 1 * p 4 * q 6 + p 0 * q 1 * q 4 * p 6 + q 0 * q 1 * p 4 * p 6) + 24 * (p 0 * q 1 * p 5 * q 6 + q 0 * q 1 * q 5 * p 6 + q 0 * p 1 * p 5 * p 6) + 24 * (p 0 * p 2 * q 3 * q 4 + p 0 * q 2 * p 3 * q 4 + q 0 * p 2 * p 3 * q 4) + 24 * (p 0 * q 2 * p 3 * q 5 + q 0 * q 2 * q 3 * p 5 + q 0 * p 2 * p 3 * p 5) + 24 * (q 0 * p 2 * p 3 * q 6 + q 0 * q 2 * q 3 * p 6 + p 0 * p 2 * q 3 * p 6) + 24 * (p 0 * q 2 * q 4 * q 5 + q 0 * p 2 * q 4 * p 5 + p 0 * q 2 * p 4 * p 5) + 24 * (q 0 * p 2 * q 4 * q 6 + p 0 * q 2 * p 4 * q 6 + p 0 * p 2 * q 4 * p 6) + 24 * (p 0 * q 2 * p 5 * q 6 + q 0 * p 2 * p 5 * q 6 + q 0 * q 2 * p 5 * p 6) + 24 * (p 0 * p 3 * q 4 * q 5 + q 0 * p 3 * p 4 * q 5 + q 0 * p 3 * q 4 * p 5) + 24 * (q 0 * p 3 * q 4 * q 6 + p 0 * q 3 * q 4 * p 6 + q 0 * p 3 * p 4 * p 6) + 24 * (q 0 * p 3 * p 5 * q 6 + q 0 * p 3 * q 5 * p 6 + q 0 * q 3 * p 5 * p 6) + 24 * (q 0 * q 4 * p 5 * q 6 + p 0 * p 4 * p 5 * q 6 + q 0 * p 4 * q 5 * p 6))
      | 1 => (24 * (q 0 * p 1 * q 2 * q 3 + p 0 * q 1 * p 2 * q 3 + p 0 * p 1 * q 2 * p 3) + 24 * (p 0 * p 1 * q 2 * q 4 + p 0 * q 1 * p 2 * q 4 + p 0 * q 1 * q 2 * p 4) + 24 * (p 0 * p 1 * q 2 * q 5 + p 0 * q 1 * q 2 * p 5 + q 0 * p 1 * q 2 * p 5) + 24 * (p 0 * q 1 * q 2 * q 6 + q 0 * p 1 * q 2 * p 6 + p 0 * q 1 * p 2 * p 6) + 24 * (p 0 * q 1 * q 3 * q 4 + p 0 * p 1 * p 3 * q 4 + q 0 * q 1 * p 3 * p 4) + 24 * (q 0 * q 1 * p 3 * q 5 + p 0 * p 1 * p 3 * q 5 + q 0 * p 1 * q 3 * p 5) + 24 * (p 0 * q 1 * q 3 * p 6 + q 0 * p 1 * q 3 * p 6 + q 0 * q 1 * p 3 * p 6) + 24 * (p 0 * p 1 * q 4 * q 5 + q 0 * q 1 * p 4 * q 5 + p 0 * q 1 * p 4 * p 5) + 24 * (p 0 * q 1 * p 4 * q 6 + p 0 * q 1 * q 4 * p 6 + q 0 * q 1 * p 4 * p 6) + 24 * (p 0 * q 1 * p 5 * q 6 + q 0 * q 1 * q 5 * p 6 + q 0 * p 1 * p 5 * p 6) + 24 * (q 1 * p 2 * q 3 * q 4 + p 1 * q 2 * p 3 * q 4 + p 1 * p 2 * q 3 * p 4) + 24 * (p 1 * p 2 * q 3 * q 5 + p 1 * q 2 * p 3 * q 5 + p 1 * q 2 * q 3 * p 5) + 24 * (p 1 * p 2 * q 3 * q 6 + p 1 * q 2 * q 3 * p 6 + q 1 * p 2 * q 3 * p 6) + 24 * (p 1 * q 2 * q 4 * q 5 + p 1 * p 2 * p 4 * q 5 + q 1 * q 2 * p 4 * p 5) + 24 * (q 1 * q 2 * p 4 * q 6 + p 1 * p 2 * p 4 * q 6 + q 1 * p 2 * q 4 * p 6) + 24 * (p 1 * p 2 * q 5 * q 6 + q 1 * q 2 * p 5 * q 6 + p 1 * q 2 * p 5 * p 6) + 24 * (p 1 * p 3 * q 4 * q 5 + p 1 * q 3 * p 4 * q 5 + q 1 * p 3 * p 4 * q 5) + 24 * (p 1 * q 3 * p 4 * q 6 + q 1 * q 3 * q 4 * p 6 + q 1 * p 3 * p 4 * p 6) + 24 * (p 1 * q 3 * q 5 * q 6 + q 1 * p 3 * q 5 * p 6 + p 1 * q 3 * p 5 * p 6) + 24 * (p 1 * p 4 * q 5 * q 6 + q 1 * p 4 * p 5 * q 6 + q 1 * p 4 * q 5 * p 6)) - 240 * S
      | 2 => (24 * (q 0 * p 1 * q 2 * q 3 + p 0 * q 1 * p 2 * q 3 + p 0 * p 1 * q 2 * p 3) + 24 * (p 0 * p 1 * q 2 * q 4 + p 0 * q 1 * p 2 * q 4 + p 0 * q 1 * q 2 * p 4) + 24 * (p 0 * p 1 * q 2 * q 5 + p 0 * q 1 * q 2 * p 5 + q 0 * p 1 * q 2 * p 5) + 24 * (p 0 * q 1 * q 2 * q 6 + q 0 * p 1 * q 2 * p 6 + p 0 * q 1 * p 2 * p 6) + 24 * (p 0 * p 2 * q 3 * q 4 + p 0 * q 2 * p 3 * q 4 + q 0 * p 2 * p 3 * q 4) + 24 * (p 0 * q 2 * p 3 * q 5 + q 0 * q 2 * q 3 * p 5 + q 0 * p 2 * p 3 * p 5) + 24 * (q 0 * p 2 * p 3 * q 6 + q 0 * q 2 * q 3 * p 6 + p 0 * p 2 * q 3 * p 6) + 24 * (p 0 * q 2 * q 4 * q 5 + q 0 * p 2 * q 4 * p 5 + p 0 * q 2 * p 4 * p 5) + 24 * (q 0 * p 2 * q 4 * q 6 + p 0 * q 2 * p 4 * q 6 + p 0 * p 2 * q 4 * p 6) + 24 * (p 0 * q 2 * p 5 * q 6 + q 0 * p 2 * p 5 * q 6 + q 0 * q 2 * p 5 * p 6) + 24 * (q 1 * p 2 * q 3 * q 4 + p 1 * q 2 * p 3 * q 4 + p 1 * p 2 * q 3 * p 4) + 24 * (p 1 * p 2 * q 3 * q 5 + p 1 * q 2 * p 3 * q 5 + p 1 * q 2 * q 3 * p 5) + 24 * (p 1 * p 2 * q 3 * q 6 + p 1 * q 2 * q 3 * p 6 + q 1 * p 2 * q 3 * p 6) + 24 * (p 1 * q 2 * q 4 * q 5 + p 1 * p 2 * p 4 * q 5 + q 1 * q 2 * p 4 * p 5) + 24 * (q 1 * q 2 * p 4 * q 6 + p 1 * p 2 * p 4 * q 6 + q 1 * p 2 * q 4 * p 6) + 24 * (p 1 * p 2 * q 5 * q 6 + q 1 * q 2 * p 5 * q 6 + p 1 * q 2 * p 5 * p 6) + 24 * (q 2 * p 3 * q 4 * q 5 + p 2 * q 3 * p 4 * q 5 + p 2 * p 3 * q 4 * p 5) + 24 * (p 2 * p 3 * q 4 * q 6 + p 2 * q 3 * p 4 * q 6 + p 2 * q 3 * q 4 * p 6) + 24 * (p 2 * q 3 * q 5 * q 6 + p 2 * p 3 * p 5 * q 6 + q 2 * q 3 * p 5 * p 6) + 24 * (p 2 * p 4 * q 5 * q 6 + p 2 * q 4 * p 5 * q 6 + q 2 * p 4 * p 5 * q 6)) - 240 * S
      | 3 => (24 * (q 0 * p 1 * q 2 * q 3 + p 0 * q 1 * p 2 * q 3 + p 0 * p 1 * q 2 * p 3) + 24 * (p 0 * q 1 * q 3 * q 4 + p 0 * p 1 * p 3 * q 4 + q 0 * q 1 * p 3 * p 4) + 24 * (q 0 * q 1 * p 3 * q 5 + p 0 * p 1 * p 3 * q 5 + q 0 * p 1 * q 3 * p 5) + 24 * (p 0 * q 1 * q 3 * p 6 + q 0 * p 1 * q 3 * p 6 + q 0 * q 1 * p 3 * p 6) + 24 * (p 0 * p 2 * q 3 * q 4 + p 0 * q 2 * p 3 * q 4 + q 0 * p 2 * p 3 * q 4) + 24 * (p 0 * q 2 * p 3 * q 5 + q 0 * q 2 * q 3 * p 5 + q 0 * p 2 * p 3 * p 5) + 24 * (q 0 * p 2 * p 3 * q 6 + q 0 * q 2 * q 3 * p 6 + p 0 * p 2 * q 3 * p 6) + 24 * (p 0 * p 3 * q 4 * q 5 + q 0 * p 3 * p 4 * q 5 + q 0 * p 3 * q 4 * p 5) + 24 * (q 0 * p 3 * q 4 * q 6 + p 0 * q 3 * q 4 * p 6 + q 0 * p 3 * p 4 * p 6) + 24 * (q 0 * p 3 * p 5 * q 6 + q 0 * p 3 * q 5 * p 6 + q 0 * q 3 * p 5 * p 6) + 24 * (q 1 * p 2 * q 3 * q 4 + p 1 * q 2 * p 3 * q 4 + p 1 * p 2 * q 3 * p 4) + 24 * (p 1 * p 2 * q 3 * q 5 + p 1 * q 2 * p 3 * q 5 + p 1 * q 2 * q 3 * p 5) + 24 * (p 1 * p 2 * q 3 * q 6 + p 1 * q 2 * q 3 * p 6 + q 1 * p 2 * q 3 * p 6) + 24 * (p 1 * p 3 * q 4 * q 5 + p 1 * q 3 * p 4 * q 5 + q 1 * p 3 * p 4 * q 5) + 24 * (p 1 * q 3 * p 4 * q 6 + q 1 * q 3 * q 4 * p 6 + q 1 * p 3 * p 4 * p 6) + 24 * (p 1 * q 3 * q 5 * q 6 + q 1 * p 3 * q 5 * p 6 + p 1 * q 3 * p 5 * p 6) + 24 * (q 2 * p 3 * q 4 * q 5 + p 2 * q 3 * p 4 * q 5 + p 2 * p 3 * q 4 * p 5) + 24 * (p 2 * p 3 * q 4 * q 6 + p 2 * q 3 * p 4 * q 6 + p 2 * q 3 * q 4 * p 6) + 24 * (p 2 * q 3 * q 5 * q 6 + p 2 * p 3 * p 5 * q 6 + q 2 * q 3 * p 5 * p 6) + 24 * (q 3 * p 4 * q 5 * q 6 + p 3 * q 4 * p 5 * q 6 + p 3 * p 4 * q 5 * p 6)) - 240 * S
      | 4 => (24 * (p 0 * p 1 * q 2 * q 4 + p 0 * q 1 * p 2 * q 4 + p 0 * q 1 * q 2 * p 4) + 24 * (p 0 * q 1 * q 3 * q 4 + p 0 * p 1 * p 3 * q 4 + q 0 * q 1 * p 3 * p 4) + 24 * (p 0 * p 1 * q 4 * q 5 + q 0 * q 1 * p 4 * q 5 + p 0 * q 1 * p 4 * p 5) + 24 * (p 0 * q 1 * p 4 * q 6 + p 0 * q 1 * q 4 * p 6 + q 0 * q 1 * p 4 * p 6) + 24 * (p 0 * p 2 * q 3 * q 4 + p 0 * q 2 * p 3 * q 4 + q 0 * p 2 * p 3 * q 4) + 24 * (p 0 * q 2 * q 4 * q 5 + q 0 * p 2 * q 4 * p 5 + p 0 * q 2 * p 4 * p 5) + 24 * (q 0 * p 2 * q 4 * q 6 + p 0 * q 2 * p 4 * q 6 + p 0 * p 2 * q 4 * p 6) + 24 * (p 0 * p 3 * q 4 * q 5 + q 0 * p 3 * p 4 * q 5 + q 0 * p 3 * q 4 * p 5) + 24 * (q 0 * p 3 * q 4 * q 6 + p 0 * q 3 * q 4 * p 6 + q 0 * p 3 * p 4 * p 6) + 24 * (q 0 * q 4 * p 5 * q 6 + p 0 * p 4 * p 5 * q 6 + q 0 * p 4 * q 5 * p 6) + 24 * (q 1 * p 2 * q 3 * q 4 + p 1 * q 2 * p 3 * q 4 + p 1 * p 2 * q 3 * p 4) + 24 * (p 1 * q 2 * q 4 * q 5 + p 1 * p 2 * p 4 * q 5 + q 1 * q 2 * p 4 * p 5) + 24 * (q 1 * q 2 * p 4 * q 6 + p 1 * p 2 * p 4 * q 6 + q 1 * p 2 * q 4 * p 6) + 24 * (p 1 * p 3 * q 4 * q 5 + p 1 * q 3 * p 4 * q 5 + q 1 * p 3 * p 4 * q 5) + 24 * (p 1 * q 3 * p 4 * q 6 + q 1 * q 3 * q 4 * p 6 + q 1 * p 3 * p 4 * p 6) + 24 * (p 1 * p 4 * q 5 * q 6 + q 1 * p 4 * p 5 * q 6 + q 1 * p 4 * q 5 * p 6) + 24 * (q 2 * p 3 * q 4 * q 5 + p 2 * q 3 * p 4 * q 5 + p 2 * p 3 * q 4 * p 5) + 24 * (p 2 * p 3 * q 4 * q 6 + p 2 * q 3 * p 4 * q 6 + p 2 * q 3 * q 4 * p 6) + 24 * (p 2 * p 4 * q 5 * q 6 + p 2 * q 4 * p 5 * q 6 + q 2 * p 4 * p 5 * q 6) + 24 * (q 3 * p 4 * q 5 * q 6 + p 3 * q 4 * p 5 * q 6 + p 3 * p 4 * q 5 * p 6)) - 240 * S
      | 5 => (24 * (p 0 * p 1 * q 2 * q 5 + p 0 * q 1 * q 2 * p 5 + q 0 * p 1 * q 2 * p 5) + 24 * (q 0 * q 1 * p 3 * q 5 + p 0 * p 1 * p 3 * q 5 + q 0 * p 1 * q 3 * p 5) + 24 * (p 0 * p 1 * q 4 * q 5 + q 0 * q 1 * p 4 * q 5 + p 0 * q 1 * p 4 * p 5) + 24 * (p 0 * q 1 * p 5 * q 6 + q 0 * q 1 * q 5 * p 6 + q 0 * p 1 * p 5 * p 6) + 24 * (p 0 * q 2 * p 3 * q 5 + q 0 * q 2 * q 3 * p 5 + q 0 * p 2 * p 3 * p 5) + 24 * (p 0 * q 2 * q 4 * q 5 + q 0 * p 2 * q 4 * p 5 + p 0 * q 2 * p 4 * p 5) + 24 * (p 0 * q 2 * p 5 * q 6 + q 0 * p 2 * p 5 * q 6 + q 0 * q 2 * p 5 * p 6) + 24 * (p 0 * p 3 * q 4 * q 5 + q 0 * p 3 * p 4 * q 5 + q 0 * p 3 * q 4 * p 5) + 24 * (q 0 * p 3 * p 5 * q 6 + q 0 * p 3 * q 5 * p 6 + q 0 * q 3 * p 5 * p 6) + 24 * (q 0 * q 4 * p 5 * q 6 + p 0 * p 4 * p 5 * q 6 + q 0 * p 4 * q 5 * p 6) + 24 * (p 1 * p 2 * q 3 * q 5 + p 1 * q 2 * p 3 * q 5 + p 1 * q 2 * q 3 * p 5) + 24 * (p 1 * q 2 * q 4 * q 5 + p 1 * p 2 * p 4 * q 5 + q 1 * q 2 * p 4 * p 5) + 24 * (p 1 * p 2 * q 5 * q 6 + q 1 * q 2 * p 5 * q 6 + p 1 * q 2 * p 5 * p 6) + 24 * (p 1 * p 3 * q 4 * q 5 + p 1 * q 3 * p 4 * q 5 + q 1 * p 3 * p 4 * q 5) + 24 * (p 1 * q 3 * q 5 * q 6 + q 1 * p 3 * q 5 * p 6 + p 1 * q 3 * p 5 * p 6) + 24 * (p 1 * p 4 * q 5 * q 6 + q 1 * p 4 * p 5 * q 6 + q 1 * p 4 * q 5 * p 6) + 24 * (q 2 * p 3 * q 4 * q 5 + p 2 * q 3 * p 4 * q 5 + p 2 * p 3 * q 4 * p 5) + 24 * (p 2 * q 3 * q 5 * q 6 + p 2 * p 3 * p 5 * q 6 + q 2 * q 3 * p 5 * p 6) + 24 * (p 2 * p 4 * q 5 * q 6 + p 2 * q 4 * p 5 * q 6 + q 2 * p 4 * p 5 * q 6) + 24 * (q 3 * p 4 * q 5 * q 6 + p 3 * q 4 * p 5 * q 6 + p 3 * p 4 * q 5 * p 6)) - 240 * S
      | 6 => (24 * (p 0 * q 1 * q 2 * q 6 + q 0 * p 1 * q 2 * p 6 + p 0 * q 1 * p 2 * p 6) + 24 * (p 0 * q 1 * q 3 * p 6 + q 0 * p 1 * q 3 * p 6 + q 0 * q 1 * p 3 * p 6) + 24 * (p 0 * q 1 * p 4 * q 6 + p 0 * q 1 * q 4 * p 6 + q 0 * q 1 * p 4 * p 6) + 24 * (p 0 * q 1 * p 5 * q 6 + q 0 * q 1 * q 5 * p 6 + q 0 * p 1 * p 5 * p 6) + 24 * (q 0 * p 2 * p 3 * q 6 + q 0 * q 2 * q 3 * p 6 + p 0 * p 2 * q 3 * p 6) + 24 * (q 0 * p 2 * q 4 * q 6 + p 0 * q 2 * p 4 * q 6 + p 0 * p 2 * q 4 * p 6) + 24 * (p 0 * q 2 * p 5 * q 6 + q 0 * p 2 * p 5 * q 6 + q 0 * q 2 * p 5 * p 6) + 24 * (q 0 * p 3 * q 4 * q 6 + p 0 * q 3 * q 4 * p 6 + q 0 * p 3 * p 4 * p 6) + 24 * (q 0 * p 3 * p 5 * q 6 + q 0 * p 3 * q 5 * p 6 + q 0 * q 3 * p 5 * p 6) + 24 * (q 0 * q 4 * p 5 * q 6 + p 0 * p 4 * p 5 * q 6 + q 0 * p 4 * q 5 * p 6) + 24 * (p 1 * p 2 * q 3 * q 6 + p 1 * q 2 * q 3 * p 6 + q 1 * p 2 * q 3 * p 6) + 24 * (q 1 * q 2 * p 4 * q 6 + p 1 * p 2 * p 4 * q 6 + q 1 * p 2 * q 4 * p 6) + 24 * (p 1 * p 2 * q 5 * q 6 + q 1 * q 2 * p 5 * q 6 + p 1 * q 2 * p 5 * p 6) + 24 * (p 1 * q 3 * p 4 * q 6 + q 1 * q 3 * q 4 * p 6 + q 1 * p 3 * p 4 * p 6) + 24 * (p 1 * q 3 * q 5 * q 6 + q 1 * p 3 * q 5 * p 6 + p 1 * q 3 * p 5 * p 6) + 24 * (p 1 * p 4 * q 5 * q 6 + q 1 * p 4 * p 5 * q 6 + q 1 * p 4 * q 5 * p 6) + 24 * (p 2 * p 3 * q 4 * q 6 + p 2 * q 3 * p 4 * q 6 + p 2 * q 3 * q 4 * p 6) + 24 * (p 2 * q 3 * q 5 * q 6 + p 2 * p 3 * p 5 * q 6 + q 2 * q 3 * p 5 * p 6) + 24 * (p 2 * p 4 * q 5 * q 6 + p 2 * q 4 * p 5 * q 6 + q 2 * p 4 * p 5 * q 6) + 24 * (q 3 * p 4 * q 5 * q 6 + p 3 * q 4 * p 5 * q 6 + p 3 * p 4 * q 5 * p 6)) - 240 * S := by
  rcases fin7_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [d4kReorIntL, d4Specs,
      maskFac4I_0, maskFac4I_1, maskFac4I_2, maskFac4I_3, maskFac4I_4, maskFac4I_5, maskFac4I_6, maskFac4I_7,
      maskFac4I_8, maskFac4I_9, maskFac4I_10, maskFac4I_11, maskFac4I_12, maskFac4I_13, maskFac4I_14, maskFac4I_15,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ne_eq, eq_self, Fin.reduceEq, not_true_eq_false, not_false_eq_true,
      or_self, or_true, true_or, or_false, false_or, and_self, and_true, true_and, and_false, false_and,
      ↓reduceIte, Int.add_zero, Int.zero_add, add_zero, zero_add]
    try linarith

lemma arIntL_eq_straight (p q pq : Fin 7 → Int) (r : Fin 7) :
    arIntL p q pq r = match r with
      | 0 => 48 * pq 0 * q 1 * q 3 + 48 * pq 0 * p 1 * p 3 + 48 * pq 0 * q 1 * q 5 + 48 * pq 0 * p 1 * p 5 + 48 * pq 0 * q 2 * q 3 + 48 * pq 0 * p 2 * p 3 + 48 * pq 0 * q 2 * q 6 + 48 * pq 0 * p 2 * p 6 + 48 * pq 0 * q 4 * q 5 + 48 * pq 0 * p 4 * p 5 + 48 * pq 0 * q 4 * q 6 + 48 * pq 0 * p 4 * p 6
      | 1 => 48 * pq 1 * q 0 * q 3 + 48 * pq 1 * p 0 * p 3 + 48 * pq 1 * q 0 * q 5 + 48 * pq 1 * p 0 * p 5 + 48 * pq 1 * q 2 * q 4 + 48 * pq 1 * p 2 * p 4 + 48 * pq 1 * q 2 * q 6 + 48 * pq 1 * p 2 * p 6 + 48 * pq 1 * q 3 * q 4 + 48 * pq 1 * p 3 * p 4 + 48 * pq 1 * q 5 * q 6 + 48 * pq 1 * p 5 * p 6
      | 2 => 48 * pq 2 * q 0 * q 3 + 48 * pq 2 * p 0 * p 3 + 48 * pq 2 * q 0 * q 6 + 48 * pq 2 * p 0 * p 6 + 48 * pq 2 * q 1 * q 4 + 48 * pq 2 * p 1 * p 4 + 48 * pq 2 * q 1 * q 6 + 48 * pq 2 * p 1 * p 6 + 48 * pq 2 * q 3 * q 5 + 48 * pq 2 * p 3 * p 5 + 48 * pq 2 * q 4 * q 5 + 48 * pq 2 * p 4 * p 5
      | 3 => 48 * pq 3 * q 0 * q 1 + 48 * pq 3 * p 0 * p 1 + 48 * pq 3 * q 0 * q 2 + 48 * pq 3 * p 0 * p 2 + 48 * pq 3 * q 1 * q 4 + 48 * pq 3 * p 1 * p 4 + 48 * pq 3 * q 2 * q 5 + 48 * pq 3 * p 2 * p 5 + 48 * pq 3 * q 4 * q 6 + 48 * pq 3 * p 4 * p 6 + 48 * pq 3 * q 5 * q 6 + 48 * pq 3 * p 5 * p 6
      | 4 => 48 * pq 4 * q 0 * q 5 + 48 * pq 4 * p 0 * p 5 + 48 * pq 4 * q 0 * q 6 + 48 * pq 4 * p 0 * p 6 + 48 * pq 4 * q 1 * q 2 + 48 * pq 4 * p 1 * p 2 + 48 * pq 4 * q 1 * q 3 + 48 * pq 4 * p 1 * p 3 + 48 * pq 4 * q 2 * q 5 + 48 * pq 4 * p 2 * p 5 + 48 * pq 4 * q 3 * q 6 + 48 * pq 4 * p 3 * p 6
      | 5 => 48 * pq 5 * q 0 * q 1 + 48 * pq 5 * p 0 * p 1 + 48 * pq 5 * q 0 * q 4 + 48 * pq 5 * p 0 * p 4 + 48 * pq 5 * q 1 * q 6 + 48 * pq 5 * p 1 * p 6 + 48 * pq 5 * q 2 * q 3 + 48 * pq 5 * p 2 * p 3 + 48 * pq 5 * q 2 * q 4 + 48 * pq 5 * p 2 * p 4 + 48 * pq 5 * q 3 * q 6 + 48 * pq 5 * p 3 * p 6
      | 6 => 48 * pq 6 * q 0 * q 2 + 48 * pq 6 * p 0 * p 2 + 48 * pq 6 * q 0 * q 4 + 48 * pq 6 * p 0 * p 4 + 48 * pq 6 * q 1 * q 2 + 48 * pq 6 * p 1 * p 2 + 48 * pq 6 * q 1 * q 5 + 48 * pq 6 * p 1 * p 5 + 48 * pq 6 * q 3 * q 4 + 48 * pq 6 * p 3 * p 4 + 48 * pq 6 * q 3 * q 5 + 48 * pq 6 * p 3 * p 5 := by
  rcases fin7_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [arIntL, t211ASpecs, bitFacI_true, bitFacI_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, eq_self, Fin.reduceEq, ↓reduceIte, Int.add_zero, Int.zero_add, add_zero, zero_add]
    try linarith

lemma brIntL_eq_straight (p q pq : Fin 7 → Int) (r : Fin 7) :
    brIntL p q pq r = match r with
      | 0 => 48 * pq 0 * q 1 * p 3 + 48 * pq 0 * q 1 * p 5 + 48 * pq 0 * q 2 * p 3 + 48 * pq 0 * q 2 * p 6 + 48 * pq 0 * q 4 * p 5 + 48 * pq 0 * q 4 * p 6
      | 1 => 48 * pq 1 * p 0 * q 3 + 48 * pq 1 * p 0 * q 5 + 48 * pq 1 * q 2 * p 4 + 48 * pq 1 * q 2 * p 6 + 48 * pq 1 * q 3 * p 4 + 48 * pq 1 * q 5 * p 6
      | 2 => 48 * pq 2 * p 0 * q 3 + 48 * pq 2 * p 0 * q 6 + 48 * pq 2 * p 1 * q 4 + 48 * pq 2 * p 1 * q 6 + 48 * pq 2 * q 3 * p 5 + 48 * pq 2 * q 4 * p 5
      | 3 => 48 * pq 3 * q 0 * p 1 + 48 * pq 3 * q 0 * p 2 + 48 * pq 3 * p 1 * q 4 + 48 * pq 3 * p 2 * q 5 + 48 * pq 3 * q 4 * p 6 + 48 * pq 3 * q 5 * p 6
      | 4 => 48 * pq 4 * p 0 * q 5 + 48 * pq 4 * p 0 * q 6 + 48 * pq 4 * q 1 * p 2 + 48 * pq 4 * q 1 * p 3 + 48 * pq 4 * p 2 * q 5 + 48 * pq 4 * p 3 * q 6
      | 5 => 48 * pq 5 * q 0 * p 1 + 48 * pq 5 * q 0 * p 4 + 48 * pq 5 * p 1 * q 6 + 48 * pq 5 * q 2 * p 3 + 48 * pq 5 * q 2 * p 4 + 48 * pq 5 * p 3 * q 6
      | 6 => 48 * pq 6 * q 0 * p 2 + 48 * pq 6 * q 0 * p 4 + 48 * pq 6 * q 1 * p 2 + 48 * pq 6 * q 1 * p 5 + 48 * pq 6 * q 3 * p 4 + 48 * pq 6 * q 3 * p 5 := by
  rcases fin7_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [brIntL, t211BSpecs, bitFacI_true, bitFacI_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, eq_self, Fin.reduceEq, ↓reduceIte, Int.add_zero, Int.zero_add, add_zero, zero_add]
    try linarith

lemma crIntL_eq_straight (p q p2q pq2 : Fin 7 → Int) (r : Fin 7) :
    crIntL p q p2q pq2 r = match r with
      | 0 => 96 * p2q 0 * q 1 + 96 * p2q 0 * q 2 + 96 * pq2 0 * p 3 + 96 * p2q 0 * q 4 + 96 * pq2 0 * p 5 + 96 * pq2 0 * p 6
      | 1 => 96 * pq2 1 * p 0 + 96 * p2q 1 * q 2 + 96 * p2q 1 * q 3 + 96 * pq2 1 * p 4 + 96 * p2q 1 * q 5 + 96 * pq2 1 * p 6
      | 2 => 96 * pq2 2 * p 0 + 96 * pq2 2 * p 1 + 96 * p2q 2 * q 3 + 96 * p2q 2 * q 4 + 96 * pq2 2 * p 5 + 96 * p2q 2 * q 6
      | 3 => 96 * p2q 3 * q 0 + 96 * pq2 3 * p 1 + 96 * pq2 3 * p 2 + 96 * p2q 3 * q 4 + 96 * p2q 3 * q 5 + 96 * pq2 3 * p 6
      | 4 => 96 * pq2 4 * p 0 + 96 * p2q 4 * q 1 + 96 * pq2 4 * p 2 + 96 * pq2 4 * p 3 + 96 * p2q 4 * q 5 + 96 * p2q 4 * q 6
      | 5 => 96 * p2q 5 * q 0 + 96 * pq2 5 * p 1 + 96 * p2q 5 * q 2 + 96 * pq2 5 * p 3 + 96 * pq2 5 * p 4 + 96 * p2q 5 * q 6
      | 6 => 96 * p2q 6 * q 0 + 96 * p2q 6 * q 1 + 96 * pq2 6 * p 2 + 96 * p2q 6 * q 3 + 96 * pq2 6 * p 4 + 96 * pq2 6 * p 5 := by
  fin_cases r <;> (simp [crIntL, Fin.sum_univ_seven, p7_adj_table]; ring)

set_option maxHeartbeats 1600000 in
lemma arkIntL_eq_straight (p q pq : Fin 7 → Int) (k r : Fin 7) :
    arkIntL p q pq k r = match k, r with
      | 0, 0 => 2 * (48 * pq 0 * q 1 * q 3) + 2 * (48 * pq 0 * p 1 * p 3) + 2 * (48 * pq 0 * q 1 * q 5) + 2 * (48 * pq 0 * p 1 * p 5) + 2 * (48 * pq 0 * q 2 * q 3) + 2 * (48 * pq 0 * p 2 * p 3) + 2 * (48 * pq 0 * q 2 * q 6) + 2 * (48 * pq 0 * p 2 * p 6) + 2 * (48 * pq 0 * q 4 * q 5) + 2 * (48 * pq 0 * p 4 * p 5) + 2 * (48 * pq 0 * q 4 * q 6) + 2 * (48 * pq 0 * p 4 * p 6)
      | 0, 1 => 48 * pq 1 * q 0 * q 3 + 48 * pq 1 * p 0 * p 3 + 48 * pq 1 * q 0 * q 5 + 48 * pq 1 * p 0 * p 5
      | 0, 2 => 48 * pq 2 * q 0 * q 3 + 48 * pq 2 * p 0 * p 3 + 48 * pq 2 * q 0 * q 6 + 48 * pq 2 * p 0 * p 6
      | 0, 3 => 48 * pq 3 * q 0 * q 1 + 48 * pq 3 * p 0 * p 1 + 48 * pq 3 * q 0 * q 2 + 48 * pq 3 * p 0 * p 2
      | 0, 4 => 48 * pq 4 * q 0 * q 5 + 48 * pq 4 * p 0 * p 5 + 48 * pq 4 * q 0 * q 6 + 48 * pq 4 * p 0 * p 6
      | 0, 5 => 48 * pq 5 * q 0 * q 1 + 48 * pq 5 * p 0 * p 1 + 48 * pq 5 * q 0 * q 4 + 48 * pq 5 * p 0 * p 4
      | 0, 6 => 48 * pq 6 * q 0 * q 2 + 48 * pq 6 * p 0 * p 2 + 48 * pq 6 * q 0 * q 4 + 48 * pq 6 * p 0 * p 4
      | 1, 0 => 48 * pq 0 * q 1 * q 3 + 48 * pq 0 * p 1 * p 3 + 48 * pq 0 * q 1 * q 5 + 48 * pq 0 * p 1 * p 5
      | 1, 1 => 2 * (48 * pq 1 * q 0 * q 3) + 2 * (48 * pq 1 * p 0 * p 3) + 2 * (48 * pq 1 * q 0 * q 5) + 2 * (48 * pq 1 * p 0 * p 5) + 2 * (48 * pq 1 * q 2 * q 4) + 2 * (48 * pq 1 * p 2 * p 4) + 2 * (48 * pq 1 * q 2 * q 6) + 2 * (48 * pq 1 * p 2 * p 6) + 2 * (48 * pq 1 * q 3 * q 4) + 2 * (48 * pq 1 * p 3 * p 4) + 2 * (48 * pq 1 * q 5 * q 6) + 2 * (48 * pq 1 * p 5 * p 6)
      | 1, 2 => 48 * pq 2 * q 1 * q 4 + 48 * pq 2 * p 1 * p 4 + 48 * pq 2 * q 1 * q 6 + 48 * pq 2 * p 1 * p 6
      | 1, 3 => 48 * pq 3 * q 0 * q 1 + 48 * pq 3 * p 0 * p 1 + 48 * pq 3 * q 1 * q 4 + 48 * pq 3 * p 1 * p 4
      | 1, 4 => 48 * pq 4 * q 1 * q 2 + 48 * pq 4 * p 1 * p 2 + 48 * pq 4 * q 1 * q 3 + 48 * pq 4 * p 1 * p 3
      | 1, 5 => 48 * pq 5 * q 0 * q 1 + 48 * pq 5 * p 0 * p 1 + 48 * pq 5 * q 1 * q 6 + 48 * pq 5 * p 1 * p 6
      | 1, 6 => 48 * pq 6 * q 1 * q 2 + 48 * pq 6 * p 1 * p 2 + 48 * pq 6 * q 1 * q 5 + 48 * pq 6 * p 1 * p 5
      | 2, 0 => 48 * pq 0 * q 2 * q 3 + 48 * pq 0 * p 2 * p 3 + 48 * pq 0 * q 2 * q 6 + 48 * pq 0 * p 2 * p 6
      | 2, 1 => 48 * pq 1 * q 2 * q 4 + 48 * pq 1 * p 2 * p 4 + 48 * pq 1 * q 2 * q 6 + 48 * pq 1 * p 2 * p 6
      | 2, 2 => 2 * (48 * pq 2 * q 0 * q 3) + 2 * (48 * pq 2 * p 0 * p 3) + 2 * (48 * pq 2 * q 0 * q 6) + 2 * (48 * pq 2 * p 0 * p 6) + 2 * (48 * pq 2 * q 1 * q 4) + 2 * (48 * pq 2 * p 1 * p 4) + 2 * (48 * pq 2 * q 1 * q 6) + 2 * (48 * pq 2 * p 1 * p 6) + 2 * (48 * pq 2 * q 3 * q 5) + 2 * (48 * pq 2 * p 3 * p 5) + 2 * (48 * pq 2 * q 4 * q 5) + 2 * (48 * pq 2 * p 4 * p 5)
      | 2, 3 => 48 * pq 3 * q 0 * q 2 + 48 * pq 3 * p 0 * p 2 + 48 * pq 3 * q 2 * q 5 + 48 * pq 3 * p 2 * p 5
      | 2, 4 => 48 * pq 4 * q 1 * q 2 + 48 * pq 4 * p 1 * p 2 + 48 * pq 4 * q 2 * q 5 + 48 * pq 4 * p 2 * p 5
      | 2, 5 => 48 * pq 5 * q 2 * q 3 + 48 * pq 5 * p 2 * p 3 + 48 * pq 5 * q 2 * q 4 + 48 * pq 5 * p 2 * p 4
      | 2, 6 => 48 * pq 6 * q 0 * q 2 + 48 * pq 6 * p 0 * p 2 + 48 * pq 6 * q 1 * q 2 + 48 * pq 6 * p 1 * p 2
      | 3, 0 => 48 * pq 0 * q 1 * q 3 + 48 * pq 0 * p 1 * p 3 + 48 * pq 0 * q 2 * q 3 + 48 * pq 0 * p 2 * p 3
      | 3, 1 => 48 * pq 1 * q 0 * q 3 + 48 * pq 1 * p 0 * p 3 + 48 * pq 1 * q 3 * q 4 + 48 * pq 1 * p 3 * p 4
      | 3, 2 => 48 * pq 2 * q 0 * q 3 + 48 * pq 2 * p 0 * p 3 + 48 * pq 2 * q 3 * q 5 + 48 * pq 2 * p 3 * p 5
      | 3, 3 => 2 * (48 * pq 3 * q 0 * q 1) + 2 * (48 * pq 3 * p 0 * p 1) + 2 * (48 * pq 3 * q 0 * q 2) + 2 * (48 * pq 3 * p 0 * p 2) + 2 * (48 * pq 3 * q 1 * q 4) + 2 * (48 * pq 3 * p 1 * p 4) + 2 * (48 * pq 3 * q 2 * q 5) + 2 * (48 * pq 3 * p 2 * p 5) + 2 * (48 * pq 3 * q 4 * q 6) + 2 * (48 * pq 3 * p 4 * p 6) + 2 * (48 * pq 3 * q 5 * q 6) + 2 * (48 * pq 3 * p 5 * p 6)
      | 3, 4 => 48 * pq 4 * q 1 * q 3 + 48 * pq 4 * p 1 * p 3 + 48 * pq 4 * q 3 * q 6 + 48 * pq 4 * p 3 * p 6
      | 3, 5 => 48 * pq 5 * q 2 * q 3 + 48 * pq 5 * p 2 * p 3 + 48 * pq 5 * q 3 * q 6 + 48 * pq 5 * p 3 * p 6
      | 3, 6 => 48 * pq 6 * q 3 * q 4 + 48 * pq 6 * p 3 * p 4 + 48 * pq 6 * q 3 * q 5 + 48 * pq 6 * p 3 * p 5
      | 4, 0 => 48 * pq 0 * q 4 * q 5 + 48 * pq 0 * p 4 * p 5 + 48 * pq 0 * q 4 * q 6 + 48 * pq 0 * p 4 * p 6
      | 4, 1 => 48 * pq 1 * q 2 * q 4 + 48 * pq 1 * p 2 * p 4 + 48 * pq 1 * q 3 * q 4 + 48 * pq 1 * p 3 * p 4
      | 4, 2 => 48 * pq 2 * q 1 * q 4 + 48 * pq 2 * p 1 * p 4 + 48 * pq 2 * q 4 * q 5 + 48 * pq 2 * p 4 * p 5
      | 4, 3 => 48 * pq 3 * q 1 * q 4 + 48 * pq 3 * p 1 * p 4 + 48 * pq 3 * q 4 * q 6 + 48 * pq 3 * p 4 * p 6
      | 4, 4 => 2 * (48 * pq 4 * q 0 * q 5) + 2 * (48 * pq 4 * p 0 * p 5) + 2 * (48 * pq 4 * q 0 * q 6) + 2 * (48 * pq 4 * p 0 * p 6) + 2 * (48 * pq 4 * q 1 * q 2) + 2 * (48 * pq 4 * p 1 * p 2) + 2 * (48 * pq 4 * q 1 * q 3) + 2 * (48 * pq 4 * p 1 * p 3) + 2 * (48 * pq 4 * q 2 * q 5) + 2 * (48 * pq 4 * p 2 * p 5) + 2 * (48 * pq 4 * q 3 * q 6) + 2 * (48 * pq 4 * p 3 * p 6)
      | 4, 5 => 48 * pq 5 * q 0 * q 4 + 48 * pq 5 * p 0 * p 4 + 48 * pq 5 * q 2 * q 4 + 48 * pq 5 * p 2 * p 4
      | 4, 6 => 48 * pq 6 * q 0 * q 4 + 48 * pq 6 * p 0 * p 4 + 48 * pq 6 * q 3 * q 4 + 48 * pq 6 * p 3 * p 4
      | 5, 0 => 48 * pq 0 * q 1 * q 5 + 48 * pq 0 * p 1 * p 5 + 48 * pq 0 * q 4 * q 5 + 48 * pq 0 * p 4 * p 5
      | 5, 1 => 48 * pq 1 * q 0 * q 5 + 48 * pq 1 * p 0 * p 5 + 48 * pq 1 * q 5 * q 6 + 48 * pq 1 * p 5 * p 6
      | 5, 2 => 48 * pq 2 * q 3 * q 5 + 48 * pq 2 * p 3 * p 5 + 48 * pq 2 * q 4 * q 5 + 48 * pq 2 * p 4 * p 5
      | 5, 3 => 48 * pq 3 * q 2 * q 5 + 48 * pq 3 * p 2 * p 5 + 48 * pq 3 * q 5 * q 6 + 48 * pq 3 * p 5 * p 6
      | 5, 4 => 48 * pq 4 * q 0 * q 5 + 48 * pq 4 * p 0 * p 5 + 48 * pq 4 * q 2 * q 5 + 48 * pq 4 * p 2 * p 5
      | 5, 5 => 2 * (48 * pq 5 * q 0 * q 1) + 2 * (48 * pq 5 * p 0 * p 1) + 2 * (48 * pq 5 * q 0 * q 4) + 2 * (48 * pq 5 * p 0 * p 4) + 2 * (48 * pq 5 * q 1 * q 6) + 2 * (48 * pq 5 * p 1 * p 6) + 2 * (48 * pq 5 * q 2 * q 3) + 2 * (48 * pq 5 * p 2 * p 3) + 2 * (48 * pq 5 * q 2 * q 4) + 2 * (48 * pq 5 * p 2 * p 4) + 2 * (48 * pq 5 * q 3 * q 6) + 2 * (48 * pq 5 * p 3 * p 6)
      | 5, 6 => 48 * pq 6 * q 1 * q 5 + 48 * pq 6 * p 1 * p 5 + 48 * pq 6 * q 3 * q 5 + 48 * pq 6 * p 3 * p 5
      | 6, 0 => 48 * pq 0 * q 2 * q 6 + 48 * pq 0 * p 2 * p 6 + 48 * pq 0 * q 4 * q 6 + 48 * pq 0 * p 4 * p 6
      | 6, 1 => 48 * pq 1 * q 2 * q 6 + 48 * pq 1 * p 2 * p 6 + 48 * pq 1 * q 5 * q 6 + 48 * pq 1 * p 5 * p 6
      | 6, 2 => 48 * pq 2 * q 0 * q 6 + 48 * pq 2 * p 0 * p 6 + 48 * pq 2 * q 1 * q 6 + 48 * pq 2 * p 1 * p 6
      | 6, 3 => 48 * pq 3 * q 4 * q 6 + 48 * pq 3 * p 4 * p 6 + 48 * pq 3 * q 5 * q 6 + 48 * pq 3 * p 5 * p 6
      | 6, 4 => 48 * pq 4 * q 0 * q 6 + 48 * pq 4 * p 0 * p 6 + 48 * pq 4 * q 3 * q 6 + 48 * pq 4 * p 3 * p 6
      | 6, 5 => 48 * pq 5 * q 1 * q 6 + 48 * pq 5 * p 1 * p 6 + 48 * pq 5 * q 3 * q 6 + 48 * pq 5 * p 3 * p 6
      | 6, 6 => 2 * (48 * pq 6 * q 0 * q 2) + 2 * (48 * pq 6 * p 0 * p 2) + 2 * (48 * pq 6 * q 0 * q 4) + 2 * (48 * pq 6 * p 0 * p 4) + 2 * (48 * pq 6 * q 1 * q 2) + 2 * (48 * pq 6 * p 1 * p 2) + 2 * (48 * pq 6 * q 1 * q 5) + 2 * (48 * pq 6 * p 1 * p 5) + 2 * (48 * pq 6 * q 3 * q 4) + 2 * (48 * pq 6 * p 3 * p 4) + 2 * (48 * pq 6 * q 3 * q 5) + 2 * (48 * pq 6 * p 3 * p 5) := by
  rcases fin7_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases fin7_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [arkIntL, t211ASpecs, bitFacI_true, bitFacI_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, eq_self, Fin.reduceEq, ↓reduceIte, Int.zero_mul, Int.one_mul, zero_mul, one_mul, Int.add_zero, Int.zero_add, add_zero, zero_add]
    try linarith

set_option maxHeartbeats 1600000 in
lemma brkIntL_eq_straight (p q pq : Fin 7 → Int) (k r : Fin 7) :
    brkIntL p q pq k r = match k, r with
      | 0, 0 => 2 * (48 * pq 0 * q 1 * p 3) + 2 * (48 * pq 0 * q 1 * p 5) + 2 * (48 * pq 0 * q 2 * p 3) + 2 * (48 * pq 0 * q 2 * p 6) + 2 * (48 * pq 0 * q 4 * p 5) + 2 * (48 * pq 0 * q 4 * p 6)
      | 0, 1 => 48 * pq 1 * p 0 * q 3 + 48 * pq 1 * p 0 * q 5
      | 0, 2 => 48 * pq 2 * p 0 * q 3 + 48 * pq 2 * p 0 * q 6
      | 0, 3 => 48 * pq 3 * q 0 * p 1 + 48 * pq 3 * q 0 * p 2
      | 0, 4 => 48 * pq 4 * p 0 * q 5 + 48 * pq 4 * p 0 * q 6
      | 0, 5 => 48 * pq 5 * q 0 * p 1 + 48 * pq 5 * q 0 * p 4
      | 0, 6 => 48 * pq 6 * q 0 * p 2 + 48 * pq 6 * q 0 * p 4
      | 1, 0 => 48 * pq 0 * q 1 * p 3 + 48 * pq 0 * q 1 * p 5
      | 1, 1 => 2 * (48 * pq 1 * p 0 * q 3) + 2 * (48 * pq 1 * p 0 * q 5) + 2 * (48 * pq 1 * q 2 * p 4) + 2 * (48 * pq 1 * q 2 * p 6) + 2 * (48 * pq 1 * q 3 * p 4) + 2 * (48 * pq 1 * q 5 * p 6)
      | 1, 2 => 48 * pq 2 * p 1 * q 4 + 48 * pq 2 * p 1 * q 6
      | 1, 3 => 48 * pq 3 * q 0 * p 1 + 48 * pq 3 * p 1 * q 4
      | 1, 4 => 48 * pq 4 * q 1 * p 2 + 48 * pq 4 * q 1 * p 3
      | 1, 5 => 48 * pq 5 * q 0 * p 1 + 48 * pq 5 * p 1 * q 6
      | 1, 6 => 48 * pq 6 * q 1 * p 2 + 48 * pq 6 * q 1 * p 5
      | 2, 0 => 48 * pq 0 * q 2 * p 3 + 48 * pq 0 * q 2 * p 6
      | 2, 1 => 48 * pq 1 * q 2 * p 4 + 48 * pq 1 * q 2 * p 6
      | 2, 2 => 2 * (48 * pq 2 * p 0 * q 3) + 2 * (48 * pq 2 * p 0 * q 6) + 2 * (48 * pq 2 * p 1 * q 4) + 2 * (48 * pq 2 * p 1 * q 6) + 2 * (48 * pq 2 * q 3 * p 5) + 2 * (48 * pq 2 * q 4 * p 5)
      | 2, 3 => 48 * pq 3 * q 0 * p 2 + 48 * pq 3 * p 2 * q 5
      | 2, 4 => 48 * pq 4 * q 1 * p 2 + 48 * pq 4 * p 2 * q 5
      | 2, 5 => 48 * pq 5 * q 2 * p 3 + 48 * pq 5 * q 2 * p 4
      | 2, 6 => 48 * pq 6 * q 0 * p 2 + 48 * pq 6 * q 1 * p 2
      | 3, 0 => 48 * pq 0 * q 1 * p 3 + 48 * pq 0 * q 2 * p 3
      | 3, 1 => 48 * pq 1 * p 0 * q 3 + 48 * pq 1 * q 3 * p 4
      | 3, 2 => 48 * pq 2 * p 0 * q 3 + 48 * pq 2 * q 3 * p 5
      | 3, 3 => 2 * (48 * pq 3 * q 0 * p 1) + 2 * (48 * pq 3 * q 0 * p 2) + 2 * (48 * pq 3 * p 1 * q 4) + 2 * (48 * pq 3 * p 2 * q 5) + 2 * (48 * pq 3 * q 4 * p 6) + 2 * (48 * pq 3 * q 5 * p 6)
      | 3, 4 => 48 * pq 4 * q 1 * p 3 + 48 * pq 4 * p 3 * q 6
      | 3, 5 => 48 * pq 5 * q 2 * p 3 + 48 * pq 5 * p 3 * q 6
      | 3, 6 => 48 * pq 6 * q 3 * p 4 + 48 * pq 6 * q 3 * p 5
      | 4, 0 => 48 * pq 0 * q 4 * p 5 + 48 * pq 0 * q 4 * p 6
      | 4, 1 => 48 * pq 1 * q 2 * p 4 + 48 * pq 1 * q 3 * p 4
      | 4, 2 => 48 * pq 2 * p 1 * q 4 + 48 * pq 2 * q 4 * p 5
      | 4, 3 => 48 * pq 3 * p 1 * q 4 + 48 * pq 3 * q 4 * p 6
      | 4, 4 => 2 * (48 * pq 4 * p 0 * q 5) + 2 * (48 * pq 4 * p 0 * q 6) + 2 * (48 * pq 4 * q 1 * p 2) + 2 * (48 * pq 4 * q 1 * p 3) + 2 * (48 * pq 4 * p 2 * q 5) + 2 * (48 * pq 4 * p 3 * q 6)
      | 4, 5 => 48 * pq 5 * q 0 * p 4 + 48 * pq 5 * q 2 * p 4
      | 4, 6 => 48 * pq 6 * q 0 * p 4 + 48 * pq 6 * q 3 * p 4
      | 5, 0 => 48 * pq 0 * q 1 * p 5 + 48 * pq 0 * q 4 * p 5
      | 5, 1 => 48 * pq 1 * p 0 * q 5 + 48 * pq 1 * q 5 * p 6
      | 5, 2 => 48 * pq 2 * q 3 * p 5 + 48 * pq 2 * q 4 * p 5
      | 5, 3 => 48 * pq 3 * p 2 * q 5 + 48 * pq 3 * q 5 * p 6
      | 5, 4 => 48 * pq 4 * p 0 * q 5 + 48 * pq 4 * p 2 * q 5
      | 5, 5 => 2 * (48 * pq 5 * q 0 * p 1) + 2 * (48 * pq 5 * q 0 * p 4) + 2 * (48 * pq 5 * p 1 * q 6) + 2 * (48 * pq 5 * q 2 * p 3) + 2 * (48 * pq 5 * q 2 * p 4) + 2 * (48 * pq 5 * p 3 * q 6)
      | 5, 6 => 48 * pq 6 * q 1 * p 5 + 48 * pq 6 * q 3 * p 5
      | 6, 0 => 48 * pq 0 * q 2 * p 6 + 48 * pq 0 * q 4 * p 6
      | 6, 1 => 48 * pq 1 * q 2 * p 6 + 48 * pq 1 * q 5 * p 6
      | 6, 2 => 48 * pq 2 * p 0 * q 6 + 48 * pq 2 * p 1 * q 6
      | 6, 3 => 48 * pq 3 * q 4 * p 6 + 48 * pq 3 * q 5 * p 6
      | 6, 4 => 48 * pq 4 * p 0 * q 6 + 48 * pq 4 * p 3 * q 6
      | 6, 5 => 48 * pq 5 * p 1 * q 6 + 48 * pq 5 * p 3 * q 6
      | 6, 6 => 2 * (48 * pq 6 * q 0 * p 2) + 2 * (48 * pq 6 * q 0 * p 4) + 2 * (48 * pq 6 * q 1 * p 2) + 2 * (48 * pq 6 * q 1 * p 5) + 2 * (48 * pq 6 * q 3 * p 4) + 2 * (48 * pq 6 * q 3 * p 5) := by
  rcases fin7_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases fin7_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [brkIntL, t211BSpecs, bitFacI_true, bitFacI_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, eq_self, Fin.reduceEq, ↓reduceIte, Int.zero_mul, Int.one_mul, zero_mul, one_mul, Int.add_zero, Int.zero_add, add_zero, zero_add]
    try linarith

set_option maxHeartbeats 1600000 in
lemma crkIntL_eq_straight (p q p2q pq2 : Fin 7 → Int) (k r : Fin 7) :
    crkIntL p q p2q pq2 k r = match k, r with
      | 0, 0 => 3 * (96 * p2q 0 * q 1) + 3 * (96 * p2q 0 * q 2) + 3 * (96 * pq2 0 * p 3) + 3 * (96 * p2q 0 * q 4) + 3 * (96 * pq2 0 * p 5) + 3 * (96 * pq2 0 * p 6)
      | 0, 1 => 96 * pq2 1 * p 0
      | 0, 2 => 96 * pq2 2 * p 0
      | 0, 3 => 96 * p2q 3 * q 0
      | 0, 4 => 96 * pq2 4 * p 0
      | 0, 5 => 96 * p2q 5 * q 0
      | 0, 6 => 96 * p2q 6 * q 0
      | 1, 0 => 96 * p2q 0 * q 1
      | 1, 1 => 3 * (96 * pq2 1 * p 0) + 3 * (96 * p2q 1 * q 2) + 3 * (96 * p2q 1 * q 3) + 3 * (96 * pq2 1 * p 4) + 3 * (96 * p2q 1 * q 5) + 3 * (96 * pq2 1 * p 6)
      | 1, 2 => 96 * pq2 2 * p 1
      | 1, 3 => 96 * pq2 3 * p 1
      | 1, 4 => 96 * p2q 4 * q 1
      | 1, 5 => 96 * pq2 5 * p 1
      | 1, 6 => 96 * p2q 6 * q 1
      | 2, 0 => 96 * p2q 0 * q 2
      | 2, 1 => 96 * p2q 1 * q 2
      | 2, 2 => 3 * (96 * pq2 2 * p 0) + 3 * (96 * pq2 2 * p 1) + 3 * (96 * p2q 2 * q 3) + 3 * (96 * p2q 2 * q 4) + 3 * (96 * pq2 2 * p 5) + 3 * (96 * p2q 2 * q 6)
      | 2, 3 => 96 * pq2 3 * p 2
      | 2, 4 => 96 * pq2 4 * p 2
      | 2, 5 => 96 * p2q 5 * q 2
      | 2, 6 => 96 * pq2 6 * p 2
      | 3, 0 => 96 * pq2 0 * p 3
      | 3, 1 => 96 * p2q 1 * q 3
      | 3, 2 => 96 * p2q 2 * q 3
      | 3, 3 => 3 * (96 * p2q 3 * q 0) + 3 * (96 * pq2 3 * p 1) + 3 * (96 * pq2 3 * p 2) + 3 * (96 * p2q 3 * q 4) + 3 * (96 * p2q 3 * q 5) + 3 * (96 * pq2 3 * p 6)
      | 3, 4 => 96 * pq2 4 * p 3
      | 3, 5 => 96 * pq2 5 * p 3
      | 3, 6 => 96 * p2q 6 * q 3
      | 4, 0 => 96 * p2q 0 * q 4
      | 4, 1 => 96 * pq2 1 * p 4
      | 4, 2 => 96 * p2q 2 * q 4
      | 4, 3 => 96 * p2q 3 * q 4
      | 4, 4 => 3 * (96 * pq2 4 * p 0) + 3 * (96 * p2q 4 * q 1) + 3 * (96 * pq2 4 * p 2) + 3 * (96 * pq2 4 * p 3) + 3 * (96 * p2q 4 * q 5) + 3 * (96 * p2q 4 * q 6)
      | 4, 5 => 96 * pq2 5 * p 4
      | 4, 6 => 96 * pq2 6 * p 4
      | 5, 0 => 96 * pq2 0 * p 5
      | 5, 1 => 96 * p2q 1 * q 5
      | 5, 2 => 96 * pq2 2 * p 5
      | 5, 3 => 96 * p2q 3 * q 5
      | 5, 4 => 96 * p2q 4 * q 5
      | 5, 5 => 3 * (96 * p2q 5 * q 0) + 3 * (96 * pq2 5 * p 1) + 3 * (96 * p2q 5 * q 2) + 3 * (96 * pq2 5 * p 3) + 3 * (96 * pq2 5 * p 4) + 3 * (96 * p2q 5 * q 6)
      | 5, 6 => 96 * pq2 6 * p 5
      | 6, 0 => 96 * pq2 0 * p 6
      | 6, 1 => 96 * pq2 1 * p 6
      | 6, 2 => 96 * p2q 2 * q 6
      | 6, 3 => 96 * pq2 3 * p 6
      | 6, 4 => 96 * p2q 4 * q 6
      | 6, 5 => 96 * p2q 5 * q 6
      | 6, 6 => 3 * (96 * p2q 6 * q 0) + 3 * (96 * p2q 6 * q 1) + 3 * (96 * pq2 6 * p 2) + 3 * (96 * p2q 6 * q 3) + 3 * (96 * pq2 6 * p 4) + 3 * (96 * pq2 6 * p 5) := by
  fin_cases k <;> fin_cases r <;> (simp [crkIntL, Fin.sum_univ_seven, p7_adj_table]; ring)

set_option maxHeartbeats 1600000 in
/-- Unpacking `checkPass1Pt = true` into the exact `List`-sum inequalities. -/
lemma checkPass1Pt_implies (K f0Num f0Den m1Max : Int) (p q pq p2q pq2 : Fin 7 → Int)
    (hok : checkPass1Pt K f0Num f0Den m1Max
      (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6)
      (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6)
      (pq 0) (pq 1) (pq 2) (pq 3) (pq 4) (pq 5) (pq 6)
      (p2q 0) (p2q 1) (p2q 2) (p2q 3) (p2q 4) (p2q 5) (p2q 6)
      (pq2 0) (pq2 1) (pq2 2) (pq2 3) (pq2 4) (pq2 5) (pq2 6) = true) :
    let S : Int := 16 * K ^ 4
    f0Den * (d4IntL p q + 32 * K ^ 2 * (∑ r : Fin 7, pq r) +
      ∑ r : Fin 7, ceilMaxQuad01 (arIntL p q pq r) (brIntL p q pq r) (crIntL p q p2q pq2 r)) ≤ f0Num * S ∧
    ∀ k : Fin 7,
      d4kIntL p q k + 128 * K ^ 2 * pq k +
        ∑ r : Fin 7, ceilMaxQuad01 (arkIntL p q pq k r) (brkIntL p q pq k r) (crkIntL p q p2q pq2 k r) ≤ m1Max * S := by
  intro S
  unfold checkPass1Pt at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨hf0, hm0⟩, hm1⟩, hm2⟩, hm3⟩, hm4⟩, hm5⟩, hm6⟩
  have hS : 16 * K * K * K * K = S := by dsimp [S]; ring
  have hK2 : K * K = K ^ 2 := by ring
  constructor
  · rw [d4IntL_eq_straight, Fin.sum_univ_seven, Fin.sum_univ_seven]
    simp only [arIntL_eq_straight, brIntL_eq_straight, crIntL_eq_straight]
    rw [hS, hK2] at hf0
    simpa only [add_assoc] using hf0
  · intro k
    rw [Fin.sum_univ_seven]
    rcases fin7_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [d4kIntL_eq_straight]; dsimp only; simp only [arkIntL_eq_straight, brkIntL_eq_straight, crkIntL_eq_straight]
      rw [hS, hK2] at hm0; simpa only [add_assoc] using hm0
    · rw [d4kIntL_eq_straight]; dsimp only; simp only [arkIntL_eq_straight, brkIntL_eq_straight, crkIntL_eq_straight]
      rw [hS, hK2] at hm1; simpa only [add_assoc] using hm1
    · rw [d4kIntL_eq_straight]; dsimp only; simp only [arkIntL_eq_straight, brkIntL_eq_straight, crkIntL_eq_straight]
      rw [hS, hK2] at hm2; simpa only [add_assoc] using hm2
    · rw [d4kIntL_eq_straight]; dsimp only; simp only [arkIntL_eq_straight, brkIntL_eq_straight, crkIntL_eq_straight]
      rw [hS, hK2] at hm3; simpa only [add_assoc] using hm3
    · rw [d4kIntL_eq_straight]; dsimp only; simp only [arkIntL_eq_straight, brkIntL_eq_straight, crkIntL_eq_straight]
      rw [hS, hK2] at hm4; simpa only [add_assoc] using hm4
    · rw [d4kIntL_eq_straight]; dsimp only; simp only [arkIntL_eq_straight, brkIntL_eq_straight, crkIntL_eq_straight]
      rw [hS, hK2] at hm5; simpa only [add_assoc] using hm5
    · rw [d4kIntL_eq_straight]; dsimp only; simp only [arkIntL_eq_straight, brkIntL_eq_straight, crkIntL_eq_straight]
      rw [hS, hK2] at hm6; simpa only [add_assoc] using hm6

/-- Exact `List`-form specification of `evalGwCore`. -/
def evalGwCoreList (K : Int) (p q pq p2q pq2 : Fin 7 → Int) : Int × Int × Int × Int × Int × Int × Int :=
  let S : Int := 16 * K ^ 4
  let f40 : Int := 32 * K ^ 2 * (∑ r : Fin 7, if r = 0 then 0 else pq r)
  let mRep : Int := f40 + ∑ r : Fin 7, ceilMaxQuad01 (arIntL p q pq r) (brIntL p q pq r) (crIntL p q p2q pq2 r)
  let g17 : Int := d4ReorIntL S p q + mRep
  let mD4 : Int := mD4ReorIntL S p q
  let hu (k : Fin 7) : Int :=
    d4kReorIntL S p q k + (if k = 0 then 0 else 128 * K ^ 2 * pq k) +
      ∑ r : Fin 7, ceilMaxQuad01 (arkIntL p q pq k r) (brkIntL p q pq k r) (crkIntL p q p2q pq2 k r)
  let hl (k : Fin 7) : Int := d4kReorIntL S p q k
  let c14 : Int := ∑ k : Fin 7, (hu k + hl k)
  let rSq (k : Fin 7) : Int :=
    let a1 := (14 * hu k - c14).natAbs
    let a2 := (14 * hl k - c14).natAbs
    let r : Int := if a1 ≥ a2 then a1 else a2
    r * r
  let s2 : Int := ∑ k : Fin 7, rSq k
  let bs2K : Int := q 1 + q 2 + p 3 + q 4 + p 5 + p 6
  (g17, mD4, mRep, f40, c14, s2, bs2K)

set_option maxHeartbeats 1600000 in
lemma evalGwCore_eq_list (K : Int) (p q pq p2q pq2 : Fin 7 → Int) :
    evalGwCore K
      (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6)
      (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6)
      (pq 0) (pq 1) (pq 2) (pq 3) (pq 4) (pq 5) (pq 6)
      (p2q 0) (p2q 1) (p2q 2) (p2q 3) (p2q 4) (p2q 5) (p2q 6)
      (pq2 0) (pq2 1) (pq2 2) (pq2 3) (pq2 4) (pq2 5) (pq2 6) =
    evalGwCoreList K p q pq p2q pq2 := by
  have hS : 16 * K * K * K * K = 16 * K ^ 4 := by ring
  have hK2 : K * K = K ^ 2 := by ring
  unfold evalGwCore evalGwCoreList
  dsimp only
  simp only [hS, hK2, Fin.sum_univ_seven, eq_self, Fin.reduceEq, ↓reduceIte, zero_add, add_zero,
    d4ReorIntL_eq_straight, mD4ReorIntL_eq_straight, d4kReorIntL_eq_straight,
    arIntL_eq_straight, brIntL_eq_straight, crIntL_eq_straight,
    arkIntL_eq_straight, brkIntL_eq_straight, crkIntL_eq_straight]
  simp only [add_assoc]

/-! ### The Four Unconditional Bernstein Soundness Theorems -/

/-- Helper: `∑_i List.sum` interchange for `List.map` over `Fin 7 → Fin 3`. -/
lemma list_sum_fin_sum {α : Type} (L : List α) (f : α → (Fin 7 → Fin 3) → ℝ) :
    (L.map fun a => ∑ ks : Fin 7 → Fin 3, f a ks).sum =
      ∑ ks : Fin 7 → Fin 3, (L.map fun a => f a ks).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

private lemma int_cast_list_map_sum {α : Type*} (L : List α) (f : α → Int) :
    (((L.map f).sum : Int) : ℝ) = (L.map fun x => (f x : ℝ)).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp [ih]

private lemma bern7_sum_add (t : Fin 7 → ℝ) (A B : (Fin 7 → Fin 3) → ℝ) :
    (∑ ks : Fin 7 → Fin 3, bern7 t ks * (A ks + B ks)) =
    (∑ ks : Fin 7 → Fin 3, bern7 t ks * A ks) + (∑ ks : Fin 7 → Fin 3, bern7 t ks * B ks) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ks _ => mul_add _ _ _

private lemma bern7_sum_r_add (t : Fin 7 → ℝ) (xf : Fin 7 → ℝ)
    (A B : (Fin 7 → Fin 3) → Fin 7 → ℝ) :
    (∑ ks : Fin 7 → Fin 3, bern7 t ks * ∑ r : Fin 7, xf r * (A ks r + B ks r)) =
    (∑ ks : Fin 7 → Fin 3, bern7 t ks * ∑ r : Fin 7, xf r * A ks r) +
    (∑ ks : Fin 7 → Fin 3, bern7 t ks * ∑ r : Fin 7, xf r * B ks r) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ks _ => ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine congrArg (bern7 t ks * ·) (Finset.sum_congr rfl fun r _ => mul_add _ _ _)

set_option maxHeartbeats 1600000 in
/-- **Theorem 1 (`checkPass1Box_sound`)**:
For any valid box `b` certified by `checkPass1Box b f0Num f0Den m1Max = true`,
every `p ∈ b`, every `x ∈ [0, 1]^7`, and every weight vector `w : Fin 7 → ℝ` with
`0 ≤ w_j`, `∑ w_j ≤ 1`, and `∑ (w_j - 1/7)^2 = bal`:
  `polyFull w p x ≤ (f0Num / f0Den) / 2401 + (m1Max / 343) * (131/100) * D * (1 + (21/2)*D + 49*D^2 + (343/4)*D^3)`
where `D = √bal`. -/
theorem checkPass1Box_sound {b : BoxSpec} (hv : b.valid) {f0Num f0Den m1Max : Int}
    (hden : 0 < f0Den) (hchk : checkPass1Box b f0Num f0Den m1Max = true)
    {w p x : Fin 7 → ℝ} {bal : ℝ}
    (hw0 : ∀ j, 0 ≤ w j) (hwsum : ∑ j : Fin 7, w j ≤ 1)
    (hbal : ∑ j : Fin 7, (w j - 1 / 7) ^ 2 = bal)
    (hp : b.mem p) (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j ≤ 1) :
    let D := Real.sqrt bal
    polyFull w p x ≤
      ((f0Num : ℝ) / (f0Den : ℝ)) / 2401 +
      ((m1Max : ℝ) / 343) * ((131 / 100 : ℝ) * D) * (1 + (21 / 2) * D + 49 * D ^ 2 + (343 / 4) * D ^ 3) := by
  intro D
  have hbal_nn : 0 ≤ bal := hbal ▸ Finset.sum_nonneg fun j _ => sq_nonneg _
  have hD0 : 0 ≤ D := Real.sqrt_nonneg bal
  let dPos (j : Fin 7) : ℝ := max 0 (w j - 1 / 7)
  have hdPos_nn : ∀ j, 0 ≤ dPos j := fun j => le_max_left 0 _
  have hdPos_leD : ∀ j, dPos j ≤ D := by
    intro j
    apply max_le hD0
    have hsq : (w j - 1 / 7) ^ 2 ≤ bal := by
      rw [← hbal]
      exact Finset.single_le_sum (fun i _ => sq_nonneg (w i - 1 / 7)) (Finset.mem_univ j)
    have h1 := Real.le_sqrt_of_sq_le hsq
    exact h1
  have hw_le : ∀ j, w j ≤ 1 / 7 + dPos j := fun j => by
    have : w j - 1 / 7 ≤ dPos j := le_max_right 0 _
    linarith
  let fac : ℝ := 1 + (21 / 2) * D + 49 * D ^ 2 + (343 / 4) * D ^ 3
  have hfac_nn : 0 ≤ fac := by dsimp [fac]; positivity
  -- Bound EVERY monomial's weight `w_a w_b w_c w_d ≤ (1/7)^4 + (1/7)^3 * (dPos a + dPos b + dPos c + dPos d) * fac`!
  have hprod4_le : ∀ a b_ c d : Fin 7,
      w a * w b_ * w c * w d ≤ (1 / 7 : ℝ) ^ 4 + (1 / 7 : ℝ) ^ 3 * (dPos a + dPos b_ + dPos c + dPos d) * fac := by
    intro a b_ c d
    have h1 : w a * w b_ * w c * w d ≤ (1 / 7 + dPos a) * (1 / 7 + dPos b_) * (1 / 7 + dPos c) * (1 / 7 + dPos d) := by
      have ha := hw_le a; have hb := hw_le b_; have hc := hw_le c; have hd := hw_le d
      have hpa : 0 ≤ 1 / 7 + dPos a := by linarith [hdPos_nn a]
      have hpb : 0 ≤ 1 / 7 + dPos b_ := by linarith [hdPos_nn b_]
      have hpc : 0 ≤ 1 / 7 + dPos c := by linarith [hdPos_nn c]
      have h12 : w a * w b_ ≤ (1 / 7 + dPos a) * (1 / 7 + dPos b_) := mul_le_mul ha hb (hw0 b_) hpa
      have h123 : w a * w b_ * w c ≤ (1 / 7 + dPos a) * (1 / 7 + dPos b_) * (1 / 7 + dPos c) :=
        mul_le_mul h12 hc (hw0 c) (mul_nonneg hpa hpb)
      exact mul_le_mul h123 hd (hw0 d) (mul_nonneg (mul_nonneg hpa hpb) hpc)
    have h2 := prod4_pos_perturb (hdPos_nn a) (hdPos_nn b_) (hdPos_nn c) (hdPos_nn d)
      (hdPos_leD a) (hdPos_leD b_) (hdPos_leD c) (hdPos_leD d)
    dsimp only [fac]
    linarith
  -- Extract Bernstein parameters `t : Fin 7 → ℝ` on box `b`
  rcases b.exists_params hv hp with ⟨t, ht, hpt⟩
  have ht0 : ∀ j, 0 ≤ t j := fun j => (ht j).1
  have ht1 : ∀ j, t j ≤ 1 := fun j => (ht j).2
  have hK : (0 : ℝ) < b.K := by exact_mod_cast hv.1
  have hS_pos : (0 : ℝ) < 16 * (b.K : ℝ) ^ 4 := by positivity
  have hp_range : ∀ j, 0 ≤ p j ∧ p j ≤ 1 := by
    intro j
    have hA' : (0 : ℝ) ≤ b.A j := by exact_mod_cast (hv.2 j).1
    have hBK' : (b.B j : ℝ) ≤ b.K := by exact_mod_cast (hv.2 j).2.2
    exact ⟨le_trans (div_nonneg hA' (le_of_lt hK)) (hp j).1, le_trans (hp j).2 ((div_le_one hK).mpr hBK')⟩
  have hmask_nn : ∀ a b_ c d m, 0 ≤ maskFac4R p a b_ c d m := by
    intro a b_ c d m; unfold maskFac4R bitFacR
    have hbf : ∀ j (bit : Bool), 0 ≤ (if bit then p j else 1 - p j) := fun j bit => by
      split_ifs <;> linarith [(hp_range j).1, (hp_range j).2]
    exact mul_nonneg (mul_nonneg (mul_nonneg (hbf a _) (hbf b_ _)) (hbf c _)) (hbf d _)
  -- Unpack `checkPass1Box` for every `ks : Fin 7 → Fin 3`
  unfold checkPass1Box at hchk
  rw [all3_7_iff] at hchk
  have hks_ok : ∀ ks : Fin 7 → Fin 3,
      let S : Int := 16 * b.K ^ 4
      f0Den * (d4IntL (bP b ks) (bQ b ks) + 32 * b.K ^ 2 * (∑ r : Fin 7, bPQ b ks r) +
        ∑ r : Fin 7, ceilMaxQuad01 (arIntL (bP b ks) (bQ b ks) (bPQ b ks) r)
          (brIntL (bP b ks) (bQ b ks) (bPQ b ks) r)
          (crIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) r)) ≤ f0Num * S ∧
      ∀ k : Fin 7,
        d4kIntL (bP b ks) (bQ b ks) k + 128 * b.K ^ 2 * bPQ b ks k +
          ∑ r : Fin 7, ceilMaxQuad01 (arkIntL (bP b ks) (bQ b ks) (bPQ b ks) k r)
            (brkIntL (bP b ks) (bQ b ks) (bPQ b ks) k r)
            (crkIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) k r) ≤ m1Max * S := by
    intro ks
    exact checkPass1Pt_implies b.K f0Num f0Den m1Max (bP b ks) (bQ b ks) (bPQ b ks) (bP2Q b ks) (bPQ2 b ks) (hchk ks)
  clear hchk
  -- Step A: Apply `hprod4_le` to every nonnegative term of `polyFull w p x`!
  -- This splits `polyFull w p x ≤ (1/2401) * F0(p, x) + (1/343) * fac * ∑_{k : Fin 7} dPos k * Fk(p, x)`.
  let F0 : ℝ :=
    (d4Specs.map fun (a, b_, c, d, g0, g1, g2) =>
      24 * (maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2)).sum +
    (∑ r : Fin 7, 4 * p r * (1 - p r)) +
    (t211ASpecs.map fun (r, a, b_, ba, bb) =>
      24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * x r).sum +
    (t211BSpecs.map fun (r, a, b_, ba, bb) =>
      24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * (1 - x r)).sum +
    (∑ r : Fin 7, ∑ r2 : Fin 7, if r2 = r then 0 else
      24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r)))
  let Fk (k : Fin 7) : ℝ :=
    (d4Specs.map fun (a, b_, c, d, g0, g1, g2) =>
      if k = a ∨ k = b_ ∨ k = c ∨ k = d then
        24 * (maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2)
      else 0).sum +
    (16 * p k * (1 - p k)) +
    (t211ASpecs.map fun (r, a, b_, ba, bb) =>
      let m : ℝ := (if r = k then 2 else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)
      m * (24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * x r)).sum +
    (t211BSpecs.map fun (r, a, b_, ba, bb) =>
      let m : ℝ := (if r = k then 2 else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)
      m * (24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * (1 - x r))).sum +
    (∑ r : Fin 7, ∑ r2 : Fin 7, if r2 = r then 0 else
      let m : ℝ := (if r = k then 3 else 0) + (if r2 = k then 1 else 0)
      m * (24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r))))
  have hpoly_split : polyFull w p x ≤ (1 / 2401 : ℝ) * F0 + (1 / 343 : ℝ) * fac * (∑ k : Fin 7, dPos k * Fk k) := by
    -- Split each of the 5 sums via `hprod4_le` and collect `dPos k`!
    have hd4_le :
        (d4Specs.map fun (a, b_, c, d, g0, g1, g2) =>
          24 * w a * w b_ * w c * w d * (maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2)).sum ≤
        (1 / 2401 : ℝ) * (d4Specs.map fun (a, b_, c, d, g0, g1, g2) =>
          24 * (maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2)).sum +
        (1 / 343 : ℝ) * fac * ∑ k : Fin 7, dPos k * (d4Specs.map fun (a, b_, c, d, g0, g1, g2) =>
          if k = a ∨ k = b_ ∨ k = c ∨ k = d then
            24 * (maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2)
          else 0).sum := by
      have hcomm : ∀ L : List (Fin 7 × Fin 7 × Fin 7 × Fin 7 × Nat × Nat × Nat),
          (∀ s ∈ L, let (a, b_, c, d, _, _, _) := s; a ≠ b_ ∧ a ≠ c ∧ a ≠ d ∧ b_ ≠ c ∧ b_ ≠ d ∧ c ≠ d) →
          (L.map fun (a, b_, c, d, g0, g1, g2) =>
            24 * w a * w b_ * w c * w d * (maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2)).sum ≤
          (1 / 2401 : ℝ) * (L.map fun (a, b_, c, d, g0, g1, g2) =>
            24 * (maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2)).sum +
          (1 / 343 : ℝ) * fac * ∑ k : Fin 7, dPos k * (L.map fun (a, b_, c, d, g0, g1, g2) =>
            if k = a ∨ k = b_ ∨ k = c ∨ k = d then
              24 * (maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2)
            else 0).sum := by
        intro L hL
        induction L with
        | nil => simp
        | cons s tl ih =>
            rcases s with ⟨a, b_, c, d, g0, g1, g2⟩
            have hdist := hL _ List.mem_cons_self
            have htl := ih (fun s' hs' => hL s' (List.mem_cons_of_mem _ hs'))
            simp only [List.map_cons, List.sum_cons]
            have hsplit_k : (∑ k : Fin 7, dPos k *
                ((if k = a ∨ k = b_ ∨ k = c ∨ k = d then
                    24 * (maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2) else 0) +
                  (tl.map fun (a, b_, c, d, g0, g1, g2) =>
                    if k = a ∨ k = b_ ∨ k = c ∨ k = d then
                      24 * (maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2)
                    else 0).sum)) =
                (∑ k : Fin 7, dPos k * (if k = a ∨ k = b_ ∨ k = c ∨ k = d then
                    24 * (maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2) else 0)) +
                (∑ k : Fin 7, dPos k * (tl.map fun (a, b_, c, d, g0, g1, g2) =>
                    if k = a ∨ k = b_ ∨ k = c ∨ k = d then
                      24 * (maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2)
                    else 0).sum) := by
              rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => mul_add _ _ _
            rw [hsplit_k, mul_add ((1 / 2401 : ℝ)), mul_add ((1 / 343 : ℝ) * fac)]
            have hsumk : (∑ k : Fin 7, dPos k * (if k = a ∨ k = b_ ∨ k = c ∨ k = d then
                24 * (maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2) else 0)) =
                (dPos a + dPos b_ + dPos c + dPos d) *
                (24 * (maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2)) := by
              have hS : (Finset.univ.filter fun k : Fin 7 => k = a ∨ k = b_ ∨ k = c ∨ k = d) = {a, b_, c, d} := by
                ext k; simp
              have h1 : (∑ k : Fin 7, dPos k * (if k = a ∨ k = b_ ∨ k = c ∨ k = d then
                  24 * (maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2) else 0)) =
                  (∑ k ∈ Finset.univ.filter (fun k : Fin 7 => k = a ∨ k = b_ ∨ k = c ∨ k = d), dPos k) *
                  (24 * (maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2)) := by
                rw [Finset.sum_mul, Finset.sum_filter]
                refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
              rw [h1, hS]
              simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
                hdist.1, hdist.2.1, hdist.2.2.1, hdist.2.2.2.1, hdist.2.2.2.2.1, hdist.2.2.2.2.2, or_self, not_false_eq_true]
              ring
            rw [hsumk]
            have hnn : 0 ≤ 24 * (maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2) := by
              linarith [hmask_nn a b_ c d g0, hmask_nn a b_ c d g1, hmask_nn a b_ c d g2]
            have hpt := mul_le_mul_of_nonneg_right (hprod4_le a b_ c d) hnn
            linarith [show 24 * w a * w b_ * w c * w d *
                (maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2) =
                (w a * w b_ * w c * w d) * (24 * (maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2)) by ring,
                show ((1 / 7 : ℝ) ^ 4 + (1 / 7 : ℝ) ^ 3 * (dPos a + dPos b_ + dPos c + dPos d) * fac) *
                (24 * (maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2)) =
                (1 / 2401 : ℝ) * (24 * (maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2)) +
                (1 / 343 : ℝ) * fac * ((dPos a + dPos b_ + dPos c + dPos d) *
                  (24 * (maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2))) by ring]
      exact hcomm d4Specs d4Specs_distinct
    have hf40_le :
        (∑ r : Fin 7, 4 * w r ^ 4 * p r * (1 - p r)) ≤
        (1 / 2401 : ℝ) * (∑ r : Fin 7, 4 * p r * (1 - p r)) +
        (1 / 343 : ℝ) * fac * ∑ k : Fin 7, dPos k * (16 * p k * (1 - p k)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun r _ => ?_
      have hnn : 0 ≤ 4 * p r * (1 - p r) := by nlinarith [(hp_range r).1, (hp_range r).2]
      have h1 := mul_le_mul_of_nonneg_right (hprod4_le r r r r) hnn
      nlinarith [show w r * w r * w r * w r = w r ^ 4 by ring]
    have ht211_le : ∀ (L : List (Fin 7 × Fin 7 × Fin 7 × Bool × Bool)) (xf : Fin 7 → ℝ),
        (∀ r, 0 ≤ xf r) →
        (L.map fun (r, a, b_, ba, bb) =>
          24 * w r ^ 2 * w a * w b_ * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * xf r).sum ≤
        (1 / 2401 : ℝ) * (L.map fun (r, a, b_, ba, bb) =>
          24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * xf r).sum +
        (1 / 343 : ℝ) * fac * ∑ k : Fin 7, dPos k * (L.map fun (r, a, b_, ba, bb) =>
          let m : ℝ := (if r = k then 2 else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)
          m * (24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * xf r)).sum := by
      intro L xf hxf
      induction L with
      | nil => simp
      | cons s tl ih =>
          rcases s with ⟨r, a, b_, ba, bb⟩
          simp only [List.map_cons, List.sum_cons]
          have hsplit_k : (∑ k : Fin 7, dPos k *
              ((((if r = k then (2 : ℝ) else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)) *
                 (24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * xf r)) +
                (tl.map fun (r, a, b_, ba, bb) =>
                  let m : ℝ := (if r = k then 2 else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)
                  m * (24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * xf r)).sum)) =
              (∑ k : Fin 7, dPos k *
                (((if r = k then (2 : ℝ) else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)) *
                 (24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * xf r))) +
              (∑ k : Fin 7, dPos k * (tl.map fun (r, a, b_, ba, bb) =>
                  let m : ℝ := (if r = k then 2 else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)
                  m * (24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * xf r)).sum) := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => mul_add _ _ _
          rw [hsplit_k, mul_add ((1 / 2401 : ℝ)), mul_add ((1 / 343 : ℝ) * fac)]
          have hsumk : (∑ k : Fin 7, dPos k *
              (((if r = k then (2 : ℝ) else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)) *
               (24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * xf r))) =
              (dPos r + dPos r + dPos a + dPos b_) *
              (24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * xf r) := by
            have h1 : ∀ k : Fin 7, dPos k * (((if r = k then (2 : ℝ) else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)) *
                (24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * xf r)) =
                ((if r = k then 2 * dPos k else 0) + (if a = k then dPos k else 0) + (if b_ = k then dPos k else 0)) *
                (24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * xf r) := fun k => by split_ifs <;> ring
            simp only [h1, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            ring
          rw [hsumk]
          have hbf : ∀ j bit, 0 ≤ bitFacR p j bit := fun j bit => by unfold bitFacR; split_ifs <;> linarith [(hp_range j).1, (hp_range j).2]
          have hnn : 0 ≤ 24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * xf r :=
            mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (hp_range r).1 (by linarith [(hp_range r).2]))) (hbf a ba)) (hbf b_ bb)) (hxf r)
          have hpt := mul_le_mul_of_nonneg_right (hprod4_le r r a b_) hnn
          linarith [show 24 * w r ^ 2 * w a * w b_ * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * xf r =
              (w r * w r * w a * w b_) * (24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * xf r) by ring,
              show ((1 / 7 : ℝ) ^ 4 + (1 / 7 : ℝ) ^ 3 * (dPos r + dPos r + dPos a + dPos b_) * fac) *
              (24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * xf r) =
              (1 / 2401 : ℝ) * (24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * xf r) +
              (1 / 343 : ℝ) * fac * ((dPos r + dPos r + dPos a + dPos b_) *
                (24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * xf r)) by ring]
    have hcr_le :
        (∑ r : Fin 7, ∑ r2 : Fin 7, if r2 = r then 0 else
          24 * w r ^ 3 * w r2 *
            (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r))) ≤
        (1 / 2401 : ℝ) * (∑ r : Fin 7, ∑ r2 : Fin 7, if r2 = r then 0 else
          24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r))) +
        (1 / 343 : ℝ) * fac * ∑ k : Fin 7, dPos k * (∑ r : Fin 7, ∑ r2 : Fin 7, if r2 = r then 0 else
          let m : ℝ := (if r = k then 3 else 0) + (if r2 = k then 1 else 0)
          m * (24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r)))) := by
      have hswap : (∑ k : Fin 7, dPos k * (∑ r : Fin 7, ∑ r2 : Fin 7, if r2 = r then 0 else
          ((if r = k then (3 : ℝ) else 0) + (if r2 = k then 1 else 0)) *
          (24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r))))) =
          ∑ r : Fin 7, ∑ r2 : Fin 7, if r2 = r then 0 else
            (dPos r + dPos r + dPos r + dPos r2) *
            (24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r))) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r2 _ => ?_
        by_cases hrr : r2 = r
        · simp [hrr]
        · simp only [hrr, ↓reduceIte]
          have h1 : ∀ k : Fin 7, dPos k * (((if r = k then (3 : ℝ) else 0) + (if r2 = k then 1 else 0)) *
              (24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r)))) =
              ((if r = k then 3 * dPos k else 0) + (if r2 = k then dPos k else 0)) *
              (24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r))) :=
            fun k => by split_ifs <;> ring
          simp only [h1, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          ring
      rw [hswap, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun r _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun r2 _ => ?_
      by_cases hrr : r2 = r
      · simp [hrr]
      · simp only [hrr, ↓reduceIte]
        have hnn : 0 ≤ 24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r)) := by
          have hxnn : 0 ≤ x r * (1 - x r) := mul_nonneg (hx0 r) (by linarith [hx1 r])
          have hpr : 0 ≤ p r ∧ p r ≤ 1 := hp_range r
          have hpr2 : 0 ≤ p r2 ∧ p r2 ≤ 1 := hp_range r2
          have h1 : 0 ≤ 1 - p r := by linarith [hpr.2]
          have h2 : 0 ≤ 1 - p r2 := by linarith [hpr2.2]
          have h3 : 0 ≤ p r := hpr.1
          have h4' : 0 ≤ p r2 := hpr2.1
          split_ifs <;> positivity
        have hpt := mul_le_mul_of_nonneg_right (hprod4_le r r r r2) hnn
        nlinarith [show w r * w r * w r * w r2 = w r ^ 3 * w r2 by ring]
    unfold polyFull
    dsimp only [F0, Fk]
    rw [mul_add (1 / 2401 : ℝ), mul_add (1 / 2401 : ℝ), mul_add (1 / 2401 : ℝ), mul_add (1 / 2401 : ℝ)]
    have hsum5 : ∀ (a b_ c d e : Fin 7 → ℝ),
        (∑ k : Fin 7, dPos k * (a k + b_ k + c k + d k + e k)) =
        (∑ k : Fin 7, dPos k * a k) + (∑ k : Fin 7, dPos k * b_ k) +
        (∑ k : Fin 7, dPos k * c k) + (∑ k : Fin 7, dPos k * d k) +
        (∑ k : Fin 7, dPos k * e k) := by
      intro a b_ c d e
      simp only [mul_add, Finset.sum_add_distrib]
    rw [hsum5, mul_add ((1 / 343 : ℝ) * fac), mul_add ((1 / 343 : ℝ) * fac),
        mul_add ((1 / 343 : ℝ) * fac), mul_add ((1 / 343 : ℝ) * fac)]
    linarith [hd4_le, hf40_le, ht211_le t211ASpecs x hx0,
              ht211_le t211BSpecs (fun r => 1 - x r) (fun r => by linarith [hx1 r]), hcr_le]
  -- Step B: Expand `16 * K^4 * F0` and `16 * K^4 * Fk k` in 7D Bernstein basis and apply `hks_ok`!
  have hF0_ub : F0 ≤ (f0Num : ℝ) / (f0Den : ℝ) := by
    have h16 : (16 * (b.K : ℝ) ^ 4) * F0 ≤ ∑ ks : Fin 7 → Fin 3, bern7 t ks *
        ((d4IntL (bP b ks) (bQ b ks) + 32 * b.K ^ 2 * (∑ r : Fin 7, bPQ b ks r) +
          ∑ r : Fin 7, ceilMaxQuad01 (arIntL (bP b ks) (bQ b ks) (bPQ b ks) r)
            (brIntL (bP b ks) (bQ b ks) (bPQ b ks) r)
            (crIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) r) : Int) : ℝ) := by
      -- Expand each of the 5 parts of `16 * K^4 * F0` into `∑ ks, bern7 t ks * ...`
      have h1 : (16 * (b.K : ℝ) ^ 4) * (d4Specs.map fun (a, b_, c, d, g0, g1, g2) =>
          24 * (maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2)).sum =
          ∑ ks : Fin 7 → Fin 3, bern7 t ks * (d4IntL (bP b ks) (bQ b ks) : ℝ) := by
        have hL : ∀ L : List (Fin 7 × Fin 7 × Fin 7 × Fin 7 × Nat × Nat × Nat),
            (∀ s ∈ L, let (a, b_, c, d, _, _, _) := s; a ≠ b_ ∧ a ≠ c ∧ a ≠ d ∧ b_ ≠ c ∧ b_ ≠ d ∧ c ≠ d) →
            (16 * (b.K : ℝ) ^ 4) * (L.map fun (a, b_, c, d, g0, g1, g2) =>
              24 * (maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2)).sum =
            ∑ ks : Fin 7 → Fin 3, bern7 t ks * ((L.map fun (a, b_, c, d, g0, g1, g2) =>
              24 * (maskFac4I (bP b ks) (bQ b ks) a b_ c d g0 + maskFac4I (bP b ks) (bQ b ks) a b_ c d g1 +
                    maskFac4I (bP b ks) (bQ b ks) a b_ c d g2)).sum : ℝ) := by
          intro L hL; induction L with
          | nil => simp
          | cons s tl ih =>
              rcases s with ⟨a, b_, c, d, g0, g1, g2⟩
              have hd := hL _ List.mem_cons_self
              have htl := ih (fun s' hs' => hL s' (List.mem_cons_of_mem _ hs'))
              simp only [List.map_cons, List.sum_cons, Int.cast_add]
              rw [mul_add (16 * (b.K : ℝ) ^ 4), bern7_sum_add, htl]; refine congrArg (· + _) ?_
              have hm0 := bern7_maskFac4 b hv hpt hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 g0
              have hm1 := bern7_maskFac4 b hv hpt hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 g1
              have hm2 := bern7_maskFac4 b hv hpt hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 g2
              have hl : (16 * (b.K : ℝ) ^ 4) * (24 * (maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2)) =
                  24 * ((16 * (b.K : ℝ) ^ 4) * maskFac4R p a b_ c d g0 + (16 * (b.K : ℝ) ^ 4) * maskFac4R p a b_ c d g1 +
                        (16 * (b.K : ℝ) ^ 4) * maskFac4R p a b_ c d g2) := by ring
              rw [hl, hm0, hm1, hm2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
              refine Finset.sum_congr rfl fun ks _ => by push_cast; ring
        rw [hL d4Specs d4Specs_distinct]
        refine Finset.sum_congr rfl fun ks _ => congrArg (bern7 t ks * ·) ?_
        unfold d4IntL; rw [int_cast_list_map_sum]; exact congrArg List.sum (List.map_congr_left fun ⟨a, b_, c, d, g0, g1, g2⟩ _ => by dsimp only; push_cast; rfl)
      have h2 : (16 * (b.K : ℝ) ^ 4) * (∑ r : Fin 7, 4 * p r * (1 - p r)) =
          ∑ ks : Fin 7 → Fin 3, bern7 t ks * ((32 * b.K ^ 2 * ∑ r : Fin 7, bPQ b ks r : Int) : ℝ) := by
        rw [Finset.mul_sum]
        have hr : ∀ r : Fin 7, (16 * (b.K : ℝ) ^ 4) * (4 * p r * (1 - p r)) =
            ∑ ks : Fin 7 → Fin 3, bern7 t ks * ((32 * b.K ^ 2 * bPQ b ks r : Int) : ℝ) := by
          intro r
          have hpq := bern7_pq_expand b hv hpt r
          have hl : (16 * (b.K : ℝ) ^ 4) * (4 * p r * (1 - p r)) = 4 * ((16 * (b.K : ℝ) ^ 4) * (p r * (1 - p r))) := by ring
          rw [hl, hpq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ks _ => by push_cast; ring
        simp_rw [hr]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ks _ => by
          rw [← Finset.mul_sum]; congr 1; push_cast; rw [Finset.mul_sum]
      have h3 : (16 * (b.K : ℝ) ^ 4) * (
          (t211ASpecs.map fun (r, a, b_, ba, bb) => 24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * x r).sum +
          (t211BSpecs.map fun (r, a, b_, ba, bb) => 24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * (1 - x r)).sum +
          (∑ r : Fin 7, ∑ r2 : Fin 7, if r2 = r then 0 else
            24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r)))) ≤
          ∑ ks : Fin 7 → Fin 3, bern7 t ks *
            ((∑ r : Fin 7, ceilMaxQuad01 (arIntL (bP b ks) (bQ b ks) (bPQ b ks) r)
              (brIntL (bP b ks) (bQ b ks) (bPQ b ks) r)
              (crIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) r) : Int) : ℝ) := by
        have hA : (16 * (b.K : ℝ) ^ 4) * (t211ASpecs.map fun (r, a, b_, ba, bb) =>
            24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * x r).sum =
            ∑ ks : Fin 7 → Fin 3, bern7 t ks * (∑ r : Fin 7, x r * (arIntL (bP b ks) (bQ b ks) (bPQ b ks) r : ℝ)) := by
          have hL : ∀ L : List (Fin 7 × Fin 7 × Fin 7 × Bool × Bool),
              (∀ s ∈ L, let (r, a, b_, _, _) := s; r ≠ a ∧ r ≠ b_ ∧ a ≠ b_) →
              (16 * (b.K : ℝ) ^ 4) * (L.map fun (r, a, b_, ba, bb) =>
                24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * x r).sum =
              ∑ ks : Fin 7 → Fin 3, bern7 t ks * ∑ r : Fin 7, x r *
                ((L.map fun (r', a, b_, ba, bb) =>
                  if r' = r then 48 * bPQ b ks r' * bitFacI (bP b ks) (bQ b ks) a ba * bitFacI (bP b ks) (bQ b ks) b_ bb else 0).sum : ℝ) := by
            intro L hL; induction L with
            | nil => simp
            | cons s tl ih =>
                rcases s with ⟨r0, a, b_, ba, bb⟩
                have hd := hL _ List.mem_cons_self
                have htl := ih (fun s' hs' => hL s' (List.mem_cons_of_mem _ hs'))
                simp only [List.map_cons, List.sum_cons, Int.cast_add]
                rw [mul_add (16 * (b.K : ℝ) ^ 4), bern7_sum_r_add, htl]; refine congrArg (· + _) ?_
                have he := bern7_t211_expand b hv hpt hd.1 hd.2.1 hd.2.2 ba bb
                have hl : (16 * (b.K : ℝ) ^ 4) * (24 * (p r0 * (1 - p r0)) * bitFacR p a ba * bitFacR p b_ bb * x r0) =
                    (24 * x r0) * ((16 * (b.K : ℝ) ^ 4) * (p r0 * (1 - p r0) * bitFacR p a ba * bitFacR p b_ bb)) := by ring
                rw [hl, he, Finset.mul_sum]
                refine Finset.sum_congr rfl fun ks _ => ?_
                push_cast
                have h1 : ∀ r : Fin 7, x r * (if r0 = r then 48 * (bPQ b ks r0 : ℝ) * (bitFacI (bP b ks) (bQ b ks) a ba : ℝ) * (bitFacI (bP b ks) (bQ b ks) b_ bb : ℝ) else 0) =
                    if r0 = r then x r * (48 * (bPQ b ks r0 : ℝ) * (bitFacI (bP b ks) (bQ b ks) a ba : ℝ) * (bitFacI (bP b ks) (bQ b ks) b_ bb : ℝ)) else 0 := fun r => by split_ifs <;> ring
                simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
          rw [hL t211ASpecs t211ASpecs_distinct]
          refine Finset.sum_congr rfl fun ks _ => congrArg (bern7 t ks * ·) (Finset.sum_congr rfl fun r _ => congrArg (x r * ·) ?_)
          unfold arIntL; rw [int_cast_list_map_sum]; exact congrArg List.sum (List.map_congr_left fun ⟨r', a, b_, ba, bb⟩ _ => by dsimp only; push_cast; rfl)
        have hB : (16 * (b.K : ℝ) ^ 4) * (t211BSpecs.map fun (r, a, b_, ba, bb) =>
            24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * (1 - x r)).sum =
            ∑ ks : Fin 7 → Fin 3, bern7 t ks * (∑ r : Fin 7, (1 - x r) * (brIntL (bP b ks) (bQ b ks) (bPQ b ks) r : ℝ)) := by
          have hL : ∀ L : List (Fin 7 × Fin 7 × Fin 7 × Bool × Bool),
              (∀ s ∈ L, let (r, a, b_, _, _) := s; r ≠ a ∧ r ≠ b_ ∧ a ≠ b_) →
              (16 * (b.K : ℝ) ^ 4) * (L.map fun (r, a, b_, ba, bb) =>
                24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * (1 - x r)).sum =
              ∑ ks : Fin 7 → Fin 3, bern7 t ks * ∑ r : Fin 7, (1 - x r) *
                ((L.map fun (r', a, b_, ba, bb) =>
                  if r' = r then 48 * bPQ b ks r' * bitFacI (bP b ks) (bQ b ks) a ba * bitFacI (bP b ks) (bQ b ks) b_ bb else 0).sum : ℝ) := by
            intro L hL; induction L with
            | nil => simp
            | cons s tl ih =>
                rcases s with ⟨r0, a, b_, ba, bb⟩
                have hd := hL _ List.mem_cons_self
                have htl := ih (fun s' hs' => hL s' (List.mem_cons_of_mem _ hs'))
                simp only [List.map_cons, List.sum_cons, Int.cast_add]
                rw [mul_add (16 * (b.K : ℝ) ^ 4), bern7_sum_r_add, htl]; refine congrArg (· + _) ?_
                have he := bern7_t211_expand b hv hpt hd.1 hd.2.1 hd.2.2 ba bb
                have hl : (16 * (b.K : ℝ) ^ 4) * (24 * (p r0 * (1 - p r0)) * bitFacR p a ba * bitFacR p b_ bb * (1 - x r0)) =
                    (24 * (1 - x r0)) * ((16 * (b.K : ℝ) ^ 4) * (p r0 * (1 - p r0) * bitFacR p a ba * bitFacR p b_ bb)) := by ring
                rw [hl, he, Finset.mul_sum]
                refine Finset.sum_congr rfl fun ks _ => ?_
                push_cast
                have h1 : ∀ r : Fin 7, (1 - x r) * (if r0 = r then 48 * (bPQ b ks r0 : ℝ) * (bitFacI (bP b ks) (bQ b ks) a ba : ℝ) * (bitFacI (bP b ks) (bQ b ks) b_ bb : ℝ) else 0) =
                    if r0 = r then (1 - x r) * (48 * (bPQ b ks r0 : ℝ) * (bitFacI (bP b ks) (bQ b ks) a ba : ℝ) * (bitFacI (bP b ks) (bQ b ks) b_ bb : ℝ)) else 0 := fun r => by split_ifs <;> ring
                simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
          rw [hL t211BSpecs t211BSpecs_distinct]
          refine Finset.sum_congr rfl fun ks _ => congrArg (bern7 t ks * ·) (Finset.sum_congr rfl fun r _ => congrArg ((1 - x r) * ·) ?_)
          unfold brIntL; rw [int_cast_list_map_sum]; exact congrArg List.sum (List.map_congr_left fun ⟨r', a, b_, ba, bb⟩ _ => by dsimp only; push_cast; rfl)
        have hC : (16 * (b.K : ℝ) ^ 4) * (∑ r : Fin 7, ∑ r2 : Fin 7, if r2 = r then 0 else
            24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r))) ≤
            ∑ ks : Fin 7 → Fin 3, bern7 t ks * (∑ r : Fin 7, x r * (1 - x r) * (crIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) r : ℝ)) := by
          rw [Finset.mul_sum]
          have hrr : ∀ r : Fin 7, (16 * (b.K : ℝ) ^ 4) * (∑ r2 : Fin 7, if r2 = r then 0 else
              24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r))) ≤
              ∑ ks : Fin 7 → Fin 3, bern7 t ks * (x r * (1 - x r) * (crIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) r : ℝ)) := by
            intro r; rw [Finset.mul_sum]
            have hstep : ∀ r2 : Fin 7, (16 * (b.K : ℝ) ^ 4) * (if r2 = r then 0 else
                24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r))) ≤
                ∑ ks : Fin 7 → Fin 3, bern7 t ks * (x r * (1 - x r) *
                  ((if r2 = r then 0 else 96 * (if P7.adj r r2 then bP2Q b ks r * bQ b ks r2 else bPQ2 b ks r * bP b ks r2) : Int) : ℝ)) := by
              intro r2; by_cases hne : r2 = r
              · simp [hne]
              · simp only [hne, ↓reduceIte]
                have hcr := bern7_cr_ub b hv ht0 ht1 hpt hne
                have hxnn : 0 ≤ 24 * (x r * (1 - x r)) := mul_nonneg (by norm_num) (mul_nonneg (hx0 r) (by linarith [hx1 r]))
                have hl : (16 * (b.K : ℝ) ^ 4) * (24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r))) =
                    (24 * (x r * (1 - x r))) * ((16 * (b.K : ℝ) ^ 4) * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2)) := by ring
                rw [hl]
                calc _ ≤ (24 * (x r * (1 - x r))) * _ := mul_le_mul_of_nonneg_left hcr hxnn
                  _ = _ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ks _ => by split_ifs <;> push_cast <;> ring
            calc _ ≤ ∑ r2 : Fin 7, ∑ ks : Fin 7 → Fin 3, bern7 t ks * (x r * (1 - x r) *
                  ((if r2 = r then 0 else 96 * (if P7.adj r r2 then bP2Q b ks r * bQ b ks r2 else bPQ2 b ks r * bP b ks r2) : Int) : ℝ)) :=
                  Finset.sum_le_sum fun r2 _ => hstep r2
              _ = _ := by
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ks _ => ?_
                  unfold crIntL; push_cast; simp only [← Finset.mul_sum]
          calc _ ≤ ∑ r : Fin 7, ∑ ks : Fin 7 → Fin 3, bern7 t ks * (x r * (1 - x r) * (crIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) r : ℝ)) :=
                Finset.sum_le_sum fun r _ => hrr r
            _ = _ := by rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ks _ => by rw [← Finset.mul_sum]
        rw [mul_add, mul_add, hA, hB]
        calc _ ≤ (∑ ks : Fin 7 → Fin 3, bern7 t ks * ∑ r : Fin 7, x r * (arIntL (bP b ks) (bQ b ks) (bPQ b ks) r : ℝ)) +
                 (∑ ks : Fin 7 → Fin 3, bern7 t ks * ∑ r : Fin 7, (1 - x r) * (brIntL (bP b ks) (bQ b ks) (bPQ b ks) r : ℝ)) +
                 (∑ ks : Fin 7 → Fin 3, bern7 t ks * ∑ r : Fin 7, x r * (1 - x r) * (crIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) r : ℝ)) := by linarith
          _ = ∑ ks : Fin 7 → Fin 3, bern7 t ks * ∑ r : Fin 7,
                (x r * (arIntL (bP b ks) (bQ b ks) (bPQ b ks) r : ℝ) +
                 (1 - x r) * (brIntL (bP b ks) (bQ b ks) (bPQ b ks) r : ℝ) +
                 x r * (1 - x r) * (crIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) r : ℝ)) := by
                simp only [← Finset.sum_add_distrib, ← mul_add]
          _ ≤ _ := by
                refine Finset.sum_le_sum fun ks _ => mul_le_mul_of_nonneg_left ?_ (bern7_nonneg ht0 ht1 ks)
                push_cast
                refine Finset.sum_le_sum fun r _ => quad01_le_ceilMaxQuad01 _ _ _ ?_ (hx0 r) (hx1 r)
                exact crIntL_nonneg (fun j => uP_nonneg (hv.2 j).1 (hv.2 j).2.1 _)
                  (fun j => uQ_nonneg (hv.2 j).2.1 (hv.2 j).2.2 _)
                  (fun j => uP2Q_nonneg (hv.2 j).1 (hv.2 j).2.1 (hv.2 j).2.2 _)
                  (fun j => uPQ2_nonneg (hv.2 j).1 (hv.2 j).2.1 (hv.2 j).2.2 _) r
      dsimp only [F0]
      have hrew : (16 * (b.K : ℝ) ^ 4) *
          ((d4Specs.map fun (a, b_, c, d, g0, g1, g2) =>
              24 * (maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2)).sum +
            (∑ r : Fin 7, 4 * p r * (1 - p r)) +
            (t211ASpecs.map fun (r, a, b_, ba, bb) =>
              24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * x r).sum +
            (t211BSpecs.map fun (r, a, b_, ba, bb) =>
              24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * (1 - x r)).sum +
            (∑ r : Fin 7, ∑ r2 : Fin 7, if r2 = r then 0 else
              24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r)))) =
          (16 * (b.K : ℝ) ^ 4) * (d4Specs.map fun (a, b_, c, d, g0, g1, g2) =>
              24 * (maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2)).sum +
          (16 * (b.K : ℝ) ^ 4) * (∑ r : Fin 7, 4 * p r * (1 - p r)) +
          (16 * (b.K : ℝ) ^ 4) * (
            (t211ASpecs.map fun (r, a, b_, ba, bb) =>
              24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * x r).sum +
            (t211BSpecs.map fun (r, a, b_, ba, bb) =>
              24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * (1 - x r)).sum +
            (∑ r : Fin 7, ∑ r2 : Fin 7, if r2 = r then 0 else
              24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r)))) := by ring
      rw [hrew, h1, h2]
      calc _ ≤ (∑ ks : Fin 7 → Fin 3, bern7 t ks * (d4IntL (bP b ks) (bQ b ks) : ℝ)) +
               (∑ ks : Fin 7 → Fin 3, bern7 t ks * ((32 * b.K ^ 2 * ∑ r : Fin 7, bPQ b ks r : Int) : ℝ)) +
               (∑ ks : Fin 7 → Fin 3, bern7 t ks *
                 ((∑ r : Fin 7, ceilMaxQuad01 (arIntL (bP b ks) (bQ b ks) (bPQ b ks) r)
                   (brIntL (bP b ks) (bQ b ks) (bPQ b ks) r)
                   (crIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) r) : Int) : ℝ)) := by linarith
        _ = _ := by simp only [← Finset.sum_add_distrib, ← mul_add]; refine Finset.sum_congr rfl fun ks _ => by push_cast; ring
    have hden_pos : (0 : ℝ) < (f0Den : ℝ) := by exact_mod_cast hden
    have hbound_sum : ∑ ks : Fin 7 → Fin 3, bern7 t ks *
        ((d4IntL (bP b ks) (bQ b ks) + 32 * b.K ^ 2 * (∑ r : Fin 7, bPQ b ks r) +
          ∑ r : Fin 7, ceilMaxQuad01 (arIntL (bP b ks) (bQ b ks) (bPQ b ks) r)
            (brIntL (bP b ks) (bQ b ks) (bPQ b ks) r)
            (crIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) r) : Int) : ℝ) ≤
        ((f0Num : ℝ) / (f0Den : ℝ)) * (16 * (b.K : ℝ) ^ 4) := by
      calc _ ≤ ∑ ks : Fin 7 → Fin 3, bern7 t ks * (((f0Num : ℝ) / (f0Den : ℝ)) * (16 * (b.K : ℝ) ^ 4)) := by
            refine Finset.sum_le_sum fun ks _ => mul_le_mul_of_nonneg_left ?_ (bern7_nonneg ht0 ht1 ks)
            have h1 := (hks_ok ks).1
            have h1R : (f0Den : ℝ) * ((d4IntL (bP b ks) (bQ b ks) + 32 * b.K ^ 2 * (∑ r : Fin 7, bPQ b ks r) +
                ∑ r : Fin 7, ceilMaxQuad01 (arIntL (bP b ks) (bQ b ks) (bPQ b ks) r)
                  (brIntL (bP b ks) (bQ b ks) (bPQ b ks) r)
                  (crIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) r) : Int) : ℝ) ≤
                (f0Num : ℝ) * (16 * (b.K : ℝ) ^ 4) := by exact_mod_cast h1
            rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]; linarith
        _ = ((f0Num : ℝ) / (f0Den : ℝ)) * (16 * (b.K : ℝ) ^ 4) := by
            rw [← Finset.sum_mul, bern7_sum_one, one_mul]
    nlinarith only [h16, hbound_sum, hS_pos]
  have hFk_ub : ∀ k : Fin 7, Fk k ≤ (m1Max : ℝ) := by
    intro k
    have h16 : (16 * (b.K : ℝ) ^ 4) * Fk k ≤ ∑ ks : Fin 7 → Fin 3, bern7 t ks *
        ((d4kIntL (bP b ks) (bQ b ks) k + 128 * b.K ^ 2 * bPQ b ks k +
          ∑ r : Fin 7, ceilMaxQuad01 (arkIntL (bP b ks) (bQ b ks) (bPQ b ks) k r)
            (brkIntL (bP b ks) (bQ b ks) (bPQ b ks) k r)
            (crkIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) k r) : Int) : ℝ) := by
      have h1 : (16 * (b.K : ℝ) ^ 4) * (d4Specs.map fun (a, b_, c, d, g0, g1, g2) =>
          if k = a ∨ k = b_ ∨ k = c ∨ k = d then
            24 * (maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2) else 0).sum =
          ∑ ks : Fin 7 → Fin 3, bern7 t ks * (d4kIntL (bP b ks) (bQ b ks) k : ℝ) := by
        have hL : ∀ L : List (Fin 7 × Fin 7 × Fin 7 × Fin 7 × Nat × Nat × Nat),
            (∀ s ∈ L, let (a, b_, c, d, _, _, _) := s; a ≠ b_ ∧ a ≠ c ∧ a ≠ d ∧ b_ ≠ c ∧ b_ ≠ d ∧ c ≠ d) →
            (16 * (b.K : ℝ) ^ 4) * (L.map fun (a, b_, c, d, g0, g1, g2) =>
              if k = a ∨ k = b_ ∨ k = c ∨ k = d then
                24 * (maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2) else 0).sum =
            ∑ ks : Fin 7 → Fin 3, bern7 t ks * ((L.map fun (a, b_, c, d, g0, g1, g2) =>
              if k = a ∨ k = b_ ∨ k = c ∨ k = d then
                24 * (maskFac4I (bP b ks) (bQ b ks) a b_ c d g0 + maskFac4I (bP b ks) (bQ b ks) a b_ c d g1 +
                      maskFac4I (bP b ks) (bQ b ks) a b_ c d g2) else 0).sum : ℝ) := by
          intro L hL; induction L with
          | nil => simp
          | cons s tl ih =>
              rcases s with ⟨a, b_, c, d, g0, g1, g2⟩
              have hd := hL _ List.mem_cons_self
              have htl := ih (fun s' hs' => hL s' (List.mem_cons_of_mem _ hs'))
              simp only [List.map_cons, List.sum_cons, Int.cast_add]
              rw [mul_add (16 * (b.K : ℝ) ^ 4), bern7_sum_add, htl]; refine congrArg (· + _) ?_
              by_cases hmem : k = a ∨ k = b_ ∨ k = c ∨ k = d
              · simp only [hmem, ↓reduceIte]
                have hm0 := bern7_maskFac4 b hv hpt hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 g0
                have hm1 := bern7_maskFac4 b hv hpt hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 g1
                have hm2 := bern7_maskFac4 b hv hpt hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 g2
                have hl : (16 * (b.K : ℝ) ^ 4) * (24 * (maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2)) =
                    24 * ((16 * (b.K : ℝ) ^ 4) * maskFac4R p a b_ c d g0 + (16 * (b.K : ℝ) ^ 4) * maskFac4R p a b_ c d g1 +
                          (16 * (b.K : ℝ) ^ 4) * maskFac4R p a b_ c d g2) := by ring
                rw [hl, hm0, hm1, hm2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
                refine Finset.sum_congr rfl fun ks _ => by push_cast; ring
              · simp [hmem]
        rw [hL d4Specs d4Specs_distinct]
        refine Finset.sum_congr rfl fun ks _ => congrArg (bern7 t ks * ·) ?_
        unfold d4kIntL; rw [int_cast_list_map_sum]; exact congrArg List.sum (List.map_congr_left fun ⟨a, b_, c, d, g0, g1, g2⟩ _ => by dsimp only; push_cast; rfl)
      have h2 : (16 * (b.K : ℝ) ^ 4) * (16 * p k * (1 - p k)) =
          ∑ ks : Fin 7 → Fin 3, bern7 t ks * ((128 * b.K ^ 2 * bPQ b ks k : Int) : ℝ) := by
        have hpq := bern7_pq_expand b hv hpt k
        have hl : (16 * (b.K : ℝ) ^ 4) * (16 * p k * (1 - p k)) = 16 * ((16 * (b.K : ℝ) ^ 4) * (p k * (1 - p k))) := by ring
        rw [hl, hpq, Finset.mul_sum]; refine Finset.sum_congr rfl fun ks _ => by push_cast; ring
      have hA : (16 * (b.K : ℝ) ^ 4) * (t211ASpecs.map fun (r, a, b_, ba, bb) =>
          let m : ℝ := (if r = k then 2 else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)
          m * (24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * x r)).sum =
          ∑ ks : Fin 7 → Fin 3, bern7 t ks * (∑ r : Fin 7, x r * (arkIntL (bP b ks) (bQ b ks) (bPQ b ks) k r : ℝ)) := by
        have hL : ∀ L : List (Fin 7 × Fin 7 × Fin 7 × Bool × Bool),
            (∀ s ∈ L, let (r, a, b_, _, _) := s; r ≠ a ∧ r ≠ b_ ∧ a ≠ b_) →
            (16 * (b.K : ℝ) ^ 4) * (L.map fun (r, a, b_, ba, bb) =>
              ((if r = k then (2 : ℝ) else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)) *
              (24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * x r)).sum =
            ∑ ks : Fin 7 → Fin 3, bern7 t ks * ∑ r : Fin 7, x r *
              ((L.map fun (r', a, b_, ba, bb) =>
                if r' = r then
                  ((if r' = k then (2 : Int) else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)) *
                  (48 * bPQ b ks r' * bitFacI (bP b ks) (bQ b ks) a ba * bitFacI (bP b ks) (bQ b ks) b_ bb)
                else 0).sum : ℝ) := by
          intro L hL; induction L with
          | nil => simp
          | cons s tl ih =>
              rcases s with ⟨r0, a, b_, ba, bb⟩
              have hd := hL _ List.mem_cons_self
              have htl := ih (fun s' hs' => hL s' (List.mem_cons_of_mem _ hs'))
              simp only [List.map_cons, List.sum_cons, Int.cast_add]
              rw [mul_add (16 * (b.K : ℝ) ^ 4), bern7_sum_r_add, htl]
              refine congr (congrArg (· + ·) ?_) (Finset.sum_congr rfl fun ks _ =>
                congrArg (bern7 t ks * ·) (Finset.sum_congr rfl fun r _ => congrArg (x r * ·) rfl))
              have he := bern7_t211_expand b hv hpt hd.1 hd.2.1 hd.2.2 ba bb
              let mI : Int := (if r0 = k then 2 else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)
              have hmR : ((if r0 = k then (2 : ℝ) else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)) = (mI : ℝ) := by
                dsimp [mI]; split_ifs <;> norm_num
              have hl : (16 * (b.K : ℝ) ^ 4) * ((mI : ℝ) * (24 * (p r0 * (1 - p r0)) * bitFacR p a ba * bitFacR p b_ bb * x r0)) =
                  ((mI : ℝ) * 24 * x r0) * ((16 * (b.K : ℝ) ^ 4) * (p r0 * (1 - p r0) * bitFacR p a ba * bitFacR p b_ bb)) := by ring
              rw [hmR, hl, he, Finset.mul_sum]
              refine Finset.sum_congr rfl fun ks _ => ?_
              have h1 : ∀ r : Fin 7, x r *
                  ((if r0 = r then
                      ((if r0 = k then (2 : Int) else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)) *
                      (48 * bPQ b ks r0 * bitFacI (bP b ks) (bQ b ks) a ba * bitFacI (bP b ks) (bQ b ks) b_ bb)
                    else 0 : Int) : ℝ) =
                  if r0 = r then x r * ((mI * (48 * bPQ b ks r0 * bitFacI (bP b ks) (bQ b ks) a ba * bitFacI (bP b ks) (bQ b ks) b_ bb) : Int) : ℝ) else 0 := by
                intro r; by_cases hrr : r0 = r
                · simp only [hrr, ↓reduceIte]; rfl
                · simp only [hrr, ↓reduceIte, Int.cast_zero, mul_zero]
              rw [Finset.sum_congr rfl (fun r _ => h1 r)]
              simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Int.cast_mul, Int.cast_ofNat]
              ring
        dsimp only; rw [hL t211ASpecs t211ASpecs_distinct]
        refine Finset.sum_congr rfl fun ks _ => congrArg (bern7 t ks * ·) (Finset.sum_congr rfl fun r _ => congrArg (x r * ·) ?_)
        unfold arkIntL; rw [int_cast_list_map_sum]; exact congrArg List.sum (List.map_congr_left fun ⟨r', a, b_, ba, bb⟩ _ => by dsimp only; push_cast; rfl)
      have hB : (16 * (b.K : ℝ) ^ 4) * (t211BSpecs.map fun (r, a, b_, ba, bb) =>
          let m : ℝ := (if r = k then 2 else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)
          m * (24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * (1 - x r))).sum =
          ∑ ks : Fin 7 → Fin 3, bern7 t ks * (∑ r : Fin 7, (1 - x r) * (brkIntL (bP b ks) (bQ b ks) (bPQ b ks) k r : ℝ)) := by
        have hL : ∀ L : List (Fin 7 × Fin 7 × Fin 7 × Bool × Bool),
            (∀ s ∈ L, let (r, a, b_, _, _) := s; r ≠ a ∧ r ≠ b_ ∧ a ≠ b_) →
            (16 * (b.K : ℝ) ^ 4) * (L.map fun (r, a, b_, ba, bb) =>
              ((if r = k then (2 : ℝ) else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)) *
              (24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * (1 - x r))).sum =
            ∑ ks : Fin 7 → Fin 3, bern7 t ks * ∑ r : Fin 7, (1 - x r) *
              ((L.map fun (r', a, b_, ba, bb) =>
                if r' = r then
                  ((if r' = k then (2 : Int) else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)) *
                  (48 * bPQ b ks r' * bitFacI (bP b ks) (bQ b ks) a ba * bitFacI (bP b ks) (bQ b ks) b_ bb)
                else 0).sum : ℝ) := by
          intro L hL; induction L with
          | nil => simp
          | cons s tl ih =>
              rcases s with ⟨r0, a, b_, ba, bb⟩
              have hd := hL _ List.mem_cons_self
              have htl := ih (fun s' hs' => hL s' (List.mem_cons_of_mem _ hs'))
              simp only [List.map_cons, List.sum_cons, Int.cast_add]
              rw [mul_add (16 * (b.K : ℝ) ^ 4), bern7_sum_r_add, htl]
              refine congr (congrArg (· + ·) ?_) (Finset.sum_congr rfl fun ks _ =>
                congrArg (bern7 t ks * ·) (Finset.sum_congr rfl fun r _ => congrArg ((1 - x r) * ·) rfl))
              have he := bern7_t211_expand b hv hpt hd.1 hd.2.1 hd.2.2 ba bb
              let mI : Int := (if r0 = k then 2 else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)
              have hmR : ((if r0 = k then (2 : ℝ) else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)) = (mI : ℝ) := by
                dsimp [mI]; split_ifs <;> norm_num
              have hl : (16 * (b.K : ℝ) ^ 4) * ((mI : ℝ) * (24 * (p r0 * (1 - p r0)) * bitFacR p a ba * bitFacR p b_ bb * (1 - x r0))) =
                  ((mI : ℝ) * 24 * (1 - x r0)) * ((16 * (b.K : ℝ) ^ 4) * (p r0 * (1 - p r0) * bitFacR p a ba * bitFacR p b_ bb)) := by ring
              rw [hmR, hl, he, Finset.mul_sum]
              refine Finset.sum_congr rfl fun ks _ => ?_
              have h1 : ∀ r : Fin 7, (1 - x r) *
                  ((if r0 = r then
                      ((if r0 = k then (2 : Int) else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)) *
                      (48 * bPQ b ks r0 * bitFacI (bP b ks) (bQ b ks) a ba * bitFacI (bP b ks) (bQ b ks) b_ bb)
                    else 0 : Int) : ℝ) =
                  if r0 = r then (1 - x r) * ((mI * (48 * bPQ b ks r0 * bitFacI (bP b ks) (bQ b ks) a ba * bitFacI (bP b ks) (bQ b ks) b_ bb) : Int) : ℝ) else 0 := by
                intro r; by_cases hrr : r0 = r
                · simp only [hrr, ↓reduceIte]; rfl
                · simp only [hrr, ↓reduceIte, Int.cast_zero, mul_zero]
              rw [Finset.sum_congr rfl (fun r _ => h1 r)]
              simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Int.cast_mul, Int.cast_ofNat]
              ring
        dsimp only; rw [hL t211BSpecs t211BSpecs_distinct]
        refine Finset.sum_congr rfl fun ks _ => congrArg (bern7 t ks * ·) (Finset.sum_congr rfl fun r _ => congrArg ((1 - x r) * ·) ?_)
        unfold brkIntL; rw [int_cast_list_map_sum]; exact congrArg List.sum (List.map_congr_left fun ⟨r', a, b_, ba, bb⟩ _ => by dsimp only; push_cast; rfl)
      have hC : (16 * (b.K : ℝ) ^ 4) * (∑ r : Fin 7, ∑ r2 : Fin 7, if r2 = r then 0 else
          let m : ℝ := (if r = k then 3 else 0) + (if r2 = k then 1 else 0)
          m * (24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r)))) ≤
          ∑ ks : Fin 7 → Fin 3, bern7 t ks * (∑ r : Fin 7, x r * (1 - x r) * (crkIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) k r : ℝ)) := by
        rw [Finset.mul_sum]
        have hrr : ∀ r : Fin 7, (16 * (b.K : ℝ) ^ 4) * (∑ r2 : Fin 7, if r2 = r then 0 else
            let m : ℝ := (if r = k then 3 else 0) + (if r2 = k then 1 else 0)
            m * (24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r)))) ≤
            ∑ ks : Fin 7 → Fin 3, bern7 t ks * (x r * (1 - x r) * (crkIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) k r : ℝ)) := by
          intro r; rw [Finset.mul_sum]
          have hstep : ∀ r2 : Fin 7, (16 * (b.K : ℝ) ^ 4) * (if r2 = r then 0 else
              let m : ℝ := (if r = k then 3 else 0) + (if r2 = k then 1 else 0)
              m * (24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r)))) ≤
              ∑ ks : Fin 7 → Fin 3, bern7 t ks * (x r * (1 - x r) *
                ((if r2 = r then 0 else ((if r = k then (3 : Int) else 0) + (if r2 = k then 1 else 0)) *
                  (96 * (if P7.adj r r2 then bP2Q b ks r * bQ b ks r2 else bPQ2 b ks r * bP b ks r2)) : Int) : ℝ)) := by
            intro r2; by_cases hne : r2 = r
            · simp [hne]
            · simp only [hne, ↓reduceIte]
              have hcr := bern7_cr_ub b hv ht0 ht1 hpt hne
              let mI : Int := (if r = k then 3 else 0) + (if r2 = k then 1 else 0)
              have hmR : ((if r = k then (3 : ℝ) else 0) + (if r2 = k then 1 else 0)) = (mI : ℝ) := by
                dsimp [mI]; split_ifs <;> norm_num
              have hm_nn : (0 : ℝ) ≤ (mI : ℝ) := by dsimp [mI]; split_ifs <;> norm_num
              have hxnn : 0 ≤ (mI : ℝ) * 24 * (x r * (1 - x r)) :=
                mul_nonneg (mul_nonneg hm_nn (by norm_num)) (mul_nonneg (hx0 r) (by linarith [hx1 r]))
              have hl : (16 * (b.K : ℝ) ^ 4) * ((mI : ℝ) * (24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r)))) =
                  ((mI : ℝ) * 24 * (x r * (1 - x r))) * ((16 * (b.K : ℝ) ^ 4) * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2)) := by ring
              rw [hmR, hl]
              calc _ ≤ ((mI : ℝ) * 24 * (x r * (1 - x r))) * _ := mul_le_mul_of_nonneg_left hcr hxnn
                _ = _ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ks _ => by dsimp only [mI]; split_ifs <;> push_cast <;> ring
          calc _ ≤ ∑ r2 : Fin 7, ∑ ks : Fin 7 → Fin 3, bern7 t ks * (x r * (1 - x r) *
                ((if r2 = r then 0 else ((if r = k then (3 : Int) else 0) + (if r2 = k then 1 else 0)) *
                  (96 * (if P7.adj r r2 then bP2Q b ks r * bQ b ks r2 else bPQ2 b ks r * bP b ks r2)) : Int) : ℝ)) :=
                Finset.sum_le_sum fun r2 _ => hstep r2
            _ = _ := by
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ks _ => ?_
                unfold crkIntL; push_cast; simp only [← Finset.mul_sum]
        calc _ ≤ ∑ r : Fin 7, ∑ ks : Fin 7 → Fin 3, bern7 t ks * (x r * (1 - x r) * (crkIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) k r : ℝ)) :=
              Finset.sum_le_sum fun r _ => hrr r
          _ = _ := by rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ks _ => by rw [← Finset.mul_sum]
      dsimp only [Fk]
      rw [mul_add, mul_add, mul_add, mul_add, h1, h2, hA, hB]
      calc _ ≤ (∑ ks : Fin 7 → Fin 3, bern7 t ks * (d4kIntL (bP b ks) (bQ b ks) k : ℝ)) +
               (∑ ks : Fin 7 → Fin 3, bern7 t ks * ((128 * b.K ^ 2 * bPQ b ks k : Int) : ℝ)) +
               (∑ ks : Fin 7 → Fin 3, bern7 t ks * ∑ r : Fin 7, x r * (arkIntL (bP b ks) (bQ b ks) (bPQ b ks) k r : ℝ)) +
               (∑ ks : Fin 7 → Fin 3, bern7 t ks * ∑ r : Fin 7, (1 - x r) * (brkIntL (bP b ks) (bQ b ks) (bPQ b ks) k r : ℝ)) +
               (∑ ks : Fin 7 → Fin 3, bern7 t ks * ∑ r : Fin 7, x r * (1 - x r) * (crkIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) k r : ℝ)) := by linarith
        _ = ∑ ks : Fin 7 → Fin 3, bern7 t ks *
              ((d4kIntL (bP b ks) (bQ b ks) k : ℝ) + ((128 * b.K ^ 2 * bPQ b ks k : Int) : ℝ) +
               ∑ r : Fin 7, (x r * (arkIntL (bP b ks) (bQ b ks) (bPQ b ks) k r : ℝ) +
                 (1 - x r) * (brkIntL (bP b ks) (bQ b ks) (bPQ b ks) k r : ℝ) +
                 x r * (1 - x r) * (crkIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) k r : ℝ))) := by
              simp only [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun ks _ => ?_
              rw [← mul_add, ← mul_add, ← mul_add, ← mul_add]
              congr 1
              have h3s : (∑ r : Fin 7, x r * (arkIntL (bP b ks) (bQ b ks) (bPQ b ks) k r : ℝ)) +
                  (∑ r : Fin 7, (1 - x r) * (brkIntL (bP b ks) (bQ b ks) (bPQ b ks) k r : ℝ)) +
                  (∑ r : Fin 7, x r * (1 - x r) * (crkIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) k r : ℝ)) =
                  ∑ r : Fin 7, (x r * (arkIntL (bP b ks) (bQ b ks) (bPQ b ks) k r : ℝ) +
                    (1 - x r) * (brkIntL (bP b ks) (bQ b ks) (bPQ b ks) k r : ℝ) +
                    x r * (1 - x r) * (crkIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) k r : ℝ)) := by
                simp only [← Finset.sum_add_distrib]
              linarith
        _ ≤ _ := by
              refine Finset.sum_le_sum fun ks _ => mul_le_mul_of_nonneg_left ?_ (bern7_nonneg ht0 ht1 ks)
              push_cast
              have hq : ∑ r : Fin 7, (x r * (arkIntL (bP b ks) (bQ b ks) (bPQ b ks) k r : ℝ) +
                  (1 - x r) * (brkIntL (bP b ks) (bQ b ks) (bPQ b ks) k r : ℝ) +
                  x r * (1 - x r) * (crkIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) k r : ℝ)) ≤
                  ∑ r : Fin 7, (ceilMaxQuad01 (arkIntL (bP b ks) (bQ b ks) (bPQ b ks) k r)
                    (brkIntL (bP b ks) (bQ b ks) (bPQ b ks) k r)
                    (crkIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) k r) : ℝ) :=
                Finset.sum_le_sum fun r _ => quad01_le_ceilMaxQuad01 _ _ _
                  (crkIntL_nonneg (fun j => uP_nonneg (hv.2 j).1 (hv.2 j).2.1 _)
                    (fun j => uQ_nonneg (hv.2 j).2.1 (hv.2 j).2.2 _)
                    (fun j => uP2Q_nonneg (hv.2 j).1 (hv.2 j).2.1 (hv.2 j).2.2 _)
                    (fun j => uPQ2_nonneg (hv.2 j).1 (hv.2 j).2.1 (hv.2 j).2.2 _) k r)
                  (hx0 r) (hx1 r)
              linarith
    have hbound_sum : ∑ ks : Fin 7 → Fin 3, bern7 t ks *
        ((d4kIntL (bP b ks) (bQ b ks) k + 128 * b.K ^ 2 * bPQ b ks k +
          ∑ r : Fin 7, ceilMaxQuad01 (arkIntL (bP b ks) (bQ b ks) (bPQ b ks) k r)
            (brkIntL (bP b ks) (bQ b ks) (bPQ b ks) k r)
            (crkIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) k r) : Int) : ℝ) ≤
        (m1Max : ℝ) * (16 * (b.K : ℝ) ^ 4) := by
      calc _ ≤ ∑ ks : Fin 7 → Fin 3, bern7 t ks * ((m1Max : ℝ) * (16 * (b.K : ℝ) ^ 4)) := by
            refine Finset.sum_le_sum fun ks _ => mul_le_mul_of_nonneg_left ?_ (bern7_nonneg ht0 ht1 ks)
            exact_mod_cast (hks_ok ks).2 k
        _ = (m1Max : ℝ) * (16 * (b.K : ℝ) ^ 4) := by rw [← Finset.sum_mul, bern7_sum_one, one_mul]
    nlinarith only [h16, hbound_sum, hS_pos]
  have hsum_dPos : ∑ k : Fin 7, dPos k ≤ (131 / 100 : ℝ) * D := sum_pos_dev_le hwsum hbal
  have hFk_sum : ∑ k : Fin 7, dPos k * Fk k ≤ (m1Max : ℝ) * ((131 / 100 : ℝ) * D) := by
    have hm1_nn : 0 ≤ (m1Max : ℝ) := by
      have h0 := hFk_ub 0
      have hFk0_nn : 0 ≤ Fk 0 := by
        dsimp only [Fk]
        have h1 : 0 ≤ (d4Specs.map fun (a, b_, c, d, g0, g1, g2) =>
            if (0 : Fin 7) = a ∨ 0 = b_ ∨ 0 = c ∨ 0 = d then
              24 * (maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2) else 0).sum := by
          apply List.sum_nonneg; intro y hy; rcases List.mem_map.mp hy with ⟨⟨a, b_, c, d, g0, g1, g2⟩, _, rfl⟩
          dsimp only; split_ifs <;> linarith [hmask_nn a b_ c d g0, hmask_nn a b_ c d g1, hmask_nn a b_ c d g2]
        have h2 : 0 ≤ 16 * p 0 * (1 - p 0) := by
          have := (hp_range 0).1; have : 0 ≤ 1 - p 0 := by linarith [(hp_range 0).2]
          positivity
        have hbf : ∀ j bit, 0 ≤ bitFacR p j bit := fun j bit => by unfold bitFacR; split_ifs <;> linarith [(hp_range j).1, (hp_range j).2]
        have h3 : 0 ≤ (t211ASpecs.map fun (r, a, b_, ba, bb) =>
            let m : ℝ := (if r = 0 then 2 else 0) + (if a = 0 then 1 else 0) + (if b_ = 0 then 1 else 0)
            m * (24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * x r)).sum := by
          apply List.sum_nonneg; intro y hy; rcases List.mem_map.mp hy with ⟨⟨r, a, b_, ba, bb⟩, _, rfl⟩
          have hm : 0 ≤ (if r = (0 : Fin 7) then (2 : ℝ) else 0) + (if a = 0 then 1 else 0) + (if b_ = 0 then 1 else 0) := by
            split_ifs <;> norm_num
          exact mul_nonneg hm (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (hp_range r).1 (by linarith [(hp_range r).2]))) (hbf a ba)) (hbf b_ bb)) (hx0 r))
        have h4 : 0 ≤ (t211BSpecs.map fun (r, a, b_, ba, bb) =>
            let m : ℝ := (if r = 0 then 2 else 0) + (if a = 0 then 1 else 0) + (if b_ = 0 then 1 else 0)
            m * (24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * (1 - x r))).sum := by
          apply List.sum_nonneg; intro y hy; rcases List.mem_map.mp hy with ⟨⟨r, a, b_, ba, bb⟩, _, rfl⟩
          have hm : 0 ≤ (if r = (0 : Fin 7) then (2 : ℝ) else 0) + (if a = 0 then 1 else 0) + (if b_ = 0 then 1 else 0) := by
            split_ifs <;> norm_num
          exact mul_nonneg hm (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (hp_range r).1 (by linarith [(hp_range r).2]))) (hbf a ba)) (hbf b_ bb)) (by linarith [hx1 r]))
        have h5 : 0 ≤ ∑ r : Fin 7, ∑ r2 : Fin 7, if r2 = r then 0 else
            let m : ℝ := (if r = 0 then 3 else 0) + (if r2 = 0 then 1 else 0)
            m * (24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r))) := by
          refine Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun r2 _ => ?_
          by_cases hrr : r2 = r
          · simp [hrr]
          · simp only [hrr, ↓reduceIte]
            have hm : 0 ≤ (if r = (0 : Fin 7) then (3 : ℝ) else 0) + (if r2 = 0 then 1 else 0) := by split_ifs <;> norm_num
            have hxnn : 0 ≤ x r * (1 - x r) := mul_nonneg (hx0 r) (by linarith [hx1 r])
            have hpr := hp_range r; have hpr2 := hp_range r2
            have h1 : 0 ≤ 1 - p r := by linarith [hpr.2]
            have h2 : 0 ≤ 1 - p r2 := by linarith [hpr2.2]
            have h3 : 0 ≤ p r := hpr.1
            have h4' : 0 ≤ p r2 := hpr2.1
            exact mul_nonneg hm (by split_ifs <;> positivity)
        linarith
      linarith
    calc ∑ k : Fin 7, dPos k * Fk k
        ≤ ∑ k : Fin 7, dPos k * (m1Max : ℝ) := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hFk_ub k) (hdPos_nn k)
      _ = (∑ k : Fin 7, dPos k) * (m1Max : ℝ) := (Finset.sum_mul _ _ _).symm
      _ ≤ ((131 / 100 : ℝ) * D) * (m1Max : ℝ) := mul_le_mul_of_nonneg_right hsum_dPos hm1_nn
      _ = (m1Max : ℝ) * ((131 / 100 : ℝ) * D) := mul_comm _ _
  have h1 : (1 / 343 : ℝ) * fac * (∑ k : Fin 7, dPos k * Fk k) ≤
      ((m1Max : ℝ) / 343) * ((131 / 100 : ℝ) * D) * fac := by
    have := mul_le_mul_of_nonneg_left hFk_sum (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 343) hfac_nn)
    linarith
  dsimp only [fac] at hpoly_split h1
  linarith only [hpoly_split, hF0_ub, h1]

set_option maxHeartbeats 1600000 in
/-- Shared core master lemma for `polyReor w p x`:
expands `2401 * 16 * K^4 * polyReor w p x` into the 7D Bernstein expectation of `evalGwCoreList`:
for EVERY `D ∈ [0, 1/60]`, `eb ≥ 0`, `w` with `∑ w_j = 1 - eb` and `∑ (w_j - 1/7)^2 ≤ D^2`, `p ∈ b`, `x ∈ [0,1]^7`:
  `2401 * (16 * K^4) * polyReor w p x ≤ ∑ ks, bern7 t ks * (g17 + (D/2)*√s2 + qI*D^2 + (|c14|/2)*eb)`. -/
lemma polyReor_le_bern7_gw {b : BoxSpec} (hv : b.valid) {w p x : Fin 7 → ℝ} {D eb : ℝ}
    (hD0 : 0 ≤ D) (hD : D ≤ 1 / 60) (heb0 : 0 ≤ eb)
    (hwsum : ∑ j : Fin 7, w j = 1 - eb) (hbal : ∑ j : Fin 7, (w j - 1 / 7) ^ 2 ≤ D ^ 2)
    (hp : b.mem p) (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j ≤ 1) :
    ∃ t : Fin 7 → ℝ, (∀ j, 0 ≤ t j ∧ t j ≤ 1) ∧
      (∀ j, p j = (1 - t j) * ((b.A j : ℝ) / b.K) + t j * ((b.B j : ℝ) / b.K)) ∧
      2401 * (16 * (b.K : ℝ) ^ 4) * polyReor w p x ≤
        ∑ ks : Fin 7 → Fin 3, bern7 t ks *
          (let (g17, mD4, mRep, f40, c14, s2, _bs2K) :=
             evalGwCoreList b.K (bP b ks) (bQ b ks) (bPQ b ks) (bP2Q b ks) (bPQ2 b ks)
           (g17 : ℝ) + (D / 2) * Real.sqrt (s2 : ℝ) +
           ((98 * mD4 + 245 * mRep + 75 * f40 : Int) : ℝ) * D ^ 2 +
           ((c14.natAbs : Int) : ℝ) / 2 * eb) := by
  rcases b.exists_params hv hp with ⟨t, ht, hpt⟩
  refine ⟨t, ht, hpt, ?_⟩
  have ht0 : ∀ j, 0 ≤ t j := fun j => (ht j).1
  have ht1 : ∀ j, t j ≤ 1 := fun j => (ht j).2
  have hK : (0 : ℝ) < b.K := by exact_mod_cast hv.1
  let δ (j : Fin 7) : ℝ := w j - 1 / 7
  have hw_eq : ∀ j, w j = 1 / 7 + δ j := fun j => by dsimp [δ]; ring
  have hsum_δ : ∑ j : Fin 7, δ j = -eb := by
    dsimp [δ]; rw [Finset.sum_sub_distrib]; norm_num; linarith
  have hsum_δ2 : ∑ j : Fin 7, δ j ^ 2 ≤ D ^ 2 := hbal
  have hp_range : ∀ j, 0 ≤ p j ∧ p j ≤ 1 := by
    intro j
    have hA' : (0 : ℝ) ≤ b.A j := by exact_mod_cast (hv.2 j).1
    have hBK' : (b.B j : ℝ) ≤ b.K := by exact_mod_cast (hv.2 j).2.2
    exact ⟨le_trans (div_nonneg hA' (le_of_lt hK)) (hp j).1, le_trans (hp j).2 ((div_le_one hK).mpr hBK')⟩
  have hmask_nn : ∀ a b_ c d m, 0 ≤ maskFac4R p a b_ c d m := by
    intro a b_ c d m; unfold maskFac4R bitFacR
    have hbf : ∀ j (bit : Bool), 0 ≤ (if bit then p j else 1 - p j) := fun j bit => by
      split_ifs <;> linarith [(hp_range j).1, (hp_range j).2]
    exact mul_nonneg (mul_nonneg (mul_nonneg (hbf a _) (hbf b_ _)) (hbf c _)) (hbf d _)
  have hbf_nn : ∀ j bit, 0 ≤ bitFacR p j bit := fun j bit => by
    unfold bitFacR; split_ifs <;> linarith [(hp_range j).1, (hp_range j).2]
  -- Exact bound `gsum ≤ 1` for every quad in `d4Specs` (so `gsum - 1 ≤ 0`, hence `|gsum - 1| = 1 - gsum`)!
  have hgsum_le1 : ∀ s ∈ d4Specs,
      let (a, b_, c, d, g0, g1, g2) := s
      maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2 ≤ 1 := by
    intro s hs
    have hdist3 : ∀ s' ∈ d4Specs, let (_, _, _, _, g0, g1, g2) := s'; g0 < 16 ∧ g1 < 16 ∧ g2 < 16 ∧ g0 ≠ g1 ∧ g0 ≠ g2 ∧ g1 ≠ g2 := by decide
    rcases s with ⟨a, b_, c, d, g0, g1, g2⟩
    have hd3 := hdist3 _ hs
    -- Every `maskFac4R p a b_ c d m` (`m ∈ Fin 16`) is a probability term summing to `1` over `Fin 16`!
    have hsum16 : ∑ m : Fin 16, maskFac4R p a b_ c d m.val = 1 := sum_maskFac4R p a b_ c d
    have hsub : ({⟨g0, hd3.1⟩, ⟨g1, hd3.2.1⟩, ⟨g2, hd3.2.2.1⟩} : Finset (Fin 16)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => hmask_nn a b_ c d m.val)
    rw [hsum16] at hle
    have hne01 : (⟨g0, hd3.1⟩ : Fin 16) ≠ ⟨g1, hd3.2.1⟩ := fun h => hd3.2.2.2.1 (congrArg Fin.val h)
    have hne02 : (⟨g0, hd3.1⟩ : Fin 16) ≠ ⟨g2, hd3.2.2.1⟩ := fun h => hd3.2.2.2.2.1 (congrArg Fin.val h)
    have hne12 : (⟨g1, hd3.2.1⟩ : Fin 16) ≠ ⟨g2, hd3.2.2.1⟩ := fun h => hd3.2.2.2.2.2 (congrArg Fin.val h)
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      hne01, hne02, hne12, or_self, not_false_eq_true] at hle
    linarith
  -- Step 1: Expand `2401 * polyReor w p x` around `w = 1/7` using `prod4_taylor_*`:
  --   `2401 * polyReor w p x ≤ G0 + ∑_k (7 * δ k) * Hk k + (98 * MD4 + 245 * MRep + 75 * F40) * D^2`!
  let G0 : ℝ :=
    (d4Specs.map fun (a, b_, c, d, g0, g1, g2) =>
      let gs := maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2
      if a ≠ 0 ∧ b_ ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 then 24 * (gs - 1) else 24 * gs).sum +
    (∑ r : Fin 7, if r = 0 then 0 else 4 * p r * (1 - p r)) +
    (t211ASpecs.map fun (r, a, b_, ba, bb) => 24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * x r).sum +
    (t211BSpecs.map fun (r, a, b_, ba, bb) => 24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * (1 - x r)).sum +
    (∑ r : Fin 7, ∑ r2 : Fin 7, if r2 = r then 0 else
      24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r)))
  let MD4 : ℝ :=
    (d4Specs.map fun (a, b_, c, d, g0, g1, g2) =>
      let gs := maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2
      if a ≠ 0 ∧ b_ ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 then 24 * (1 - gs) else 24 * gs).sum
  let F40R : ℝ := ∑ r : Fin 7, if r = 0 then 0 else 4 * p r * (1 - p r)
  let MRepR : ℝ :=
    F40R +
    (t211ASpecs.map fun (r, a, b_, ba, bb) => 24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * x r).sum +
    (t211BSpecs.map fun (r, a, b_, ba, bb) => 24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * (1 - x r)).sum +
    (∑ r : Fin 7, ∑ r2 : Fin 7, if r2 = r then 0 else
      24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r)))
  let Hk (k : Fin 7) : ℝ :=
    (d4Specs.map fun (a, b_, c, d, g0, g1, g2) =>
      if k = a ∨ k = b_ ∨ k = c ∨ k = d then
        let gs := maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2
        if a ≠ 0 ∧ b_ ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 then 24 * (gs - 1) else 24 * gs
      else 0).sum +
    (if k = 0 then 0 else 16 * p k * (1 - p k)) +
    (t211ASpecs.map fun (r, a, b_, ba, bb) =>
      let m : ℝ := (if r = k then 2 else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)
      m * (24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * x r)).sum +
    (t211BSpecs.map fun (r, a, b_, ba, bb) =>
      let m : ℝ := (if r = k then 2 else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)
      m * (24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * (1 - x r))).sum +
    (∑ r : Fin 7, ∑ r2 : Fin 7, if r2 = r then 0 else
      let m : ℝ := (if r = k then 3 else 0) + (if r2 = k then 1 else 0)
      m * (24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r))))
  have htaylor : 2401 * polyReor w p x ≤
      G0 + (∑ k : Fin 7, (7 * δ k) * Hk k) + (98 * MD4 + 245 * MRepR + 75 * F40R) * D ^ 2 := by
    have hsum_sub4 : ∀ a b_ c d : Fin 7, a ≠ b_ → a ≠ c → a ≠ d → b_ ≠ c → b_ ≠ d → c ≠ d →
        δ a ^ 2 + δ b_ ^ 2 + δ c ^ 2 + δ d ^ 2 ≤ D ^ 2 := by
      intro a b_ c d hab hac had hbc hbd hcd
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({a, b_, c, d} : Finset (Fin 7)))
        (fun i _ _ => sq_nonneg (δ i))
      simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
        hab, hac, had, hbc, hbd, hcd, or_self, not_false_eq_true] at hle
      linarith
    have hsum_sub3 : ∀ r a b_ : Fin 7, r ≠ a → r ≠ b_ → a ≠ b_ → δ r ^ 2 + δ a ^ 2 + δ b_ ^ 2 ≤ D ^ 2 := by
      intro r a b_ hra hrb hab
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({r, a, b_} : Finset (Fin 7)))
        (fun i _ _ => sq_nonneg (δ i))
      simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
        hra, hrb, hab, or_self, not_false_eq_true] at hle
      linarith
    have hsum_sub2 : ∀ r s : Fin 7, r ≠ s → δ r ^ 2 + δ s ^ 2 ≤ D ^ 2 := by
      intro r s hrs
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({r, s} : Finset (Fin 7)))
        (fun i _ _ => sq_nonneg (δ i))
      simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_singleton, hrs, not_false_eq_true] at hle
      linarith
    have hsum_sub1 : ∀ r : Fin 7, δ r ^ 2 ≤ D ^ 2 := fun r =>
      le_trans (Finset.single_le_sum (fun i _ => sq_nonneg (δ i)) (Finset.mem_univ r)) hsum_δ2
    -- Apply Taylor bound to each of the 5 parts of `2401 * polyReor w p x`!
    have hd4 : 2401 * (d4Specs.map fun (a, b_, c, d, g0, g1, g2) =>
        let gs := maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2
        if a ≠ 0 ∧ b_ ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 then 24 * w a * w b_ * w c * w d * (gs - 1)
        else 24 * w a * w b_ * w c * w d * gs).sum ≤
        (d4Specs.map fun (a, b_, c, d, g0, g1, g2) =>
          let gs := maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2
          if a ≠ 0 ∧ b_ ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 then 24 * (gs - 1) else 24 * gs).sum +
        (∑ k : Fin 7, (7 * δ k) * (d4Specs.map fun (a, b_, c, d, g0, g1, g2) =>
          if k = a ∨ k = b_ ∨ k = c ∨ k = d then
            let gs := maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2
            if a ≠ 0 ∧ b_ ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 then 24 * (gs - 1) else 24 * gs
          else 0).sum) + 98 * MD4 * D ^ 2 := by
      have hL : ∀ L : List (Fin 7 × Fin 7 × Fin 7 × Fin 7 × Nat × Nat × Nat),
          (∀ s ∈ L, let (a, b_, c, d, _, _, _) := s; a ≠ b_ ∧ a ≠ c ∧ a ≠ d ∧ b_ ≠ c ∧ b_ ≠ d ∧ c ≠ d) →
          (∀ s ∈ L, let (a, b_, c, d, g0, g1, g2) := s; maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2 ≤ 1) →
          2401 * (L.map fun (a, b_, c, d, g0, g1, g2) =>
            let gs := maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2
            if a ≠ 0 ∧ b_ ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 then 24 * w a * w b_ * w c * w d * (gs - 1)
            else 24 * w a * w b_ * w c * w d * gs).sum ≤
          (L.map fun (a, b_, c, d, g0, g1, g2) =>
            let gs := maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2
            if a ≠ 0 ∧ b_ ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 then 24 * (gs - 1) else 24 * gs).sum +
          (∑ k : Fin 7, (7 * δ k) * (L.map fun (a, b_, c, d, g0, g1, g2) =>
            if k = a ∨ k = b_ ∨ k = c ∨ k = d then
              let gs := maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2
              if a ≠ 0 ∧ b_ ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 then 24 * (gs - 1) else 24 * gs
            else 0).sum) +
          98 * (L.map fun (a, b_, c, d, g0, g1, g2) =>
            let gs := maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2
            if a ≠ 0 ∧ b_ ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 then 24 * (1 - gs) else 24 * gs).sum * D ^ 2 := by
        intro L hLd hLg; induction L with
        | nil => simp
        | cons s tl ih =>
            rcases s with ⟨a, b_, c, d, g0, g1, g2⟩
            have hd := hLd _ List.mem_cons_self
            have hg := hLg _ List.mem_cons_self
            have htl := ih (fun s' hs' => hLd s' (List.mem_cons_of_mem _ hs')) (fun s' hs' => hLg s' (List.mem_cons_of_mem _ hs'))
            simp only [List.map_cons, List.sum_cons]
            have hsplit_k : (∑ k : Fin 7, (7 * δ k) *
                ((if k = a ∨ k = b_ ∨ k = c ∨ k = d then
                    let gs := maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2
                    if a ≠ 0 ∧ b_ ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 then 24 * (gs - 1) else 24 * gs
                  else 0) +
                  (tl.map fun (a, b_, c, d, g0, g1, g2) =>
                    if k = a ∨ k = b_ ∨ k = c ∨ k = d then
                      let gs := maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2
                      if a ≠ 0 ∧ b_ ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 then 24 * (gs - 1) else 24 * gs
                    else 0).sum)) =
                (∑ k : Fin 7, (7 * δ k) * (if k = a ∨ k = b_ ∨ k = c ∨ k = d then
                    let gs := maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2
                    if a ≠ 0 ∧ b_ ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 then 24 * (gs - 1) else 24 * gs
                  else 0)) +
                (∑ k : Fin 7, (7 * δ k) * (tl.map fun (a, b_, c, d, g0, g1, g2) =>
                    if k = a ∨ k = b_ ∨ k = c ∨ k = d then
                      let gs := maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2
                      if a ≠ 0 ∧ b_ ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 then 24 * (gs - 1) else 24 * gs
                    else 0).sum) := by
              rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => mul_add _ _ _
            rw [hsplit_k, mul_add (2401 : ℝ), mul_add (98 : ℝ), add_mul _ _ (D ^ 2)]
            have ht4 := prod4_taylor_distinct hD0 hD (hsum_sub4 a b_ c d hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2)
            rw [abs_le] at ht4
            have hsumk : ∀ C : ℝ, (∑ k : Fin 7, (7 * δ k) * (if k = a ∨ k = b_ ∨ k = c ∨ k = d then C else 0)) =
                7 * (δ a + δ b_ + δ c + δ d) * C := by
              intro C
              have hS : (Finset.univ.filter fun k : Fin 7 => k = a ∨ k = b_ ∨ k = c ∨ k = d) = {a, b_, c, d} := by ext k; simp
              have h1 : (∑ k : Fin 7, (7 * δ k) * (if k = a ∨ k = b_ ∨ k = c ∨ k = d then C else 0)) =
                  (∑ k ∈ Finset.univ.filter (fun k : Fin 7 => k = a ∨ k = b_ ∨ k = c ∨ k = d), 7 * δ k) * C := by
                rw [Finset.sum_mul, Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
              rw [h1, hS]
              simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
                hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2, or_self, not_false_eq_true]
              ring
            have hgs_nn : 0 ≤ maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2 := by
              linarith [hmask_nn a b_ c d g0, hmask_nn a b_ c d g1, hmask_nn a b_ c d g2]
            rw [hsumk]
            by_cases h0 : a ≠ 0 ∧ b_ ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0
            · simp only [if_pos h0]
              have hneg : 0 ≤ 24 * (1 - (maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2)) := by linarith
              rw [hw_eq a, hw_eq b_, hw_eq c, hw_eq d]
              nlinarith
            · simp only [if_neg h0]
              rw [hw_eq a, hw_eq b_, hw_eq c, hw_eq d]
              nlinarith
      exact hL d4Specs d4Specs_distinct hgsum_le1
    have hf40 : 2401 * (∑ r : Fin 7, if r = 0 then 0 else 4 * w r ^ 4 * p r * (1 - p r)) ≤
        F40R + (∑ k : Fin 7, (7 * δ k) * (if k = 0 then 0 else 16 * p k * (1 - p k))) + 320 * F40R * D ^ 2 := by
      dsimp only [F40R]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun r _ => ?_
      by_cases hr0 : r = 0
      · simp [hr0]
      · simp only [hr0, ↓reduceIte]
        have ht4 := prod4_taylor_40 hD0 hD (hsum_sub1 r)
        rw [abs_le] at ht4
        have hnn : 0 ≤ 4 * p r * (1 - p r) := by nlinarith [(hp_range r).1, (hp_range r).2]
        rw [hw_eq r]
        have hmul := mul_le_mul_of_nonneg_right ht4.2 hnn
        have hpow : (1 / 7 + δ r) ^ 4 = (1 / 7 + δ r) * (1 / 7 + δ r) * (1 / 7 + δ r) * (1 / 7 + δ r) := by ring
        rw [hpow]
        linarith
    have ht211 : ∀ (L : List (Fin 7 × Fin 7 × Fin 7 × Bool × Bool)) (xf : Fin 7 → ℝ),
        (∀ s ∈ L, let (r, a, b_, _, _) := s; r ≠ a ∧ r ≠ b_ ∧ a ≠ b_) → (∀ r, 0 ≤ xf r) →
        2401 * (L.map fun (r, a, b_, ba, bb) =>
          24 * w r ^ 2 * w a * w b_ * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * xf r).sum ≤
        (L.map fun (r, a, b_, ba, bb) => 24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * xf r).sum +
        (∑ k : Fin 7, (7 * δ k) * (L.map fun (r, a, b_, ba, bb) =>
          let m : ℝ := (if r = k then 2 else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)
          m * (24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * xf r)).sum) +
        245 * (L.map fun (r, a, b_, ba, bb) => 24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * xf r).sum * D ^ 2 := by
      intro L xf hLd hxf; induction L with
      | nil => simp
      | cons s tl ih =>
          rcases s with ⟨r, a, b_, ba, bb⟩
          have hd := hLd _ List.mem_cons_self
          have htl := ih (fun s' hs' => hLd s' (List.mem_cons_of_mem _ hs'))
          simp only [List.map_cons, List.sum_cons]
          have hsplit_k : (∑ k : Fin 7, (7 * δ k) *
              ((((if r = k then (2 : ℝ) else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)) *
                 (24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * xf r)) +
                (tl.map fun (r, a, b_, ba, bb) =>
                  let m : ℝ := (if r = k then 2 else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)
                  m * (24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * xf r)).sum)) =
              (∑ k : Fin 7, (7 * δ k) *
                (((if r = k then (2 : ℝ) else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)) *
                 (24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * xf r))) +
              (∑ k : Fin 7, (7 * δ k) * (tl.map fun (r, a, b_, ba, bb) =>
                  let m : ℝ := (if r = k then 2 else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)
                  m * (24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * xf r)).sum) := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => mul_add _ _ _
          rw [hsplit_k, mul_add (2401 : ℝ), mul_add (245 : ℝ), add_mul _ _ (D ^ 2)]
          have ht4 := prod4_taylor_211 hD0 hD (hsum_sub3 r a b_ hd.1 hd.2.1 hd.2.2)
          rw [abs_le] at ht4
          have hsumk : ∀ C : ℝ, (∑ k : Fin 7, (7 * δ k) * (((if r = k then (2 : ℝ) else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)) * C)) =
              7 * (δ r + δ r + δ a + δ b_) * C := by
            intro C
            have h1 : ∀ k : Fin 7, (7 * δ k) * (((if r = k then (2 : ℝ) else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)) * C) =
                ((if r = k then 14 * δ k else 0) + (if a = k then 7 * δ k else 0) + (if b_ = k then 7 * δ k else 0)) * C := fun k => by split_ifs <;> ring
            simp only [h1, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
          rw [hsumk]
          have hnn : 0 ≤ 24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * xf r :=
            mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (hp_range r).1 (by linarith [(hp_range r).2]))) (hbf_nn a ba)) (hbf_nn b_ bb)) (hxf r)
          rw [hw_eq r, hw_eq a, hw_eq b_]
          have hmul := mul_le_mul_of_nonneg_right ht4.2 hnn
          have hpow : (1 / 7 + δ r) ^ 2 * (1 / 7 + δ a) * (1 / 7 + δ b_) =
              (1 / 7 + δ r) * (1 / 7 + δ r) * (1 / 7 + δ a) * (1 / 7 + δ b_) := by ring
          have hrew1 : 24 * (1 / 7 + δ r) ^ 2 * (1 / 7 + δ a) * (1 / 7 + δ b_) *
              (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * xf r =
              ((1 / 7 + δ r) * (1 / 7 + δ r) * (1 / 7 + δ a) * (1 / 7 + δ b_)) *
              (24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * xf r) := by ring
          rw [hrew1]
          linarith
    have hcr : 2401 * (∑ r : Fin 7, ∑ r2 : Fin 7, if r2 = r then 0 else
        24 * w r ^ 3 * w r2 *
          (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r))) ≤
        (∑ r : Fin 7, ∑ r2 : Fin 7, if r2 = r then 0 else
          24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r))) +
        (∑ k : Fin 7, (7 * δ k) * (∑ r : Fin 7, ∑ r2 : Fin 7, if r2 = r then 0 else
          let m : ℝ := (if r = k then 3 else 0) + (if r2 = k then 1 else 0)
          m * (24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r))))) +
        245 * (∑ r : Fin 7, ∑ r2 : Fin 7, if r2 = r then 0 else
          24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r))) * D ^ 2 := by
      have hswap : (∑ k : Fin 7, (7 * δ k) * (∑ r : Fin 7, ∑ r2 : Fin 7, if r2 = r then 0 else
          ((if r = k then (3 : ℝ) else 0) + (if r2 = k then 1 else 0)) *
          (24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r))))) =
          ∑ r : Fin 7, ∑ r2 : Fin 7, if r2 = r then 0 else
            7 * (δ r + δ r + δ r + δ r2) *
            (24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r))) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r2 _ => ?_
        by_cases hrr : r2 = r
        · simp [hrr]
        · simp only [hrr, ↓reduceIte]
          have h1 : ∀ k : Fin 7, (7 * δ k) * (((if r = k then (3 : ℝ) else 0) + (if r2 = k then 1 else 0)) *
              (24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r)))) =
              ((if r = k then 21 * δ k else 0) + (if r2 = k then 7 * δ k else 0)) *
              (24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r))) := fun k => by split_ifs <;> ring
          simp only [h1, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
      rw [hswap, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun r _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun r2 _ => ?_
      by_cases hrr : r2 = r
      · simp [hrr]
      · simp only [hrr, ↓reduceIte]
        have ht4 := prod4_taylor_31 hD0 hD (hsum_sub2 r r2 (Ne.symm hrr))
        rw [abs_le] at ht4
        have hnn : 0 ≤ 24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r)) := by
          have hxnn : 0 ≤ x r * (1 - x r) := mul_nonneg (hx0 r) (by linarith [hx1 r])
          have hpr := hp_range r; have hpr2 := hp_range r2
          have h1 : 0 ≤ 1 - p r := by linarith [hpr.2]
          have h2 : 0 ≤ 1 - p r2 := by linarith [hpr2.2]
          have h3 : 0 ≤ p r := hpr.1
          have h4' : 0 ≤ p r2 := hpr2.1
          split_ifs <;> positivity
        rw [hw_eq r, hw_eq r2]
        have hmul := mul_le_mul_of_nonneg_right ht4.2 hnn
        have hrew1 : 24 * (1 / 7 + δ r) ^ 3 * (1 / 7 + δ r2) *
            (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r)) =
            ((1 / 7 + δ r) * (1 / 7 + δ r) * (1 / 7 + δ r) * (1 / 7 + δ r2)) *
            (24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r))) := by ring
        rw [hrew1]
        linarith
    unfold polyReor
    dsimp only [G0, Hk, MRepR]
    rw [mul_add (2401 : ℝ), mul_add (2401 : ℝ), mul_add (2401 : ℝ), mul_add (2401 : ℝ)]
    have hsum5 : ∀ (a b_ c d e : Fin 7 → ℝ),
        (∑ k : Fin 7, (7 * δ k) * (a k + b_ k + c k + d k + e k)) =
        (∑ k : Fin 7, (7 * δ k) * a k) + (∑ k : Fin 7, (7 * δ k) * b_ k) +
        (∑ k : Fin 7, (7 * δ k) * c k) + (∑ k : Fin 7, (7 * δ k) * d k) +
        (∑ k : Fin 7, (7 * δ k) * e k) := by
      intro a b_ c d e
      simp only [mul_add, Finset.sum_add_distrib]
    rw [hsum5]
    have hD2_split : (98 * MD4 + 245 * (F40R +
        (t211ASpecs.map fun (r, a, b_, ba, bb) => 24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * x r).sum +
        (t211BSpecs.map fun (r, a, b_, ba, bb) => 24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * (1 - x r)).sum +
        (∑ r : Fin 7, ∑ r2 : Fin 7, if r2 = r then 0 else
          24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r)))) +
        75 * F40R) * D ^ 2 =
        98 * MD4 * D ^ 2 + 320 * F40R * D ^ 2 +
        245 * (t211ASpecs.map fun (r, a, b_, ba, bb) => 24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * x r).sum * D ^ 2 +
        245 * (t211BSpecs.map fun (r, a, b_, ba, bb) => 24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * (1 - x r)).sum * D ^ 2 +
        245 * (∑ r : Fin 7, ∑ r2 : Fin 7, if r2 = r then 0 else
          24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r))) * D ^ 2 := by ring
    rw [hD2_split]
    linarith [hd4, hf40, ht211 t211ASpecs x t211ASpecs_distinct hx0,
              ht211 t211BSpecs (fun r => 1 - x r) t211BSpecs_distinct (fun r => by linarith [hx1 r]), hcr]
  -- Step 2: Expand `(16 * K^4)` times the RHS of `htaylor` into the 7D Bernstein expectation!
  have hS_pos : (0 : ℝ) < 16 * (b.K : ℝ) ^ 4 := by positivity
  -- Helper: expand `16 * K^4 * (G0 + ∑ (7*δ k) * Hk k + (98*MD4 + 245*MRepR + 75*F40R)*D^2)`
  -- Note: for each `ks`, `H_lo[k] ≤ Hk_at_ks[k] ≤ H_up[k]`, and by Cauchy-Schwarz:
  --   `∑_k (7 * δ k) * Hk_at_ks[k] = ∑_k (7 * δ k) * (Hk_at_ks[k] - c14/14) - (7 * eb) * (c14/14)`
  --   `≤ (7 * D) * √(∑_k (r_k/14)^2) + (|c14|/2) * eb = (D / 2) * √s2 + (|c14|/2) * eb`!
  -- Build exact `bern7` expansions for `G0`, `MD4`, `F40R`, `MRepR`, and each `Hk k`:
  have hG0_d4 : (16 * (b.K : ℝ) ^ 4) * (d4Specs.map fun (a, b_, c, d, g0, g1, g2) =>
      let gs := maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2
      if a ≠ 0 ∧ b_ ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 then 24 * (gs - 1) else 24 * gs).sum =
      ∑ ks : Fin 7 → Fin 3, bern7 t ks * (d4ReorIntL (16 * b.K ^ 4) (bP b ks) (bQ b ks) : ℝ) := by
    have hL : ∀ L : List (Fin 7 × Fin 7 × Fin 7 × Fin 7 × Nat × Nat × Nat),
        (∀ s ∈ L, let (a, b_, c, d, _, _, _) := s; a ≠ b_ ∧ a ≠ c ∧ a ≠ d ∧ b_ ≠ c ∧ b_ ≠ d ∧ c ≠ d) →
        (16 * (b.K : ℝ) ^ 4) * (L.map fun (a, b_, c, d, g0, g1, g2) =>
          let gs := maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2
          if a ≠ 0 ∧ b_ ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 then 24 * (gs - 1) else 24 * gs).sum =
        ∑ ks : Fin 7 → Fin 3, bern7 t ks * ((L.map fun (a, b_, c, d, g0, g1, g2) =>
          let qv := 24 * (maskFac4I (bP b ks) (bQ b ks) a b_ c d g0 + maskFac4I (bP b ks) (bQ b ks) a b_ c d g1 +
                          maskFac4I (bP b ks) (bQ b ks) a b_ c d g2)
          if a ≠ 0 ∧ b_ ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 then qv - 24 * (16 * b.K ^ 4) else qv).sum : ℝ) := by
      intro L hL; induction L with
      | nil => simp
      | cons s tl ih =>
          rcases s with ⟨a, b_, c, d, g0, g1, g2⟩
          have hd := hL _ List.mem_cons_self
          have htl := ih (fun s' hs' => hL s' (List.mem_cons_of_mem _ hs'))
          simp only [List.map_cons, List.sum_cons, Int.cast_add]
          rw [mul_add (16 * (b.K : ℝ) ^ 4), bern7_sum_add, htl]; refine congrArg (· + _) ?_
          have hm0 := bern7_maskFac4 b hv hpt hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 g0
          have hm1 := bern7_maskFac4 b hv hpt hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 g1
          have hm2 := bern7_maskFac4 b hv hpt hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 g2
          by_cases h0 : a ≠ 0 ∧ b_ ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0
          · simp only [if_pos h0]
            have hconst : (16 * (b.K : ℝ) ^ 4) * 24 = ∑ ks : Fin 7 → Fin 3, bern7 t ks * (24 * (16 * (b.K : ℝ) ^ 4)) := by
              rw [← Finset.sum_mul, bern7_sum_one, one_mul]; ring
            have hl : (16 * (b.K : ℝ) ^ 4) * (24 * (maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2 - 1)) =
                24 * ((16 * (b.K : ℝ) ^ 4) * maskFac4R p a b_ c d g0 + (16 * (b.K : ℝ) ^ 4) * maskFac4R p a b_ c d g1 +
                      (16 * (b.K : ℝ) ^ 4) * maskFac4R p a b_ c d g2) - (16 * (b.K : ℝ) ^ 4) * 24 := by ring
            rw [hl, hm0, hm1, hm2, hconst, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun ks _ => by push_cast; ring
          · simp only [if_neg h0]
            have hl : (16 * (b.K : ℝ) ^ 4) * (24 * (maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2)) =
                24 * ((16 * (b.K : ℝ) ^ 4) * maskFac4R p a b_ c d g0 + (16 * (b.K : ℝ) ^ 4) * maskFac4R p a b_ c d g1 +
                      (16 * (b.K : ℝ) ^ 4) * maskFac4R p a b_ c d g2) := by ring
            rw [hl, hm0, hm1, hm2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun ks _ => by push_cast; ring
    rw [hL d4Specs d4Specs_distinct]
    refine Finset.sum_congr rfl fun ks _ => congrArg (bern7 t ks * ·) ?_
    unfold d4ReorIntL; rw [int_cast_list_map_sum]; exact congrArg List.sum (List.map_congr_left fun ⟨a, b_, c, d, g0, g1, g2⟩ _ => by dsimp only; push_cast; rfl)
  have hMD4_eq : (16 * (b.K : ℝ) ^ 4) * MD4 =
      ∑ ks : Fin 7 → Fin 3, bern7 t ks * (mD4ReorIntL (16 * b.K ^ 4) (bP b ks) (bQ b ks) : ℝ) := by
    have hL : ∀ L : List (Fin 7 × Fin 7 × Fin 7 × Fin 7 × Nat × Nat × Nat),
        (∀ s ∈ L, let (a, b_, c, d, _, _, _) := s; a ≠ b_ ∧ a ≠ c ∧ a ≠ d ∧ b_ ≠ c ∧ b_ ≠ d ∧ c ≠ d) →
        (16 * (b.K : ℝ) ^ 4) * (L.map fun (a, b_, c, d, g0, g1, g2) =>
          let gs := maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2
          if a ≠ 0 ∧ b_ ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 then 24 * (1 - gs) else 24 * gs).sum =
        ∑ ks : Fin 7 → Fin 3, bern7 t ks * ((L.map fun (a, b_, c, d, g0, g1, g2) =>
          let qv := 24 * (maskFac4I (bP b ks) (bQ b ks) a b_ c d g0 + maskFac4I (bP b ks) (bQ b ks) a b_ c d g1 +
                          maskFac4I (bP b ks) (bQ b ks) a b_ c d g2)
          if a ≠ 0 ∧ b_ ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 then 24 * (16 * b.K ^ 4) - qv else qv).sum : ℝ) := by
      intro L hL; induction L with
      | nil => simp
      | cons s tl ih =>
          rcases s with ⟨a, b_, c, d, g0, g1, g2⟩
          have hd := hL _ List.mem_cons_self
          have htl := ih (fun s' hs' => hL s' (List.mem_cons_of_mem _ hs'))
          simp only [List.map_cons, List.sum_cons, Int.cast_add]
          rw [mul_add (16 * (b.K : ℝ) ^ 4), bern7_sum_add, htl]; refine congrArg (· + _) ?_
          have hm0 := bern7_maskFac4 b hv hpt hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 g0
          have hm1 := bern7_maskFac4 b hv hpt hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 g1
          have hm2 := bern7_maskFac4 b hv hpt hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 g2
          by_cases h0 : a ≠ 0 ∧ b_ ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0
          · simp only [if_pos h0]
            have hconst : (16 * (b.K : ℝ) ^ 4) * 24 = ∑ ks : Fin 7 → Fin 3, bern7 t ks * (24 * (16 * (b.K : ℝ) ^ 4)) := by
              rw [← Finset.sum_mul, bern7_sum_one, one_mul]; ring
            have hl : (16 * (b.K : ℝ) ^ 4) * (24 * (1 - (maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2))) =
                (16 * (b.K : ℝ) ^ 4) * 24 - 24 * ((16 * (b.K : ℝ) ^ 4) * maskFac4R p a b_ c d g0 + (16 * (b.K : ℝ) ^ 4) * maskFac4R p a b_ c d g1 +
                      (16 * (b.K : ℝ) ^ 4) * maskFac4R p a b_ c d g2) := by ring
            rw [hl, hm0, hm1, hm2, hconst, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun ks _ => by push_cast; ring
          · simp only [if_neg h0]
            have hl : (16 * (b.K : ℝ) ^ 4) * (24 * (maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2)) =
                24 * ((16 * (b.K : ℝ) ^ 4) * maskFac4R p a b_ c d g0 + (16 * (b.K : ℝ) ^ 4) * maskFac4R p a b_ c d g1 +
                      (16 * (b.K : ℝ) ^ 4) * maskFac4R p a b_ c d g2) := by ring
            rw [hl, hm0, hm1, hm2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun ks _ => by push_cast; ring
    rw [hL d4Specs d4Specs_distinct]
    refine Finset.sum_congr rfl fun ks _ => congrArg (bern7 t ks * ·) ?_
    unfold mD4ReorIntL; rw [int_cast_list_map_sum]; exact congrArg List.sum (List.map_congr_left fun ⟨a, b_, c, d, g0, g1, g2⟩ _ => by dsimp only; push_cast; rfl)
  have hF40_eq : (16 * (b.K : ℝ) ^ 4) * F40R =
      ∑ ks : Fin 7 → Fin 3, bern7 t ks * ((32 * b.K ^ 2 * ∑ r : Fin 7, if r = 0 then 0 else bPQ b ks r : Int) : ℝ) := by
    dsimp only [F40R]; rw [Finset.mul_sum]
    have hr : ∀ r : Fin 7, (16 * (b.K : ℝ) ^ 4) * (if r = 0 then 0 else 4 * p r * (1 - p r)) =
        ∑ ks : Fin 7 → Fin 3, bern7 t ks * ((32 * b.K ^ 2 * (if r = 0 then 0 else bPQ b ks r) : Int) : ℝ) := by
      intro r; by_cases hr0 : r = 0
      · simp [hr0]
      · simp only [hr0, ↓reduceIte]
        have hpq := bern7_pq_expand b hv hpt r
        have hl : (16 * (b.K : ℝ) ^ 4) * (4 * p r * (1 - p r)) = 4 * ((16 * (b.K : ℝ) ^ 4) * (p r * (1 - p r))) := by ring
        rw [hl, hpq, Finset.mul_sum]; refine Finset.sum_congr rfl fun ks _ => by push_cast; ring
    simp_rw [hr]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ks _ => by rw [← Finset.mul_sum]; congr 1; push_cast; rw [Finset.mul_sum]
  have hMRep_ub : (16 * (b.K : ℝ) ^ 4) * MRepR ≤
      ∑ ks : Fin 7 → Fin 3, bern7 t ks *
        ((32 * b.K ^ 2 * (∑ r : Fin 7, if r = 0 then 0 else bPQ b ks r) +
          ∑ r : Fin 7, ceilMaxQuad01 (arIntL (bP b ks) (bQ b ks) (bPQ b ks) r)
            (brIntL (bP b ks) (bQ b ks) (bPQ b ks) r)
            (crIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) r) : Int) : ℝ) := by
    have hA : (16 * (b.K : ℝ) ^ 4) * (t211ASpecs.map fun (r, a, b_, ba, bb) =>
        24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * x r).sum =
        ∑ ks : Fin 7 → Fin 3, bern7 t ks * (∑ r : Fin 7, x r * (arIntL (bP b ks) (bQ b ks) (bPQ b ks) r : ℝ)) := by
      have hL : ∀ L : List (Fin 7 × Fin 7 × Fin 7 × Bool × Bool),
          (∀ s ∈ L, let (r, a, b_, _, _) := s; r ≠ a ∧ r ≠ b_ ∧ a ≠ b_) →
          (16 * (b.K : ℝ) ^ 4) * (L.map fun (r, a, b_, ba, bb) =>
            24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * x r).sum =
          ∑ ks : Fin 7 → Fin 3, bern7 t ks * ∑ r : Fin 7, x r *
            ((L.map fun (r', a, b_, ba, bb) =>
              if r' = r then 48 * bPQ b ks r' * bitFacI (bP b ks) (bQ b ks) a ba * bitFacI (bP b ks) (bQ b ks) b_ bb else 0).sum : ℝ) := by
        intro L hL; induction L with
        | nil => simp
        | cons s tl ih =>
            rcases s with ⟨r0, a, b_, ba, bb⟩
            have hd := hL _ List.mem_cons_self; have htl := ih (fun s' hs' => hL s' (List.mem_cons_of_mem _ hs'))
            simp only [List.map_cons, List.sum_cons, Int.cast_add]
            rw [mul_add (16 * (b.K : ℝ) ^ 4), bern7_sum_r_add, htl]; refine congrArg (· + _) ?_
            have he := bern7_t211_expand b hv hpt hd.1 hd.2.1 hd.2.2 ba bb
            have hl : (16 * (b.K : ℝ) ^ 4) * (24 * (p r0 * (1 - p r0)) * bitFacR p a ba * bitFacR p b_ bb * x r0) =
                (24 * x r0) * ((16 * (b.K : ℝ) ^ 4) * (p r0 * (1 - p r0) * bitFacR p a ba * bitFacR p b_ bb)) := by ring
            rw [hl, he, Finset.mul_sum]; refine Finset.sum_congr rfl fun ks _ => ?_
            push_cast
            have h1 : ∀ r : Fin 7, x r * (if r0 = r then 48 * (bPQ b ks r0 : ℝ) * (bitFacI (bP b ks) (bQ b ks) a ba : ℝ) * (bitFacI (bP b ks) (bQ b ks) b_ bb : ℝ) else 0) =
                if r0 = r then x r * (48 * (bPQ b ks r0 : ℝ) * (bitFacI (bP b ks) (bQ b ks) a ba : ℝ) * (bitFacI (bP b ks) (bQ b ks) b_ bb : ℝ)) else 0 := fun r => by split_ifs <;> ring
            simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
      rw [hL t211ASpecs t211ASpecs_distinct]
      refine Finset.sum_congr rfl fun ks _ => congrArg (bern7 t ks * ·) (Finset.sum_congr rfl fun r _ => congrArg (x r * ·) ?_)
      unfold arIntL; rw [int_cast_list_map_sum]; exact congrArg List.sum (List.map_congr_left fun ⟨r', a, b_, ba, bb⟩ _ => by dsimp only; push_cast; rfl)
    have hB : (16 * (b.K : ℝ) ^ 4) * (t211BSpecs.map fun (r, a, b_, ba, bb) =>
        24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * (1 - x r)).sum =
        ∑ ks : Fin 7 → Fin 3, bern7 t ks * (∑ r : Fin 7, (1 - x r) * (brIntL (bP b ks) (bQ b ks) (bPQ b ks) r : ℝ)) := by
      have hL : ∀ L : List (Fin 7 × Fin 7 × Fin 7 × Bool × Bool),
          (∀ s ∈ L, let (r, a, b_, _, _) := s; r ≠ a ∧ r ≠ b_ ∧ a ≠ b_) →
          (16 * (b.K : ℝ) ^ 4) * (L.map fun (r, a, b_, ba, bb) =>
            24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * (1 - x r)).sum =
          ∑ ks : Fin 7 → Fin 3, bern7 t ks * ∑ r : Fin 7, (1 - x r) *
            ((L.map fun (r', a, b_, ba, bb) =>
              if r' = r then 48 * bPQ b ks r' * bitFacI (bP b ks) (bQ b ks) a ba * bitFacI (bP b ks) (bQ b ks) b_ bb else 0).sum : ℝ) := by
        intro L hL; induction L with
        | nil => simp
        | cons s tl ih =>
            rcases s with ⟨r0, a, b_, ba, bb⟩
            have hd := hL _ List.mem_cons_self; have htl := ih (fun s' hs' => hL s' (List.mem_cons_of_mem _ hs'))
            simp only [List.map_cons, List.sum_cons, Int.cast_add]
            rw [mul_add (16 * (b.K : ℝ) ^ 4), bern7_sum_r_add, htl]; refine congrArg (· + _) ?_
            have he := bern7_t211_expand b hv hpt hd.1 hd.2.1 hd.2.2 ba bb
            have hl : (16 * (b.K : ℝ) ^ 4) * (24 * (p r0 * (1 - p r0)) * bitFacR p a ba * bitFacR p b_ bb * (1 - x r0)) =
                (24 * (1 - x r0)) * ((16 * (b.K : ℝ) ^ 4) * (p r0 * (1 - p r0) * bitFacR p a ba * bitFacR p b_ bb)) := by ring
            rw [hl, he, Finset.mul_sum]; refine Finset.sum_congr rfl fun ks _ => ?_
            push_cast
            have h1 : ∀ r : Fin 7, (1 - x r) * (if r0 = r then 48 * (bPQ b ks r0 : ℝ) * (bitFacI (bP b ks) (bQ b ks) a ba : ℝ) * (bitFacI (bP b ks) (bQ b ks) b_ bb : ℝ) else 0) =
                if r0 = r then (1 - x r) * (48 * (bPQ b ks r0 : ℝ) * (bitFacI (bP b ks) (bQ b ks) a ba : ℝ) * (bitFacI (bP b ks) (bQ b ks) b_ bb : ℝ)) else 0 := fun r => by split_ifs <;> ring
            simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
      rw [hL t211BSpecs t211BSpecs_distinct]
      refine Finset.sum_congr rfl fun ks _ => congrArg (bern7 t ks * ·) (Finset.sum_congr rfl fun r _ => congrArg ((1 - x r) * ·) ?_)
      unfold brIntL; rw [int_cast_list_map_sum]; exact congrArg List.sum (List.map_congr_left fun ⟨r', a, b_, ba, bb⟩ _ => by dsimp only; push_cast; rfl)
    have hC : (16 * (b.K : ℝ) ^ 4) * (∑ r : Fin 7, ∑ r2 : Fin 7, if r2 = r then 0 else
        24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r))) ≤
        ∑ ks : Fin 7 → Fin 3, bern7 t ks * (∑ r : Fin 7, x r * (1 - x r) * (crIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) r : ℝ)) := by
      rw [Finset.mul_sum]
      have hrr : ∀ r : Fin 7, (16 * (b.K : ℝ) ^ 4) * (∑ r2 : Fin 7, if r2 = r then 0 else
          24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r))) ≤
          ∑ ks : Fin 7 → Fin 3, bern7 t ks * (x r * (1 - x r) * (crIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) r : ℝ)) := by
        intro r; rw [Finset.mul_sum]
        have hstep : ∀ r2 : Fin 7, (16 * (b.K : ℝ) ^ 4) * (if r2 = r then 0 else
            24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r))) ≤
            ∑ ks : Fin 7 → Fin 3, bern7 t ks * (x r * (1 - x r) *
              ((if r2 = r then 0 else 96 * (if P7.adj r r2 then bP2Q b ks r * bQ b ks r2 else bPQ2 b ks r * bP b ks r2) : Int) : ℝ)) := by
          intro r2; by_cases hne : r2 = r
          · simp [hne]
          · simp only [hne, ↓reduceIte]
            have hcr := bern7_cr_ub b hv ht0 ht1 hpt hne
            have hxnn : 0 ≤ 24 * (x r * (1 - x r)) := mul_nonneg (by norm_num) (mul_nonneg (hx0 r) (by linarith [hx1 r]))
            have hl : (16 * (b.K : ℝ) ^ 4) * (24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r))) =
                (24 * (x r * (1 - x r))) * ((16 * (b.K : ℝ) ^ 4) * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2)) := by ring
            rw [hl]
            calc _ ≤ (24 * (x r * (1 - x r))) * _ := mul_le_mul_of_nonneg_left hcr hxnn
              _ = _ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ks _ => by split_ifs <;> push_cast <;> ring
        calc _ ≤ ∑ r2 : Fin 7, ∑ ks : Fin 7 → Fin 3, bern7 t ks * (x r * (1 - x r) *
              ((if r2 = r then 0 else 96 * (if P7.adj r r2 then bP2Q b ks r * bQ b ks r2 else bPQ2 b ks r * bP b ks r2) : Int) : ℝ)) :=
              Finset.sum_le_sum fun r2 _ => hstep r2
          _ = _ := by rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ks _ => by unfold crIntL; push_cast; simp only [← Finset.mul_sum]
      calc _ ≤ ∑ r : Fin 7, ∑ ks : Fin 7 → Fin 3, bern7 t ks * (x r * (1 - x r) * (crIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) r : ℝ)) :=
            Finset.sum_le_sum fun r _ => hrr r
        _ = _ := by rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ks _ => by rw [← Finset.mul_sum]
    dsimp only [MRepR]
    rw [mul_add, mul_add, mul_add, hF40_eq, hA, hB]
    calc _ ≤ (∑ ks : Fin 7 → Fin 3, bern7 t ks * ((32 * b.K ^ 2 * ∑ r : Fin 7, if r = 0 then 0 else bPQ b ks r : Int) : ℝ)) +
             (∑ ks : Fin 7 → Fin 3, bern7 t ks * ∑ r : Fin 7, x r * (arIntL (bP b ks) (bQ b ks) (bPQ b ks) r : ℝ)) +
             (∑ ks : Fin 7 → Fin 3, bern7 t ks * ∑ r : Fin 7, (1 - x r) * (brIntL (bP b ks) (bQ b ks) (bPQ b ks) r : ℝ)) +
             (∑ ks : Fin 7 → Fin 3, bern7 t ks * ∑ r : Fin 7, x r * (1 - x r) * (crIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) r : ℝ)) := by linarith
      _ = ∑ ks : Fin 7 → Fin 3, bern7 t ks * (((32 * b.K ^ 2 * ∑ r : Fin 7, if r = 0 then 0 else bPQ b ks r : Int) : ℝ) +
            ∑ r : Fin 7, (x r * (arIntL (bP b ks) (bQ b ks) (bPQ b ks) r : ℝ) +
              (1 - x r) * (brIntL (bP b ks) (bQ b ks) (bPQ b ks) r : ℝ) +
              x r * (1 - x r) * (crIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) r : ℝ))) := by
            simp only [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun ks _ => ?_
            rw [← mul_add, ← mul_add, ← mul_add]
            congr 1
            have h3s : (∑ r : Fin 7, x r * (arIntL (bP b ks) (bQ b ks) (bPQ b ks) r : ℝ)) +
                (∑ r : Fin 7, (1 - x r) * (brIntL (bP b ks) (bQ b ks) (bPQ b ks) r : ℝ)) +
                (∑ r : Fin 7, x r * (1 - x r) * (crIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) r : ℝ)) =
                ∑ r : Fin 7, (x r * (arIntL (bP b ks) (bQ b ks) (bPQ b ks) r : ℝ) +
                  (1 - x r) * (brIntL (bP b ks) (bQ b ks) (bPQ b ks) r : ℝ) +
                  x r * (1 - x r) * (crIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) r : ℝ)) := by
              simp only [← Finset.sum_add_distrib]
            linarith
      _ ≤ _ := by
            refine Finset.sum_le_sum fun ks _ => mul_le_mul_of_nonneg_left ?_ (bern7_nonneg ht0 ht1 ks)
            push_cast
            refine add_le_add (le_refl _) (Finset.sum_le_sum fun r _ => quad01_le_ceilMaxQuad01 _ _ _ ?_ (hx0 r) (hx1 r))
            exact crIntL_nonneg (fun j => uP_nonneg (hv.2 j).1 (hv.2 j).2.1 (ks j))
              (fun j => uQ_nonneg (hv.2 j).2.1 (hv.2 j).2.2 (ks j))
              (fun j => uP2Q_nonneg (hv.2 j).1 (hv.2 j).2.1 (hv.2 j).2.2 (ks j))
              (fun j => uPQ2_nonneg (hv.2 j).1 (hv.2 j).2.1 (hv.2 j).2.2 (ks j)) r
  -- Step 3: Expand `16 * K^4 * ∑_k (7 * δ k) * Hk k` using `H_lo[k] ≤ Hk_at_ks ≤ H_up[k]` + Cauchy-Schwarz!
  have hHk_lin : (16 * (b.K : ℝ) ^ 4) * (∑ k : Fin 7, (7 * δ k) * Hk k) ≤
      ∑ ks : Fin 7 → Fin 3, bern7 t ks *
        (let (_g17, _mD4, _mRep, _f40, c14, s2, _bs2K) :=
           evalGwCoreList b.K (bP b ks) (bQ b ks) (bPQ b ks) (bP2Q b ks) (bPQ2 b ks)
         (D / 2) * Real.sqrt (s2 : ℝ) + ((c14.natAbs : Int) : ℝ) / 2 * eb) := by
    -- Express `16 * K^4 * Hk k` as `∑ ks, bern7 t ks * (hkVal ks k)` with `hl ks k ≤ hkVal ks k ≤ hu ks k`!
    -- Wait: notice `p r^2 (1 - p r)` in `Cr` has `0 ≤ p r^2 (1 - p r) * (1 - p r2) ≤ bern7_cr_ub`,
    -- so we write `16 * K^4 * Hk k = (∑ ks, bern7 t ks * hl_ks) + Hk_pos k` where `0 ≤ Hk_pos k ≤ ∑ ks, bern7 t ks * (hu_ks - hl_ks)`!
    -- Then split each `(7 * δ k) * Hk_pos k`: if `δ k ≥ 0` use `≤ (7 * δ k) * ∑ ks, bern7 * (hu - hl)`; if `δ k < 0` use `≤ 0`!
    -- Thus at EVERY `ks`, we get `hk_eff ks k ∈ [hl ks k, hu ks k]`!!
    let hl (ks : Fin 7 → Fin 3) (k : Fin 7) : Int := d4kReorIntL (16 * b.K ^ 4) (bP b ks) (bQ b ks) k
    let hu (ks : Fin 7 → Fin 3) (k : Fin 7) : Int :=
      hl ks k + (if k = 0 then 0 else 128 * b.K ^ 2 * bPQ b ks k) +
      ∑ r : Fin 7, ceilMaxQuad01 (arkIntL (bP b ks) (bQ b ks) (bPQ b ks) k r)
        (brkIntL (bP b ks) (bQ b ks) (bPQ b ks) k r)
        (crkIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) k r)
    have hHk_bounds : ∀ k : Fin 7,
        (∑ ks : Fin 7 → Fin 3, bern7 t ks * (hl ks k : ℝ)) ≤ (16 * (b.K : ℝ) ^ 4) * Hk k ∧
        (16 * (b.K : ℝ) ^ 4) * Hk k ≤ (∑ ks : Fin 7 → Fin 3, bern7 t ks * (hu ks k : ℝ)) := by
      intro k
      have hd4k : (16 * (b.K : ℝ) ^ 4) * (d4Specs.map fun (a, b_, c, d, g0, g1, g2) =>
          if k = a ∨ k = b_ ∨ k = c ∨ k = d then
            let gs := maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2
            if a ≠ 0 ∧ b_ ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 then 24 * (gs - 1) else 24 * gs
          else 0).sum = ∑ ks : Fin 7 → Fin 3, bern7 t ks * (hl ks k : ℝ) := by
        have hL : ∀ L : List (Fin 7 × Fin 7 × Fin 7 × Fin 7 × Nat × Nat × Nat),
            (∀ s ∈ L, let (a, b_, c, d, _, _, _) := s; a ≠ b_ ∧ a ≠ c ∧ a ≠ d ∧ b_ ≠ c ∧ b_ ≠ d ∧ c ≠ d) →
            (16 * (b.K : ℝ) ^ 4) * (L.map fun (a, b_, c, d, g0, g1, g2) =>
              if k = a ∨ k = b_ ∨ k = c ∨ k = d then
                let gs := maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2
                if a ≠ 0 ∧ b_ ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 then 24 * (gs - 1) else 24 * gs
              else 0).sum =
            ∑ ks : Fin 7 → Fin 3, bern7 t ks * ((L.map fun (a, b_, c, d, g0, g1, g2) =>
              if k = a ∨ k = b_ ∨ k = c ∨ k = d then
                let qv := 24 * (maskFac4I (bP b ks) (bQ b ks) a b_ c d g0 + maskFac4I (bP b ks) (bQ b ks) a b_ c d g1 +
                                maskFac4I (bP b ks) (bQ b ks) a b_ c d g2)
                if a ≠ 0 ∧ b_ ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 then qv - 24 * (16 * b.K ^ 4) else qv
              else 0).sum : ℝ) := by
          intro L hL; induction L with
          | nil => simp
          | cons s tl ih =>
              rcases s with ⟨a, b_, c, d, g0, g1, g2⟩
              have hd := hL _ List.mem_cons_self; have htl := ih (fun s' hs' => hL s' (List.mem_cons_of_mem _ hs'))
              simp only [List.map_cons, List.sum_cons, Int.cast_add]
              rw [mul_add (16 * (b.K : ℝ) ^ 4), bern7_sum_add, htl]; refine congrArg (· + _) ?_
              by_cases hmem : k = a ∨ k = b_ ∨ k = c ∨ k = d
              · simp only [hmem, ↓reduceIte]
                have hm0 := bern7_maskFac4 b hv hpt hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 g0
                have hm1 := bern7_maskFac4 b hv hpt hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 g1
                have hm2 := bern7_maskFac4 b hv hpt hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 g2
                by_cases h0 : a ≠ 0 ∧ b_ ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0
                · simp only [if_pos h0]
                  have hconst : (16 * (b.K : ℝ) ^ 4) * 24 = ∑ ks : Fin 7 → Fin 3, bern7 t ks * (24 * (16 * (b.K : ℝ) ^ 4)) := by
                    rw [← Finset.sum_mul, bern7_sum_one, one_mul]; ring
                  have hl' : (16 * (b.K : ℝ) ^ 4) * (24 * (maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2 - 1)) =
                      24 * ((16 * (b.K : ℝ) ^ 4) * maskFac4R p a b_ c d g0 + (16 * (b.K : ℝ) ^ 4) * maskFac4R p a b_ c d g1 +
                            (16 * (b.K : ℝ) ^ 4) * maskFac4R p a b_ c d g2) - (16 * (b.K : ℝ) ^ 4) * 24 := by ring
                  rw [hl', hm0, hm1, hm2, hconst, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun ks _ => by push_cast; ring
                · simp only [if_neg h0]
                  have hl' : (16 * (b.K : ℝ) ^ 4) * (24 * (maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2)) =
                      24 * ((16 * (b.K : ℝ) ^ 4) * maskFac4R p a b_ c d g0 + (16 * (b.K : ℝ) ^ 4) * maskFac4R p a b_ c d g1 +
                            (16 * (b.K : ℝ) ^ 4) * maskFac4R p a b_ c d g2) := by ring
                  rw [hl', hm0, hm1, hm2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun ks _ => by push_cast; ring
              · simp [hmem]
        rw [hL d4Specs d4Specs_distinct]
        refine Finset.sum_congr rfl fun ks _ => congrArg (bern7 t ks * ·) ?_
        dsimp only [hl]; unfold d4kReorIntL; rw [int_cast_list_map_sum]; exact congrArg List.sum (List.map_congr_left fun ⟨a, b_, c, d, g0, g1, g2⟩ _ => by dsimp only; push_cast; rfl)
      have hrem_nn : 0 ≤ (if k = 0 then 0 else 16 * p k * (1 - p k)) +
          (t211ASpecs.map fun (r, a, b_, ba, bb) =>
            let m : ℝ := (if r = k then 2 else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)
            m * (24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * x r)).sum +
          (t211BSpecs.map fun (r, a, b_, ba, bb) =>
            let m : ℝ := (if r = k then 2 else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)
            m * (24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * (1 - x r))).sum +
          (∑ r : Fin 7, ∑ r2 : Fin 7, if r2 = r then 0 else
            let m : ℝ := (if r = k then 3 else 0) + (if r2 = k then 1 else 0)
            m * (24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r)))) := by
        have h1 : 0 ≤ (if k = 0 then (0 : ℝ) else 16 * p k * (1 - p k)) := by split_ifs <;> nlinarith [(hp_range k).1, (hp_range k).2]
        have h2 : 0 ≤ (t211ASpecs.map fun (r, a, b_, ba, bb) =>
            let m : ℝ := (if r = k then 2 else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)
            m * (24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * x r)).sum := by
          apply List.sum_nonneg; intro y hy; rcases List.mem_map.mp hy with ⟨⟨r, a, b_, ba, bb⟩, _, rfl⟩
          have hm : 0 ≤ (if r = k then (2 : ℝ) else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0) := by split_ifs <;> norm_num
          exact mul_nonneg hm (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (hp_range r).1 (by linarith [(hp_range r).2]))) (hbf_nn a ba)) (hbf_nn b_ bb)) (hx0 r))
        have h3 : 0 ≤ (t211BSpecs.map fun (r, a, b_, ba, bb) =>
            let m : ℝ := (if r = k then 2 else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)
            m * (24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * (1 - x r))).sum := by
          apply List.sum_nonneg; intro y hy; rcases List.mem_map.mp hy with ⟨⟨r, a, b_, ba, bb⟩, _, rfl⟩
          have hm : 0 ≤ (if r = k then (2 : ℝ) else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0) := by split_ifs <;> norm_num
          exact mul_nonneg hm (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (hp_range r).1 (by linarith [(hp_range r).2]))) (hbf_nn a ba)) (hbf_nn b_ bb)) (by linarith [hx1 r]))
        have h4 : 0 ≤ ∑ r : Fin 7, ∑ r2 : Fin 7, if r2 = r then 0 else
            let m : ℝ := (if r = k then 3 else 0) + (if r2 = k then 1 else 0)
            m * (24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r))) := by
          refine Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun r2 _ => ?_
          by_cases hrr : r2 = r
          · simp [hrr]
          · simp only [hrr, ↓reduceIte]
            have hm : 0 ≤ (if r = k then (3 : ℝ) else 0) + (if r2 = k then 1 else 0) := by split_ifs <;> norm_num
            have hxnn : 0 ≤ x r * (1 - x r) := mul_nonneg (hx0 r) (by linarith [hx1 r])
            have hpr := hp_range r; have hpr2 := hp_range r2
            have h1 : 0 ≤ 1 - p r := by linarith [hpr.2]
            have h2 : 0 ≤ 1 - p r2 := by linarith [hpr2.2]
            have h3 : 0 ≤ p r := hpr.1
            have h4' : 0 ≤ p r2 := hpr2.1
            exact mul_nonneg hm (by split_ifs <;> positivity)
        linarith
      constructor
      · dsimp only [Hk]; rw [mul_add, mul_add, mul_add, mul_add, hd4k]; nlinarith only [hrem_nn, hS_pos]
      · -- Upper bound on `16 * K^4 * Hk k`: exact same expansion as `Fk k`!
        have h2 : (16 * (b.K : ℝ) ^ 4) * (if k = 0 then 0 else 16 * p k * (1 - p k)) =
            ∑ ks : Fin 7 → Fin 3, bern7 t ks * ((if k = 0 then 0 else 128 * b.K ^ 2 * bPQ b ks k : Int) : ℝ) := by
          by_cases hk0 : k = 0
          · simp [hk0]
          · simp only [hk0, ↓reduceIte]
            have hpq := bern7_pq_expand b hv hpt k
            have hl' : (16 * (b.K : ℝ) ^ 4) * (16 * p k * (1 - p k)) = 16 * ((16 * (b.K : ℝ) ^ 4) * (p k * (1 - p k))) := by ring
            rw [hl', hpq, Finset.mul_sum]; refine Finset.sum_congr rfl fun ks _ => by push_cast; ring
        have hA : (16 * (b.K : ℝ) ^ 4) * (t211ASpecs.map fun (r, a, b_, ba, bb) =>
            let m : ℝ := (if r = k then 2 else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)
            m * (24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * x r)).sum =
            ∑ ks : Fin 7 → Fin 3, bern7 t ks * (∑ r : Fin 7, x r * (arkIntL (bP b ks) (bQ b ks) (bPQ b ks) k r : ℝ)) := by
          have hL : ∀ L : List (Fin 7 × Fin 7 × Fin 7 × Bool × Bool),
              (∀ s ∈ L, let (r, a, b_, _, _) := s; r ≠ a ∧ r ≠ b_ ∧ a ≠ b_) →
              (16 * (b.K : ℝ) ^ 4) * (L.map fun (r, a, b_, ba, bb) =>
                ((if r = k then (2 : ℝ) else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)) *
                (24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * x r)).sum =
              ∑ ks : Fin 7 → Fin 3, bern7 t ks * ∑ r : Fin 7, x r *
                ((L.map fun (r', a, b_, ba, bb) =>
                  if r' = r then
                    ((if r' = k then (2 : Int) else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)) *
                    (48 * bPQ b ks r' * bitFacI (bP b ks) (bQ b ks) a ba * bitFacI (bP b ks) (bQ b ks) b_ bb)
                  else 0).sum : ℝ) := by
            intro L hL; induction L with
            | nil => simp
            | cons s tl ih =>
                rcases s with ⟨r0, a, b_, ba, bb⟩
                have hd := hL _ List.mem_cons_self; have htl := ih (fun s' hs' => hL s' (List.mem_cons_of_mem _ hs'))
                simp only [List.map_cons, List.sum_cons, Int.cast_add]
                rw [mul_add (16 * (b.K : ℝ) ^ 4), bern7_sum_r_add, htl]
                refine congr (congrArg (· + ·) ?_) (Finset.sum_congr rfl fun ks _ =>
                  congrArg (bern7 t ks * ·) (Finset.sum_congr rfl fun r _ => congrArg (x r * ·) rfl))
                have he := bern7_t211_expand b hv hpt hd.1 hd.2.1 hd.2.2 ba bb
                let mI : Int := (if r0 = k then 2 else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)
                have hmR : ((if r0 = k then (2 : ℝ) else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)) = (mI : ℝ) := by
                  dsimp [mI]; split_ifs <;> norm_num
                have hl' : (16 * (b.K : ℝ) ^ 4) * ((mI : ℝ) * (24 * (p r0 * (1 - p r0)) * bitFacR p a ba * bitFacR p b_ bb * x r0)) =
                    ((mI : ℝ) * 24 * x r0) * ((16 * (b.K : ℝ) ^ 4) * (p r0 * (1 - p r0) * bitFacR p a ba * bitFacR p b_ bb)) := by ring
                rw [hmR, hl', he, Finset.mul_sum]; refine Finset.sum_congr rfl fun ks _ => ?_
                have h1 : ∀ r : Fin 7, x r *
                    ((if r0 = r then
                        ((if r0 = k then (2 : Int) else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)) *
                        (48 * bPQ b ks r0 * bitFacI (bP b ks) (bQ b ks) a ba * bitFacI (bP b ks) (bQ b ks) b_ bb)
                      else 0 : Int) : ℝ) =
                    if r0 = r then x r * ((mI * (48 * bPQ b ks r0 * bitFacI (bP b ks) (bQ b ks) a ba * bitFacI (bP b ks) (bQ b ks) b_ bb) : Int) : ℝ) else 0 := by
                  intro r; by_cases hrr : r0 = r
                  · simp only [hrr, ↓reduceIte]; rfl
                  · simp only [hrr, ↓reduceIte, Int.cast_zero, mul_zero]
                rw [Finset.sum_congr rfl (fun r _ => h1 r)]
                simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Int.cast_mul, Int.cast_ofNat]
                ring
          dsimp only; rw [hL t211ASpecs t211ASpecs_distinct]
          refine Finset.sum_congr rfl fun ks _ => congrArg (bern7 t ks * ·) (Finset.sum_congr rfl fun r _ => congrArg (x r * ·) ?_)
          unfold arkIntL; rw [int_cast_list_map_sum]; exact congrArg List.sum (List.map_congr_left fun ⟨r', a, b_, ba, bb⟩ _ => by dsimp only; push_cast; rfl)
        have hB : (16 * (b.K : ℝ) ^ 4) * (t211BSpecs.map fun (r, a, b_, ba, bb) =>
            let m : ℝ := (if r = k then 2 else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)
            m * (24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * (1 - x r))).sum =
            ∑ ks : Fin 7 → Fin 3, bern7 t ks * (∑ r : Fin 7, (1 - x r) * (brkIntL (bP b ks) (bQ b ks) (bPQ b ks) k r : ℝ)) := by
          have hL : ∀ L : List (Fin 7 × Fin 7 × Fin 7 × Bool × Bool),
              (∀ s ∈ L, let (r, a, b_, _, _) := s; r ≠ a ∧ r ≠ b_ ∧ a ≠ b_) →
              (16 * (b.K : ℝ) ^ 4) * (L.map fun (r, a, b_, ba, bb) =>
                ((if r = k then (2 : ℝ) else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)) *
                (24 * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * (1 - x r))).sum =
              ∑ ks : Fin 7 → Fin 3, bern7 t ks * ∑ r : Fin 7, (1 - x r) *
                ((L.map fun (r', a, b_, ba, bb) =>
                  if r' = r then
                    ((if r' = k then (2 : Int) else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)) *
                    (48 * bPQ b ks r' * bitFacI (bP b ks) (bQ b ks) a ba * bitFacI (bP b ks) (bQ b ks) b_ bb)
                  else 0).sum : ℝ) := by
            intro L hL; induction L with
            | nil => simp
            | cons s tl ih =>
                rcases s with ⟨r0, a, b_, ba, bb⟩
                have hd := hL _ List.mem_cons_self; have htl := ih (fun s' hs' => hL s' (List.mem_cons_of_mem _ hs'))
                simp only [List.map_cons, List.sum_cons, Int.cast_add]
                rw [mul_add (16 * (b.K : ℝ) ^ 4), bern7_sum_r_add, htl]
                refine congr (congrArg (· + ·) ?_) (Finset.sum_congr rfl fun ks _ =>
                  congrArg (bern7 t ks * ·) (Finset.sum_congr rfl fun r _ => congrArg ((1 - x r) * ·) rfl))
                have he := bern7_t211_expand b hv hpt hd.1 hd.2.1 hd.2.2 ba bb
                let mI : Int := (if r0 = k then 2 else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)
                have hmR : ((if r0 = k then (2 : ℝ) else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)) = (mI : ℝ) := by
                  dsimp [mI]; split_ifs <;> norm_num
                have hl' : (16 * (b.K : ℝ) ^ 4) * ((mI : ℝ) * (24 * (p r0 * (1 - p r0)) * bitFacR p a ba * bitFacR p b_ bb * (1 - x r0))) =
                    ((mI : ℝ) * 24 * (1 - x r0)) * ((16 * (b.K : ℝ) ^ 4) * (p r0 * (1 - p r0) * bitFacR p a ba * bitFacR p b_ bb)) := by ring
                rw [hmR, hl', he, Finset.mul_sum]; refine Finset.sum_congr rfl fun ks _ => ?_
                have h1 : ∀ r : Fin 7, (1 - x r) *
                    ((if r0 = r then
                        ((if r0 = k then (2 : Int) else 0) + (if a = k then 1 else 0) + (if b_ = k then 1 else 0)) *
                        (48 * bPQ b ks r0 * bitFacI (bP b ks) (bQ b ks) a ba * bitFacI (bP b ks) (bQ b ks) b_ bb)
                      else 0 : Int) : ℝ) =
                    if r0 = r then (1 - x r) * ((mI * (48 * bPQ b ks r0 * bitFacI (bP b ks) (bQ b ks) a ba * bitFacI (bP b ks) (bQ b ks) b_ bb) : Int) : ℝ) else 0 := by
                  intro r; by_cases hrr : r0 = r
                  · simp only [hrr, ↓reduceIte]; rfl
                  · simp only [hrr, ↓reduceIte, Int.cast_zero, mul_zero]
                rw [Finset.sum_congr rfl (fun r _ => h1 r)]
                simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Int.cast_mul, Int.cast_ofNat]
                ring
          dsimp only; rw [hL t211BSpecs t211BSpecs_distinct]
          refine Finset.sum_congr rfl fun ks _ => congrArg (bern7 t ks * ·) (Finset.sum_congr rfl fun r _ => congrArg ((1 - x r) * ·) ?_)
          unfold brkIntL; rw [int_cast_list_map_sum]; exact congrArg List.sum (List.map_congr_left fun ⟨r', a, b_, ba, bb⟩ _ => by dsimp only; push_cast; rfl)
        have hC : (16 * (b.K : ℝ) ^ 4) * (∑ r : Fin 7, ∑ r2 : Fin 7, if r2 = r then 0 else
            let m : ℝ := (if r = k then 3 else 0) + (if r2 = k then 1 else 0)
            m * (24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r)))) ≤
            ∑ ks : Fin 7 → Fin 3, bern7 t ks * (∑ r : Fin 7, x r * (1 - x r) * (crkIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) k r : ℝ)) := by
          rw [Finset.mul_sum]
          have hrr : ∀ r : Fin 7, (16 * (b.K : ℝ) ^ 4) * (∑ r2 : Fin 7, if r2 = r then 0 else
              let m : ℝ := (if r = k then 3 else 0) + (if r2 = k then 1 else 0)
              m * (24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r)))) ≤
              ∑ ks : Fin 7 → Fin 3, bern7 t ks * (x r * (1 - x r) * (crkIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) k r : ℝ)) := by
            intro r; rw [Finset.mul_sum]
            have hstep : ∀ r2 : Fin 7, (16 * (b.K : ℝ) ^ 4) * (if r2 = r then 0 else
                let m : ℝ := (if r = k then 3 else 0) + (if r2 = k then 1 else 0)
                m * (24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r)))) ≤
                ∑ ks : Fin 7 → Fin 3, bern7 t ks * (x r * (1 - x r) *
                  ((if r2 = r then 0 else ((if r = k then (3 : Int) else 0) + (if r2 = k then 1 else 0)) *
                    (96 * (if P7.adj r r2 then bP2Q b ks r * bQ b ks r2 else bPQ2 b ks r * bP b ks r2)) : Int) : ℝ)) := by
              intro r2; by_cases hne : r2 = r
              · simp [hne]
              · simp only [hne, ↓reduceIte]
                have hcr := bern7_cr_ub b hv ht0 ht1 hpt hne
                let mI : Int := (if r = k then 3 else 0) + (if r2 = k then 1 else 0)
                have hmR : ((if r = k then (3 : ℝ) else 0) + (if r2 = k then 1 else 0)) = (mI : ℝ) := by dsimp [mI]; split_ifs <;> norm_num
                have hm_nn : (0 : ℝ) ≤ (mI : ℝ) := by dsimp [mI]; split_ifs <;> norm_num
                have hxnn : 0 ≤ (mI : ℝ) * 24 * (x r * (1 - x r)) :=
                  mul_nonneg (mul_nonneg hm_nn (by norm_num)) (mul_nonneg (hx0 r) (by linarith [hx1 r]))
                have hl' : (16 * (b.K : ℝ) ^ 4) * ((mI : ℝ) * (24 * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r)))) =
                    ((mI : ℝ) * 24 * (x r * (1 - x r))) * ((16 * (b.K : ℝ) ^ 4) * (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2)) := by ring
                rw [hmR, hl']
                calc _ ≤ ((mI : ℝ) * 24 * (x r * (1 - x r))) * _ := mul_le_mul_of_nonneg_left hcr hxnn
                  _ = _ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ks _ => by dsimp only [mI]; split_ifs <;> push_cast <;> ring
            calc _ ≤ ∑ r2 : Fin 7, ∑ ks : Fin 7 → Fin 3, bern7 t ks * (x r * (1 - x r) *
                  ((if r2 = r then 0 else ((if r = k then (3 : Int) else 0) + (if r2 = k then 1 else 0)) *
                    (96 * (if P7.adj r r2 then bP2Q b ks r * bQ b ks r2 else bPQ2 b ks r * bP b ks r2)) : Int) : ℝ)) :=
                  Finset.sum_le_sum fun r2 _ => hstep r2
              _ = _ := by rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ks _ => by unfold crkIntL; push_cast; simp only [← Finset.mul_sum]
          calc _ ≤ ∑ r : Fin 7, ∑ ks : Fin 7 → Fin 3, bern7 t ks * (x r * (1 - x r) * (crkIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) k r : ℝ)) :=
                Finset.sum_le_sum fun r _ => hrr r
            _ = _ := by rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ks _ => by rw [← Finset.mul_sum]
        dsimp only [Hk]
        rw [mul_add, mul_add, mul_add, mul_add, hd4k, h2, hA, hB]
        calc _ ≤ (∑ ks : Fin 7 → Fin 3, bern7 t ks * (hl ks k : ℝ)) +
                 (∑ ks : Fin 7 → Fin 3, bern7 t ks * ((if k = 0 then 0 else 128 * b.K ^ 2 * bPQ b ks k : Int) : ℝ)) +
                 (∑ ks : Fin 7 → Fin 3, bern7 t ks * ∑ r : Fin 7, x r * (arkIntL (bP b ks) (bQ b ks) (bPQ b ks) k r : ℝ)) +
                 (∑ ks : Fin 7 → Fin 3, bern7 t ks * ∑ r : Fin 7, (1 - x r) * (brkIntL (bP b ks) (bQ b ks) (bPQ b ks) k r : ℝ)) +
                 (∑ ks : Fin 7 → Fin 3, bern7 t ks * ∑ r : Fin 7, x r * (1 - x r) * (crkIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) k r : ℝ)) := by linarith
          _ = ∑ ks : Fin 7 → Fin 3, bern7 t ks *
                ((hl ks k : ℝ) + ((if k = 0 then 0 else 128 * b.K ^ 2 * bPQ b ks k : Int) : ℝ) +
                 ∑ r : Fin 7, (x r * (arkIntL (bP b ks) (bQ b ks) (bPQ b ks) k r : ℝ) +
                   (1 - x r) * (brkIntL (bP b ks) (bQ b ks) (bPQ b ks) k r : ℝ) +
                   x r * (1 - x r) * (crkIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) k r : ℝ))) := by
                simp only [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun ks _ => ?_
                rw [← mul_add, ← mul_add, ← mul_add, ← mul_add]
                congr 1
                have h3s : (∑ r : Fin 7, x r * (arkIntL (bP b ks) (bQ b ks) (bPQ b ks) k r : ℝ)) +
                    (∑ r : Fin 7, (1 - x r) * (brkIntL (bP b ks) (bQ b ks) (bPQ b ks) k r : ℝ)) +
                    (∑ r : Fin 7, x r * (1 - x r) * (crkIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) k r : ℝ)) =
                    ∑ r : Fin 7, (x r * (arkIntL (bP b ks) (bQ b ks) (bPQ b ks) k r : ℝ) +
                      (1 - x r) * (brkIntL (bP b ks) (bQ b ks) (bPQ b ks) k r : ℝ) +
                      x r * (1 - x r) * (crkIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) k r : ℝ)) := by
                  simp only [← Finset.sum_add_distrib]
                linarith
          _ ≤ _ := by
                refine Finset.sum_le_sum fun ks _ => mul_le_mul_of_nonneg_left ?_ (bern7_nonneg ht0 ht1 ks)
                dsimp only [hu]; push_cast
                refine add_le_add (le_refl _) (Finset.sum_le_sum fun r _ => quad01_le_ceilMaxQuad01 _ _ _ ?_ (hx0 r) (hx1 r))
                exact crkIntL_nonneg (fun j => uP_nonneg (hv.2 j).1 (hv.2 j).2.1 (ks j))
                  (fun j => uQ_nonneg (hv.2 j).2.1 (hv.2 j).2.2 (ks j))
                  (fun j => uP2Q_nonneg (hv.2 j).1 (hv.2 j).2.1 (hv.2 j).2.2 (ks j))
                  (fun j => uPQ2_nonneg (hv.2 j).1 (hv.2 j).2.1 (hv.2 j).2.2 (ks j)) k r
    -- Now apply the per-`ks` mean-shift Cauchy-Schwarz bound!
    let Hval (ks : Fin 7 → Fin 3) (k : Fin 7) : ℝ := if 0 ≤ δ k then (hu ks k : ℝ) else (hl ks k : ℝ)
    have hlin_step : (16 * (b.K : ℝ) ^ 4) * (∑ k : Fin 7, (7 * δ k) * Hk k) ≤
        ∑ ks : Fin 7 → Fin 3, bern7 t ks * (∑ k : Fin 7, (7 * δ k) * Hval ks k) := by
      rw [Finset.mul_sum]
      calc _ = ∑ k : Fin 7, (7 * δ k) * ((16 * (b.K : ℝ) ^ 4) * Hk k) :=
              Finset.sum_congr rfl fun k _ => by ring
        _ ≤ ∑ k : Fin 7, (7 * δ k) * (∑ ks : Fin 7 → Fin 3, bern7 t ks * Hval ks k) := by
              refine Finset.sum_le_sum fun k _ => ?_
              dsimp only [Hval]
              split_ifs with hδ
              · exact mul_le_mul_of_nonneg_left (hHk_bounds k).2 (by linarith)
              · exact mul_le_mul_of_nonpos_left (hHk_bounds k).1 (by linarith)
        _ = _ := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun ks _ => ?_
              refine Finset.sum_congr rfl fun k _ => by ring
    refine le_trans hlin_step (Finset.sum_le_sum fun ks _ => mul_le_mul_of_nonneg_left ?_ (bern7_nonneg ht0 ht1 ks))
    -- At fixed `ks`: Cauchy-Schwarz with `c = c14 / 14`!
    dsimp only [evalGwCoreList]
    let c14 : Int := ∑ k : Fin 7, (hu ks k + hl ks k)
    let c : ℝ := (c14 : ℝ) / 14
    have hshift : (∑ k : Fin 7, (7 * δ k) * Hval ks k) =
        (∑ k : Fin 7, (7 * δ k) * (Hval ks k - c)) - (7 * eb) * c := by
      have h1 : ∀ k : Fin 7, (7 * δ k) * Hval ks k = (7 * δ k) * (Hval ks k - c) + (7 * c) * δ k := fun k => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_δ]; ring
    rw [hshift]
    have hcs : (∑ k : Fin 7, (7 * δ k) * (Hval ks k - c)) ^ 2 ≤
        (∑ k : Fin 7, (7 * δ k) ^ 2) * (∑ k : Fin 7, (Hval ks k - c) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => 7 * δ k) (fun k => Hval ks k - c)
    have hδsq : ∑ k : Fin 7, (7 * δ k) ^ 2 ≤ 49 * D ^ 2 := by
      have : ∑ k : Fin 7, (7 * δ k) ^ 2 = 49 * ∑ k : Fin 7, δ k ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [this]; linarith
    let s2I : Int := ∑ k : Fin 7,
      let a1 := (14 * hu ks k - c14).natAbs
      let a2 := (14 * hl ks k - c14).natAbs
      let r : Int := if a1 ≥ a2 then a1 else a2
      r * r
    have hs2_nn : (0 : ℝ) ≤ (s2I : ℝ) := by
      dsimp only [s2I]; push_cast; refine Finset.sum_nonneg fun k _ => by positivity
    have hHsq : ∑ k : Fin 7, (Hval ks k - c) ^ 2 ≤ (s2I : ℝ) / 196 := by
      have hpt : ∀ k : Fin 7, 196 * (Hval ks k - c) ^ 2 ≤
          ((let a1 := (14 * hu ks k - c14).natAbs
            let a2 := (14 * hl ks k - c14).natAbs
            let r : Int := if a1 ≥ a2 then a1 else a2
            r * r : Int) : ℝ) := by
        intro k
        have habs_gen : ∀ z : Int, (z : ℝ) ^ 2 = ((z.natAbs : Int) : ℝ) ^ 2 := fun z => by
          have h1 : (z : ℝ) ^ 2 = |(z : ℝ)| ^ 2 := (sq_abs _).symm
          rw [h1, ← Int.cast_abs, ← Int.natCast_natAbs z]
        have hrew : 196 * (Hval ks k - c) ^ 2 = (14 * Hval ks k - (c14 : ℝ)) ^ 2 := by dsimp [c]; ring
        rw [hrew]
        dsimp only [Hval]
        by_cases hδ : 0 ≤ δ k <;> by_cases hge : (14 * hu ks k - c14).natAbs ≥ (14 * hl ks k - c14).natAbs
        · simp only [if_pos hδ, if_pos hge]
          have h1 := habs_gen (14 * hu ks k - c14)
          push_cast at h1 ⊢; rw [h1, sq]
        · simp only [if_pos hδ, if_neg hge]
          have h1 := habs_gen (14 * hu ks k - c14)
          have hle : (((14 * hu ks k - c14).natAbs : Int) : ℝ) ≤ (((14 * hl ks k - c14).natAbs : Int) : ℝ) := by
            exact_mod_cast (le_of_not_ge hge)
          push_cast at h1 hle ⊢; rw [h1, sq]
          exact mul_le_mul hle hle (abs_nonneg _) (abs_nonneg _)
        · simp only [if_neg hδ, if_pos hge]
          have h1 := habs_gen (14 * hl ks k - c14)
          have hle : (((14 * hl ks k - c14).natAbs : Int) : ℝ) ≤ (((14 * hu ks k - c14).natAbs : Int) : ℝ) := by
            exact_mod_cast hge
          push_cast at h1 hle ⊢; rw [h1, sq]
          exact mul_le_mul hle hle (abs_nonneg _) (abs_nonneg _)
        · simp only [if_neg hδ, if_neg hge]
          have h1 := habs_gen (14 * hl ks k - c14)
          push_cast at h1 ⊢; rw [h1, sq]
      have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hpt k
      rw [← Finset.mul_sum] at hsum
      have hcast : (∑ k : Fin 7, ((let a1 := (14 * hu ks k - c14).natAbs
            let a2 := (14 * hl ks k - c14).natAbs
            let r : Int := if a1 ≥ a2 then a1 else a2
            r * r : Int) : ℝ)) = (s2I : ℝ) := by dsimp [s2I]; push_cast; rfl
      rw [hcast] at hsum; linarith
    have hcs2 : (∑ k : Fin 7, (7 * δ k) * (Hval ks k - c)) ≤ (D / 2) * Real.sqrt (s2I : ℝ) := by
      have hsq : (∑ k : Fin 7, (7 * δ k) * (Hval ks k - c)) ^ 2 ≤ ((D / 2) * Real.sqrt (s2I : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hs2_nn]
        have hnn1 : 0 ≤ ∑ k : Fin 7, (Hval ks k - c) ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
        have h1 : (∑ k : Fin 7, (7 * δ k) ^ 2) * (∑ k : Fin 7, (Hval ks k - c) ^ 2) ≤ (49 * D ^ 2) * ((s2I : ℝ) / 196) :=
          mul_le_mul hδsq hHsq hnn1 (by positivity)
        linarith [show (49 * D ^ 2) * ((s2I : ℝ) / 196) = (D / 2) ^ 2 * (s2I : ℝ) by ring]
      have hrhs_nn : 0 ≤ (D / 2) * Real.sqrt (s2I : ℝ) := by positivity
      nlinarith only [hsq, hrhs_nn, sq_nonneg ((∑ k : Fin 7, (7 * δ k) * (Hval ks k - c)) - (D / 2) * Real.sqrt (s2I : ℝ))]
    have heb_term : -(7 * eb) * c ≤ ((c14.natAbs : Int) : ℝ) / 2 * eb := by
      have hc_abs : -c ≤ ((c14.natAbs : Int) : ℝ) / 14 := by
        dsimp [c]; have h1 : -(c14 : ℝ) ≤ |(c14 : ℝ)| := neg_le_abs _
        have h2 : |(c14 : ℝ)| = ((c14.natAbs : Int) : ℝ) := by rw [← Int.cast_abs]; exact_mod_cast (Int.natCast_natAbs c14).symm
        linarith
      nlinarith only [hc_abs, heb0]
    linarith
  -- Step 4: Combine `htaylor`, `hG0_d4`, `hMRep_ub`, `hHk_lin`, `hMD4_eq`, `hF40_eq`!
  have hG0_ub : (16 * (b.K : ℝ) ^ 4) * G0 ≤ ∑ ks : Fin 7 → Fin 3, bern7 t ks *
      ((d4ReorIntL (16 * b.K ^ 4) (bP b ks) (bQ b ks) +
        (32 * b.K ^ 2 * (∑ r : Fin 7, if r = 0 then 0 else bPQ b ks r) +
         ∑ r : Fin 7, ceilMaxQuad01 (arIntL (bP b ks) (bQ b ks) (bPQ b ks) r)
           (brIntL (bP b ks) (bQ b ks) (bPQ b ks) r)
           (crIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) r)) : Int) : ℝ) := by
    have hsplit : G0 = (d4Specs.map fun (a, b_, c, d, g0, g1, g2) =>
        let gs := maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2
        if a ≠ 0 ∧ b_ ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 then 24 * (gs - 1) else 24 * gs).sum + MRepR := by
      dsimp only [G0, MRepR, F40R]; ring
    rw [hsplit, mul_add, hG0_d4]
    calc _ ≤ (∑ ks : Fin 7 → Fin 3, bern7 t ks * (d4ReorIntL (16 * b.K ^ 4) (bP b ks) (bQ b ks) : ℝ)) +
             (∑ ks : Fin 7 → Fin 3, bern7 t ks *
               ((32 * b.K ^ 2 * (∑ r : Fin 7, if r = 0 then 0 else bPQ b ks r) +
                 ∑ r : Fin 7, ceilMaxQuad01 (arIntL (bP b ks) (bQ b ks) (bPQ b ks) r)
                   (brIntL (bP b ks) (bQ b ks) (bPQ b ks) r)
                   (crIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) r) : Int) : ℝ)) := by linarith
      _ = _ := by rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun ks _ => by push_cast; ring
  have hQ_ub : (16 * (b.K : ℝ) ^ 4) * ((98 * MD4 + 245 * MRepR + 75 * F40R) * D ^ 2) ≤
      ∑ ks : Fin 7 → Fin 3, bern7 t ks *
        (let (_g17, mD4, mRep, f40, _c14, _s2, _bs2K) :=
           evalGwCoreList b.K (bP b ks) (bQ b ks) (bPQ b ks) (bP2Q b ks) (bPQ2 b ks)
         ((98 * mD4 + 245 * mRep + 75 * f40 : Int) : ℝ) * D ^ 2) := by
    have hrew : (16 * (b.K : ℝ) ^ 4) * ((98 * MD4 + 245 * MRepR + 75 * F40R) * D ^ 2) =
        (98 * ((16 * (b.K : ℝ) ^ 4) * MD4) + 245 * ((16 * (b.K : ℝ) ^ 4) * MRepR) + 75 * ((16 * (b.K : ℝ) ^ 4) * F40R)) * D ^ 2 := by ring
    rw [hrew, hMD4_eq, hF40_eq]
    have hD2 : 0 ≤ D ^ 2 := sq_nonneg D
    have h245 : 245 * ((16 * (b.K : ℝ) ^ 4) * MRepR) ≤ 245 * _ := mul_le_mul_of_nonneg_left hMRep_ub (by norm_num)
    calc _ ≤ (98 * (∑ ks : Fin 7 → Fin 3, bern7 t ks * (mD4ReorIntL (16 * b.K ^ 4) (bP b ks) (bQ b ks) : ℝ)) +
              245 * (∑ ks : Fin 7 → Fin 3, bern7 t ks *
                ((32 * b.K ^ 2 * (∑ r : Fin 7, if r = 0 then 0 else bPQ b ks r) +
                  ∑ r : Fin 7, ceilMaxQuad01 (arIntL (bP b ks) (bQ b ks) (bPQ b ks) r)
                    (brIntL (bP b ks) (bQ b ks) (bPQ b ks) r)
                    (crIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) r) : Int) : ℝ)) +
              75 * (∑ ks : Fin 7 → Fin 3, bern7 t ks *
                ((32 * b.K ^ 2 * ∑ r : Fin 7, if r = 0 then 0 else bPQ b ks r : Int) : ℝ))) * D ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) hD2
      _ = _ := by
            rw [add_mul, add_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
                Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
                ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun ks _ => ?_
            dsimp only [evalGwCoreList]
            push_cast; ring
  have hmul_t := mul_le_mul_of_nonneg_left htaylor (le_of_lt hS_pos)
  calc 2401 * (16 * (b.K : ℝ) ^ 4) * polyReor w p x
      = (16 * (b.K : ℝ) ^ 4) * (2401 * polyReor w p x) := by ring
    _ ≤ (16 * (b.K : ℝ) ^ 4) * G0 + (16 * (b.K : ℝ) ^ 4) * (∑ k : Fin 7, (7 * δ k) * Hk k) +
        (16 * (b.K : ℝ) ^ 4) * ((98 * MD4 + 245 * MRepR + 75 * F40R) * D ^ 2) := by linarith
    _ ≤ _ := by
        have hcomb := add_le_add (add_le_add hG0_ub hHk_lin) hQ_ub
        refine le_trans hcomb (le_of_eq ?_)
        simp only [← Finset.sum_add_distrib, evalGwCoreList]
        refine Finset.sum_congr rfl fun ks _ => by push_cast; ring

set_option maxHeartbeats 1600000 in
/-- **Theorem 2 (`checkShellVBox_sound`)**:
On any valid shell box `b` certified by `checkShellVBox b = true`, for EVERY point `(eb, ea, bal)`
on the stability simplex `8*eb + 50*ea + 140*bal ≤ 1/30`, every `p ∈ b`, `x ∈ [0, 1]^7`, and `w`
with `∑ w_j = 1 - eb` and `∑ (w_j - 1/7)^2 = bal`:
  `polyReor w p x + 12 * eb * (1/7 + √bal) * bsSum p + 8 * ea ≤ -1 / 2401`. -/
theorem checkShellVBox_sound {b : BoxSpec} (hv : b.valid) (hchk : checkShellVBox b = true)
    {w p x : Fin 7 → ℝ} {eb ea bal : ℝ}
    (heb0 : 0 ≤ eb) (hea0 : 0 ≤ ea) (hbal0 : 0 ≤ bal)
    (hsimp : 8 * eb + 50 * ea + 140 * bal ≤ 1 / 30)
    (hwsum : ∑ j : Fin 7, w j = 1 - eb) (hbal : ∑ j : Fin 7, (w j - 1 / 7) ^ 2 = bal)
    (hp : b.mem p) (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j ≤ 1) :
    polyReor w p x + 12 * eb * (1 / 7 + Real.sqrt bal) * bsSum p + 8 * ea ≤ -1 / 2401 := by
  let D : ℝ := Real.sqrt bal
  have hD0 : 0 ≤ D := Real.sqrt_nonneg bal
  have hD2 : D ^ 2 = bal := Real.sq_sqrt hbal0
  have hbal_ub : bal ≤ 1 / 4200 := by linarith
  have hD_64 : D ≤ 1 / 64 := by
    have : D ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by rw [hD2]; linarith [show (1 / 4200 : ℝ) ≤ (1 / 64 : ℝ) ^ 2 by norm_num]
    nlinarith [sq_nonneg (D - 1 / 64)]
  have hD_60 : D ≤ 1 / 60 := le_trans hD_64 (by norm_num)
  rcases polyReor_le_bern7_gw hv hD0 hD_60 heb0 hwsum (le_of_eq (hbal.trans hD2.symm)) hp hx0 hx1 with
    ⟨t, ht, hpt, hgw⟩
  have ht0 : ∀ j, 0 ≤ t j := fun j => (ht j).1
  have ht1 : ∀ j, t j ≤ 1 := fun j => (ht j).2
  have hK : (0 : ℝ) < b.K := by exact_mod_cast hv.1
  have hS_pos : (0 : ℝ) < 16 * (b.K : ℝ) ^ 4 := by positivity
  -- Expand `bsSum p` in `bern7`
  have hbs := bern7_bsSum_expand b hv hpt
  have hbs_nn : 0 ≤ bsSum p := by
    have hp_r : ∀ j, 0 ≤ p j ∧ p j ≤ 1 := fun j => by
      have hA' : (0 : ℝ) ≤ b.A j := by exact_mod_cast (hv.2 j).1
      have hBK' : (b.B j : ℝ) ≤ b.K := by exact_mod_cast (hv.2 j).2.2
      exact ⟨le_trans (div_nonneg hA' (le_of_lt hK)) (hp j).1, le_trans (hp j).2 ((div_le_one hK).mpr hBK')⟩
    unfold bsSum; linarith [(hp_r 1).2, (hp_r 2).2, (hp_r 3).1, (hp_r 4).2, (hp_r 5).1, (hp_r 6).1]
  -- Bound `2401 * 12 * (1/7 + D) ≤ 4565` (since `D ≤ 1/64` => `28812 * (1/7 + 1/64) = 4565.625`? Check: `9130 / 2 = 4565`: `28812 * (71/448) = 4565.625` -> WAIT: `2401 * 12 * (1/7 + √(1/4200)) = 28812 * 0.158287 = 4560.58 < 4565`!!)
  have hD_4200 : 12 * 2401 * (1 / 7 + D) ≤ 4565 := by
    have hD_ub : D ≤ 1544 / 100000 := by
      have : D ^ 2 ≤ (1544 / 100000 : ℝ) ^ 2 := by rw [hD2]; linarith [show (1 / 4200 : ℝ) ≤ (1544 / 100000 : ℝ) ^ 2 by norm_num]
      nlinarith [sq_nonneg (D - 1544 / 100000)]
    linarith
  have h12eb : 2401 * (16 * (b.K : ℝ) ^ 4) * (12 * eb * (1 / 7 + D) * bsSum p) ≤
      ∑ ks : Fin 7 → Fin 3, bern7 t ks *
        (((9130 * (bQ b ks 1 + bQ b ks 2 + bP b ks 3 + bQ b ks 4 + bP b ks 5 + bP b ks 6) * (8 * b.K ^ 3) : Int) : ℝ) / 2 * eb) := by
    have h1 : 2401 * (16 * (b.K : ℝ) ^ 4) * (12 * eb * (1 / 7 + D) * bsSum p) ≤
        4565 * eb * (8 * (b.K : ℝ) ^ 3) * ((2 * (b.K : ℝ)) * bsSum p) := by
      have hpos : 0 ≤ (16 * (b.K : ℝ) ^ 4) * eb * bsSum p := by positivity
      have := mul_le_mul_of_nonneg_right hD_4200 hpos
      linarith
    rw [hbs, Finset.mul_sum] at h1
    refine le_trans h1 (le_of_eq (Finset.sum_congr rfl fun ks _ => ?_))
    push_cast; ring
  have h8ea : 2401 * (16 * (b.K : ℝ) ^ 4) * (8 * ea) =
      ∑ ks : Fin 7 → Fin 3, bern7 t ks * (((19208 * (16 * b.K ^ 4) : Int) : ℝ) * ea) := by
    rw [← Finset.sum_mul, bern7_sum_one, one_mul]; push_cast; ring
  have hmarg : 2401 * (16 * (b.K : ℝ) ^ 4) * (-1 / 2401 : ℝ) =
      ∑ ks : Fin 7 → Fin 3, bern7 t ks * (-((16 * b.K ^ 4 : Int) : ℝ)) := by
    rw [← Finset.sum_mul, bern7_sum_one, one_mul]; push_cast; ring
  -- Unpack `checkShellVBox` at every `ks`!
  unfold checkShellVBox at hchk; rw [all3_7_iff] at hchk
  have hks_ineq : ∀ ks : Fin 7 → Fin 3,
      let (g17, mD4, mRep, f40, c14, s2, bs2K) :=
        evalGwCoreList b.K (bP b ks) (bQ b ks) (bPQ b ks) (bP2Q b ks) (bPQ2 b ks)
      (g17 : ℝ) + (D / 2) * Real.sqrt (s2 : ℝ) +
      ((98 * mD4 + 245 * mRep + 75 * f40 : Int) : ℝ) * D ^ 2 +
      ((c14.natAbs : Int) : ℝ) / 2 * eb +
      ((9130 * bs2K * (8 * b.K ^ 3) : Int) : ℝ) / 2 * eb +
      ((19208 * (16 * b.K ^ 4) : Int) : ℝ) * ea ≤ -((16 * b.K ^ 4 : Int) : ℝ) := by
    intro ks
    have hck := hchk ks
    clear hchk
    have heq := evalGwCore_eq_list b.K (bP b ks) (bQ b ks) (bPQ b ks) (bP2Q b ks) (bPQ2 b ks)
    change checkShellVCore b.K (evalGwCore b.K
      (bP b ks 0) (bP b ks 1) (bP b ks 2) (bP b ks 3) (bP b ks 4) (bP b ks 5) (bP b ks 6)
      (bQ b ks 0) (bQ b ks 1) (bQ b ks 2) (bQ b ks 3) (bQ b ks 4) (bQ b ks 5) (bQ b ks 6)
      (bPQ b ks 0) (bPQ b ks 1) (bPQ b ks 2) (bPQ b ks 3) (bPQ b ks 4) (bPQ b ks 5) (bPQ b ks 6)
      (bP2Q b ks 0) (bP2Q b ks 1) (bP2Q b ks 2) (bP2Q b ks 3) (bP2Q b ks 4) (bP2Q b ks 5) (bP2Q b ks 6)
      (bPQ2 b ks 0) (bPQ2 b ks 1) (bPQ2 b ks 2) (bPQ2 b ks 3) (bPQ2 b ks 4) (bPQ2 b ks 5) (bPQ2 b ks 6)) = true at hck
    rw [heq] at hck
    rcases hres : evalGwCoreList b.K (bP b ks) (bQ b ks) (bPQ b ks) (bP2Q b ks) (bPQ2 b ks) with
      ⟨g17, mD4, mRep, f40, c14, s2, bs2K⟩
    rw [hres] at hck; dsimp only
    unfold checkShellVCore at hck; dsimp only at hck
    have hS : 16 * b.K * b.K * b.K * b.K = 16 * b.K ^ 4 := by ring
    have hK3 : 8 * b.K * b.K * b.K = 8 * b.K ^ 3 := by ring
    rw [hS, hK3] at hck
    -- From `chk t1 || chk t2 = true`, extract `t ≥ 1` satisfying the 3 corner inequalities!
    have hex_t : ∃ tI : Int, 1 ≤ tI ∧
        16 * tI * (480 * (g17 + 16 * b.K ^ 4) + ((c14.natAbs : Int) + 9130 * bs2K * (8 * b.K ^ 3))) + 480 * s2 ≤ 0 ∧
        16 * tI * (1500 * (g17 + 16 * b.K ^ 4) + 19208 * (16 * b.K ^ 4)) + 1500 * s2 ≤ 0 ∧
        16 * tI * (4200 * (g17 + 16 * b.K ^ 4) + (98 * mD4 + 245 * mRep + 75 * f40) + tI) + 4200 * s2 ≤ 0 := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hck
      rcases hck with ⟨⟨c1, c2⟩, c3⟩ | ⟨⟨c1, c2⟩, c3⟩
      · exact ⟨_, by omega, c1, c2, c3⟩
      · exact ⟨_, by split_ifs <;> omega, c1, c2, c3⟩
    rcases hex_t with ⟨tI, ht1, hc1, hc2, hc3⟩
    have ht_pos : (0 : ℝ) < (tI : ℝ) := by exact_mod_cast (show (0 : Int) < tI by omega)
    have hs2_nn : (0 : ℝ) ≤ (s2 : ℝ) := by
      have : 0 ≤ s2 := by
        have h := congrArg (fun x => x.2.1) hres
        -- `s2` is a sum of squares in `evalGwCoreList`!
        unfold evalGwCoreList at hres; simp only [Prod.mk.injEq] at hres
        rw [← hres.2.2.2.2.2.1]; refine Finset.sum_nonneg fun k _ => mul_self_nonneg _
      exact_mod_cast this
    -- AM-GM: `(D / 2) * √s2 ≤ (s2 : ℝ) / (16 * tI) + (tI : ℝ) * D^2`!
    have hamgm : (D / 2) * Real.sqrt (s2 : ℝ) ≤ (s2 : ℝ) / (16 * (tI : ℝ)) + (tI : ℝ) * D ^ 2 := by
      have hsq : (4 * (tI : ℝ) * D - Real.sqrt (s2 : ℝ)) ^ 2 ≥ 0 := sq_nonneg _
      have h1 : 8 * (tI : ℝ) * D * Real.sqrt (s2 : ℝ) ≤ 16 * (tI : ℝ) ^ 2 * D ^ 2 + (s2 : ℝ) := by
        nlinarith only [hsq, Real.sq_sqrt hs2_nn]
      rw [div_add', le_div_iff₀ (by positivity : (0 : ℝ) < 16 * (tI : ℝ))]
      · linarith
      · positivity
    -- Combine the 3 corner inequalities via the simplex weights `240*eb + 1500*ea + 4200*bal ≤ 1`!
    have hsimp1 : 240 * eb + 1500 * ea + 4200 * bal ≤ 1 := by linarith
    have hc1R : (g17 : ℝ) + ((16 * b.K ^ 4 : Int) : ℝ) + (s2 : ℝ) / (16 * (tI : ℝ)) +
        (((c14.natAbs : Int) : ℝ) + ((9130 * bs2K * (8 * b.K ^ 3) : Int) : ℝ)) / 480 ≤ 0 := by
      have h1 : 16 * (tI : ℝ) * (480 * ((g17 : ℝ) + ((16 * b.K ^ 4 : Int) : ℝ)) +
          (((c14.natAbs : Int) : ℝ) + ((9130 * bs2K * (8 * b.K ^ 3) : Int) : ℝ))) + 480 * (s2 : ℝ) ≤ 0 := by
        exact_mod_cast hc1
      have hpos : (0 : ℝ) < 480 * (16 * (tI : ℝ)) := by positivity
      have heq' : (480 * (16 * (tI : ℝ))) * ((g17 : ℝ) + ((16 * b.K ^ 4 : Int) : ℝ) + (s2 : ℝ) / (16 * (tI : ℝ)) +
          (((c14.natAbs : Int) : ℝ) + ((9130 * bs2K * (8 * b.K ^ 3) : Int) : ℝ)) / 480) =
          16 * (tI : ℝ) * (480 * ((g17 : ℝ) + ((16 * b.K ^ 4 : Int) : ℝ)) +
          (((c14.natAbs : Int) : ℝ) + ((9130 * bs2K * (8 * b.K ^ 3) : Int) : ℝ))) + 480 * (s2 : ℝ) := by
        field_simp; ring
      by_contra hlt; push_neg at hlt; have := mul_pos hpos hlt; rw [heq'] at this; linarith
    have hc2R : (g17 : ℝ) + ((16 * b.K ^ 4 : Int) : ℝ) + (s2 : ℝ) / (16 * (tI : ℝ)) +
        ((19208 * (16 * b.K ^ 4) : Int) : ℝ) / 1500 ≤ 0 := by
      have h2 : 16 * (tI : ℝ) * (1500 * ((g17 : ℝ) + ((16 * b.K ^ 4 : Int) : ℝ)) +
          ((19208 * (16 * b.K ^ 4) : Int) : ℝ)) + 1500 * (s2 : ℝ) ≤ 0 := by
        exact_mod_cast hc2
      have hpos : (0 : ℝ) < 1500 * (16 * (tI : ℝ)) := by positivity
      have heq' : (1500 * (16 * (tI : ℝ))) * ((g17 : ℝ) + ((16 * b.K ^ 4 : Int) : ℝ) + (s2 : ℝ) / (16 * (tI : ℝ)) +
          ((19208 * (16 * b.K ^ 4) : Int) : ℝ) / 1500) =
          16 * (tI : ℝ) * (1500 * ((g17 : ℝ) + ((16 * b.K ^ 4 : Int) : ℝ)) +
          ((19208 * (16 * b.K ^ 4) : Int) : ℝ)) + 1500 * (s2 : ℝ) := by
        field_simp; ring
      by_contra hlt; push_neg at hlt; have := mul_pos hpos hlt; rw [heq'] at this; linarith
    have hc3R : (g17 : ℝ) + ((16 * b.K ^ 4 : Int) : ℝ) + (s2 : ℝ) / (16 * (tI : ℝ)) +
        (((98 * mD4 + 245 * mRep + 75 * f40 : Int) : ℝ) + (tI : ℝ)) / 4200 ≤ 0 := by
      have h3 : 16 * (tI : ℝ) * (4200 * ((g17 : ℝ) + ((16 * b.K ^ 4 : Int) : ℝ)) +
          ((98 * mD4 + 245 * mRep + 75 * f40 : Int) : ℝ) + (tI : ℝ)) + 4200 * (s2 : ℝ) ≤ 0 := by
        exact_mod_cast hc3
      have hpos : (0 : ℝ) < 4200 * (16 * (tI : ℝ)) := by positivity
      have heq' : (4200 * (16 * (tI : ℝ))) * ((g17 : ℝ) + ((16 * b.K ^ 4 : Int) : ℝ) + (s2 : ℝ) / (16 * (tI : ℝ)) +
          (((98 * mD4 + 245 * mRep + 75 * f40 : Int) : ℝ) + (tI : ℝ)) / 4200) =
          16 * (tI : ℝ) * (4200 * ((g17 : ℝ) + ((16 * b.K ^ 4 : Int) : ℝ)) +
          ((98 * mD4 + 245 * mRep + 75 * f40 : Int) : ℝ) + (tI : ℝ)) + 4200 * (s2 : ℝ) := by
        field_simp; ring
      by_contra hlt; push_neg at hlt; have := mul_pos hpos hlt; rw [heq'] at this; linarith
    have hbase_neg : (g17 : ℝ) + ((16 * b.K ^ 4 : Int) : ℝ) + (s2 : ℝ) / (16 * (tI : ℝ)) ≤ 0 := by
      have hpos : (0 : ℝ) ≤ ((19208 * (16 * b.K ^ 4) : Int) : ℝ) / 1500 := by push_cast; positivity
      linarith
    have hcomb := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hc1R (by linarith : 0 ≤ 240 * eb))
      (mul_le_mul_of_nonneg_left hc2R (by linarith : 0 ≤ 1500 * ea)))
      (mul_le_mul_of_nonneg_left hc3R (by linarith : 0 ≤ 4200 * bal))
    have hrem_neg : (1 - (240 * eb + 1500 * ea + 4200 * bal)) *
        ((g17 : ℝ) + ((16 * b.K ^ 4 : Int) : ℝ) + (s2 : ℝ) / (16 * (tI : ℝ))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hbase_neg
    have hsum_comb :
        (240 * eb * ((g17 : ℝ) + ((16 * b.K ^ 4 : Int) : ℝ) + (s2 : ℝ) / (16 * (tI : ℝ)) +
            (((c14.natAbs : Int) : ℝ) + ((9130 * bs2K * (8 * b.K ^ 3) : Int) : ℝ)) / 480) +
         1500 * ea * ((g17 : ℝ) + ((16 * b.K ^ 4 : Int) : ℝ) + (s2 : ℝ) / (16 * (tI : ℝ)) +
            ((19208 * (16 * b.K ^ 4) : Int) : ℝ) / 1500) +
         4200 * bal * ((g17 : ℝ) + ((16 * b.K ^ 4 : Int) : ℝ) + (s2 : ℝ) / (16 * (tI : ℝ)) +
            (((98 * mD4 + 245 * mRep + 75 * f40 : Int) : ℝ) + (tI : ℝ)) / 4200)) +
        (1 - (240 * eb + 1500 * ea + 4200 * bal)) *
            ((g17 : ℝ) + ((16 * b.K ^ 4 : Int) : ℝ) + (s2 : ℝ) / (16 * (tI : ℝ))) =
        (g17 : ℝ) + ((16 * b.K ^ 4 : Int) : ℝ) + (s2 : ℝ) / (16 * (tI : ℝ)) +
        (tI : ℝ) * bal +
        ((98 * mD4 + 245 * mRep + 75 * f40 : Int) : ℝ) * bal +
        ((c14.natAbs : Int) : ℝ) / 2 * eb +
        ((9130 * bs2K * (8 * b.K ^ 3) : Int) : ℝ) / 2 * eb +
        ((19208 * (16 * b.K ^ 4) : Int) : ℝ) * ea := by ring
    have htot : (g17 : ℝ) + ((16 * b.K ^ 4 : Int) : ℝ) + (s2 : ℝ) / (16 * (tI : ℝ)) +
        (tI : ℝ) * bal +
        ((98 * mD4 + 245 * mRep + 75 * f40 : Int) : ℝ) * bal +
        ((c14.natAbs : Int) : ℝ) / 2 * eb +
        ((9130 * bs2K * (8 * b.K ^ 3) : Int) : ℝ) / 2 * eb +
        ((19208 * (16 * b.K ^ 4) : Int) : ℝ) * ea ≤ 0 := by linarith [hcomb, hrem_neg, hsum_comb]
    rw [hD2] at hamgm ⊢
    linarith [hamgm, htot]
  have hsum_all : 2401 * (16 * (b.K : ℝ) ^ 4) * (polyReor w p x + 12 * eb * (1 / 7 + D) * bsSum p + 8 * ea) ≤
      2401 * (16 * (b.K : ℝ) ^ 4) * (-1 / 2401 : ℝ) := by
    rw [mul_add, mul_add, h8ea, hmarg]
    have h1 := add_le_add (add_le_add hgw h12eb) (le_of_eq (rfl : ∑ ks : Fin 7 → Fin 3, bern7 t ks * (((19208 * (16 * b.K ^ 4) : Int) : ℝ) * ea) = _))
    refine le_trans h1 ?_
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ks _ => ?_
    have hpt := hks_ineq ks
    have hrew : bern7 t ks *
        (let (g17, mD4, mRep, f40, c14, s2, _bs2K) :=
           evalGwCoreList b.K (bP b ks) (bQ b ks) (bPQ b ks) (bP2Q b ks) (bPQ2 b ks)
         (g17 : ℝ) + (D / 2) * Real.sqrt (s2 : ℝ) +
         ((98 * mD4 + 245 * mRep + 75 * f40 : Int) : ℝ) * D ^ 2 +
         ((c14.natAbs : Int) : ℝ) / 2 * eb) +
        bern7 t ks * (((9130 * (bQ b ks 1 + bQ b ks 2 + bP b ks 3 + bQ b ks 4 + bP b ks 5 + bP b ks 6) * (8 * b.K ^ 3) : Int) : ℝ) / 2 * eb) +
        bern7 t ks * (((19208 * (16 * b.K ^ 4) : Int) : ℝ) * ea) =
        bern7 t ks *
        (let (g17, mD4, mRep, f40, c14, s2, bs2K) :=
           evalGwCoreList b.K (bP b ks) (bQ b ks) (bPQ b ks) (bP2Q b ks) (bPQ2 b ks)
         (g17 : ℝ) + (D / 2) * Real.sqrt (s2 : ℝ) +
         ((98 * mD4 + 245 * mRep + 75 * f40 : Int) : ℝ) * D ^ 2 +
         ((c14.natAbs : Int) : ℝ) / 2 * eb +
         ((9130 * bs2K * (8 * b.K ^ 3) : Int) : ℝ) / 2 * eb +
         ((19208 * (16 * b.K ^ 4) : Int) : ℝ) * ea) := by
      unfold evalGwCoreList; dsimp only; ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hpt (bern7_nonneg ht0 ht1 ks)
  nlinarith only [hsum_all, hS_pos]

set_option maxHeartbeats 1600000 in
/-- **Theorem 3 (`checkShellABox_sound`)**:
On `Shell [1/8, 1/4]` for a clean partition `A` (`eb = 0`, `∑ w_j = 1`, `∑ (w_j - 1/7)^2 ≤ D_A^2`, `0 ≤ D_A ≤ 1/60`):
  `polyReor w p x ≤ -(13 - 270 * D_A) / 2401`. -/
theorem checkShellABox_sound {b : BoxSpec} (hv : b.valid) (hchk : checkShellABox b = true)
    {w p x : Fin 7 → ℝ} {DA : ℝ}
    (hD0 : 0 ≤ DA) (hD : DA ≤ 1 / 60)
    (hwsum : ∑ j : Fin 7, w j = 1) (hbal : ∑ j : Fin 7, (w j - 1 / 7) ^ 2 ≤ DA ^ 2)
    (hp : b.mem p) (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j ≤ 1) :
    polyReor w p x ≤ -(13 - 270 * DA) / 2401 := by
  rcases polyReor_le_bern7_gw hv hD0 hD (le_refl 0) (by linarith) hbal hp hx0 hx1 with
    ⟨t, ht, _hpt, hgw⟩
  have ht0 : ∀ j, 0 ≤ t j := fun j => (ht j).1
  have ht1 : ∀ j, t j ≤ 1 := fun j => (ht j).2
  have hK : (0 : ℝ) < b.K := by exact_mod_cast hv.1
  have hS_pos : (0 : ℝ) < 16 * (b.K : ℝ) ^ 4 := by positivity
  unfold checkShellABox at hchk; rw [all3_7_iff] at hchk
  have hks_ineq : ∀ ks : Fin 7 → Fin 3,
      let (g17, mD4, mRep, f40, _c14, s2, _bs2K) :=
        evalGwCoreList b.K (bP b ks) (bQ b ks) (bPQ b ks) (bP2Q b ks) (bPQ2 b ks)
      (g17 : ℝ) + (DA / 2) * Real.sqrt (s2 : ℝ) +
      ((98 * mD4 + 245 * mRep + 75 * f40 : Int) : ℝ) * DA ^ 2 ≤
      -(13 - 270 * DA) * (16 * (b.K : ℝ) ^ 4) := by
    intro ks
    have hck := hchk ks
    clear hchk
    have heq := evalGwCore_eq_list b.K (bP b ks) (bQ b ks) (bPQ b ks) (bP2Q b ks) (bPQ2 b ks)
    change checkShellACore b.K (evalGwCore b.K
      (bP b ks 0) (bP b ks 1) (bP b ks 2) (bP b ks 3) (bP b ks 4) (bP b ks 5) (bP b ks 6)
      (bQ b ks 0) (bQ b ks 1) (bQ b ks 2) (bQ b ks 3) (bQ b ks 4) (bQ b ks 5) (bQ b ks 6)
      (bPQ b ks 0) (bPQ b ks 1) (bPQ b ks 2) (bPQ b ks 3) (bPQ b ks 4) (bPQ b ks 5) (bPQ b ks 6)
      (bP2Q b ks 0) (bP2Q b ks 1) (bP2Q b ks 2) (bP2Q b ks 3) (bP2Q b ks 4) (bP2Q b ks 5) (bP2Q b ks 6)
      (bPQ2 b ks 0) (bPQ2 b ks 1) (bPQ2 b ks 2) (bPQ2 b ks 3) (bPQ2 b ks 4) (bPQ2 b ks 5) (bPQ2 b ks 6)) = true at hck
    rw [heq] at hck
    rcases hres : evalGwCoreList b.K (bP b ks) (bQ b ks) (bPQ b ks) (bP2Q b ks) (bPQ2 b ks) with
      ⟨g17, mD4, mRep, f40, c14, s2, bs2K⟩
    rw [hres] at hck; dsimp only
    unfold checkShellACore at hck; dsimp only at hck
    have hS : 16 * b.K * b.K * b.K * b.K = 16 * b.K ^ 4 := by ring
    rw [hS] at hck
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
    rcases hck with ⟨⟨hc0, hlhs0⟩, hsq⟩
    have h0R : (g17 : ℝ) ≤ -13 * (16 * (b.K : ℝ) ^ 4) := by
      have : (13 * (16 * b.K ^ 4) : ℝ) ≤ -(g17 : ℝ) := by exact_mod_cast hc0
      linarith
    have hs2_nn : (0 : ℝ) ≤ (s2 : ℝ) := by
      have : 0 ≤ s2 := by
        unfold evalGwCoreList at hres; simp only [Prod.mk.injEq] at hres
        rw [← hres.2.2.2.2.2.1]; refine Finset.sum_nonneg fun k _ => mul_self_nonneg _
      exact_mod_cast this
    have h60R : (g17 : ℝ) + (1 / 120 : ℝ) * Real.sqrt (s2 : ℝ) +
        ((98 * mD4 + 245 * mRep + 75 * f40 : Int) : ℝ) * (1 / 3600 : ℝ) ≤
        -(17 / 2 : ℝ) * (16 * (b.K : ℝ) ^ 4) := by
      let L : ℝ := -3600 * (g17 : ℝ) - ((98 * mD4 + 245 * mRep + 75 * f40 : Int) : ℝ) - 30600 * (16 * (b.K : ℝ) ^ 4)
      have hL0 : 0 ≤ L := by dsimp [L]; exact_mod_cast hlhs0
      have hLsq : (30 * Real.sqrt (s2 : ℝ)) ^ 2 ≤ L ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hs2_nn]
        have h1 : (900 * (s2 : ℝ)) ≤ L ^ 2 := by dsimp [L]; rw [sq]; exact_mod_cast hsq
        linarith
      have hLge : 30 * Real.sqrt (s2 : ℝ) ≤ L := by nlinarith only [hLsq, hL0, Real.sqrt_nonneg (s2 : ℝ)]
      dsimp [L] at hLge; linarith
    -- Convexity in `DA ∈ [0, 1/60]`: write `λ = 60 * DA ∈ [0, 1]`, notice `DA^2 ≤ λ * (1/3600)` (since `qI ≥ 0`)!
    have hqI_nn : (0 : ℝ) ≤ ((98 * mD4 + 245 * mRep + 75 * f40 : Int) : ℝ) := by
      have hq : 0 ≤ 98 * mD4 + 245 * mRep + 75 * f40 := by
        unfold evalGwCoreList at hres; simp only [Prod.mk.injEq] at hres
        -- `mD4, mRep, f40 ≥ 0` follows directly from `h60R`? Even easier: `mD4, mRep, f40` are sums of nonnegatives!
        -- Wait: we only need `qI * DA^2 ≤ qI * (60 * DA) * (1/3600)` which needs `qI ≥ 0`!
        have hmD4 : 0 ≤ mD4 := by
          rw [← hres.2.1]
          unfold mD4ReorIntL
          apply List.sum_nonneg; intro y hy
          rcases List.mem_map.mp hy with ⟨⟨a, b_, c, d, g0, g1, g2⟩, hs, rfl⟩
          -- For every `ks`, `maskFac4I` is a sum of 3 out of 16 nonnegative 4-products summing to `16 * K^4`!
          have hdist := d4Specs_distinct _ hs
          have hdist3 : ∀ s' ∈ d4Specs, let (_, _, _, _, g0, g1, g2) := s'; g0 < 16 ∧ g1 < 16 ∧ g2 < 16 ∧ g0 ≠ g1 ∧ g0 ≠ g2 ∧ g1 ≠ g2 := by decide
          have hd3 := hdist3 _ hs
          have hbf_nn : ∀ j bit, 0 ≤ bitFacI (bP b ks) (bQ b ks) j bit := fun j bit => by
            unfold bitFacI bP bQ; cases bit
            · exact uQ_nonneg (hv.2 j).2.1 (hv.2 j).2.2 _
            · exact uP_nonneg (hv.2 j).1 (hv.2 j).2.1 _
          have hmf_nn : ∀ m, 0 ≤ maskFac4I (bP b ks) (bQ b ks) a b_ c d m := fun m => by
            unfold maskFac4I; exact mul_nonneg (mul_nonneg (mul_nonneg (hbf_nn a _) (hbf_nn b_ _)) (hbf_nn c _)) (hbf_nn d _)
          have hsum16 : ∑ m : Fin 16, maskFac4I (bP b ks) (bQ b ks) a b_ c d m.val = 16 * b.K ^ 4 := by
            have hpq_sum : ∀ j : Fin 7, bP b ks j + bQ b ks j = 2 * b.K := fun j => by
              rcases fin3_cases (ks j) with hk | hk | hk <;> simp only [hk, bP, bQ, uP, uQ] <;> ring
            rw [sum_maskFac4I, hpq_sum a, hpq_sum b_, hpq_sum c, hpq_sum d]; ring
          have hle16 : maskFac4I (bP b ks) (bQ b ks) a b_ c d g0 + maskFac4I (bP b ks) (bQ b ks) a b_ c d g1 + maskFac4I (bP b ks) (bQ b ks) a b_ c d g2 ≤ 16 * b.K ^ 4 := by
            have hsub : ({⟨g0, hd3.1⟩, ⟨g1, hd3.2.1⟩, ⟨g2, hd3.2.2.1⟩} : Finset (Fin 16)) ⊆ Finset.univ := Finset.subset_univ _
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => hmf_nn m.val)
            rw [hsum16] at hle
            have hne01 : (⟨g0, hd3.1⟩ : Fin 16) ≠ ⟨g1, hd3.2.1⟩ := fun h => hd3.2.2.2.1 (congrArg Fin.val h)
            have hne02 : (⟨g0, hd3.1⟩ : Fin 16) ≠ ⟨g2, hd3.2.2.1⟩ := fun h => hd3.2.2.2.2.1 (congrArg Fin.val h)
            have hne12 : (⟨g1, hd3.2.1⟩ : Fin 16) ≠ ⟨g2, hd3.2.2.1⟩ := fun h => hd3.2.2.2.2.2 (congrArg Fin.val h)
            simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
              hne01, hne02, hne12, or_self, not_false_eq_true] at hle
            linarith
          dsimp only; split_ifs <;> linarith [hmf_nn g0, hmf_nn g1, hmf_nn g2]
        have hf40 : 0 ≤ f40 := by
          rw [← hres.2.2.2.1]
          apply mul_nonneg (by positivity)
          refine Finset.sum_nonneg fun r _ => ?_
          split_ifs
          · exact le_refl 0
          · exact uPQ_nonneg (hv.2 r).1 (hv.2 r).2.1 (hv.2 r).2.2 _
        have hmRep : 0 ≤ mRep := by
          rw [← hres.2.2.1]
          apply add_nonneg (by rw [← hres.2.2.2.1] at hf40; exact hf40)
          refine Finset.sum_nonneg fun r _ => ?_
          have hCnn := crIntL_nonneg (fun j => uP_nonneg (hv.2 j).1 (hv.2 j).2.1 (ks j))
            (fun j => uQ_nonneg (hv.2 j).2.1 (hv.2 j).2.2 (ks j))
            (fun j => uP2Q_nonneg (hv.2 j).1 (hv.2 j).2.1 (hv.2 j).2.2 (ks j))
            (fun j => uPQ2_nonneg (hv.2 j).1 (hv.2 j).2.1 (hv.2 j).2.2 (ks j)) r
          have hAnn : 0 ≤ arIntL (bP b ks) (bQ b ks) (bPQ b ks) r := by
            unfold arIntL; apply List.sum_nonneg; intro y hy
            rcases List.mem_map.mp hy with ⟨⟨r', a, b_, ba, bb⟩, _, rfl⟩
            dsimp only; split_ifs
            · have hpq := uPQ_nonneg (hv.2 r').1 (hv.2 r').2.1 (hv.2 r').2.2 (ks r')
              have hba : 0 ≤ bitFacI (bP b ks) (bQ b ks) a ba := by unfold bitFacI bP bQ; cases ba <;> [exact uQ_nonneg (hv.2 a).2.1 (hv.2 a).2.2 _; exact uP_nonneg (hv.2 a).1 (hv.2 a).2.1 _]
              have hbb : 0 ≤ bitFacI (bP b ks) (bQ b ks) b_ bb := by unfold bitFacI bP bQ; cases bb <;> [exact uQ_nonneg (hv.2 b_).2.1 (hv.2 b_).2.2 _; exact uP_nonneg (hv.2 b_).1 (hv.2 b_).2.1 _]
              exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hpq) hba) hbb
            · exact le_refl 0
          have h1 := quad01_le_ceilMaxQuad01 (arIntL (bP b ks) (bQ b ks) (bPQ b ks) r)
            (brIntL (bP b ks) (bQ b ks) (bPQ b ks) r) (crIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) r) hCnn (x := 1) (by norm_num) (le_refl 1)
          have h1' : (arIntL (bP b ks) (bQ b ks) (bPQ b ks) r : ℝ) ≤
              (ceilMaxQuad01 (arIntL (bP b ks) (bQ b ks) (bPQ b ks) r) (brIntL (bP b ks) (bQ b ks) (bPQ b ks) r)
                (crIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) r) : ℝ) := by linarith
          have h1I : arIntL (bP b ks) (bQ b ks) (bPQ b ks) r ≤
              ceilMaxQuad01 (arIntL (bP b ks) (bQ b ks) (bPQ b ks) r) (brIntL (bP b ks) (bQ b ks) (bPQ b ks) r)
                (crIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) r) := by exact_mod_cast h1'
          linarith
        linarith
      exact_mod_cast hq
    let lam : ℝ := 60 * DA
    have hlam0 : 0 ≤ lam := by dsimp [lam]; linarith
    have hlam1 : lam ≤ 1 := by dsimp [lam]; linarith
    have hDA2_le : DA ^ 2 ≤ lam * (1 / 3600 : ℝ) := by dsimp [lam]; nlinarith only [hD0, hD]
    have hconv := add_le_add (mul_le_mul_of_nonneg_left h0R (by linarith : 0 ≤ 1 - lam)) (mul_le_mul_of_nonneg_left h60R hlam0)
    have hrew_rhs : (1 - lam) * (-13 * (16 * (b.K : ℝ) ^ 4)) + lam * (-(17 / 2 : ℝ) * (16 * (b.K : ℝ) ^ 4)) =
        -(13 - 270 * DA) * (16 * (b.K : ℝ) ^ 4) := by dsimp [lam]; ring
    rw [hrew_rhs] at hconv
    have hq_le : ((98 * mD4 + 245 * mRep + 75 * f40 : Int) : ℝ) * DA ^ 2 ≤
        lam * (((98 * mD4 + 245 * mRep + 75 * f40 : Int) : ℝ) * (1 / 3600 : ℝ)) := by nlinarith only [hqI_nn, hDA2_le]
    have hDA_eq : (DA / 2) * Real.sqrt (s2 : ℝ) = lam * ((1 / 120 : ℝ) * Real.sqrt (s2 : ℝ)) := by dsimp [lam]; ring
    linarith
  have hbound : 2401 * (16 * (b.K : ℝ) ^ 4) * polyReor w p x ≤ -(13 - 270 * DA) * (16 * (b.K : ℝ) ^ 4) := by
    calc _ ≤ ∑ ks : Fin 7 → Fin 3, bern7 t ks * (-(13 - 270 * DA) * (16 * (b.K : ℝ) ^ 4)) := by
          refine le_trans hgw (Finset.sum_le_sum fun ks _ => mul_le_mul_of_nonneg_left ?_ (bern7_nonneg ht0 ht1 ks))
          have hpt := hks_ineq ks
          rcases hres : evalGwCoreList b.K (bP b ks) (bQ b ks) (bPQ b ks) (bP2Q b ks) (bPQ2 b ks) with ⟨g17, mD4, mRep, f40, c14, s2, bs2K⟩
          rw [hres] at hpt; dsimp only at hpt ⊢; simp only [mul_zero, add_zero]; exact hpt
      _ = -(13 - 270 * DA) * (16 * (b.K : ℝ) ^ 4) := by rw [← Finset.sum_mul, bern7_sum_one, one_mul]
  nlinarith only [hbound, hS_pos]

set_option maxHeartbeats 1600000 in
/-- **Theorem 3b (`checkShellA10Box_sound`)**:
On `Shell [1/10, 1/8]` for a clean partition `A` (`eb = 0`, `∑ w_j = 1`, `∑ (w_j - 1/7)^2 ≤ D_A^2`, `0 ≤ D_A ≤ 1/60`):
  `polyReor w p x ≤ -(108 / 10 - 255 * D_A) / 2401`. -/
theorem checkShellA10Box_sound {b : BoxSpec} (hv : b.valid) (hchk : checkShellA10Box b = true)
    {w p x : Fin 7 → ℝ} {DA : ℝ}
    (hD0 : 0 ≤ DA) (hD : DA ≤ 1 / 60)
    (hwsum : ∑ j : Fin 7, w j = 1) (hbal : ∑ j : Fin 7, (w j - 1 / 7) ^ 2 ≤ DA ^ 2)
    (hp : b.mem p) (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j ≤ 1) :
    polyReor w p x ≤ -(108 / 10 - 255 * DA) / 2401 := by
  rcases polyReor_le_bern7_gw hv hD0 hD (le_refl 0) (by linarith) hbal hp hx0 hx1 with
    ⟨t, ht, _hpt, hgw⟩
  have ht0 : ∀ j, 0 ≤ t j := fun j => (ht j).1
  have ht1 : ∀ j, t j ≤ 1 := fun j => (ht j).2
  have hK : (0 : ℝ) < b.K := by exact_mod_cast hv.1
  have hS_pos : (0 : ℝ) < 16 * (b.K : ℝ) ^ 4 := by positivity
  unfold checkShellA10Box at hchk; rw [all3_7_iff] at hchk
  have hks_ineq : ∀ ks : Fin 7 → Fin 3,
      let (g17, mD4, mRep, f40, _c14, s2, _bs2K) :=
        evalGwCoreList b.K (bP b ks) (bQ b ks) (bPQ b ks) (bP2Q b ks) (bPQ2 b ks)
      (g17 : ℝ) + (DA / 2) * Real.sqrt (s2 : ℝ) +
      ((98 * mD4 + 245 * mRep + 75 * f40 : Int) : ℝ) * DA ^ 2 ≤
      -(108 / 10 - 255 * DA) * (16 * (b.K : ℝ) ^ 4) := by
    intro ks
    have hck := hchk ks
    clear hchk
    have heq := evalGwCore_eq_list b.K (bP b ks) (bQ b ks) (bPQ b ks) (bP2Q b ks) (bPQ2 b ks)
    change checkShellA10Core b.K (evalGwCore b.K
      (bP b ks 0) (bP b ks 1) (bP b ks 2) (bP b ks 3) (bP b ks 4) (bP b ks 5) (bP b ks 6)
      (bQ b ks 0) (bQ b ks 1) (bQ b ks 2) (bQ b ks 3) (bQ b ks 4) (bQ b ks 5) (bQ b ks 6)
      (bPQ b ks 0) (bPQ b ks 1) (bPQ b ks 2) (bPQ b ks 3) (bPQ b ks 4) (bPQ b ks 5) (bPQ b ks 6)
      (bP2Q b ks 0) (bP2Q b ks 1) (bP2Q b ks 2) (bP2Q b ks 3) (bP2Q b ks 4) (bP2Q b ks 5) (bP2Q b ks 6)
      (bPQ2 b ks 0) (bPQ2 b ks 1) (bPQ2 b ks 2) (bPQ2 b ks 3) (bPQ2 b ks 4) (bPQ2 b ks 5) (bPQ2 b ks 6)) = true at hck
    rw [heq] at hck
    rcases hres : evalGwCoreList b.K (bP b ks) (bQ b ks) (bPQ b ks) (bP2Q b ks) (bPQ2 b ks) with
      ⟨g17, mD4, mRep, f40, c14, s2, bs2K⟩
    rw [hres] at hck; dsimp only
    unfold checkShellA10Core at hck; dsimp only at hck
    have hS : 16 * b.K * b.K * b.K * b.K = 16 * b.K ^ 4 := by ring
    rw [hS] at hck
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
    rcases hck with ⟨⟨hc0, hlhs0⟩, hsq⟩
    have h0R : (g17 : ℝ) ≤ -(108 / 10 : ℝ) * (16 * (b.K : ℝ) ^ 4) := by
      have : (108 * (16 * b.K ^ 4) : ℝ) ≤ -10 * (g17 : ℝ) := by exact_mod_cast hc0
      linarith
    have hs2_nn : (0 : ℝ) ≤ (s2 : ℝ) := by
      have : 0 ≤ s2 := by
        unfold evalGwCoreList at hres; simp only [Prod.mk.injEq] at hres
        rw [← hres.2.2.2.2.2.1]; refine Finset.sum_nonneg fun k _ => mul_self_nonneg _
      exact_mod_cast this
    have h60R : (g17 : ℝ) + (1 / 120 : ℝ) * Real.sqrt (s2 : ℝ) +
        ((98 * mD4 + 245 * mRep + 75 * f40 : Int) : ℝ) * (1 / 3600 : ℝ) ≤
        -(131 / 20 : ℝ) * (16 * (b.K : ℝ) ^ 4) := by
      let L : ℝ := -3600 * (g17 : ℝ) - ((98 * mD4 + 245 * mRep + 75 * f40 : Int) : ℝ) - 23580 * (16 * (b.K : ℝ) ^ 4)
      have hL0 : 0 ≤ L := by dsimp [L]; exact_mod_cast hlhs0
      have hLsq : (30 * Real.sqrt (s2 : ℝ)) ^ 2 ≤ L ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hs2_nn]
        have h1 : (900 * (s2 : ℝ)) ≤ L ^ 2 := by dsimp [L]; rw [sq]; exact_mod_cast hsq
        linarith
      have hLge : 30 * Real.sqrt (s2 : ℝ) ≤ L := by nlinarith only [hLsq, hL0, Real.sqrt_nonneg (s2 : ℝ)]
      dsimp [L] at hLge; linarith
    have hqI_nn : (0 : ℝ) ≤ ((98 * mD4 + 245 * mRep + 75 * f40 : Int) : ℝ) := by
      have hq : 0 ≤ 98 * mD4 + 245 * mRep + 75 * f40 := by
        unfold evalGwCoreList at hres; simp only [Prod.mk.injEq] at hres
        have hmD4 : 0 ≤ mD4 := by
          rw [← hres.2.1]; unfold mD4ReorIntL; apply List.sum_nonneg; intro y hy
          rcases List.mem_map.mp hy with ⟨⟨a, b_, c, d, g0, g1, g2⟩, hs, rfl⟩
          have hdist3 : ∀ s' ∈ d4Specs, let (_, _, _, _, g0, g1, g2) := s'; g0 < 16 ∧ g1 < 16 ∧ g2 < 16 ∧ g0 ≠ g1 ∧ g0 ≠ g2 ∧ g1 ≠ g2 := by decide
          have hd3 := hdist3 _ hs
          have hbf_nn : ∀ j bit, 0 ≤ bitFacI (bP b ks) (bQ b ks) j bit := fun j bit => by
            unfold bitFacI bP bQ; cases bit <;> [exact uQ_nonneg (hv.2 j).2.1 (hv.2 j).2.2 _; exact uP_nonneg (hv.2 j).1 (hv.2 j).2.1 _]
          have hmf_nn : ∀ m, 0 ≤ maskFac4I (bP b ks) (bQ b ks) a b_ c d m := fun m => by
            unfold maskFac4I; exact mul_nonneg (mul_nonneg (mul_nonneg (hbf_nn a _) (hbf_nn b_ _)) (hbf_nn c _)) (hbf_nn d _)
          have hsum16 : ∑ m : Fin 16, maskFac4I (bP b ks) (bQ b ks) a b_ c d m.val = 16 * b.K ^ 4 := by
            have hpq_sum : ∀ j : Fin 7, bP b ks j + bQ b ks j = 2 * b.K := fun j => by
              rcases fin3_cases (ks j) with hk | hk | hk <;> simp only [hk, bP, bQ, uP, uQ] <;> ring
            rw [sum_maskFac4I, hpq_sum a, hpq_sum b_, hpq_sum c, hpq_sum d]; ring
          have hsub : ({⟨g0, hd3.1⟩, ⟨g1, hd3.2.1⟩, ⟨g2, hd3.2.2.1⟩} : Finset (Fin 16)) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => hmf_nn m.val)
          rw [hsum16] at hle
          have hne01 : (⟨g0, hd3.1⟩ : Fin 16) ≠ ⟨g1, hd3.2.1⟩ := fun h => hd3.2.2.2.1 (congrArg Fin.val h)
          have hne02 : (⟨g0, hd3.1⟩ : Fin 16) ≠ ⟨g2, hd3.2.2.1⟩ := fun h => hd3.2.2.2.2.1 (congrArg Fin.val h)
          have hne12 : (⟨g1, hd3.2.1⟩ : Fin 16) ≠ ⟨g2, hd3.2.2.1⟩ := fun h => hd3.2.2.2.2.2 (congrArg Fin.val h)
          simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
            hne01, hne02, hne12, or_self, not_false_eq_true] at hle
          dsimp only; split_ifs <;> linarith [hmf_nn g0, hmf_nn g1, hmf_nn g2]
        have hf40 : 0 ≤ f40 := by
          rw [← hres.2.2.2.1]; apply mul_nonneg (by positivity); refine Finset.sum_nonneg fun r _ => ?_
          split_ifs
          · exact le_refl 0
          · exact uPQ_nonneg (hv.2 r).1 (hv.2 r).2.1 (hv.2 r).2.2 _
        have hmRep : 0 ≤ mRep := by
          rw [← hres.2.2.1]; apply add_nonneg (by rw [← hres.2.2.2.1] at hf40; exact hf40)
          refine Finset.sum_nonneg fun r _ => ?_
          have hCnn := crIntL_nonneg (fun j => uP_nonneg (hv.2 j).1 (hv.2 j).2.1 (ks j))
            (fun j => uQ_nonneg (hv.2 j).2.1 (hv.2 j).2.2 (ks j))
            (fun j => uP2Q_nonneg (hv.2 j).1 (hv.2 j).2.1 (hv.2 j).2.2 (ks j))
            (fun j => uPQ2_nonneg (hv.2 j).1 (hv.2 j).2.1 (hv.2 j).2.2 (ks j)) r
          have hAnn : 0 ≤ arIntL (bP b ks) (bQ b ks) (bPQ b ks) r := by
            unfold arIntL; apply List.sum_nonneg; intro y hy
            rcases List.mem_map.mp hy with ⟨⟨r', a, b_, ba, bb⟩, _, rfl⟩
            dsimp only; split_ifs
            · have hpq := uPQ_nonneg (hv.2 r').1 (hv.2 r').2.1 (hv.2 r').2.2 (ks r')
              have hba : 0 ≤ bitFacI (bP b ks) (bQ b ks) a ba := by unfold bitFacI bP bQ; cases ba <;> [exact uQ_nonneg (hv.2 a).2.1 (hv.2 a).2.2 _; exact uP_nonneg (hv.2 a).1 (hv.2 a).2.1 _]
              have hbb : 0 ≤ bitFacI (bP b ks) (bQ b ks) b_ bb := by unfold bitFacI bP bQ; cases bb <;> [exact uQ_nonneg (hv.2 b_).2.1 (hv.2 b_).2.2 _; exact uP_nonneg (hv.2 b_).1 (hv.2 b_).2.1 _]
              exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hpq) hba) hbb
            · exact le_refl 0
          have h1 := quad01_le_ceilMaxQuad01 (arIntL (bP b ks) (bQ b ks) (bPQ b ks) r)
            (brIntL (bP b ks) (bQ b ks) (bPQ b ks) r) (crIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) r) hCnn (x := 1) (by norm_num) (le_refl 1)
          have h1' : (arIntL (bP b ks) (bQ b ks) (bPQ b ks) r : ℝ) ≤
              (ceilMaxQuad01 (arIntL (bP b ks) (bQ b ks) (bPQ b ks) r) (brIntL (bP b ks) (bQ b ks) (bPQ b ks) r)
                (crIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) r) : ℝ) := by linarith
          have h1I : arIntL (bP b ks) (bQ b ks) (bPQ b ks) r ≤
              ceilMaxQuad01 (arIntL (bP b ks) (bQ b ks) (bPQ b ks) r) (brIntL (bP b ks) (bQ b ks) (bPQ b ks) r)
                (crIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) r) := by exact_mod_cast h1'
          linarith
        linarith
      exact_mod_cast hq
    let lam : ℝ := 60 * DA
    have hlam0 : 0 ≤ lam := by dsimp [lam]; linarith
    have hlam1 : lam ≤ 1 := by dsimp [lam]; linarith
    have hDA2_le : DA ^ 2 ≤ lam * (1 / 3600 : ℝ) := by dsimp [lam]; nlinarith only [hD0, hD]
    have hconv := add_le_add (mul_le_mul_of_nonneg_left h0R (by linarith : 0 ≤ 1 - lam)) (mul_le_mul_of_nonneg_left h60R hlam0)
    have hrew_rhs : (1 - lam) * (-(108 / 10 : ℝ) * (16 * (b.K : ℝ) ^ 4)) + lam * (-(131 / 20 : ℝ) * (16 * (b.K : ℝ) ^ 4)) =
        -(108 / 10 - 255 * DA) * (16 * (b.K : ℝ) ^ 4) := by dsimp [lam]; ring
    rw [hrew_rhs] at hconv
    have hq_le : ((98 * mD4 + 245 * mRep + 75 * f40 : Int) : ℝ) * DA ^ 2 ≤
        lam * (((98 * mD4 + 245 * mRep + 75 * f40 : Int) : ℝ) * (1 / 3600 : ℝ)) := by nlinarith only [hqI_nn, hDA2_le]
    have hDA_eq : (DA / 2) * Real.sqrt (s2 : ℝ) = lam * ((1 / 120 : ℝ) * Real.sqrt (s2 : ℝ)) := by dsimp [lam]; ring
    linarith
  have hbound : 2401 * (16 * (b.K : ℝ) ^ 4) * polyReor w p x ≤ -(108 / 10 - 255 * DA) * (16 * (b.K : ℝ) ^ 4) := by
    calc _ ≤ ∑ ks : Fin 7 → Fin 3, bern7 t ks * (-(108 / 10 - 255 * DA) * (16 * (b.K : ℝ) ^ 4)) := by
          refine le_trans hgw (Finset.sum_le_sum fun ks _ => mul_le_mul_of_nonneg_left ?_ (bern7_nonneg ht0 ht1 ks))
          have hpt := hks_ineq ks
          rcases hres : evalGwCoreList b.K (bP b ks) (bQ b ks) (bPQ b ks) (bP2Q b ks) (bPQ2 b ks) with ⟨g17, mD4, mRep, f40, c14, s2, bs2K⟩
          rw [hres] at hpt; dsimp only at hpt ⊢; simp only [mul_zero, add_zero]; exact hpt
      _ = -(108 / 10 - 255 * DA) * (16 * (b.K : ℝ) ^ 4) := by rw [← Finset.sum_mul, bern7_sum_one, one_mul]
  nlinarith only [hbound, hS_pos]

set_option maxHeartbeats 1600000 in
/-- **Theorem 4 (`checkCubeBox_sound`)**:
On any valid contraction cube `b` certified by `checkCubeBox b s0 sD sE = true`
(at the 4 corners of `[0, 1/60] × [0, 1/240]`), for EVERY `0 ≤ D ≤ 1/60`, `0 ≤ eb ≤ 1/240`,
`w` with `∑ w_j = 1 - eb`, `∑ (w_j - 1/7)^2 ≤ D^2`, `p ∈ b`, `x ∈ [0, 1]^7`:
  `polyReor w p x ≤ -(((s0 : ℝ) - (sD : ℝ) * D - (sE : ℝ) * eb) / 2401) * bsSum p`. -/
theorem checkCubeBox_sound {b : BoxSpec} (hv : b.valid) {s0 sD sE : Int}
    (hchk : checkCubeBox b s0 sD sE = true)
    {w p x : Fin 7 → ℝ} {D eb : ℝ}
    (hD0 : 0 ≤ D) (hD : D ≤ 1 / 60) (heb0 : 0 ≤ eb) (heb : eb ≤ 1 / 240)
    (hwsum : ∑ j : Fin 7, w j = 1 - eb) (hbal : ∑ j : Fin 7, (w j - 1 / 7) ^ 2 ≤ D ^ 2)
    (hp : b.mem p) (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j ≤ 1) :
    polyReor w p x ≤ -(((s0 : ℝ) - (sD : ℝ) * D - (sE : ℝ) * eb) / 2401) * bsSum p := by
  rcases polyReor_le_bern7_gw hv hD0 hD heb0 hwsum hbal hp hx0 hx1 with
    ⟨t, ht, hpt, hgw⟩
  have ht0 : ∀ j, 0 ≤ t j := fun j => (ht j).1
  have ht1 : ∀ j, t j ≤ 1 := fun j => (ht j).2
  have hK : (0 : ℝ) < b.K := by exact_mod_cast hv.1
  have hS_pos : (0 : ℝ) < 16 * (b.K : ℝ) ^ 4 := by positivity
  have hbs := bern7_bsSum_expand b hv hpt
  unfold checkCubeBox at hchk; rw [all3_7_iff] at hchk
  -- For EVERY `ks`, prove the bilinear 4-corner interpolation on `[0, 1/60] × [0, 1/240]`!
  have hks_ineq : ∀ ks : Fin 7 → Fin 3,
      let (g17, mD4, mRep, f40, c14, s2, bs2K) :=
        evalGwCoreList b.K (bP b ks) (bQ b ks) (bPQ b ks) (bP2Q b ks) (bPQ2 b ks)
      (g17 : ℝ) + (D / 2) * Real.sqrt (s2 : ℝ) +
      ((98 * mD4 + 245 * mRep + 75 * f40 : Int) : ℝ) * D ^ 2 +
      ((c14.natAbs : Int) : ℝ) / 2 * eb ≤
      -((s0 : ℝ) - (sD : ℝ) * D - (sE : ℝ) * eb) * ((bs2K * (8 * b.K ^ 3) : Int) : ℝ) := by
    intro ks
    have hck := hchk ks
    clear hchk
    have heq := evalGwCore_eq_list b.K (bP b ks) (bQ b ks) (bPQ b ks) (bP2Q b ks) (bPQ2 b ks)
    change checkCubeCore b.K s0 sD sE (evalGwCore b.K
      (bP b ks 0) (bP b ks 1) (bP b ks 2) (bP b ks 3) (bP b ks 4) (bP b ks 5) (bP b ks 6)
      (bQ b ks 0) (bQ b ks 1) (bQ b ks 2) (bQ b ks 3) (bQ b ks 4) (bQ b ks 5) (bQ b ks 6)
      (bPQ b ks 0) (bPQ b ks 1) (bPQ b ks 2) (bPQ b ks 3) (bPQ b ks 4) (bPQ b ks 5) (bPQ b ks 6)
      (bP2Q b ks 0) (bP2Q b ks 1) (bP2Q b ks 2) (bP2Q b ks 3) (bP2Q b ks 4) (bP2Q b ks 5) (bP2Q b ks 6)
      (bPQ2 b ks 0) (bPQ2 b ks 1) (bPQ2 b ks 2) (bPQ2 b ks 3) (bPQ2 b ks 4) (bPQ2 b ks 5) (bPQ2 b ks 6)) = true at hck
    rw [heq] at hck
    rcases hres : evalGwCoreList b.K (bP b ks) (bQ b ks) (bPQ b ks) (bP2Q b ks) (bPQ2 b ks) with
      ⟨g17, mD4, mRep, f40, c14, s2, bs2K⟩
    rw [hres] at hck; dsimp only
    by_cases hbs0 : bs2K = 0
    · -- When `bs2K = 0`, EVERY coordinate `q_j` (`j = 1..6`) is `0`, so `g17 = mD4 = mRep = f40 = c14 = s2 = 0`!
      have hq0 : bQ b ks 1 = 0 ∧ bQ b ks 2 = 0 ∧ bP b ks 3 = 0 ∧ bQ b ks 4 = 0 ∧ bP b ks 5 = 0 ∧ bP b ks 6 = 0 := by
        have hq1 := uQ_nonneg (hv.2 1).2.1 (hv.2 1).2.2 (ks 1)
        have hq2 := uQ_nonneg (hv.2 2).2.1 (hv.2 2).2.2 (ks 2)
        have hp3 := uP_nonneg (hv.2 3).1 (hv.2 3).2.1 (ks 3)
        have hq4 := uQ_nonneg (hv.2 4).2.1 (hv.2 4).2.2 (ks 4)
        have hp5 := uP_nonneg (hv.2 5).1 (hv.2 5).2.1 (ks 5)
        have hp6 := uP_nonneg (hv.2 6).1 (hv.2 6).2.1 (ks 6)
        unfold evalGwCoreList at hres; simp only [Prod.mk.injEq] at hres
        rw [← hres.2.2.2.2.2.2] at hbs0
        unfold bP bQ at hbs0 ⊢; omega
      -- Deduce all `bPQ, bP2Q, bPQ2` for `j = 1..6` are `0` AND `bP/bQ` match `P7[0][j] * 2*K`!
      have hpq_zero : ∀ j : Fin 7, j ≠ 0 → bPQ b ks j = 0 ∧ bP2Q b ks j = 0 ∧ bPQ2 b ks j = 0 := by
        intro j hj
        have hA0 := (hv.2 j).1; have hAB := (hv.2 j).2.1; have hBK := (hv.2 j).2.2
        have hzero_p : bP b ks j = 0 → bPQ b ks j = 0 ∧ bP2Q b ks j = 0 ∧ bPQ2 b ks j = 0 := by
          intro hpz
          rcases fin3_cases (ks j) with hk | hk | hk <;>
            simp only [hk, bP, bPQ, bP2Q, bPQ2, uP, uPQ, uP2Q, uPQ2] at hpz ⊢
          · have hA : b.A j = 0 := by omega
            simp [hA]
          · have hA : b.A j = 0 := by omega
            have hB : b.B j = 0 := by omega
            simp [hA, hB]
          · have hB : b.B j = 0 := by omega
            simp [hB]
        have hzero_q : bQ b ks j = 0 → bPQ b ks j = 0 ∧ bP2Q b ks j = 0 ∧ bPQ2 b ks j = 0 := by
          intro hqz
          rcases fin3_cases (ks j) with hk | hk | hk <;>
            simp only [hk, bQ, bPQ, bP2Q, bPQ2, uQ, uPQ, uP2Q, uPQ2] at hqz ⊢
          · have hA : b.K - b.A j = 0 := by omega
            simp [hA]
          · have h1 : b.K - b.A j = 0 := by omega
            have h2 : b.K - b.B j = 0 := by omega
            simp [h1, h2]
          · have hB : b.K - b.B j = 0 := by omega
            simp [hB]
        rcases fin7_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hj
        · exact hzero_q hq0.1
        · exact hzero_q hq0.2.1
        · exact hzero_p hq0.2.2.1
        · exact hzero_q hq0.2.2.2.1
        · exact hzero_p hq0.2.2.2.2.1
        · exact hzero_p hq0.2.2.2.2.2
      have hPQ_sum : ∀ j : Fin 7, bP b ks j + bQ b ks j = 2 * b.K := fun j => by
        rcases fin3_cases (ks j) with hk | hk | hk <;> simp only [hk, bP, bQ, uP, uQ] <;> ring
      -- Every single term of `evalGwCoreList` vanishes at `bs2K = 0`!
      have hp1 : bP b ks 1 = 2 * b.K := by linarith [hPQ_sum 1, hq0.1]
      have hp2 : bP b ks 2 = 2 * b.K := by linarith [hPQ_sum 2, hq0.2.1]
      have hq3 : bQ b ks 3 = 2 * b.K := by linarith [hPQ_sum 3, hq0.2.2.1]
      have hp4 : bP b ks 4 = 2 * b.K := by linarith [hPQ_sum 4, hq0.2.2.2.1]
      have hq5 : bQ b ks 5 = 2 * b.K := by linarith [hPQ_sum 5, hq0.2.2.2.2.1]
      have hq6 : bQ b ks 6 = 2 * b.K := by linarith [hPQ_sum 6, hq0.2.2.2.2.2]
      -- Notice: even when `p 0` is arbitrary (`k0 ∈ {0,1,2}`), EVERY `0 ∈ quad` mask AND EVERY `t211_A/B[0]` AND `Cr[0]`
      -- vanishes because `q1 = q2 = p3 = q4 = p5 = p6 = 0` (v acts cleanly as vertex `0` of `P₇`!!)!
      have hall_zero : g17 = 0 ∧ mD4 = 0 ∧ mRep = 0 ∧ f40 = 0 ∧ c14 = 0 ∧ s2 = 0 := by
        unfold evalGwCoreList at hres; simp only [Prod.mk.injEq] at hres
        rcases hres with ⟨hg17, hmD4, hmRep, hf40, hc14, hs2, _⟩
        have hz1 := hpq_zero 1 (by decide); have hz2 := hpq_zero 2 (by decide); have hz3 := hpq_zero 3 (by decide)
        have hz4 := hpq_zero 4 (by decide); have hz5 := hpq_zero 5 (by decide); have hz6 := hpq_zero 6 (by decide)
        have h_f40 : f40 = 0 := by
          rw [← hf40, Fin.sum_univ_seven]
          simp [hz1.1, hz2.1, hz3.1, hz4.1, hz5.1, hz6.1]
        have h_ar : ∀ r : Fin 7, arIntL (bP b ks) (bQ b ks) (bPQ b ks) r = 0 := by
          intro r; rw [arIntL_eq_straight]
          rcases fin7_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [hq0.1, hq0.2.1, hq0.2.2.1, hq0.2.2.2.1, hq0.2.2.2.2.1, hq0.2.2.2.2.2,
                  hz1.1, hz2.1, hz3.1, hz4.1, hz5.1, hz6.1]
        have h_br : ∀ r : Fin 7, brIntL (bP b ks) (bQ b ks) (bPQ b ks) r = 0 := by
          intro r; rw [brIntL_eq_straight]
          rcases fin7_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [hq0.1, hq0.2.1, hq0.2.2.1, hq0.2.2.2.1, hq0.2.2.2.2.1, hq0.2.2.2.2.2,
                  hz1.1, hz2.1, hz3.1, hz4.1, hz5.1, hz6.1]
        have h_cr : ∀ r : Fin 7, crIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) r = 0 := by
          intro r; rw [crIntL_eq_straight]
          rcases fin7_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [hq0.1, hq0.2.1, hq0.2.2.1, hq0.2.2.2.1, hq0.2.2.2.2.1, hq0.2.2.2.2.2,
                  hz1.2.1, hz1.2.2, hz2.2.1, hz2.2.2, hz3.2.1, hz3.2.2,
                  hz4.2.1, hz4.2.2, hz5.2.1, hz5.2.2, hz6.2.1, hz6.2.2]
        have h_ark : ∀ k r : Fin 7, arkIntL (bP b ks) (bQ b ks) (bPQ b ks) k r = 0 := by
          intro k r; rw [arkIntL_eq_straight]
          rcases fin7_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases fin7_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [hq0.1, hq0.2.1, hq0.2.2.1, hq0.2.2.2.1, hq0.2.2.2.2.1, hq0.2.2.2.2.2,
                  hz1.1, hz2.1, hz3.1, hz4.1, hz5.1, hz6.1]
        have h_brk : ∀ k r : Fin 7, brkIntL (bP b ks) (bQ b ks) (bPQ b ks) k r = 0 := by
          intro k r; rw [brkIntL_eq_straight]
          rcases fin7_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases fin7_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [hq0.1, hq0.2.1, hq0.2.2.1, hq0.2.2.2.1, hq0.2.2.2.2.1, hq0.2.2.2.2.2,
                  hz1.1, hz2.1, hz3.1, hz4.1, hz5.1, hz6.1]
        have h_crk : ∀ k r : Fin 7, crkIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) k r = 0 := by
          intro k r; rw [crkIntL_eq_straight]
          rcases fin7_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases fin7_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [hq0.1, hq0.2.1, hq0.2.2.1, hq0.2.2.2.1, hq0.2.2.2.2.1, hq0.2.2.2.2.2,
                  hz1.2.1, hz1.2.2, hz2.2.1, hz2.2.2, hz3.2.1, hz3.2.2,
                  hz4.2.1, hz4.2.2, hz5.2.1, hz5.2.2, hz6.2.1, hz6.2.2]
        have h_d4r : d4ReorIntL (16 * b.K ^ 4) (bP b ks) (bQ b ks) = 0 := by
          rw [d4ReorIntL_eq_straight]
          simp only [hq0.1, hq0.2.1, hq0.2.2.1, hq0.2.2.2.1, hq0.2.2.2.2.1, hq0.2.2.2.2.2,
                     hp1, hp2, hq3, hp4, hq5, hq6]
          ring
        have h_md4 : mD4ReorIntL (16 * b.K ^ 4) (bP b ks) (bQ b ks) = 0 := by
          rw [mD4ReorIntL_eq_straight]
          simp only [hq0.1, hq0.2.1, hq0.2.2.1, hq0.2.2.2.1, hq0.2.2.2.2.1, hq0.2.2.2.2.2,
                     hp1, hp2, hq3, hp4, hq5, hq6]
          ring
        have h_d4kr : ∀ k : Fin 7, d4kReorIntL (16 * b.K ^ 4) (bP b ks) (bQ b ks) k = 0 := by
          intro k; rw [d4kReorIntL_eq_straight]
          rcases fin7_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals
            simp only [hq0.1, hq0.2.1, hq0.2.2.1, hq0.2.2.2.1, hq0.2.2.2.2.1, hq0.2.2.2.2.2,
                       hp1, hp2, hq3, hp4, hq5, hq6]
            ring
        have h_mq0 : ceilMaxQuad01 0 0 0 = 0 := by decide
        have h_mRep : mRep = 0 := by
          rw [← hmRep, show 32 * b.K ^ 2 * ∑ r : Fin 7, (if r = 0 then 0 else bPQ b ks r) = 0 by rw [hf40]; exact h_f40]
          simp [h_ar, h_br, h_cr, h_mq0]
        have h_g17 : g17 = 0 := by rw [← hg17, h_d4r, show (32 * b.K ^ 2 * ∑ r : Fin 7, (if r = 0 then 0 else bPQ b ks r)) + _ = mRep from hmRep, h_mRep]; ring
        have h_c14 : c14 = 0 := by
          rw [← hc14]
          have h0 : ∀ k : Fin 7, (d4kReorIntL (16 * b.K ^ 4) (bP b ks) (bQ b ks) k +
              (if k = 0 then 0 else 128 * b.K ^ 2 * bPQ b ks k) +
              ∑ r : Fin 7, ceilMaxQuad01 (arkIntL (bP b ks) (bQ b ks) (bPQ b ks) k r)
                (brkIntL (bP b ks) (bQ b ks) (bPQ b ks) k r)
                (crkIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) k r)) +
              d4kReorIntL (16 * b.K ^ 4) (bP b ks) (bQ b ks) k = 0 := by
            intro k; rw [h_d4kr k]; simp only [h_ark, h_brk, h_crk, h_mq0, Finset.sum_const_zero, add_zero, zero_add]
            rcases fin7_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp [hz1.1, hz2.1, hz3.1, hz4.1, hz5.1, hz6.1]
          simp [h0]
        have h_s2 : s2 = 0 := by
          rw [← hs2]
          have h0 : ∀ k : Fin 7,
              (d4kReorIntL (16 * b.K ^ 4) (bP b ks) (bQ b ks) k +
                (if k = 0 then 0 else 128 * b.K ^ 2 * bPQ b ks k) +
                ∑ r : Fin 7, ceilMaxQuad01 (arkIntL (bP b ks) (bQ b ks) (bPQ b ks) k r)
                  (brkIntL (bP b ks) (bQ b ks) (bPQ b ks) k r)
                  (crkIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) k r)) = 0 := by
            intro k; rw [h_d4kr k]; simp only [h_ark, h_brk, h_crk, h_mq0, Finset.sum_const_zero, add_zero, zero_add]
            rcases fin7_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp [hz1.1, hz2.1, hz3.1, hz4.1, hz5.1, hz6.1]
          have hcc : (∑ k : Fin 7, ((d4kReorIntL (16 * b.K ^ 4) (bP b ks) (bQ b ks) k +
              (if k = 0 then 0 else 128 * b.K ^ 2 * bPQ b ks k) +
              ∑ r : Fin 7, ceilMaxQuad01 (arkIntL (bP b ks) (bQ b ks) (bPQ b ks) k r)
                (brkIntL (bP b ks) (bQ b ks) (bPQ b ks) k r)
                (crkIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) k r)) +
              d4kReorIntL (16 * b.K ^ 4) (bP b ks) (bQ b ks) k)) = 0 := hc14.trans h_c14
          simp_rw [hcc, h0, h_d4kr]
          simp
        exact ⟨h_g17, hmD4.symm.trans h_md4, h_mRep, h_f40, h_c14, h_s2⟩
      rcases hall_zero with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      simp [hbs0]
    · -- Non-zero `bs2K`: unpack the 4 corner checks of `[0, 1/60] × [0, 1/240]` and interpolate bilinearly!
      unfold checkCubeCore at hck; dsimp only at hck
      have hne_b : (bs2K == 0) = false := beq_false_of_ne hbs0
      rw [hne_b] at hck; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hck
      rcases hck with ⟨⟨⟨hc00, hc10⟩, hc01⟩, hc11⟩
      have hK3 : 8 * b.K * b.K * b.K = 8 * b.K ^ 3 := by ring
      have hs2_nn : (0 : ℝ) ≤ (s2 : ℝ) := by
        have : 0 ≤ s2 := by
          unfold evalGwCoreList at hres; simp only [Prod.mk.injEq] at hres
          rw [← hres.2.2.2.2.2.1]; refine Finset.sum_nonneg fun k _ => mul_self_nonneg _
        exact_mod_cast this
      let qI : Int := 98 * mD4 + 245 * mRep + 75 * f40
      let bsS : Int := bs2K * (8 * b.K ^ 3)
      have hcorner : ∀ (dN eN : Int),
          checkCubeCorner b.K s0 sD sE dN 60 eN 240 g17 qI (c14.natAbs : Int) bsS s2 = true →
          0 ≤ dN →
          (g17 : ℝ) + ((dN : ℝ) / 120) * Real.sqrt (s2 : ℝ) + (qI : ℝ) * ((dN : ℝ) / 60) ^ 2 +
            ((c14.natAbs : Int) : ℝ) / 2 * ((eN : ℝ) / 240) ≤
          -((s0 : ℝ) - (sD : ℝ) * ((dN : ℝ) / 60) - (sE : ℝ) * ((eN : ℝ) / 240)) * (bsS : ℝ) := by
        intro dN eN hc hdN
        unfold checkCubeCorner at hc; dsimp only at hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        rcases hc with ⟨hl0, hsq⟩
        let L : ℝ := 2 * 60 * 60 * 240
        let lhs : ℝ := -(g17 : ℝ) * L - (qI : ℝ) * (2 * (dN : ℝ) * (dN : ℝ) * 240) -
          ((c14.natAbs : Int) : ℝ) * (60 * 60 * (eN : ℝ)) -
          (bsS : ℝ) * ((s0 : ℝ) * L - (sD : ℝ) * (2 * (dN : ℝ) * 60 * 240) - (sE : ℝ) * (2 * 60 * 60 * (eN : ℝ)))
        have hl0R : 0 ≤ lhs := by dsimp [lhs, L]; exact_mod_cast hl0
        have hsqR : (((dN : ℝ) * 60 * 240) * Real.sqrt (s2 : ℝ)) ^ 2 ≤ lhs ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hs2_nn]
          have : ((dN : ℝ) * 60 * 240) * ((dN : ℝ) * 60 * 240) * (s2 : ℝ) ≤ lhs ^ 2 := by
            dsimp [lhs, L]; rw [sq]; exact_mod_cast hsq
          nlinarith only [this]
        have hge : ((dN : ℝ) * 60 * 240) * Real.sqrt (s2 : ℝ) ≤ lhs := by
          have hdN' : (0 : ℝ) ≤ (dN : ℝ) := by exact_mod_cast hdN
          nlinarith only [hsqR, hl0R, mul_nonneg (by positivity : (0 : ℝ) ≤ (dN : ℝ) * 60 * 240) (Real.sqrt_nonneg (s2 : ℝ))]
        dsimp [lhs, L] at hge; linarith
      rw [hK3] at hc00 hc10 hc01 hc11
      have h00 := hcorner 0 0 hc00 (le_refl 0)
      have h10 := hcorner 1 0 hc10 (by decide)
      have h01 := hcorner 0 1 hc01 (le_refl 0)
      have h11 := hcorner 1 1 hc11 (by decide)
      have hqI_nn : (0 : ℝ) ≤ (qI : ℝ) := by
        have hq : 0 ≤ qI := by
          dsimp only [qI]
          unfold evalGwCoreList at hres; simp only [Prod.mk.injEq] at hres
          have hmD4 : 0 ≤ mD4 := by
            rw [← hres.2.1]; unfold mD4ReorIntL; apply List.sum_nonneg; intro y hy
            rcases List.mem_map.mp hy with ⟨⟨a, b_, c, d, g0, g1, g2⟩, hs, rfl⟩
            have hdist3 : ∀ s' ∈ d4Specs, let (_, _, _, _, g0, g1, g2) := s'; g0 < 16 ∧ g1 < 16 ∧ g2 < 16 ∧ g0 ≠ g1 ∧ g0 ≠ g2 ∧ g1 ≠ g2 := by decide
            have hd3 := hdist3 _ hs
            have hbf_nn : ∀ j bit, 0 ≤ bitFacI (bP b ks) (bQ b ks) j bit := fun j bit => by
              unfold bitFacI bP bQ; cases bit <;> [exact uQ_nonneg (hv.2 j).2.1 (hv.2 j).2.2 _; exact uP_nonneg (hv.2 j).1 (hv.2 j).2.1 _]
            have hmf_nn : ∀ m, 0 ≤ maskFac4I (bP b ks) (bQ b ks) a b_ c d m := fun m => by
              unfold maskFac4I; exact mul_nonneg (mul_nonneg (mul_nonneg (hbf_nn a _) (hbf_nn b_ _)) (hbf_nn c _)) (hbf_nn d _)
            have hsum16 : ∑ m : Fin 16, maskFac4I (bP b ks) (bQ b ks) a b_ c d m.val = 16 * b.K ^ 4 := by
              have hpq_sum : ∀ j : Fin 7, bP b ks j + bQ b ks j = 2 * b.K := fun j => by
                rcases fin3_cases (ks j) with hk | hk | hk <;> simp only [hk, bP, bQ, uP, uQ] <;> ring
              rw [sum_maskFac4I, hpq_sum a, hpq_sum b_, hpq_sum c, hpq_sum d]; ring
            have hsub : ({⟨g0, hd3.1⟩, ⟨g1, hd3.2.1⟩, ⟨g2, hd3.2.2.1⟩} : Finset (Fin 16)) ⊆ Finset.univ := Finset.subset_univ _
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => hmf_nn m.val)
            rw [hsum16] at hle
            have hne01 : (⟨g0, hd3.1⟩ : Fin 16) ≠ ⟨g1, hd3.2.1⟩ := fun h => hd3.2.2.2.1 (congrArg Fin.val h)
            have hne02 : (⟨g0, hd3.1⟩ : Fin 16) ≠ ⟨g2, hd3.2.2.1⟩ := fun h => hd3.2.2.2.2.1 (congrArg Fin.val h)
            have hne12 : (⟨g1, hd3.2.1⟩ : Fin 16) ≠ ⟨g2, hd3.2.2.1⟩ := fun h => hd3.2.2.2.2.2 (congrArg Fin.val h)
            simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
              hne01, hne02, hne12, or_self, not_false_eq_true] at hle
            dsimp only; split_ifs <;> linarith [hmf_nn g0, hmf_nn g1, hmf_nn g2]
          have hf40 : 0 ≤ f40 := by
            rw [← hres.2.2.2.1]; apply mul_nonneg (by positivity); refine Finset.sum_nonneg fun r _ => ?_
            split_ifs
            · exact le_refl 0
            · exact uPQ_nonneg (hv.2 r).1 (hv.2 r).2.1 (hv.2 r).2.2 _
          have hmRep : 0 ≤ mRep := by
            rw [← hres.2.2.1]; apply add_nonneg (by rw [← hres.2.2.2.1] at hf40; exact hf40)
            refine Finset.sum_nonneg fun r _ => ?_
            have hCnn := crIntL_nonneg (fun j => uP_nonneg (hv.2 j).1 (hv.2 j).2.1 (ks j))
              (fun j => uQ_nonneg (hv.2 j).2.1 (hv.2 j).2.2 (ks j))
              (fun j => uP2Q_nonneg (hv.2 j).1 (hv.2 j).2.1 (hv.2 j).2.2 (ks j))
              (fun j => uPQ2_nonneg (hv.2 j).1 (hv.2 j).2.1 (hv.2 j).2.2 (ks j)) r
            have hAnn : 0 ≤ arIntL (bP b ks) (bQ b ks) (bPQ b ks) r := by
              unfold arIntL; apply List.sum_nonneg; intro y hy
              rcases List.mem_map.mp hy with ⟨⟨r', a, b_, ba, bb⟩, _, rfl⟩
              dsimp only; split_ifs
              · have hpq := uPQ_nonneg (hv.2 r').1 (hv.2 r').2.1 (hv.2 r').2.2 (ks r')
                have hba : 0 ≤ bitFacI (bP b ks) (bQ b ks) a ba := by unfold bitFacI bP bQ; cases ba <;> [exact uQ_nonneg (hv.2 a).2.1 (hv.2 a).2.2 _; exact uP_nonneg (hv.2 a).1 (hv.2 a).2.1 _]
                have hbb : 0 ≤ bitFacI (bP b ks) (bQ b ks) b_ bb := by unfold bitFacI bP bQ; cases bb <;> [exact uQ_nonneg (hv.2 b_).2.1 (hv.2 b_).2.2 _; exact uP_nonneg (hv.2 b_).1 (hv.2 b_).2.1 _]
                exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hpq) hba) hbb
              · exact le_refl 0
            have h1 := quad01_le_ceilMaxQuad01 (arIntL (bP b ks) (bQ b ks) (bPQ b ks) r)
              (brIntL (bP b ks) (bQ b ks) (bPQ b ks) r) (crIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) r) hCnn (x := 1) (by norm_num) (le_refl 1)
            have h1' : (arIntL (bP b ks) (bQ b ks) (bPQ b ks) r : ℝ) ≤
                (ceilMaxQuad01 (arIntL (bP b ks) (bQ b ks) (bPQ b ks) r) (brIntL (bP b ks) (bQ b ks) (bPQ b ks) r)
                  (crIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) r) : ℝ) := by linarith
            have h1I : arIntL (bP b ks) (bQ b ks) (bPQ b ks) r ≤
                ceilMaxQuad01 (arIntL (bP b ks) (bQ b ks) (bPQ b ks) r) (brIntL (bP b ks) (bQ b ks) (bPQ b ks) r)
                  (crIntL (bP b ks) (bQ b ks) (bP2Q b ks) (bPQ2 b ks) r) := by exact_mod_cast h1'
            linarith
          linarith
        exact_mod_cast hq
      let u : ℝ := 60 * D
      let v : ℝ := 240 * eb
      have hu0 : 0 ≤ u := by dsimp [u]; linarith
      have hu1 : u ≤ 1 := by dsimp [u]; linarith
      have hv0 : 0 ≤ v := by dsimp [v]; linarith
      have hv1 : v ≤ 1 := by dsimp [v]; linarith
      have hw00 : 0 ≤ (1 - u) * (1 - v) := by nlinarith only [hu1, hv1]
      have hw10 : 0 ≤ u * (1 - v) := by nlinarith only [hu0, hv1]
      have hw01 : 0 ≤ (1 - u) * v := by nlinarith only [hu1, hv0]
      have hw11 : 0 ≤ u * v := by nlinarith only [hu0, hv0]
      have hbi := add_le_add (add_le_add (mul_le_mul_of_nonneg_left h00 hw00) (mul_le_mul_of_nonneg_left h10 hw10))
        (add_le_add (mul_le_mul_of_nonneg_left h01 hw01) (mul_le_mul_of_nonneg_left h11 hw11))
      have hD2_le : D ^ 2 ≤ u * (1 / 60 : ℝ) ^ 2 := by dsimp [u]; nlinarith only [hD0, hD]
      dsimp only [qI, bsS] at hbi hqI_nn ⊢
      push_cast at hbi hqI_nn ⊢
      have hident_lhs : (1 - u) * (1 - v) * ((g17 : ℝ) + ((0 : Int) : ℝ) / 120 * Real.sqrt (s2 : ℝ) +
            ((98 * mD4 + 245 * mRep + 75 * f40 : Int) : ℝ) * (((0 : Int) : ℝ) / 60) ^ 2 + ((c14.natAbs : Int) : ℝ) / 2 * (((0 : Int) : ℝ) / 240)) +
          u * (1 - v) * ((g17 : ℝ) + ((1 : Int) : ℝ) / 120 * Real.sqrt (s2 : ℝ) +
            ((98 * mD4 + 245 * mRep + 75 * f40 : Int) : ℝ) * (((1 : Int) : ℝ) / 60) ^ 2 + ((c14.natAbs : Int) : ℝ) / 2 * (((0 : Int) : ℝ) / 240)) +
          ((1 - u) * v * ((g17 : ℝ) + ((0 : Int) : ℝ) / 120 * Real.sqrt (s2 : ℝ) +
            ((98 * mD4 + 245 * mRep + 75 * f40 : Int) : ℝ) * (((0 : Int) : ℝ) / 60) ^ 2 + ((c14.natAbs : Int) : ℝ) / 2 * (((1 : Int) : ℝ) / 240)) +
          u * v * ((g17 : ℝ) + ((1 : Int) : ℝ) / 120 * Real.sqrt (s2 : ℝ) +
            ((98 * mD4 + 245 * mRep + 75 * f40 : Int) : ℝ) * (((1 : Int) : ℝ) / 60) ^ 2 + ((c14.natAbs : Int) : ℝ) / 2 * (((1 : Int) : ℝ) / 240))) =
          (g17 : ℝ) + (D / 2) * Real.sqrt (s2 : ℝ) +
          ((98 * mD4 + 245 * mRep + 75 * f40 : Int) : ℝ) * (u * (1 / 60 : ℝ) ^ 2) +
          ((c14.natAbs : Int) : ℝ) / 2 * eb := by dsimp [u, v]; push_cast; ring
      have hident_rhs : (1 - u) * (1 - v) * (-((s0 : ℝ) - (sD : ℝ) * (((0 : Int) : ℝ) / 60) - (sE : ℝ) * (((0 : Int) : ℝ) / 240)) * ((bs2K : ℝ) * (8 * (b.K : ℝ) ^ 3))) +
          u * (1 - v) * (-((s0 : ℝ) - (sD : ℝ) * (((1 : Int) : ℝ) / 60) - (sE : ℝ) * (((0 : Int) : ℝ) / 240)) * ((bs2K : ℝ) * (8 * (b.K : ℝ) ^ 3))) +
          ((1 - u) * v * (-((s0 : ℝ) - (sD : ℝ) * (((0 : Int) : ℝ) / 60) - (sE : ℝ) * (((1 : Int) : ℝ) / 240)) * ((bs2K : ℝ) * (8 * (b.K : ℝ) ^ 3))) +
          u * v * (-((s0 : ℝ) - (sD : ℝ) * (((1 : Int) : ℝ) / 60) - (sE : ℝ) * (((1 : Int) : ℝ) / 240)) * ((bs2K : ℝ) * (8 * (b.K : ℝ) ^ 3)))) =
          -((s0 : ℝ) - (sD : ℝ) * D - (sE : ℝ) * eb) * ((bs2K : ℝ) * (8 * (b.K : ℝ) ^ 3)) := by dsimp [u, v]; push_cast; ring
      push_cast at hident_lhs hident_rhs
      rw [hident_lhs, hident_rhs] at hbi
      nlinarith only [hbi, hD2_le, hqI_nn]
  have hsum_all : 2401 * (16 * (b.K : ℝ) ^ 4) * polyReor w p x ≤
      -((s0 : ℝ) - (sD : ℝ) * D - (sE : ℝ) * eb) * (8 * (b.K : ℝ) ^ 3) * ((2 * (b.K : ℝ)) * bsSum p) := by
    rw [hbs, Finset.mul_sum]
    refine le_trans hgw (Finset.sum_le_sum fun ks _ => ?_)
    have hpt := hks_ineq ks
    rcases hres : evalGwCoreList b.K (bP b ks) (bQ b ks) (bPQ b ks) (bP2Q b ks) (bPQ2 b ks) with ⟨g17, mD4, mRep, f40, c14, s2, bs2K⟩
    rw [hres] at hpt; dsimp only at hpt ⊢
    have hbs_eq : bs2K = bQ b ks 1 + bQ b ks 2 + bP b ks 3 + bQ b ks 4 + bP b ks 5 + bP b ks 6 := by
      unfold evalGwCoreList at hres; simp only [Prod.mk.injEq] at hres; exact hres.2.2.2.2.2.2.symm
    rw [hbs_eq] at hpt
    have hrew : -((s0 : ℝ) - (sD : ℝ) * D - (sE : ℝ) * eb) * (8 * (b.K : ℝ) ^ 3) *
        (bern7 t ks * ((bQ b ks 1 + bQ b ks 2 + bP b ks 3 + bQ b ks 4 + bP b ks 5 + bP b ks 6 : Int) : ℝ)) =
        bern7 t ks * (-((s0 : ℝ) - (sD : ℝ) * D - (sE : ℝ) * eb) *
          (((bQ b ks 1 + bQ b ks 2 + bP b ks 3 + bQ b ks 4 + bP b ks 5 + bP b ks 6) * (8 * b.K ^ 3) : Int) : ℝ)) := by
      push_cast; ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hpt (bern7_nonneg ht0 ht1 ks)
  nlinarith only [hsum_all, hS_pos]

end Paley7Inducibility.Bernstein
