module

public import Paley7Inducibility.Defs
public import Paley7Inducibility.LowerBound
public import Paley7Inducibility.Bernstein.CombTables
public import Paley7Inducibility.Bernstein.VertexDeg
public import Mathlib.Tactic

@[expose] public section

/-!
# Stage B Simultaneous-Flip Closure on a Clean 7-Partition `A`

Proves `simFlip_countT11_strict_increase`:
Given a clean 7-partition `part : Fin n → Fin 7` (`B = ∅`) of `T : Tournament n`
with `E_bad > 0` bad crossing arcs, balance defect `∑ (w_r - 1/7)^2 ≤ DA^2`,
bad crossing density `2 * E_bad / n^2 ≤ eaA`, and max per-vertex bad crossing degree `≤ dmax * n`,
if
  `3 * eaA + 2 * dmax^2 + 129 * (1/7 + DA)^2 * dmax < 2836/34300 - (121/100)*DA - 16*DA^2 - 100*DA^3`,
then simultaneously flipping all bad crossing arcs to match `P₇` (`cleanBlowupOf T part`)
**strictly increases** `countT11`!

Proof ingredients (ZERO `O(1/n)` error, ZERO floats):
1. Pure-kernel `Aut(P₇)` arc-transitivity (`p7_arc_transitive`) reduces every bad crossing arc
   to `(0, 1)` (`P7.adj 0 1 = true`, flipped `1 → 0`).
2. `k = 1` exact single-arc drop: 60/60 rainbow triples lost (`simFlip_rainbow_all_lost`),
   exhaustive 14 non-rainbow multisets (`simFlip_nonrainbow_2111/221/311/41/32_impossible/other_impossible`),
   plus a `24 × 24` pure-`Int` interval bound proving projected gradient norm `≤ 121/100`.
3. `k ≥ 2` exact inclusion-exclusion cover by disjoint bad-arc pairs (`3 * eaA`),
   3-stars (`2 * dmax^2`), and 2-paths via `twoPathTotalWeight_sum_le` (`129 * (1/7 + DA)^2 * dmax`).
-/

namespace Paley7Inducibility.Bernstein

open scoped Classical

/-- Simultaneously flip ALL bad crossing arcs of `T` relative to `part : Fin n → Fin 7`
to match `P₇`, while preserving all intra-part arcs verbatim. -/
def cleanBlowupOf {n : ℕ} (T : Tournament n) (part : Fin n → Fin 7) : Tournament n where
  adj u v := if part u = part v then T.adj u v else P7.adj (part u) (part v)
  irrefl u := by simp [T.irrefl]
  total u v huv := by
    by_cases hp : part u = part v
    · rw [if_pos hp, if_pos hp.symm]; exact T.total u v huv
    · rw [if_neg hp, if_neg (Ne.symm hp)]; exact P7.total (part u) (part v) hp

lemma cleanBlowupOf_isClean {n : ℕ} (T : Tournament n) (part : Fin n → Fin 7) :
    IsCleanP7Blowup (cleanBlowupOf T part) part := by
  intro u v huv; simp [cleanBlowupOf, huv]

/-- Unordered bad crossing edges `(u, v)` (`u.val < v.val`) of `T` relative to `part`. -/
def badEdges {n : ℕ} (T : Tournament n) (part : Fin n → Fin 7) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter fun uv =>
    uv.1.val < uv.2.val ∧ part uv.1 ≠ part uv.2 ∧ T.adj uv.1 uv.2 ≠ P7.adj (part uv.1) (part uv.2)

/-- Ordered bad crossing neighbors of vertex `u` relative to `part`. -/
def badNeighOf {n : ℕ} (T : Tournament n) (part : Fin n → Fin 7) (u : Fin n) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter fun w =>
    part u ≠ part w ∧ T.adj u w ≠ P7.adj (part u) (part w)

private lemma flip_ne_adj' {n : ℕ} (T : Tournament n) (part : Fin n → Fin 7) {u v : Fin n}
    (hp : part u ≠ part v) (h : T.adj u v ≠ P7.adj (part u) (part v)) :
    T.adj v u ≠ P7.adj (part v) (part u) := by
  have huv : u ≠ v := fun heq => hp (by rw [heq])
  rw [T.total v u (Ne.symm huv), P7.total (part v) (part u) (Ne.symm hp)]
  intro heq
  cases h1 : T.adj u v <;> cases h2 : P7.adj (part u) (part v) <;> simp [h1, h2] at heq h

private lemma ne_bool_eq_not {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp at h ⊢

lemma sum_card_badNeighOf_eq {n : ℕ} (T : Tournament n) (part : Fin n → Fin 7) :
    (∑ u : Fin n, (badNeighOf T part u).card) = 2 * (badEdges T part).card := by
  let AllBad := (Finset.univ : Finset (Fin n × Fin n)).filter fun uv =>
    part uv.1 ≠ part uv.2 ∧ T.adj uv.1 uv.2 ≠ P7.adj (part uv.1) (part uv.2)
  have hsum : ∑ u : Fin n, (badNeighOf T part u).card = AllBad.card := by
    simp only [badNeighOf, AllBad, Finset.card_filter]
    exact (Fintype.sum_prod_type (fun uv : Fin n × Fin n =>
      if part uv.1 ≠ part uv.2 ∧ T.adj uv.1 uv.2 ≠ P7.adj (part uv.1) (part uv.2) then 1 else 0)).symm
  rw [hsum]
  let GtBad := AllBad.filter fun uv => uv.2.val < uv.1.val
  have hgt_eq : GtBad.card = (badEdges T part).card := by
    refine Finset.card_bij (fun uv _ => (uv.2, uv.1)) ?_ ?_ ?_
    · intro uv huv; rcases Finset.mem_filter.mp huv with ⟨hB, hlt⟩
      rcases (Finset.mem_filter.mp hB).2 with ⟨hp, hadj⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, Ne.symm hp, flip_ne_adj' T part hp hadj⟩
    · intro p1 _ p2 _ h; rcases Prod.mk.inj h with ⟨h2, h1⟩; exact Prod.ext h1 h2
    · intro uv huv; rcases (Finset.mem_filter.mp huv).2 with ⟨hlt, hp, hadj⟩
      exact ⟨(uv.2, uv.1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hp, flip_ne_adj' T part hp hadj⟩, hlt⟩, rfl⟩
  have hdisj : Disjoint (badEdges T part) GtBad := by
    rw [Finset.disjoint_left]; intro uv h1 h2
    have a1 := (Finset.mem_filter.mp h1).2.1; have a2 := (Finset.mem_filter.mp h2).2; omega
  have hunion : badEdges T part ∪ GtBad = AllBad := by
    ext uv; simp only [badEdges, GtBad, AllBad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨_, hp, ha⟩ | ⟨⟨hp, ha⟩, _⟩) <;> exact ⟨hp, ha⟩
    · rintro ⟨hp, ha⟩
      have hne : uv.1.val ≠ uv.2.val := fun h => hp (by rw [Fin.ext h])
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hlt, hp, ha⟩
      · exact Or.inr ⟨⟨hp, ha⟩, hgt⟩
  have hc := Finset.card_union_of_disjoint hdisj
  rw [hunion, hgt_eq] at hc; omega

/-! ### Pure-Kernel `24 × 24` Interval Proof of Projected Gradient Norm `≤ 121 / 100` -/

private def ivAdd (a b : Int × Int) : Int × Int := (a.1 + b.1, a.2 + b.2)
private def ivSub (a b : Int × Int) : Int × Int := (a.1 - b.2, a.2 - b.1)
private def ivScale (c : Int) (a : Int × Int) : Int × Int :=
  if 0 ≤ c then (c * a.1, c * a.2) else (c * a.2, c * a.1)
private def ivMul (a b : Int × Int) : Int × Int :=
  let p1 := a.1 * b.1; let p2 := a.1 * b.2; let p3 := a.2 * b.1; let p4 := a.2 * b.2
  (min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4))
private def ivSqMax (a : Int × Int) : Int :=
  max (a.1 * a.1) (a.2 * a.2)

/-- Pure-Int check on `24 × 24` grid (scale `M = 24`, cubic scale `S3 = 13824`):
for every cell `(i, j) ∈ Fin 24 × Fin 24`, picking `c14 = (sum of midpoints of g0..g6)` in scale `14 * S3`,
`∑_{r=0..6} (14 * g_r - c14)^2 ≤ 196 * (49 * 121 / 100)^2 * S3^2`!
(Multiply by `10000`: `10000 * ∑ (14*g_r - c14)^2 ≤ 196 * 5929^2 * 13824^2`!) -/
private def checkGradCell (i j : Nat) : Bool :=
  let M : Int := 24
  let M2 : Int := 576
  let M3 : Int := 13824
  let p0 : Int × Int := (i, i + 1)
  let q0 : Int × Int := (M - i - 1, M - i)
  let p1 : Int × Int := (j, j + 1)
  let q1 : Int × Int := (M - j - 1, M - j)
  let diff : Int × Int := ivSub p0 p1
  let sm : Int × Int := ivAdd p0 p1
  let p0sq : Int × Int := (i * i, (i + 1) * (i + 1))
  let q1sq : Int × Int := ((M - j - 1) * (M - j - 1), (M - j) * (M - j))
  -- All `g_r` scaled by `M^3 = 13824`:
  let t0a := ivAdd (18 * M3, 18 * M3) (ivScale (6 * M2) p0)
  let t0b := ivScale (12 * M) (ivMul (ivSub (M, M) (ivScale 2 p0)) diff)
  let t0c := ivScale 9 (ivMul p0sq q0)
  let g0 := ivScale (-1) (ivAdd t0a (ivAdd t0b t0c))
  let t1a := ivSub (24 * M3, 24 * M3) (ivScale (6 * M2) p1)
  let t1b := ivScale (12 * M) (ivMul (ivSub (M, M) (ivScale 2 p1)) (ivScale (-1) diff))
  let t1c := ivScale 9 (ivMul p1 q1sq)
  let g1 := ivScale (-1) (ivAdd t1a (ivAdd t1b t1c))
  let g2 := ivSub (30 * M3, 30 * M3) (ivScale (6 * M2) diff)
  let g3 := ivAdd (ivSub (30 * M3, 30 * M3) (ivScale (6 * M2) sm)) (ivScale (6 * M) (ivMul diff diff))
  let g4 : Int × Int := (24 * M3, 24 * M3)
  let g5 := ivAdd (ivAdd (18 * M3, 18 * M3) (ivScale (6 * M2) sm)) (ivScale (6 * M) (ivMul diff diff))
  let g6 := g2
  -- `c14 = sum_r (g_r.1 + g_r.2)` represents `14 * c_ij` in scale `M^3`!
  let c14 : Int := (g0.1 + g0.2) + (g1.1 + g1.2) + (g2.1 + g2.2) + (g3.1 + g3.2) +
                   (g4.1 + g4.2) + (g5.1 + g5.2) + (g6.1 + g6.2)
  let d (g : Int × Int) : Int := ivSqMax (ivSub (ivScale 14 g) (c14, c14))
  let tot : Int := d g0 + d g1 + d g2 + d g3 + d g4 + d g5 + d g6
  decide (10000 * tot ≤ 196 * 5929 * 5929 * M3 * M3)

private theorem checkGradGrid_ok :
    (List.range 24).all (fun i => (List.range 24).all (fun j => checkGradCell i j)) = true := by
  decide

private lemma iv_mem_add {a b : Int × Int} {x y : ℝ}
    (hx : (a.1 : ℝ) ≤ x ∧ x ≤ (a.2 : ℝ)) (hy : (b.1 : ℝ) ≤ y ∧ y ≤ (b.2 : ℝ)) :
    ((ivAdd a b).1 : ℝ) ≤ x + y ∧ x + y ≤ ((ivAdd a b).2 : ℝ) := by
  simp only [ivAdd, Int.cast_add]; constructor <;> linarith

private lemma iv_mem_sub {a b : Int × Int} {x y : ℝ}
    (hx : (a.1 : ℝ) ≤ x ∧ x ≤ (a.2 : ℝ)) (hy : (b.1 : ℝ) ≤ y ∧ y ≤ (b.2 : ℝ)) :
    ((ivSub a b).1 : ℝ) ≤ x - y ∧ x - y ≤ ((ivSub a b).2 : ℝ) := by
  simp only [ivSub, Int.cast_sub]; constructor <;> linarith

private lemma iv_mem_scale {a : Int × Int} (c : Int) {x : ℝ}
    (hx : (a.1 : ℝ) ≤ x ∧ x ≤ (a.2 : ℝ)) :
    ((ivScale c a).1 : ℝ) ≤ (c : ℝ) * x ∧ (c : ℝ) * x ≤ ((ivScale c a).2 : ℝ) := by
  unfold ivScale; split_ifs with hc
  · have hcR : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    simp only [Int.cast_mul]; constructor <;> nlinarith
  · have hc0 : c ≤ 0 := by omega
    have hcR : (c : ℝ) ≤ 0 := by exact_mod_cast hc0
    simp only [Int.cast_mul]; constructor <;> nlinarith

private lemma iv_mem_mul {a b : Int × Int} {x y : ℝ}
    (hx : (a.1 : ℝ) ≤ x ∧ x ≤ (a.2 : ℝ)) (hy : (b.1 : ℝ) ≤ y ∧ y ≤ (b.2 : ℝ)) :
    ((ivMul a b).1 : ℝ) ≤ x * y ∧ x * y ≤ ((ivMul a b).2 : ℝ) := by
  unfold ivMul; dsimp only
  have hstep1 : min ((a.1 : ℝ) * y) ((a.2 : ℝ) * y) ≤ x * y ∧ x * y ≤ max ((a.1 : ℝ) * y) ((a.2 : ℝ) * y) := by
    by_cases hy0 : 0 ≤ y
    · exact ⟨le_trans (min_le_left _ _) (by nlinarith), le_trans (by nlinarith) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (by nlinarith), le_trans (by nlinarith) (le_max_left _ _)⟩
  have hstep2 : ∀ c : ℝ, min (c * (b.1 : ℝ)) (c * (b.2 : ℝ)) ≤ c * y ∧ c * y ≤ max (c * (b.1 : ℝ)) (c * (b.2 : ℝ)) := by
    intro c; by_cases hc0 : 0 ≤ c
    · exact ⟨le_trans (min_le_left _ _) (by nlinarith), le_trans (by nlinarith) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (by nlinarith), le_trans (by nlinarith) (le_max_left _ _)⟩
  have hlo : min (min ((a.1 : ℝ) * b.1) ((a.1 : ℝ) * b.2)) (min ((a.2 : ℝ) * b.1) ((a.2 : ℝ) * b.2)) ≤ x * y :=
    le_trans (min_le_min (hstep2 a.1).1 (hstep2 a.2).1) hstep1.1
  have hhi : x * y ≤ max (max ((a.1 : ℝ) * b.1) ((a.1 : ℝ) * b.2)) (max ((a.2 : ℝ) * b.1) ((a.2 : ℝ) * b.2)) :=
    le_trans hstep1.2 (max_le_max (hstep2 a.1).2 (hstep2 a.2).2)
  exact ⟨by push_cast; exact hlo, by push_cast; exact hhi⟩

private lemma iv_sq_le_sqMax {a : Int × Int} {x : ℝ}
    (hx : (a.1 : ℝ) ≤ x ∧ x ≤ (a.2 : ℝ)) :
    x ^ 2 ≤ (ivSqMax a : ℝ) := by
  unfold ivSqMax; push_cast
  by_cases hx0 : 0 ≤ x
  · exact le_trans (by nlinarith) (le_max_right _ _)
  · exact le_trans (by nlinarith) (le_max_left _ _)

set_option maxHeartbeats 800000 in
/-- Exact single-arc cubic drop inequality on the simplex `∑ w_r = 1`, `∑ (w_r - 1/7)^2 ≤ DA^2`:
  `2836 / 34300 - (121 / 100) * DA - 16 * DA^2 - 100 * DA^3 ≤ rain(w) - nr(w, p0, p1)`. -/
theorem simFlip_singleArc_poly_lb {w : Fin 7 → ℝ} {DA p0 p1 : ℝ}
    (hwsum : ∑ r : Fin 7, w r = 1)
    (hDA0 : 0 ≤ DA) (hbal : ∑ r : Fin 7, (w r - 1 / 7) ^ 2 ≤ DA ^ 2)
    (hp0 : 0 ≤ p0 ∧ p0 ≤ 1) (hp1 : 0 ≤ p1 ∧ p1 ≤ 1) :
    let rain := 6 * (w 2*w 3*w 4 + w 2*w 3*w 5 + w 2*w 3*w 6 + w 2*w 4*w 5 + w 2*w 4*w 6 +
                     w 2*w 5*w 6 + w 3*w 4*w 5 + w 3*w 4*w 6 + w 3*w 5*w 6 + w 4*w 5*w 6)
    let nr := 6 * p0 * w 0 * (w 2 * w 3 + w 4 * w 6)
            + 6 * (1 - p0) * w 0 * w 4 * w 5
            + 6 * p1 * w 1 * w 3 * w 4
            + 6 * (1 - p1) * w 1 * (w 2 * w 4 + w 5 * w 6)
            + 6 * (p0 * p1 + (1 - p0) * (1 - p1)) * w 0 * w 1 * (w 3 + w 5)
            + 6 * p0 * (1 - p0) * w 0 ^ 2 * (w 3 + w 5)
            + 6 * p1 * (1 - p1) * w 1 ^ 2 * (w 3 + w 5)
            + 3 * p0 ^ 2 * (1 - p0) * w 0 ^ 3
            + 3 * p1 * (1 - p1) ^ 2 * w 1 ^ 3
    2836 / 34300 - (121 / 100) * DA - 16 * DA ^ 2 - 100 * DA ^ 3 ≤ rain - nr := by
  intro rain nr
  let δ : Fin 7 → ℝ := fun r => w r - 1 / 7
  have hw_eq : ∀ r : Fin 7, w r = 1 / 7 + δ r := fun r => by dsimp [δ]; ring
  have hδ_sum : ∑ r : Fin 7, δ r = 0 := by
    simp only [δ, Finset.sum_sub_distrib, hwsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hδ_sq : ∑ r : Fin 7, δ r ^ 2 ≤ DA ^ 2 := hbal
  have hδ_le : ∀ r : Fin 7, |δ r| ≤ DA := fun r => by
    have h1 : δ r ^ 2 ≤ DA ^ 2 := le_trans (Finset.single_le_sum (fun j _ => sq_nonneg (δ j)) (Finset.mem_univ r)) hδ_sq
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (δ r - DA), sq_nonneg (δ r + DA)]
  have hprod2 : ∀ a b : Fin 7, |δ a * δ b| ≤ (δ a ^ 2 + δ b ^ 2) / 2 := fun a b => by
    rw [abs_mul]; nlinarith [sq_nonneg (|δ a| - |δ b|), sq_abs (δ a), sq_abs (δ b)]
  have hq3_sharp : ∀ a b c : Fin 7, |δ a * δ b + δ a * δ c + δ b * δ c| ≤ δ a ^ 2 + δ b ^ 2 + δ c ^ 2 := fun a b c => by
    have h1 := hprod2 a b; have h2 := hprod2 a c; have h3 := hprod2 b c
    linarith [abs_add_le (δ a * δ b + δ a * δ c) (δ b * δ c), abs_add_le (δ a * δ b) (δ a * δ c)]
  have hc3 : ∀ a b c : Fin 7, |δ a * δ b * δ c| ≤ DA ^ 3 := fun a b c => by
    rw [abs_mul, abs_mul]
    have ha := hδ_le a; have hb := hδ_le b; have hc := hδ_le c
    have h1 : |δ a| * |δ b| ≤ DA * DA := mul_le_mul ha hb (abs_nonneg _) hDA0
    have h2 : |δ a| * |δ b| * |δ c| ≤ DA * DA * DA := mul_le_mul h1 hc (abs_nonneg _) (mul_nonneg hDA0 hDA0)
    linarith [show DA * DA * DA = DA ^ 3 by ring]
  -- Define exact linear gradient `g : Fin 7 → ℝ` (times 49):
  let g : Fin 7 → ℝ := fun r => match r with
    | 0 => -(18 + 6 * p0 + 12 * (1 - 2 * p0) * (p0 - p1) + 9 * p0 ^ 2 * (1 - p0))
    | 1 => -(24 - 6 * p1 + 12 * (1 - 2 * p1) * (p1 - p0) + 9 * p1 * (1 - p1) ^ 2)
    | 2 => 30 - 6 * (p0 - p1)
    | 3 => 30 - 6 * (p0 + p1) + 6 * (p0 - p1) ^ 2
    | 4 => 24
    | 5 => 18 + 6 * (p0 + p1) + 6 * (p0 - p1) ^ 2
    | 6 => 30 - 6 * (p0 - p1)
  -- Step 1: Bound `-(1/49) * ∑ r, g r * δ r ≤ (121 / 100) * DA` via `checkGradGrid_ok`!
  have hlin_bound : -(1 / 49 : ℝ) * (∑ r : Fin 7, g r * δ r) ≤ (121 / 100 : ℝ) * DA := by
    -- Pick cell `(i, j) ∈ {0..23} × {0..23}` containing `(p0, p1)`!
    let i : Nat := min 23 (Nat.floor (24 * p0))
    let j : Nat := min 23 (Nat.floor (24 * p1))
    have hi_lt : i < 24 := by dsimp [i]; omega
    have hj_lt : j < 24 := by dsimp [j]; omega
    have hi_mem : (i : ℝ) ≤ 24 * p0 ∧ 24 * p0 ≤ (i : ℝ) + 1 := by
      dsimp only [i]
      by_cases h23 : Nat.floor (24 * p0) ≤ 23
      · rw [min_eq_right h23]
        exact ⟨Nat.floor_le (by linarith), le_of_lt (Nat.lt_floor_add_one _)⟩
      · have h24 : 23 ≤ Nat.floor (24 * p0) := by omega
        rw [min_eq_left h24]
        have : (23 : ℝ) ≤ 24 * p0 := le_trans (by exact_mod_cast h24) (Nat.floor_le (by linarith))
        constructor <;> norm_num <;> linarith
    have hj_mem : (j : ℝ) ≤ 24 * p1 ∧ 24 * p1 ≤ (j : ℝ) + 1 := by
      dsimp only [j]
      by_cases h23 : Nat.floor (24 * p1) ≤ 23
      · rw [min_eq_right h23]
        exact ⟨Nat.floor_le (by linarith), le_of_lt (Nat.lt_floor_add_one _)⟩
      · have h24 : 23 ≤ Nat.floor (24 * p1) := by omega
        rw [min_eq_left h24]
        have : (23 : ℝ) ≤ 24 * p1 := le_trans (by exact_mod_cast h24) (Nat.floor_le (by linarith))
        constructor <;> norm_num <;> linarith
    have hcell : checkGradCell i j = true := by
      have h := checkGradGrid_ok
      simp only [List.all_eq_true, List.mem_range] at h
      exact h i hi_lt j hj_lt
    unfold checkGradCell at hcell
    simp only [decide_eq_true_eq] at hcell
    let M : Int := 24; let M2 : Int := 576; let M3 : Int := 13824
    let p0I : Int × Int := (i, i + 1); let q0I : Int × Int := (M - i - 1, M - i)
    let p1I : Int × Int := (j, j + 1); let q1I : Int × Int := (M - j - 1, M - j)
    let diffI := ivSub p0I p1I; let smI := ivAdd p0I p1I
    let p0sqI : Int × Int := (i * i, (i + 1) * (i + 1))
    let q1sqI : Int × Int := ((M - j - 1) * (M - j - 1), (M - j) * (M - j))
    let g0I := ivScale (-1) (ivAdd (ivAdd (18 * M3, 18 * M3) (ivScale (6 * M2) p0I))
      (ivAdd (ivScale (12 * M) (ivMul (ivSub (M, M) (ivScale 2 p0I)) diffI)) (ivScale 9 (ivMul p0sqI q0I))))
    let g1I := ivScale (-1) (ivAdd (ivSub (24 * M3, 24 * M3) (ivScale (6 * M2) p1I))
      (ivAdd (ivScale (12 * M) (ivMul (ivSub (M, M) (ivScale 2 p1I)) (ivScale (-1) diffI))) (ivScale 9 (ivMul p1I q1sqI))))
    let g2I := ivSub (30 * M3, 30 * M3) (ivScale (6 * M2) diffI)
    let g3I := ivAdd (ivSub (30 * M3, 30 * M3) (ivScale (6 * M2) smI)) (ivScale (6 * M) (ivMul diffI diffI))
    let g4I : Int × Int := (24 * M3, 24 * M3)
    let g5I := ivAdd (ivAdd (18 * M3, 18 * M3) (ivScale (6 * M2) smI)) (ivScale (6 * M) (ivMul diffI diffI))
    let c14 : Int := (g0I.1 + g0I.2) + (g1I.1 + g1I.2) + (g2I.1 + g2I.2) + (g3I.1 + g3I.2) +
                     (g4I.1 + g4I.2) + (g5I.1 + g5I.2) + (g2I.1 + g2I.2)
    have hp0I : (p0I.1 : ℝ) ≤ 24 * p0 ∧ 24 * p0 ≤ (p0I.2 : ℝ) := by dsimp [p0I]; push_cast; exact hi_mem
    have hq0I : (q0I.1 : ℝ) ≤ 24 * (1 - p0) ∧ 24 * (1 - p0) ≤ (q0I.2 : ℝ) := by dsimp [q0I, M]; push_cast; constructor <;> linarith
    have hp1I : (p1I.1 : ℝ) ≤ 24 * p1 ∧ 24 * p1 ≤ (p1I.2 : ℝ) := by dsimp [p1I]; push_cast; exact hj_mem
    have hq1I : (q1I.1 : ℝ) ≤ 24 * (1 - p1) ∧ 24 * (1 - p1) ≤ (q1I.2 : ℝ) := by dsimp [q1I, M]; push_cast; constructor <;> linarith
    have hdiffI := iv_mem_sub hp0I hp1I
    have hsmI := iv_mem_add hp0I hp1I
    have hp0sqI : (p0sqI.1 : ℝ) ≤ (24 * p0) ^ 2 ∧ (24 * p0) ^ 2 ≤ (p0sqI.2 : ℝ) := by
      dsimp [p0sqI]; push_cast; constructor <;> nlinarith [hi_mem.1, hi_mem.2, (Nat.cast_nonneg i : (0 : ℝ) ≤ (i : ℝ))]
    have hq1sqI : (q1sqI.1 : ℝ) ≤ (24 * (1 - p1)) ^ 2 ∧ (24 * (1 - p1)) ^ 2 ≤ (q1sqI.2 : ℝ) := by
      dsimp [q1sqI, M]; push_cast; have : (0 : ℝ) ≤ 24 - (j : ℝ) - 1 := by
        have : j ≤ 23 := by omega
        have : (j : ℝ) ≤ 23 := by exact_mod_cast this
        linarith
      constructor <;> nlinarith [hj_mem.1, hj_mem.2]
    have hg0m : (g0I.1 : ℝ) ≤ (M3 : ℝ) * g 0 ∧ (M3 : ℝ) * g 0 ≤ (g0I.2 : ℝ) := by
      have h1 := iv_mem_scale (-1) (iv_mem_add
        (iv_mem_add (a := (18 * M3, 18 * M3)) ⟨le_refl _, le_refl _⟩ (iv_mem_scale (6 * M2) hp0I))
        (iv_mem_add (iv_mem_scale (12 * M) (iv_mem_mul (iv_mem_sub (a := (M, M)) ⟨le_refl _, le_refl _⟩ (iv_mem_scale 2 hp0I)) hdiffI))
                    (iv_mem_scale 9 (iv_mem_mul hp0sqI hq0I))))
      have heq : (M3 : ℝ) * g 0 = (-1 : ℝ) * (((18 * M3 : Int) : ℝ) + ((6 * M2 : Int) : ℝ) * (24 * p0) +
          (((12 * M : Int) : ℝ) * ((((M : Int) : ℝ) - (2 : ℝ) * (24 * p0)) * (24 * p0 - 24 * p1)) +
           (9 : ℝ) * ((24 * p0) ^ 2 * (24 * (1 - p0))))) := by dsimp [g, M, M2, M3]; push_cast; ring
      rw [heq]; simpa [g0I] using h1
    have hg1m : (g1I.1 : ℝ) ≤ (M3 : ℝ) * g 1 ∧ (M3 : ℝ) * g 1 ≤ (g1I.2 : ℝ) := by
      have h1 := iv_mem_scale (-1) (iv_mem_add
        (iv_mem_sub (a := (24 * M3, 24 * M3)) ⟨le_refl _, le_refl _⟩ (iv_mem_scale (6 * M2) hp1I))
        (iv_mem_add (iv_mem_scale (12 * M) (iv_mem_mul (iv_mem_sub (a := (M, M)) ⟨le_refl _, le_refl _⟩ (iv_mem_scale 2 hp1I)) (iv_mem_scale (-1) hdiffI)))
                    (iv_mem_scale 9 (iv_mem_mul hp1I hq1sqI))))
      have heq : (M3 : ℝ) * g 1 = (-1 : ℝ) * (((24 * M3 : Int) : ℝ) - ((6 * M2 : Int) : ℝ) * (24 * p1) +
          (((12 * M : Int) : ℝ) * ((((M : Int) : ℝ) - (2 : ℝ) * (24 * p1)) * ((-1 : ℝ) * (24 * p0 - 24 * p1))) +
           (9 : ℝ) * ((24 * p1) * (24 * (1 - p1)) ^ 2))) := by dsimp [g, M, M2, M3]; push_cast; ring
      rw [heq]; simpa [g1I] using h1
    have hg2m : (g2I.1 : ℝ) ≤ (M3 : ℝ) * g 2 ∧ (M3 : ℝ) * g 2 ≤ (g2I.2 : ℝ) := by
      have h1 := iv_mem_sub (a := (30 * M3, 30 * M3)) ⟨le_refl _, le_refl _⟩ (iv_mem_scale (6 * M2) hdiffI)
      have heq : (M3 : ℝ) * g 2 = ((30 * M3 : Int) : ℝ) - ((6 * M2 : Int) : ℝ) * (24 * p0 - 24 * p1) := by dsimp [g, M2, M3]; push_cast; ring
      rw [heq]; simpa [g2I] using h1
    have hg3m : (g3I.1 : ℝ) ≤ (M3 : ℝ) * g 3 ∧ (M3 : ℝ) * g 3 ≤ (g3I.2 : ℝ) := by
      have h1 := iv_mem_add (iv_mem_sub (a := (30 * M3, 30 * M3)) ⟨le_refl _, le_refl _⟩ (iv_mem_scale (6 * M2) hsmI))
        (iv_mem_scale (6 * M) (iv_mem_mul hdiffI hdiffI))
      have heq : (M3 : ℝ) * g 3 = ((30 * M3 : Int) : ℝ) - ((6 * M2 : Int) : ℝ) * (24 * p0 + 24 * p1) +
          ((6 * M : Int) : ℝ) * ((24 * p0 - 24 * p1) * (24 * p0 - 24 * p1)) := by dsimp [g, M, M2, M3]; push_cast; ring
      rw [heq]; simpa [g3I] using h1
    have hg4m : (g4I.1 : ℝ) ≤ (M3 : ℝ) * g 4 ∧ (M3 : ℝ) * g 4 ≤ (g4I.2 : ℝ) := by
      dsimp [g4I, g, M3]; push_cast; constructor <;> linarith
    have hg5m : (g5I.1 : ℝ) ≤ (M3 : ℝ) * g 5 ∧ (M3 : ℝ) * g 5 ≤ (g5I.2 : ℝ) := by
      have h1 := iv_mem_add (iv_mem_add (a := (18 * M3, 18 * M3)) ⟨le_refl _, le_refl _⟩ (iv_mem_scale (6 * M2) hsmI))
        (iv_mem_scale (6 * M) (iv_mem_mul hdiffI hdiffI))
      have heq : (M3 : ℝ) * g 5 = ((18 * M3 : Int) : ℝ) + ((6 * M2 : Int) : ℝ) * (24 * p0 + 24 * p1) +
          ((6 * M : Int) : ℝ) * ((24 * p0 - 24 * p1) * (24 * p0 - 24 * p1)) := by dsimp [g, M, M2, M3]; push_cast; ring
      rw [heq]; simpa [g5I] using h1
    have hg6m : (g2I.1 : ℝ) ≤ (M3 : ℝ) * g 6 ∧ (M3 : ℝ) * g 6 ≤ (g2I.2 : ℝ) := hg2m
    -- Now let `cShift : ℝ := (c14 : ℝ) / (14 * (M3 : ℝ))`: since `∑ δ_r = 0`, `∑ g_r * δ_r = ∑ (g_r - cShift) * δ_r`!
    let cShift : ℝ := (c14 : ℝ) / (14 * (M3 : ℝ))
    have hsq_sum : ∑ r : Fin 7, (g r - cShift) ^ 2 ≤ ((49 * (121 / 100 : ℝ)) ^ 2) := by
      have hd0 := iv_sq_le_sqMax (iv_mem_sub (iv_mem_scale 14 hg0m) (b := (c14, c14)) ⟨le_refl _, le_refl _⟩)
      have hd1 := iv_sq_le_sqMax (iv_mem_sub (iv_mem_scale 14 hg1m) (b := (c14, c14)) ⟨le_refl _, le_refl _⟩)
      have hd2 := iv_sq_le_sqMax (iv_mem_sub (iv_mem_scale 14 hg2m) (b := (c14, c14)) ⟨le_refl _, le_refl _⟩)
      have hd3 := iv_sq_le_sqMax (iv_mem_sub (iv_mem_scale 14 hg3m) (b := (c14, c14)) ⟨le_refl _, le_refl _⟩)
      have hd4 := iv_sq_le_sqMax (iv_mem_sub (iv_mem_scale 14 hg4m) (b := (c14, c14)) ⟨le_refl _, le_refl _⟩)
      have hd5 := iv_sq_le_sqMax (iv_mem_sub (iv_mem_scale 14 hg5m) (b := (c14, c14)) ⟨le_refl _, le_refl _⟩)
      have hd6 := iv_sq_le_sqMax (iv_mem_sub (iv_mem_scale 14 hg6m) (b := (c14, c14)) ⟨le_refl _, le_refl _⟩)
      let s0 : Int := ivSqMax (ivSub (ivScale 14 g0I) (c14, c14))
      let s1 : Int := ivSqMax (ivSub (ivScale 14 g1I) (c14, c14))
      let s2 : Int := ivSqMax (ivSub (ivScale 14 g2I) (c14, c14))
      let s3 : Int := ivSqMax (ivSub (ivScale 14 g3I) (c14, c14))
      let s4 : Int := ivSqMax (ivSub (ivScale 14 g4I) (c14, c14))
      let s5 : Int := ivSqMax (ivSub (ivScale 14 g5I) (c14, c14))
      have hcellI : 10000 * (s0 + s1 + s2 + s3 + s4 + s5 + s2) ≤ 196 * 5929 * 5929 * M3 * M3 := hcell
      have hcellR : (10000 : ℝ) * ((s0 : ℝ) + (s1 : ℝ) + (s2 : ℝ) + (s3 : ℝ) + (s4 : ℝ) + (s5 : ℝ) + (s2 : ℝ)) ≤
          196 * 5929 * 5929 * (M3 : ℝ) * (M3 : ℝ) := by
        have h := Int.cast_le (R := ℝ) |>.mpr hcellI
        simp only [Int.cast_mul, Int.cast_add, Int.cast_ofNat] at h
        exact h
      have hsc : ∀ r : Fin 7, (14 * ((M3 : ℝ) * g r) - (c14 : ℝ)) ^ 2 = (14 * (M3 : ℝ)) ^ 2 * (g r - cShift) ^ 2 := fun r => by
        dsimp [cShift, M3]; push_cast; ring
      rw [Fin.sum_univ_seven]
      have hsum_sc : (14 * (M3 : ℝ)) ^ 2 * ((g 0 - cShift) ^ 2 + (g 1 - cShift) ^ 2 + (g 2 - cShift) ^ 2 +
          (g 3 - cShift) ^ 2 + (g 4 - cShift) ^ 2 + (g 5 - cShift) ^ 2 + (g 6 - cShift) ^ 2) ≤
          (196 * 5929 * 5929 * (M3 : ℝ) * (M3 : ℝ)) / 10000 := by
        have hd0' : (14 * (M3 : ℝ)) ^ 2 * (g 0 - cShift) ^ 2 ≤ (s0 : ℝ) := by
          rw [← hsc 0]; simpa only [Int.cast_ofNat] using hd0
        have hd1' : (14 * (M3 : ℝ)) ^ 2 * (g 1 - cShift) ^ 2 ≤ (s1 : ℝ) := by
          rw [← hsc 1]; simpa only [Int.cast_ofNat] using hd1
        have hd2' : (14 * (M3 : ℝ)) ^ 2 * (g 2 - cShift) ^ 2 ≤ (s2 : ℝ) := by
          rw [← hsc 2]; simpa only [Int.cast_ofNat] using hd2
        have hd3' : (14 * (M3 : ℝ)) ^ 2 * (g 3 - cShift) ^ 2 ≤ (s3 : ℝ) := by
          rw [← hsc 3]; simpa only [Int.cast_ofNat] using hd3
        have hd4' : (14 * (M3 : ℝ)) ^ 2 * (g 4 - cShift) ^ 2 ≤ (s4 : ℝ) := by
          rw [← hsc 4]; simpa only [Int.cast_ofNat] using hd4
        have hd5' : (14 * (M3 : ℝ)) ^ 2 * (g 5 - cShift) ^ 2 ≤ (s5 : ℝ) := by
          rw [← hsc 5]; simpa only [Int.cast_ofNat] using hd5
        have hd6' : (14 * (M3 : ℝ)) ^ 2 * (g 6 - cShift) ^ 2 ≤ (s2 : ℝ) := by
          rw [← hsc 6]; simpa only [Int.cast_ofNat] using hd6
        have hdist : (14 * (M3 : ℝ)) ^ 2 * ((g 0 - cShift) ^ 2 + (g 1 - cShift) ^ 2 + (g 2 - cShift) ^ 2 +
            (g 3 - cShift) ^ 2 + (g 4 - cShift) ^ 2 + (g 5 - cShift) ^ 2 + (g 6 - cShift) ^ 2) =
            (14 * (M3 : ℝ)) ^ 2 * (g 0 - cShift) ^ 2 + (14 * (M3 : ℝ)) ^ 2 * (g 1 - cShift) ^ 2 +
            (14 * (M3 : ℝ)) ^ 2 * (g 2 - cShift) ^ 2 + (14 * (M3 : ℝ)) ^ 2 * (g 3 - cShift) ^ 2 +
            (14 * (M3 : ℝ)) ^ 2 * (g 4 - cShift) ^ 2 + (14 * (M3 : ℝ)) ^ 2 * (g 5 - cShift) ^ 2 +
            (14 * (M3 : ℝ)) ^ 2 * (g 6 - cShift) ^ 2 := by ring
        have hsum_s : (14 * (M3 : ℝ)) ^ 2 * ((g 0 - cShift) ^ 2 + (g 1 - cShift) ^ 2 + (g 2 - cShift) ^ 2 +
            (g 3 - cShift) ^ 2 + (g 4 - cShift) ^ 2 + (g 5 - cShift) ^ 2 + (g 6 - cShift) ^ 2) ≤
            (s0 : ℝ) + (s1 : ℝ) + (s2 : ℝ) + (s3 : ℝ) + (s4 : ℝ) + (s5 : ℝ) + (s2 : ℝ) := by
          rw [hdist]; linarith only [hd0', hd1', hd2', hd3', hd4', hd5', hd6']
        exact le_trans hsum_s
          ((le_div_iff₀ (by norm_num : (0 : ℝ) < 10000)).mpr (by rw [mul_comm]; exact hcellR))
      have hM3 : (0 : ℝ) < (14 * (M3 : ℝ)) ^ 2 := by dsimp [M3]; norm_num
      have hRHS : (196 * 5929 * 5929 * (M3 : ℝ) * (M3 : ℝ)) / 10000 =
          (14 * (M3 : ℝ)) ^ 2 * (49 * (121 / 100 : ℝ)) ^ 2 := by dsimp [M3]; norm_num
      rw [hRHS] at hsum_sc
      exact le_of_mul_le_mul_left hsum_sc hM3
    have hshift_eq : ∑ r : Fin 7, g r * δ r = ∑ r : Fin 7, (g r - cShift) * δ r := by
      have : ∑ r : Fin 7, (g r - cShift) * δ r = (∑ r : Fin 7, g r * δ r) - cShift * (∑ r : Fin 7, δ r) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r _ => by ring
      rw [this, hδ_sum, mul_zero, sub_zero]
    have hcs : (∑ r : Fin 7, (g r - cShift) * δ r) ^ 2 ≤ (∑ r : Fin 7, (g r - cShift) ^ 2) * (∑ r : Fin 7, δ r ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r => g r - cShift) δ
    have hprod_le : (∑ r : Fin 7, (g r - cShift) * δ r) ^ 2 ≤ ((49 * (121 / 100 : ℝ)) * DA) ^ 2 := by
      have h1 := mul_le_mul hsq_sum hδ_sq (Finset.sum_nonneg fun r _ => sq_nonneg _) (sq_nonneg _)
      have h2 : (49 * (121 / 100 : ℝ)) ^ 2 * DA ^ 2 = ((49 * (121 / 100 : ℝ)) * DA) ^ 2 := by ring
      linarith
    rw [hshift_eq]
    have h49 : 0 ≤ 49 * (121 / 100 : ℝ) * DA := mul_nonneg (by norm_num) hDA0
    have habs := abs_le.mp (abs_le_of_sq_le_sq hprod_le h49)
    linarith [habs.1]
  -- Step 2: Degree-0 bound `2836 / 34300 ≤ (1/343) * (60 - ...)`!
  have hdeg0 : (2836 / 34300 : ℝ) ≤
      (1 / 343 : ℝ) * (60 - (30 + 6 * (p0 - p1) - 12 * (p0 - p1) ^ 2 + 3 * p0 ^ 2 * (1 - p0) + 3 * p1 * (1 - p1) ^ 2)) := by
    have h1 : 3 * p0 ^ 2 * (1 - p0) ≤ 4 / 9 := by nlinarith only [sq_nonneg (3 * p0 - 2), hp0.1]
    have h2 : 3 * p1 * (1 - p1) ^ 2 ≤ 4 / 9 := by nlinarith only [sq_nonneg (3 * p1 - 1), hp1.2]
    have h3 : 30 + 6 * (p0 - p1) - 12 * (p0 - p1) ^ 2 ≤ 3075 / 100 := by nlinarith only [sq_nonneg (p0 - p1 - 1 / 4)]
    linarith only [h1, h2, h3]
  -- Step 3: Exact algebraic expansion of `rain - nr` in powers of `δ` + triangle inequality on deg 2 & deg 3!
  let monQ (a b c : Fin 7) : ℝ := δ a * δ b + δ a * δ c + δ b * δ c
  let monC (a b c : Fin 7) : ℝ := δ a * δ b * δ c
  let quadRem : ℝ :=
    6 * (monQ 2 3 4 + monQ 2 3 5 + monQ 2 3 6 + monQ 2 4 5 + monQ 2 4 6 +
         monQ 2 5 6 + monQ 3 4 5 + monQ 3 4 6 + monQ 3 5 6 + monQ 4 5 6) -
    (6 * p0 * (monQ 0 2 3 + monQ 0 4 6) +
     6 * (1 - p0) * monQ 0 4 5 +
     6 * p1 * monQ 1 3 4 +
     6 * (1 - p1) * (monQ 1 2 4 + monQ 1 5 6) +
     6 * (p0 * p1 + (1 - p0) * (1 - p1)) * (monQ 0 1 3 + monQ 0 1 5) +
     6 * p0 * (1 - p0) * (monQ 0 0 3 + monQ 0 0 5) +
     6 * p1 * (1 - p1) * (monQ 1 1 3 + monQ 1 1 5) +
     3 * p0 ^ 2 * (1 - p0) * monQ 0 0 0 +
     3 * p1 * (1 - p1) ^ 2 * monQ 1 1 1)
  let cubRem : ℝ :=
    6 * (monC 2 3 4 + monC 2 3 5 + monC 2 3 6 + monC 2 4 5 + monC 2 4 6 +
         monC 2 5 6 + monC 3 4 5 + monC 3 4 6 + monC 3 5 6 + monC 4 5 6) -
    (6 * p0 * (monC 0 2 3 + monC 0 4 6) +
     6 * (1 - p0) * monC 0 4 5 +
     6 * p1 * monC 1 3 4 +
     6 * (1 - p1) * (monC 1 2 4 + monC 1 5 6) +
     6 * (p0 * p1 + (1 - p0) * (1 - p1)) * (monC 0 1 3 + monC 0 1 5) +
     6 * p0 * (1 - p0) * (monC 0 0 3 + monC 0 0 5) +
     6 * p1 * (1 - p1) * (monC 1 1 3 + monC 1 1 5) +
     3 * p0 ^ 2 * (1 - p0) * monC 0 0 0 +
     3 * p1 * (1 - p1) ^ 2 * monC 1 1 1)
  have hexp : rain - nr =
      (1 / 343 : ℝ) * (60 - (30 + 6 * (p0 - p1) - 12 * (p0 - p1) ^ 2 + 3 * p0 ^ 2 * (1 - p0) + 3 * p1 * (1 - p1) ^ 2)) +
      (1 / 49 : ℝ) * (∑ r : Fin 7, g r * δ r) +
      (1 / 7 : ℝ) * quadRem + cubRem := by
    dsimp only [rain, nr, g, quadRem, cubRem, monQ, monC]
    rw [Fin.sum_univ_seven]
    simp only [hw_eq]
    ring
  have hquad_bound : -(1 / 7 : ℝ) * quadRem ≤ 16 * DA ^ 2 := by
    have hsq_le : ∀ r : Fin 7, δ r ^ 2 ≤ DA ^ 2 := fun r =>
      le_trans (Finset.single_le_sum (fun j _ => sq_nonneg (δ j)) (Finset.mem_univ r)) hδ_sq
    have hsum7 : δ 0 ^ 2 + δ 1 ^ 2 + δ 2 ^ 2 + δ 3 ^ 2 + δ 4 ^ 2 + δ 5 ^ 2 + δ 6 ^ 2 ≤ DA ^ 2 := by
      simpa only [Fin.sum_univ_seven] using hδ_sq
    have hmq_le : ∀ a b c : Fin 7, -monQ a b c ≤ δ a ^ 2 + δ b ^ 2 + δ c ^ 2 ∧ monQ a b c ≤ δ a ^ 2 + δ b ^ 2 + δ c ^ 2 := fun a b c => by
      have h := abs_le.mp (hq3_sharp a b c); exact ⟨by linarith, h.2⟩
    have hrain_q : -(monQ 2 3 4 + monQ 2 3 5 + monQ 2 3 6 + monQ 2 4 5 + monQ 2 4 6 +
        monQ 2 5 6 + monQ 3 4 5 + monQ 3 4 6 + monQ 3 5 6 + monQ 4 5 6) ≤ 6 * DA ^ 2 := by
      linarith [(hmq_le 2 3 4).1, (hmq_le 2 3 5).1, (hmq_le 2 3 6).1, (hmq_le 2 4 5).1, (hmq_le 2 4 6).1,
        (hmq_le 2 5 6).1, (hmq_le 3 4 5).1, (hmq_le 3 4 6).1, (hmq_le 3 5 6).1, (hmq_le 4 5 6).1,
        sq_nonneg (δ 0), sq_nonneg (δ 1)]
    have hdist_q : ∀ a b c : Fin 7, a ≠ b → a ≠ c → b ≠ c → monQ a b c ≤ DA ^ 2 := fun a b c hab hac hbc => by
      have h1 := (hmq_le a b c).2
      have hsub : ({a, b, c} : Finset (Fin 7)) ⊆ Finset.univ := Finset.subset_univ _
      have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => sq_nonneg (δ r))
      simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
        hab, hac, hbc, or_self, not_false_eq_true] at hs
      linarith
    have hrep2_q : ∀ a c : Fin 7, a ≠ c → monQ a a c ≤ 2 * DA ^ 2 := fun a c hac => by
      have h1 := (hmq_le a a c).2
      have hsub : ({a, c} : Finset (Fin 7)) ⊆ Finset.univ := Finset.subset_univ _
      have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => sq_nonneg (δ r))
      simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_singleton, hac, not_false_eq_true] at hs
      linarith [hsq_le a]
    have hrep3_q : ∀ a : Fin 7, monQ a a a ≤ 3 * DA ^ 2 := fun a => by linarith [(hmq_le a a a).2, hsq_le a]
    have hc22_nn : 0 ≤ p0 * p1 + (1 - p0) * (1 - p1) := by nlinarith only [hp0.1, hp0.2, hp1.1, hp1.2]
    have hc22_le : p0 * p1 + (1 - p0) * (1 - p1) ≤ 1 := by nlinarith only [hp0.1, hp0.2, hp1.1, hp1.2]
    have hc30_nn : 0 ≤ p0 * (1 - p0) := by nlinarith only [hp0.1, hp0.2]
    have hc30_le : p0 * (1 - p0) ≤ 1 / 4 := by nlinarith only [sq_nonneg (p0 - 1 / 2)]
    have hc31_nn : 0 ≤ p1 * (1 - p1) := by nlinarith only [hp1.1, hp1.2]
    have hc31_le : p1 * (1 - p1) ≤ 1 / 4 := by nlinarith only [sq_nonneg (p1 - 1 / 2)]
    have hc40_nn : 0 ≤ 3 * p0 ^ 2 * (1 - p0) := by nlinarith only [sq_nonneg p0, hp0.1, hp0.2]
    have hc40_le : 3 * p0 ^ 2 * (1 - p0) ≤ 1 := by nlinarith only [sq_nonneg (3 * p0 - 2), hp0.1]
    have hc41_nn : 0 ≤ 3 * p1 * (1 - p1) ^ 2 := by nlinarith only [sq_nonneg (1 - p1), hp1.1, hp1.2]
    have hc41_le : 3 * p1 * (1 - p1) ^ 2 ≤ 1 := by nlinarith only [sq_nonneg (3 * p1 - 1), hp1.2]
    have hnr_q :
        6 * p0 * (monQ 0 2 3 + monQ 0 4 6) + 6 * (1 - p0) * monQ 0 4 5 +
        6 * p1 * monQ 1 3 4 + 6 * (1 - p1) * (monQ 1 2 4 + monQ 1 5 6) +
        6 * (p0 * p1 + (1 - p0) * (1 - p1)) * (monQ 0 1 3 + monQ 0 1 5) +
        6 * p0 * (1 - p0) * (monQ 0 0 3 + monQ 0 0 5) +
        6 * p1 * (1 - p1) * (monQ 1 1 3 + monQ 1 1 5) +
        3 * p0 ^ 2 * (1 - p0) * monQ 0 0 0 +
        3 * p1 * (1 - p1) ^ 2 * monQ 1 1 1 ≤ 54 * DA ^ 2 := by
      have q023 := hdist_q 0 2 3 (by decide) (by decide) (by decide)
      have q046 := hdist_q 0 4 6 (by decide) (by decide) (by decide)
      have q045 := hdist_q 0 4 5 (by decide) (by decide) (by decide)
      have q134 := hdist_q 1 3 4 (by decide) (by decide) (by decide)
      have q124 := hdist_q 1 2 4 (by decide) (by decide) (by decide)
      have q156 := hdist_q 1 5 6 (by decide) (by decide) (by decide)
      have q013 := hdist_q 0 1 3 (by decide) (by decide) (by decide)
      have q015 := hdist_q 0 1 5 (by decide) (by decide) (by decide)
      have q003 := hrep2_q 0 3 (by decide); have q005 := hrep2_q 0 5 (by decide)
      have q113 := hrep2_q 1 3 (by decide); have q115 := hrep2_q 1 5 (by decide)
      have q000 := hrep3_q 0; have q111 := hrep3_q 1
      have hD2 : 0 ≤ DA ^ 2 := sq_nonneg DA
      have t1 : 6 * p0 * (monQ 0 2 3 + monQ 0 4 6) ≤ 6 * p0 * (2 * DA ^ 2) := mul_le_mul_of_nonneg_left (by linarith only [q023, q046]) (by linarith only [hp0.1])
      have t2 : 6 * (1 - p0) * monQ 0 4 5 ≤ 6 * (1 - p0) * DA ^ 2 := mul_le_mul_of_nonneg_left q045 (by linarith only [hp0.2])
      have t3 : 6 * p1 * monQ 1 3 4 ≤ 6 * p1 * DA ^ 2 := mul_le_mul_of_nonneg_left q134 (by linarith only [hp1.1])
      have t4 : 6 * (1 - p1) * (monQ 1 2 4 + monQ 1 5 6) ≤ 6 * (1 - p1) * (2 * DA ^ 2) := mul_le_mul_of_nonneg_left (by linarith only [q124, q156]) (by linarith only [hp1.2])
      have t5 : 6 * (p0 * p1 + (1 - p0) * (1 - p1)) * (monQ 0 1 3 + monQ 0 1 5) ≤ 12 * DA ^ 2 := by
        calc _ ≤ 6 * (p0 * p1 + (1 - p0) * (1 - p1)) * (2 * DA ^ 2) := mul_le_mul_of_nonneg_left (by linarith only [q013, q015]) (by linarith only [hc22_nn])
          _ ≤ 6 * 1 * (2 * DA ^ 2) := mul_le_mul_of_nonneg_right (by linarith only [hc22_le]) (by linarith only [hD2])
          _ = 12 * DA ^ 2 := by ring
      have t6 : 6 * p0 * (1 - p0) * (monQ 0 0 3 + monQ 0 0 5) ≤ 6 * DA ^ 2 := by
        calc _ = 6 * (p0 * (1 - p0)) * (monQ 0 0 3 + monQ 0 0 5) := by ring
          _ ≤ 6 * (p0 * (1 - p0)) * (4 * DA ^ 2) := mul_le_mul_of_nonneg_left (by linarith only [q003, q005]) (by linarith only [hc30_nn])
          _ ≤ 6 * (1 / 4) * (4 * DA ^ 2) := mul_le_mul_of_nonneg_right (by linarith only [hc30_le]) (by linarith only [hD2])
          _ = 6 * DA ^ 2 := by ring
      have t7 : 6 * p1 * (1 - p1) * (monQ 1 1 3 + monQ 1 1 5) ≤ 6 * DA ^ 2 := by
        calc _ = 6 * (p1 * (1 - p1)) * (monQ 1 1 3 + monQ 1 1 5) := by ring
          _ ≤ 6 * (p1 * (1 - p1)) * (4 * DA ^ 2) := mul_le_mul_of_nonneg_left (by linarith only [q113, q115]) (by linarith only [hc31_nn])
          _ ≤ 6 * (1 / 4) * (4 * DA ^ 2) := mul_le_mul_of_nonneg_right (by linarith only [hc31_le]) (by linarith only [hD2])
          _ = 6 * DA ^ 2 := by ring
      have t8 : 3 * p0 ^ 2 * (1 - p0) * monQ 0 0 0 ≤ 3 * DA ^ 2 := by
        calc _ ≤ 3 * p0 ^ 2 * (1 - p0) * (3 * DA ^ 2) := mul_le_mul_of_nonneg_left q000 hc40_nn
          _ ≤ 1 * (3 * DA ^ 2) := mul_le_mul_of_nonneg_right hc40_le (by linarith only [hD2])
          _ = 3 * DA ^ 2 := by ring
      have t9 : 3 * p1 * (1 - p1) ^ 2 * monQ 1 1 1 ≤ 3 * DA ^ 2 := by
        calc _ ≤ 3 * p1 * (1 - p1) ^ 2 * (3 * DA ^ 2) := mul_le_mul_of_nonneg_left q111 hc41_nn
          _ ≤ 1 * (3 * DA ^ 2) := mul_le_mul_of_nonneg_right hc41_le (by linarith only [hD2])
          _ = 3 * DA ^ 2 := by ring
      have t14 : 6 * p0 * (2 * DA ^ 2) + 6 * (1 - p0) * DA ^ 2 + 6 * p1 * DA ^ 2 + 6 * (1 - p1) * (2 * DA ^ 2) ≤ 24 * DA ^ 2 := by
        have hlin : (18 + 6 * (p0 - p1)) ≤ 24 := by linarith only [hp0.2, hp1.1]
        calc _ = (18 + 6 * (p0 - p1)) * DA ^ 2 := by ring
          _ ≤ 24 * DA ^ 2 := mul_le_mul_of_nonneg_right hlin hD2
      linarith only [t1, t2, t3, t4, t5, t6, t7, t8, t9, t14]
    dsimp only [quadRem]; linarith only [hrain_q, hnr_q, sq_nonneg DA]
  have hcub_bound : -cubRem ≤ 100 * DA ^ 3 := by
    have hmc : ∀ a b c : Fin 7, -monC a b c ≤ DA ^ 3 ∧ monC a b c ≤ DA ^ 3 := fun a b c => by
      have h := abs_le.mp (hc3 a b c); exact ⟨by linarith only [h.1], h.2⟩
    have hc22_nn : 0 ≤ p0 * p1 + (1 - p0) * (1 - p1) := by nlinarith only [hp0.1, hp0.2, hp1.1, hp1.2]
    have hc22_le : p0 * p1 + (1 - p0) * (1 - p1) ≤ 1 := by nlinarith only [hp0.1, hp0.2, hp1.1, hp1.2]
    have hc30_nn : 0 ≤ p0 * (1 - p0) := by nlinarith only [hp0.1, hp0.2]
    have hc30_le : p0 * (1 - p0) ≤ 1 / 4 := by nlinarith only [sq_nonneg (p0 - 1 / 2)]
    have hc31_nn : 0 ≤ p1 * (1 - p1) := by nlinarith only [hp1.1, hp1.2]
    have hc31_le : p1 * (1 - p1) ≤ 1 / 4 := by nlinarith only [sq_nonneg (p1 - 1 / 2)]
    have hc40_nn : 0 ≤ 3 * p0 ^ 2 * (1 - p0) := by nlinarith only [sq_nonneg p0, hp0.1, hp0.2]
    have hc40_le : 3 * p0 ^ 2 * (1 - p0) ≤ 1 := by nlinarith only [sq_nonneg (3 * p0 - 2), hp0.1]
    have hc41_nn : 0 ≤ 3 * p1 * (1 - p1) ^ 2 := by nlinarith only [sq_nonneg (1 - p1), hp1.1, hp1.2]
    have hc41_le : 3 * p1 * (1 - p1) ^ 2 ≤ 1 := by nlinarith only [sq_nonneg (3 * p1 - 1), hp1.2]
    have hnr_c :
        6 * p0 * (monC 0 2 3 + monC 0 4 6) + 6 * (1 - p0) * monC 0 4 5 +
        6 * p1 * monC 1 3 4 + 6 * (1 - p1) * (monC 1 2 4 + monC 1 5 6) +
        6 * (p0 * p1 + (1 - p0) * (1 - p1)) * (monC 0 1 3 + monC 0 1 5) +
        6 * p0 * (1 - p0) * (monC 0 0 3 + monC 0 0 5) +
        6 * p1 * (1 - p1) * (monC 1 1 3 + monC 1 1 5) +
        3 * p0 ^ 2 * (1 - p0) * monC 0 0 0 +
        3 * p1 * (1 - p1) ^ 2 * monC 1 1 1 ≤ 40 * DA ^ 3 := by
      have hDA3 : 0 ≤ DA ^ 3 := pow_nonneg hDA0 3
      have c1 : 6 * p0 * (monC 0 2 3 + monC 0 4 6) ≤ 6 * p0 * (2 * DA ^ 3) := mul_le_mul_of_nonneg_left (by linarith only [(hmc 0 2 3).2, (hmc 0 4 6).2]) (by linarith only [hp0.1])
      have c2 : 6 * (1 - p0) * monC 0 4 5 ≤ 6 * (1 - p0) * DA ^ 3 := mul_le_mul_of_nonneg_left (hmc 0 4 5).2 (by linarith only [hp0.2])
      have c3 : 6 * p1 * monC 1 3 4 ≤ 6 * p1 * DA ^ 3 := mul_le_mul_of_nonneg_left (hmc 1 3 4).2 (by linarith only [hp1.1])
      have c4 : 6 * (1 - p1) * (monC 1 2 4 + monC 1 5 6) ≤ 6 * (1 - p1) * (2 * DA ^ 3) := mul_le_mul_of_nonneg_left (by linarith only [(hmc 1 2 4).2, (hmc 1 5 6).2]) (by linarith only [hp1.2])
      have c5 : 6 * (p0 * p1 + (1 - p0) * (1 - p1)) * (monC 0 1 3 + monC 0 1 5) ≤ 6 * (p0 * p1 + (1 - p0) * (1 - p1)) * (2 * DA ^ 3) :=
        mul_le_mul_of_nonneg_left (by linarith only [(hmc 0 1 3).2, (hmc 0 1 5).2]) (by linarith only [hc22_nn])
      have c6 : 6 * p0 * (1 - p0) * (monC 0 0 3 + monC 0 0 5) ≤ 6 * (p0 * (1 - p0)) * (2 * DA ^ 3) := by
        rw [show 6 * p0 * (1 - p0) = 6 * (p0 * (1 - p0)) by ring]
        exact mul_le_mul_of_nonneg_left (by linarith only [(hmc 0 0 3).2, (hmc 0 0 5).2]) (by linarith only [hc30_nn])
      have c7 : 6 * p1 * (1 - p1) * (monC 1 1 3 + monC 1 1 5) ≤ 6 * (p1 * (1 - p1)) * (2 * DA ^ 3) := by
        rw [show 6 * p1 * (1 - p1) = 6 * (p1 * (1 - p1)) by ring]
        exact mul_le_mul_of_nonneg_left (by linarith only [(hmc 1 1 3).2, (hmc 1 1 5).2]) (by linarith only [hc31_nn])
      have c8 : 3 * p0 ^ 2 * (1 - p0) * monC 0 0 0 ≤ 3 * p0 ^ 2 * (1 - p0) * DA ^ 3 := mul_le_mul_of_nonneg_left (hmc 0 0 0).2 hc40_nn
      have c9 : 3 * p1 * (1 - p1) ^ 2 * monC 1 1 1 ≤ 3 * p1 * (1 - p1) ^ 2 * DA ^ 3 := mul_le_mul_of_nonneg_left (hmc 1 1 1).2 hc41_nn
      have hsum_coeff :
          6 * p0 * 2 + 6 * (1 - p0) + 6 * p1 + 6 * (1 - p1) * 2 +
          6 * (p0 * p1 + (1 - p0) * (1 - p1)) * 2 +
          6 * (p0 * (1 - p0)) * 2 + 6 * (p1 * (1 - p1)) * 2 +
          3 * p0 ^ 2 * (1 - p0) + 3 * p1 * (1 - p1) ^ 2 ≤ 40 := by
        nlinarith only [sq_nonneg (p0 - p1), hp0.1, hp0.2, hp1.1, hp1.2, hc40_le, hc41_le]
      have htot := mul_le_mul_of_nonneg_right hsum_coeff hDA3
      have hring : (6 * p0 * 2 + 6 * (1 - p0) + 6 * p1 + 6 * (1 - p1) * 2 +
          6 * (p0 * p1 + (1 - p0) * (1 - p1)) * 2 +
          6 * (p0 * (1 - p0)) * 2 + 6 * (p1 * (1 - p1)) * 2 +
          3 * p0 ^ 2 * (1 - p0) + 3 * p1 * (1 - p1) ^ 2) * DA ^ 3 =
          6 * p0 * (2 * DA ^ 3) + 6 * (1 - p0) * DA ^ 3 + 6 * p1 * DA ^ 3 + 6 * (1 - p1) * (2 * DA ^ 3) +
          6 * (p0 * p1 + (1 - p0) * (1 - p1)) * (2 * DA ^ 3) +
          6 * (p0 * (1 - p0)) * (2 * DA ^ 3) + 6 * (p1 * (1 - p1)) * (2 * DA ^ 3) +
          3 * p0 ^ 2 * (1 - p0) * DA ^ 3 + 3 * p1 * (1 - p1) ^ 2 * DA ^ 3 := by ring
      linarith only [c1, c2, c3, c4, c5, c6, c7, c8, c9, htot, hring]
    dsimp only [cubRem]
    linarith only [(hmc 2 3 4).1, (hmc 2 3 5).1, (hmc 2 3 6).1, (hmc 2 4 5).1, (hmc 2 4 6).1,
      (hmc 2 5 6).1, (hmc 3 4 5).1, (hmc 3 4 6).1, (hmc 3 5 6).1, (hmc 4 5 6).1, hnr_c]
  rw [hexp]; linarith only [hdeg0, hlin_bound, hquad_bound, hcub_bound]

/-! ### Per-Edge `k = 1` Exact Single-Arc Drop on Finite Tournaments -/

set_option maxHeartbeats 1600000 in
/-- For a FIXED bad crossing edge `e = (u, w)` (oriented so `P7.adj (part u) (part w) = true`
and `T.adj w u = true`), let:
* `Rain(e)` = ALL rainbow 5-subsets of `Fin n` containing `{u, w}`,
* `NR1(e)` = ALL non-rainbow 5-subsets `S` containing `{u, w}` with `e` as the UNIQUE bad edge in `S`
  that induce `T₁₁` in `T`.
Then `6 * (|Rain(e)| - |NR1(e)|) ≥ n^3 * (2836/34300 - (121/100)*DA - 16*DA^2 - 100*DA^3)`! -/
lemma simFlip_singleArc_drop {n : ℕ} (hn : 0 < n) (T : Tournament n) (part : Fin n → Fin 7)
    {u w : Fin n} (hpuw : P7.adj (part u) (part w) = true) (hTwu : T.adj w u = true)
    {DA : ℝ} (hDA0 : 0 ≤ DA)
    (hbal : ∑ r : Fin 7, (((partFiber part r).card : ℝ) / (n : ℝ) - 1 / 7) ^ 2 ≤ DA ^ 2) :
    let RainE := ((Finset.univ : Finset (Fin n)).powersetCard 5).filter fun S =>
      u ∈ S ∧ w ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, part x = part y → x = y
    let NR1E := ((Finset.univ : Finset (Fin n)).powersetCard 5).filter fun S =>
      u ∈ S ∧ w ∈ S ∧ (¬ ∀ x ∈ S, ∀ y ∈ S, part x = part y → x = y) ∧
      (∀ x ∈ S, ∀ y ∈ S, part x ≠ part y → ({x, y} : Finset (Fin n)) ≠ {u, w} → T.adj x y = P7.adj (part x) (part y)) ∧
      T.Induces T11 S
    (n : ℝ) ^ 3 * (2836 / 34300 - (121 / 100) * DA - 16 * DA ^ 2 - 100 * DA ^ 3) ≤
      6 * ((RainE.card : ℝ) - (NR1E.card : ℝ)) := by
  intro RainE NR1E
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hne_p : part u ≠ part w := fun h => by rw [h, P7.irrefl] at hpuw; cases hpuw
  have huv : u ≠ w := fun h => hne_p (by rw [h])
  have hTuv_f : T.adj u w = false := T.adj_antisymm hTwu
  -- Apply `p7_arc_transitive` to obtain an automorphism `σ : Fin 7 ≃ Fin 7` of `P₇` with `σ 0 = part u`, `σ 1 = part w`!
  rcases p7_arc_transitive (part u) (part w) hpuw with ⟨a, b, hσ_inj, hσ_adj, hσ0, hσ1⟩
  dsimp only at hσ_inj hσ_adj hσ0 hσ1
  let σFn : Fin 7 → Fin 7 := fun x =>
    ⟨((match a with | ⟨0, _⟩ => (1 : Fin 7) | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 4).val * x.val + b.val) % 7,
      Nat.mod_lt _ (by decide)⟩
  have hσ_inj' : Function.Injective σFn := fun x y h => hσ_inj x y h
  let σ : Equiv.Perm (Fin 7) := Equiv.ofBijective σFn (Finite.injective_iff_bijective.mp hσ_inj')
  have hσ_eq : ∀ x y : Fin 7, P7.adj (σ x) (σ y) = P7.adj x y := fun x y => hσ_adj x y
  have hσ_0 : σ 0 = part u := hσ0
  have hσ_1 : σ 1 = part w := hσ1
  -- Define relabeled partition `qPart v := σ.symm (part v)`: then `qPart u = 0`, `qPart w = 1`, and `P7.adj (qPart x) (qPart y) = P7.adj (part x) (part y)`!
  let qPart : Fin n → Fin 7 := fun x => σ.symm (part x)
  have hqu : qPart u = 0 := by dsimp [qPart]; rw [← hσ_0, Equiv.symm_apply_apply]
  have hqw : qPart w = 1 := by dsimp [qPart]; rw [← hσ_1, Equiv.symm_apply_apply]
  have hqAdj : ∀ x y : Fin n, P7.adj (qPart x) (qPart y) = P7.adj (part x) (part y) := fun x y => by
    dsimp [qPart]; rw [← hσ_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hqFib : ∀ r : Fin 7, partFiber qPart r = partFiber part (σ r) := fun r => by
    ext x; simp only [partFiber, Finset.mem_filter, Finset.mem_univ, true_and, qPart]
    exact Equiv.symm_apply_eq σ
  let W : Fin 7 → ℝ := fun r => ((partFiber qPart r).card : ℝ) / (n : ℝ)
  have hW_card : ∀ r : Fin 7, ((partFiber qPart r).card : ℝ) = (n : ℝ) * W r := fun r => by
    dsimp [W]; field_simp [ne_of_gt hn_pos]
  have hW_sum : ∑ r : Fin 7, W r = 1 := by
    dsimp [W]; rw [← Finset.sum_div]
    have hcard : ∑ r : Fin 7, (partFiber qPart r).card = n := by
      have hdisj : ∀ r1 r2 : Fin 7, r1 ≠ r2 → Disjoint (partFiber qPart r1) (partFiber qPart r2) := by
        intro r1 r2 hne; rw [Finset.disjoint_left]; intro x h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [← Finset.card_biUnion (fun r1 _ r2 _ h => hdisj r1 r2 h)]
      have huniv : Finset.univ.biUnion (partFiber qPart) = Finset.univ := by
        ext x; simp [partFiber]
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_sum, hcard, div_self (ne_of_gt hn_pos)]
  have hW_bal : ∑ r : Fin 7, (W r - 1 / 7) ^ 2 ≤ DA ^ 2 := by
    have heq : ∑ r : Fin 7, (W r - 1 / 7) ^ 2 = ∑ r : Fin 7, (((partFiber part r).card : ℝ) / (n : ℝ) - 1 / 7) ^ 2 := by
      refine Fintype.sum_equiv σ _ _ fun r => ?_
      dsimp [W]; rw [hqFib r]
    rw [heq]; exact hbal
  -- 1. Exact rainbow count `6 * |RainE| = n^3 * rain(W)`!
  have hRain_eq : 6 * (RainE.card : ℝ) = (n : ℝ) ^ 3 *
      (6 * (W 2*W 3*W 4 + W 2*W 3*W 5 + W 2*W 3*W 6 + W 2*W 4*W 5 + W 2*W 4*W 6 +
            W 2*W 5*W 6 + W 3*W 4*W 5 + W 3*W 4*W 6 + W 3*W 5*W 6 + W 4*W 5*W 6)) := by
    let P3 : Finset (Finset (Fin 7)) := ({2, 3, 4, 5, 6} : Finset (Fin 7)).powersetCard 3
    have hP3_eq : P3 =
        ({({2,3,4} : Finset (Fin 7)), {2,3,5}, {2,3,6}, {2,4,5}, {2,4,6},
          {2,5,6}, {3,4,5}, {3,4,6}, {3,5,6}, {4,5,6}} : Finset (Finset (Fin 7))) := by decide
    have hbij : RainE.card = ∑ Q ∈ P3, ∏ r ∈ Q, (partFiber qPart r).card := by
      -- Partition `RainE` by `(S.erase u |>.erase w).image qPart ∈ P3`!
      have hmap : ∀ S ∈ RainE, ((S.erase u).erase w).image qPart ∈ P3 := by
        intro S hS
        rcases Finset.mem_filter.mp hS with ⟨hS5, huS, hwS, hSinj⟩
        have hScard := (Finset.mem_powersetCard.mp hS5).2
        have hw_er : w ∈ S.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, hwS⟩
        have hcard3 : ((S.erase u).erase w).card = 3 := by
          rw [Finset.card_erase_of_mem hw_er, Finset.card_erase_of_mem huS, hScard]
        rw [Finset.mem_powersetCard]
        refine ⟨fun r hr => ?_, ?_⟩
        · rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
          have hxS : x ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
          have hxu : x ≠ u := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1
          have hxw : x ≠ w := (Finset.mem_erase.mp hx).1
          have hq0 : qPart x ≠ 0 := fun h => hxu (hSinj x hxS u huS (σ.symm.injective (h.trans hqu.symm)))
          have hq1 : qPart x ≠ 1 := fun h => hxw (hSinj x hxS w hwS (σ.symm.injective (h.trans hqw.symm)))
          generalize qPart x = r' at hq0 hq1 ⊢
          fin_cases r' <;> first | exact absurd rfl hq0 | exact absurd rfl hq1 | decide
        · rw [Finset.card_image_of_injOn (fun x hx y hy h =>
            hSinj x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
                  y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)) (σ.symm.injective h)), hcard3]
      have hfilt_eq : RainE.filter (fun S => ((S.erase u).erase w).image qPart ∈ P3) = RainE :=
        Finset.filter_true_of_mem hmap
      rw [← hfilt_eq, ← Finset.sum_card_fiberwise_eq_card_filter (s := RainE) (t := P3) (g := fun S => ((S.erase u).erase w).image qPart)]
      refine Finset.sum_congr rfl fun Q hQ => ?_
      have hQsub := (Finset.mem_powersetCard.mp hQ).1
      have hQcard := (Finset.mem_powersetCard.mp hQ).2
      have h0not : (0 : Fin 7) ∉ Q := fun h => by have := hQsub h; revert this; decide
      have h1not : (1 : Fin 7) ∉ Q := fun h => by have := hQsub h; revert this; decide
      let F := Fintype.piFinset (fun r : Q => partFiber qPart r.val)
      have hFcard : F.card = ∏ r ∈ Q, (partFiber qPart r).card := by
        rw [Fintype.card_piFinset]; exact Finset.prod_coe_sort Q (fun r => (partFiber qPart r).card)
      rw [← hFcard]
      refine Finset.card_bij (fun S _ => fun r : Q =>
        Classical.choose (show ∃ x ∈ (S.erase u).erase w, qPart x = r.val from by
          have := (Finset.mem_filter.mp ‹_›).2; exact Finset.mem_image.mp (this ▸ r.property))) ?_ ?_ ?_
      · -- Actually cleaner direction: biject `F → RainE.filter (...)` via `g ↦ insert u (insert w (univ.image g))`!
        intro _ _; exact Fintype.mem_piFinset.mpr fun r => by
          have hsp := Classical.choose_spec (show ∃ x ∈ (‹_› : Finset (Fin n)).erase u |>.erase w, qPart x = r.val from by
            have := (Finset.mem_filter.mp ‹_›).2; exact Finset.mem_image.mp (this ▸ r.property))
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp.2⟩
      · intro S1 hS1 S2 hS2 heq
        rcases Finset.mem_filter.mp hS1 with ⟨hR1, hI1⟩
        rcases Finset.mem_filter.mp hS2 with ⟨hR2, hI2⟩
        rcases Finset.mem_filter.mp hR1 with ⟨_, hu1, hw1, hinj1⟩
        rcases Finset.mem_filter.mp hR2 with ⟨_, hu2, hw2, hinj2⟩
        have hpick : ∀ x ∈ (S1.erase u).erase w, x ∈ (S2.erase u).erase w := by
          intro x hx
          have hr : qPart x ∈ Q := by rw [← hI1]; exact Finset.mem_image_of_mem qPart hx
          have hfn := congrFun heq ⟨qPart x, hr⟩
          have hsp1 := Classical.choose_spec (show ∃ y ∈ (S1.erase u).erase w, qPart y = qPart x from ⟨x, hx, rfl⟩)
          have hsp2 := Classical.choose_spec (show ∃ y ∈ (S2.erase u).erase w, qPart y = qPart x from by
            exact Finset.mem_image.mp (hI2 ▸ hr))
          have hx1 : Classical.choose (show ∃ y ∈ (S1.erase u).erase w, qPart y = qPart x from ⟨x, hx, rfl⟩) = x :=
            hinj1 _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hsp1.1))
                  x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)) (σ.symm.injective hsp1.2)
          rw [← hx1, hfn]; exact hsp2.1
        have hpick2 : ∀ x ∈ (S2.erase u).erase w, x ∈ (S1.erase u).erase w := by
          intro x hx
          have hr : qPart x ∈ Q := by rw [← hI2]; exact Finset.mem_image_of_mem qPart hx
          have hfn := (congrFun heq ⟨qPart x, hr⟩).symm
          have hsp2 := Classical.choose_spec (show ∃ y ∈ (S2.erase u).erase w, qPart y = qPart x from ⟨x, hx, rfl⟩)
          have hsp1 := Classical.choose_spec (show ∃ y ∈ (S1.erase u).erase w, qPart y = qPart x from by
            exact Finset.mem_image.mp (hI1 ▸ hr))
          have hx2 : Classical.choose (show ∃ y ∈ (S2.erase u).erase w, qPart y = qPart x from ⟨x, hx, rfl⟩) = x :=
            hinj2 _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hsp2.1))
                  x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)) (σ.symm.injective hsp2.2)
          rw [← hx2, hfn]; exact hsp1.1
        ext x; by_cases hxu : x = u
        · subst hxu; simp [hu1, hu2]
        · by_cases hxw : x = w
          · subst hxw; simp [hw1, hw2]
          · constructor
            · intro h; exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hpick x (Finset.mem_erase.mpr ⟨hxw, Finset.mem_erase.mpr ⟨hxu, h⟩⟩)))
            · intro h; exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hpick2 x (Finset.mem_erase.mpr ⟨hxw, Finset.mem_erase.mpr ⟨hxu, h⟩⟩)))
      · intro g hg
        have hgp : ∀ r : Q, qPart (g r) = r.val := fun r => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hg r)).2
        have hginj : Function.Injective g := fun a b hab => Subtype.ext (by rw [← hgp a, ← hgp b, hab])
        have hg_neu : ∀ r : Q, g r ≠ u := fun r h => h0not (by have hr : r.val = 0 := (by rw [← hgp r, h, hqu]); exact hr ▸ r.property)
        have hg_new : ∀ r : Q, g r ≠ w := fun r h => h1not (by have hr : r.val = 1 := (by rw [← hgp r, h, hqw]); exact hr ▸ r.property)
        let S := insert u (insert w (Finset.univ.image g))
        have hu_not : u ∉ insert w (Finset.univ.image g) := by
          simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or]
          exact ⟨huv, fun ⟨r, hr⟩ => hg_neu r hr⟩
        have hw_not : w ∉ Finset.univ.image g := by
          simp only [Finset.mem_image, Finset.mem_univ, true_and]; rintro ⟨r, hr⟩; exact hg_new r hr
        have her : (S.erase u).erase w = Finset.univ.image g := by
          dsimp only [S]; rw [Finset.erase_insert hu_not, Finset.erase_insert hw_not]
        have hSmem : S ∈ RainE.filter (fun S => ((S.erase u).erase w).image qPart = Q) := by
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨⟨Finset.subset_univ _, ?_⟩, by simp [S], by simp [S], ?_⟩, ?_⟩
          · dsimp only [S]
            rw [Finset.card_insert_of_notMem hu_not, Finset.card_insert_of_notMem hw_not,
                Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_coe, hQcard]
          · intro x hx y hy hp
            have hq : qPart x = qPart y := by dsimp [qPart]; rw [hp]
            dsimp only [S] at hx hy
            simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
            rcases hx with rfl | rfl | ⟨rx, rfl⟩ <;> rcases hy with rfl | rfl | ⟨ry, rfl⟩
            · rfl
            · rw [hqu, hqw] at hq; cases hq
            · rw [hqu, hgp ry] at hq; exact absurd (hq ▸ ry.property) h0not
            · rw [hqw, hqu] at hq; cases hq
            · rfl
            · rw [hqw, hgp ry] at hq; exact absurd (hq ▸ ry.property) h1not
            · rw [hgp rx, hqu] at hq; exact absurd (hq.symm ▸ rx.property) h0not
            · rw [hgp rx, hqw] at hq; exact absurd (hq.symm ▸ rx.property) h1not
            · rw [hgp rx, hgp ry] at hq; rw [Subtype.ext hq]
          · rw [her]; ext r; simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨_, ⟨rx, rfl⟩, rfl⟩; rw [hgp rx]; exact rx.property
            · intro hr; exact ⟨g ⟨r, hr⟩, ⟨⟨r, hr⟩, rfl⟩, hgp ⟨r, hr⟩⟩
        refine ⟨S, hSmem, ?_⟩
        funext r
        have hsp := Classical.choose_spec (show ∃ x ∈ (S.erase u).erase w, qPart x = r.val from by
          rw [her]; exact ⟨g r, Finset.mem_image_of_mem g (Finset.mem_univ r), hgp r⟩)
        let x0 := Classical.choose (show ∃ x ∈ (S.erase u).erase w, qPart x = r.val from by
          rw [her]; exact ⟨g r, Finset.mem_image_of_mem g (Finset.mem_univ r), hgp r⟩)
        have hmem_img : x0 ∈ Finset.univ.image g := by rw [← her]; exact hsp.1
        rcases Finset.mem_image.mp hmem_img with ⟨r', _, hr'⟩
        have heq_r : r' = r := Subtype.ext (by rw [← hgp r', hr', hsp.2])
        show x0 = g r
        rw [← hr', heq_r]
    have hbij_exp : RainE.card =
        (partFiber qPart 2).card * (partFiber qPart 3).card * (partFiber qPart 4).card +
        (partFiber qPart 2).card * (partFiber qPart 3).card * (partFiber qPart 5).card +
        (partFiber qPart 2).card * (partFiber qPart 3).card * (partFiber qPart 6).card +
        (partFiber qPart 2).card * (partFiber qPart 4).card * (partFiber qPart 5).card +
        (partFiber qPart 2).card * (partFiber qPart 4).card * (partFiber qPart 6).card +
        (partFiber qPart 2).card * (partFiber qPart 5).card * (partFiber qPart 6).card +
        (partFiber qPart 3).card * (partFiber qPart 4).card * (partFiber qPart 5).card +
        (partFiber qPart 3).card * (partFiber qPart 4).card * (partFiber qPart 6).card +
        (partFiber qPart 3).card * (partFiber qPart 5).card * (partFiber qPart 6).card +
        (partFiber qPart 4).card * (partFiber qPart 5).card * (partFiber qPart 6).card := by
      rw [hbij, hP3_eq]
      repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]
      repeat rw [Finset.prod_insert (by decide)]
      simp only [Finset.prod_singleton]; ring
    rw [hbij_exp]; push_cast [hW_card]; ring
  -- 2. Define intra-part out-fractions `p0, p1 ∈ [0, 1]` of `u` in `A₀ \ {u}` and `w` in `A₁ \ {w}`!
  let A0out := ((partFiber qPart 0).erase u).filter fun x => T.adj u x = true
  let A0in  := ((partFiber qPart 0).erase u).filter fun x => T.adj x u = true
  let A1out := ((partFiber qPart 1).erase w).filter fun x => T.adj w x = true
  let A1in  := ((partFiber qPart 1).erase w).filter fun x => T.adj x w = true
  let p0 : ℝ := if (partFiber qPart 0).card = 0 then 0 else (A0out.card : ℝ) / ((partFiber qPart 0).card : ℝ)
  let p1 : ℝ := if (partFiber qPart 1).card = 0 then 0 else (A1out.card : ℝ) / ((partFiber qPart 1).card : ℝ)
  have hp0_mem : 0 ≤ p0 ∧ p0 ≤ 1 := by
    dsimp [p0]; split_ifs with h0
    · exact ⟨le_refl 0, by norm_num⟩
    · have hpos : (0 : ℝ) < ((partFiber qPart 0).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      have hle : A0out.card ≤ (partFiber qPart 0).card := le_trans (Finset.card_filter_le _ _) Finset.card_erase_le
      exact ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hpos), (div_le_one hpos).mpr (by exact_mod_cast hle)⟩
  have hp1_mem : 0 ≤ p1 ∧ p1 ≤ 1 := by
    dsimp [p1]; split_ifs with h0
    · exact ⟨le_refl 0, by norm_num⟩
    · have hpos : (0 : ℝ) < ((partFiber qPart 1).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      have hle : A1out.card ≤ (partFiber qPart 1).card := le_trans (Finset.card_filter_le _ _) Finset.card_erase_le
      exact ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hpos), (div_le_one hpos).mpr (by exact_mod_cast hle)⟩
  have hA0out_eq : (A0out.card : ℝ) = (n : ℝ) * W 0 * p0 := by
    dsimp [p0]; split_ifs with h0
    · have hle : A0out.card ≤ (partFiber qPart 0).card := le_trans (Finset.card_filter_le _ _) Finset.card_erase_le
      have hA0z : A0out.card = 0 := by omega
      simp [hA0z]
    · rw [← hW_card 0, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h0)]
  have hA1out_eq : (A1out.card : ℝ) = (n : ℝ) * W 1 * p1 := by
    dsimp [p1]; split_ifs with h0
    · have hle : A1out.card ≤ (partFiber qPart 1).card := le_trans (Finset.card_filter_le _ _) Finset.card_erase_le
      have hA1z : A1out.card = 0 := by omega
      simp [hA1z]
    · rw [← hW_card 1, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h0)]
  have hA0in_le : (A0in.card : ℝ) ≤ (n : ℝ) * W 0 * (1 - p0) := by
    have hdisj : Disjoint A0out A0in := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have hne : u ≠ x := Ne.symm (Finset.mem_erase.mp (Finset.mem_filter.mp h1).1).1
      rcases T.total_cases u x hne with ⟨_, f⟩ | ⟨f, _⟩
      · rw [(Finset.mem_filter.mp h2).2] at f; cases f
      · rw [(Finset.mem_filter.mp h1).2] at f; cases f
    have hsum : A0out.card + A0in.card ≤ (partFiber qPart 0).card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact le_trans (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))) Finset.card_erase_le
    have hR : (A0out.card : ℝ) + (A0in.card : ℝ) ≤ (n : ℝ) * W 0 := by rw [← hW_card 0]; exact_mod_cast hsum
    linarith [hA0out_eq]
  have hA1in_le : (A1in.card : ℝ) ≤ (n : ℝ) * W 1 * (1 - p1) := by
    have hdisj : Disjoint A1out A1in := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have hne : w ≠ x := Ne.symm (Finset.mem_erase.mp (Finset.mem_filter.mp h1).1).1
      rcases T.total_cases w x hne with ⟨_, f⟩ | ⟨f, _⟩
      · rw [(Finset.mem_filter.mp h2).2] at f; cases f
      · rw [(Finset.mem_filter.mp h1).2] at f; cases f
    have hsum : A1out.card + A1in.card ≤ (partFiber qPart 1).card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact le_trans (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))) Finset.card_erase_le
    have hR : (A1out.card : ℝ) + (A1in.card : ℝ) ≤ (n : ℝ) * W 1 := by rw [← hW_card 1]; exact_mod_cast hsum
    linarith [hA1out_eq]
  -- 3. Cover `NR1E` by the 14 exact multiset boxes (using `simFlip_nonrainbow_2111/221/311/41/32_impossible/other_impossible`)!
  let F (r : Fin 7) : Finset (Fin n) := partFiber qPart r
  let mkS3 (a b c : Fin n) : Finset (Fin n) := {u, w, a, b, c}
  let B_023 := ((A0out ×ˢ F 2) ×ˢ F 3).image fun t => mkS3 t.1.1 t.1.2 t.2
  let B_046 := ((A0out ×ˢ F 4) ×ˢ F 6).image fun t => mkS3 t.1.1 t.1.2 t.2
  let B_045 := ((A0in  ×ˢ F 4) ×ˢ F 5).image fun t => mkS3 t.1.1 t.1.2 t.2
  let B_134 := ((A1out ×ˢ F 3) ×ˢ F 4).image fun t => mkS3 t.1.1 t.1.2 t.2
  let B_124 := ((A1in  ×ˢ F 2) ×ˢ F 4).image fun t => mkS3 t.1.1 t.1.2 t.2
  let B_156 := ((A1in  ×ˢ F 5) ×ˢ F 6).image fun t => mkS3 t.1.1 t.1.2 t.2
  let B_013 := (((A0out ×ˢ A1out) ∪ (A0in ×ˢ A1in)) ×ˢ F 3).image fun t => mkS3 t.1.1 t.1.2 t.2
  let B_015 := (((A0out ×ˢ A1out) ∪ (A0in ×ˢ A1in)) ×ˢ F 5).image fun t => mkS3 t.1.1 t.1.2 t.2
  let B_003 := ((A0out ×ˢ A0in) ×ˢ F 3).image fun t => mkS3 t.1.1 t.1.2 t.2
  let B_005 := ((A0out ×ˢ A0in) ×ˢ F 5).image fun t => mkS3 t.1.1 t.1.2 t.2
  let B_113 := ((A1out ×ˢ A1in) ×ˢ F 3).image fun t => mkS3 t.1.1 t.1.2 t.2
  let B_115 := ((A1out ×ˢ A1in) ×ˢ F 5).image fun t => mkS3 t.1.1 t.1.2 t.2
  let B_000 := ((A0out.powersetCard 2) ×ˢ A0in).image fun t => insert u (insert w (insert t.2 t.1))
  let B_111 := ((A1in.powersetCard 2) ×ˢ A1out).image fun t => insert u (insert w (insert t.2 t.1))
  have hNR_cov : NR1E ⊆
      B_023 ∪ B_046 ∪ B_045 ∪ B_134 ∪ B_124 ∪ B_156 ∪
      B_013 ∪ B_015 ∪ B_003 ∪ B_005 ∪ B_113 ∪ B_115 ∪ B_000 ∪ B_111 := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hS5, huS, hwS, hNotRain, hClean, hSind⟩
    have hScard := (Finset.mem_powersetCard.mp hS5).2
    have hw_er : w ∈ S.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, hwS⟩
    have hrem3 : ((S.erase u).erase w).card = 3 := by
      rw [Finset.card_erase_of_mem hw_er, Finset.card_erase_of_mem huS, hScard]
    rcases Finset.card_eq_three.mp hrem3 with ⟨x, y, z, hxy, hxz, hyz, hrem_eq⟩
    have hmem_rem : ∀ t, t ∈ ({x, y, z} : Finset (Fin n)) ↔ t ∈ (S.erase u).erase w := fun t => by rw [hrem_eq]
    have hx_er := (hmem_rem x).mp (by simp)
    have hy_er := (hmem_rem y).mp (by simp)
    have hz_er := (hmem_rem z).mp (by simp)
    have hxS : x ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx_er)
    have hyS : y ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy_er)
    have hzS : z ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz_er)
    have hxne : x ≠ u ∧ x ≠ w := ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hx_er)).1, (Finset.mem_erase.mp hx_er).1⟩
    have hyne : y ≠ u ∧ y ≠ w := ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hy_er)).1, (Finset.mem_erase.mp hy_er).1⟩
    have hzne : z ≠ u ∧ z ≠ w := ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hz_er)).1, (Finset.mem_erase.mp hz_er).1⟩
    have hS_eq : ({u, w, x, y, z} : Finset (Fin n)) = S := by
      have h1 : insert u (insert w ({x, y, z} : Finset (Fin n))) = S := by
        rw [← hrem_eq, Finset.insert_erase hw_er, Finset.insert_erase huS]
      simpa using h1
    have hclean_q : ∀ p q : Fin n, p ∈ S → q ∈ S → qPart p ≠ qPart q → ({p, q} : Finset (Fin n)) ≠ {u, w} →
        T.adj p q = P7.adj (qPart p) (qPart q) := fun p q hp hq hqp hne => by
      rw [hqAdj p q]; exact hClean p hp q hq (fun h => hqp (by dsimp [qPart]; rw [h])) hne
    have hnot_T : ∀ p q : Fin n, p ≠ q → T.adj q p = !(T.adj p q) := fun p q h => by
      rcases T.total_cases p q h with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> simp [a1, a2]
    -- Helper to test `isT11Fn` on any permutation of `(u, w, a, b, c)` = `S`!
    have hmk_t11 : ∀ (a b c : Fin n), a ∈ S → b ∈ S → c ∈ S →
        a ≠ u → a ≠ w → b ≠ u → b ≠ w → c ≠ u → c ≠ w → a ≠ b → a ≠ c → b ≠ c →
        let f5 : Fin 5 → Fin n | 0 => u | 1 => w | 2 => a | 3 => b | 4 => c
        ∃ hf5 : Function.Injective f5, isT11Fn (T.induced f5 hf5).adj = true := by
      intro a b c haS hbS hcS hau haw hbu hbw hcu hcw hab hac hbc
      let f5 : Fin 5 → Fin n | 0 => u | 1 => w | 2 => a | 3 => b | 4 => c
      have hf5 : Function.Injective f5 := by
        intro p q hpq; fin_cases p <;> fin_cases q <;> simp [f5] at hpq ⊢ <;>
          first | rfl | exact absurd hpq huv | exact absurd hpq.symm huv |
                  exact absurd hpq hau | exact absurd hpq.symm hau | exact absurd hpq haw | exact absurd hpq.symm haw |
                  exact absurd hpq hbu | exact absurd hpq.symm hbu | exact absurd hpq hbw | exact absurd hpq.symm hbw |
                  exact absurd hpq hcu | exact absurd hpq.symm hcu | exact absurd hpq hcw | exact absurd hpq.symm hcw |
                  exact absurd hpq hab | exact absurd hpq.symm hab | exact absurd hpq hac | exact absurd hpq.symm hac |
                  exact absurd hpq hbc | exact absurd hpq.symm hbc
      have himg : Finset.univ.image f5 = S := by
        apply Finset.eq_of_subset_of_card_le
        · intro t ht; rcases Finset.mem_image.mp ht with ⟨k, _, rfl⟩; fin_cases k <;> assumption
        · rw [hScard, Finset.card_image_of_injective _ hf5, Finset.card_fin]
      exact ⟨hf5, (induces_T11_iff_isT11Fn T S f5 hf5 himg).mp hSind⟩
    have hclean_f5 : ∀ (f5 : Fin 5 → Fin n),
        f5 0 = u → f5 1 = w → (∀ k, f5 k ∈ S) → Function.Injective f5 →
        ∀ p q : Fin 5, qPart (f5 p) ≠ qPart (f5 q) → ¬ (p = 0 ∧ q = 1) → ¬ (p = 1 ∧ q = 0) →
        T.adj (f5 p) (f5 q) = P7.adj (qPart (f5 p)) (qPart (f5 q)) := by
      intro f5 hf0 hf1 hfS hfinj p q hqp h01 h10
      apply hclean_q (f5 p) (f5 q) (hfS p) (hfS q) hqp
      intro hEq
      have m1 : f5 p ∈ ({u, w} : Finset (Fin n)) := hEq ▸ by simp
      have m2 : f5 q ∈ ({u, w} : Finset (Fin n)) := hEq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton, ← hf0, ← hf1] at m1 m2
      have hpq : p ≠ q := fun h => hqp (by rw [h])
      rcases m1 with h1 | h1 <;> rcases m2 with h2 | h2
      · exact hpq (hfinj (h1.trans h2.symm))
      · exact h01 ⟨hfinj h1, hfinj h2⟩
      · exact h10 ⟨hfinj h1, hfinj h2⟩
      · exact hpq (hfinj (h1.trans h2.symm))
    -- First rule out ANY repeated part `r ∉ {0, 1}` among `{x, y, z}` via `simFlip_nonrainbow_other_impossible`!
    have hno_rep_out : ∀ a b c : Fin n, ({a, b, c} : Finset (Fin n)) = {x, y, z} →
        a ≠ b → a ≠ c → b ≠ c → qPart a = qPart b → qPart a ≠ 0 → qPart a ≠ 1 → False := by
      intro a b c hEq hab hac hbc hqab hqa0 hqa1
      have ha_er := (hmem_rem a).mp (hEq ▸ by simp)
      have hb_er := (hmem_rem b).mp (hEq ▸ by simp)
      have hc_er := (hmem_rem c).mp (hEq ▸ by simp)
      have haS : a ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha_er)
      have hbS : b ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb_er)
      have hcS : c ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc_er)
      have hau : a ≠ u := (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha_er)).1
      have haw : a ≠ w := (Finset.mem_erase.mp ha_er).1
      have hbu : b ≠ u := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hb_er)).1
      have hbw : b ≠ w := (Finset.mem_erase.mp hb_er).1
      have hcu : c ≠ u := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc_er)).1
      have hcw : c ≠ w := (Finset.mem_erase.mp hc_er).1
      rcases hmk_t11 a b c haS hbS hcS hau haw hbu hbw hcu hcw hab hac hbc with ⟨hf5, ht11⟩
      let r := qPart a; let f := qPart c
      let e23 := T.adj a b
      let e24 := if f = r then T.adj a c else if f = 0 then T.adj u c else T.adj w c
      let e34 := T.adj b c
      have hne_pair : ∀ p q : Fin n, p ∈ S → q ∈ S → (p ≠ u ∧ p ≠ w ∨ q ≠ u ∧ q ≠ w) → ({p, q} : Finset (Fin n)) ≠ {u, w} := by
        intro p q _ _ h hEq'; have := Finset.ext_iff.mp hEq'
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := (this p).mp (by simp); simp [h1, h2] at this
        · have := (this q).mp (by simp); simp [h1, h2] at this
      have hfalse : isT11Fn (T.induced (fun k : Fin 5 => match k with | 0 => u | 1 => w | 2 => a | 3 => b | 4 => c) hf5).adj = false := by
        convert simFlip_nonrainbow_other_impossible r r f e23 e24 e34 hqa0 hqa1 rfl using 2
        funext p q
        fin_cases p <;> fin_cases q <;> dsimp only <;> simp only [Tournament.induced, T.irrefl, beq_self_eq_true, ↓reduceIte, Fin.reduceBEq, Bool.false_eq_true]
        all_goals solve
          | rfl
          | exact hTuv_f | exact hTwu
          | exact hnot_T a b hab
          | (by_cases hf : f = r <;> [simp [hf, e24, r, f]; simp [hf, r, f, hclean_q a c haS hcS (by dsimp [r, f]; exact Ne.symm hf) (hne_pair _ _ haS hcS (Or.inl ⟨hau, haw⟩))]])
          | (by_cases hf : f = r <;> [simp [hf, e24, r, f, hnot_T a c hac]; simp [hf, r, f, hclean_q c a hcS haS (by dsimp [r, f]; exact hf) (hne_pair _ _ hcS haS (Or.inl ⟨hcu, hcw⟩))]])
          | (by_cases hf : f = r <;> [simp [hf, e34]; (simp only [beq_iff_eq, if_neg hf]; simpa [r, f, hqab] using hclean_q b c hbS hcS (by rw [← hqab]; exact Ne.symm hf) (hne_pair _ _ hbS hcS (Or.inl ⟨hbu, hbw⟩)))])
          | (by_cases hf : f = r <;> [simp [hf, e34, hnot_T b c hbc]; (simp only [beq_iff_eq, if_neg hf]; simpa [r, f, hqab] using hclean_q c b hcS hbS (by rw [← hqab]; exact hf) (hne_pair _ _ hcS hbS (Or.inl ⟨hcu, hcw⟩)))])
          | (by_cases hf : f = 0 <;> [simp [hf, e24, r, hqa0.symm]; simp [hf, f, hclean_q u c huS hcS (by rw [hqu]; exact Ne.symm hf) (hne_pair _ _ huS hcS (Or.inr ⟨hcu, hcw⟩)), hqu]])
          | (by_cases hf : f = 0 <;> [simp [hf, e24, r, hqa0.symm, hnot_T u c (Ne.symm hcu)]; simp [hf, f, hclean_q c u hcS huS (by rw [hqu]; exact hf) (hne_pair _ _ hcS huS (Or.inl ⟨hcu, hcw⟩)), hqu]])
          | (by_cases hf : f = 1 <;> [simp [hf, e24, r, hqa1.symm]; simp [hf, f, hclean_q w c hwS hcS (by rw [hqw]; exact Ne.symm hf) (hne_pair _ _ hwS hcS (Or.inr ⟨hcu, hcw⟩)), hqw]])
          | (by_cases hf : f = 1 <;> [simp [hf, e24, r, hqa1.symm, hnot_T w c (Ne.symm hcw)]; simp [hf, f, hclean_q c w hcS hwS (by rw [hqw]; exact hf) (hne_pair _ _ hcS hwS (Or.inl ⟨hcu, hcw⟩)), hqw]])
          | (simpa [hqu] using hclean_q u a huS haS (by rw [hqu]; exact Ne.symm hqa0) (hne_pair _ _ huS haS (Or.inr ⟨hau, haw⟩)))
          | (simpa [hqu] using hclean_q a u haS huS (by rw [hqu]; exact hqa0) (hne_pair _ _ haS huS (Or.inl ⟨hau, haw⟩)))
          | (simpa [hqw] using hclean_q w a hwS haS (by rw [hqw]; exact Ne.symm hqa1) (hne_pair _ _ hwS haS (Or.inr ⟨hau, haw⟩)))
          | (simpa [hqw] using hclean_q a w haS hwS (by rw [hqw]; exact hqa1) (hne_pair _ _ haS hwS (Or.inl ⟨hau, haw⟩)))
          | (simpa [hqu, ← hqab] using hclean_q u b huS hbS (by rw [hqu, ← hqab]; exact Ne.symm hqa0) (hne_pair _ _ huS hbS (Or.inr ⟨hbu, hbw⟩)))
          | (simpa [hqu, ← hqab] using hclean_q b u hbS huS (by rw [hqu, ← hqab]; exact hqa0) (hne_pair _ _ hbS huS (Or.inl ⟨hbu, hbw⟩)))
          | (simpa [hqw, ← hqab] using hclean_q w b hwS hbS (by rw [hqw, ← hqab]; exact Ne.symm hqa1) (hne_pair _ _ hwS hbS (Or.inr ⟨hbu, hbw⟩)))
          | (simpa [hqw, ← hqab] using hclean_q b w hbS hwS (by rw [hqw, ← hqab]; exact hqa1) (hne_pair _ _ hbS hwS (Or.inl ⟨hbu, hbw⟩)))
      rw [hfalse] at ht11; cases ht11
    -- Count how many of `{x, y, z}` lie in `A₀` (`c0`) and `A₁` (`c1`)!
    let R0 := ({x, y, z} : Finset (Fin n)).filter fun t => qPart t = 0
    let R1 := ({x, y, z} : Finset (Fin n)).filter fun t => qPart t = 1
    let Ro := ({x, y, z} : Finset (Fin n)).filter fun t => qPart t ≠ 0 ∧ qPart t ≠ 1
    have hRcard : R0.card + R1.card + Ro.card = 3 := by
      have h1 : Disjoint R0 R1 := by rw [Finset.disjoint_left]; intro t h1 h2; have := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2; cases this
      have h2 : Disjoint (R0 ∪ R1) Ro := by
        rw [Finset.disjoint_left]; intro t ht1 ht2
        rcases Finset.mem_union.mp ht1 with h | h
        · exact (Finset.mem_filter.mp ht2).2.1 (Finset.mem_filter.mp h).2
        · exact (Finset.mem_filter.mp ht2).2.2 (Finset.mem_filter.mp h).2
      have hun : R0 ∪ R1 ∪ Ro = {x, y, z} := by
        ext t; simp only [R0, R1, Ro, Finset.mem_union, Finset.mem_filter]; tauto
      have hcard3 : ({x, y, z} : Finset (Fin n)).card = 3 := by simp [hxy, hxz, hyz]
      rw [← Finset.card_union_of_disjoint h1, ← Finset.card_union_of_disjoint h2, hun, hcard3]
    -- Since `S` is NOT rainbow and NO part outside `{0, 1}` repeats, `R0.card + R1.card ≥ 1`!
    have h01_pos : 1 ≤ R0.card + R1.card := by
      by_contra h0; push_neg at h0
      have hRo3 : Ro.card = 3 := by omega
      have hRo_eq : Ro = {x, y, z} := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hRo3]; simp [hxy, hxz, hyz])
      have hxo := (Finset.mem_filter.mp (hRo_eq.symm ▸ by simp : x ∈ Ro)).2
      have hyo := (Finset.mem_filter.mp (hRo_eq.symm ▸ by simp : y ∈ Ro)).2
      have hzo := (Finset.mem_filter.mp (hRo_eq.symm ▸ by simp : z ∈ Ro)).2
      have hqxy : qPart x ≠ qPart y := fun h => hno_rep_out x y z rfl hxy hxz hyz h hxo.1 hxo.2
      have hqxz : qPart x ≠ qPart z := fun h => hno_rep_out x z y (by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩) hxz hxy (Ne.symm hyz) h hxo.1 hxo.2
      have hqyz : qPart y ≠ qPart z := fun h => hno_rep_out y z x (by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩) hyz (Ne.symm hxy) (Ne.symm hxz) h hyo.1 hyo.2
      apply hNotRain; intro a ha b hb hp
      have hq : qPart a = qPart b := by dsimp [qPart]; rw [hp]
      rw [← hS_eq] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl
      all_goals try simp only [hqu, hqw] at hq
      all_goals solve
        | rfl | cases hq
        | exact absurd hq.symm hxo.1 | exact absurd hq hxo.1 | exact absurd hq.symm hxo.2 | exact absurd hq hxo.2
        | exact absurd hq.symm hyo.1 | exact absurd hq hyo.1 | exact absurd hq.symm hyo.2 | exact absurd hq hyo.2
        | exact absurd hq.symm hzo.1 | exact absurd hq hzo.1 | exact absurd hq.symm hzo.2 | exact absurd hq hzo.2
        | exact absurd hq hqxy | exact absurd hq.symm hqxy | exact absurd hq hqxz | exact absurd hq.symm hqxz
        | exact absurd hq hqyz | exact absurd hq.symm hqyz
    -- Helper: `hne_pair` for clean cross-arc lookup
    have hne_pair : ∀ p q : Fin n, p ∈ S → q ∈ S → (p ≠ u ∧ p ≠ w ∨ q ≠ u ∧ q ≠ w) → ({p, q} : Finset (Fin n)) ≠ {u, w} := by
      intro p q _ _ h hEq'; have := Finset.ext_iff.mp hEq'
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := (this p).mp (by simp); simp [h1, h2] at this
      · have := (this q).mp (by simp); simp [h1, h2] at this
    -- Now case-split on `(R0.card, R1.card)` ∈ `{(3,0), (0,3), (2,1), (1,2), (2,0), (0,2), (1,1), (1,0), (0,1)}`!
    -- Case 1: `(3, 0)` -> `B_000` (via `simFlip_nonrainbow_41.1`)
    by_cases h30 : R0.card = 3
    · have hR0_eq : R0 = {x, y, z} := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [h30]; simp [hxy, hxz, hyz])
      have hqx : qPart x = 0 := (Finset.mem_filter.mp (hR0_eq.symm ▸ by simp : x ∈ R0)).2
      have hqy : qPart y = 0 := (Finset.mem_filter.mp (hR0_eq.symm ▸ by simp : y ∈ R0)).2
      have hqz : qPart z = 0 := (Finset.mem_filter.mp (hR0_eq.symm ▸ by simp : z ∈ R0)).2
      rcases hmk_t11 x y z hxS hyS hzS hxne.1 hxne.2 hyne.1 hyne.2 hzne.1 hzne.2 hxy hxz hyz with ⟨hf5, ht11⟩
      have hcnt2 := (simFlip_nonrainbow_41 (T.adj u x) (T.adj u y) (T.adj u z) (T.adj x y) (T.adj x z) (T.adj y z)).1 (by
        convert ht11 using 2; symm
        funext p q
        by_cases hpq : p = q
        · subst hpq; simp [Tournament.induced, T.irrefl]
        · have hbeq : (p == q) = false := beq_false_of_ne hpq
          simp only [Tournament.induced, hbeq, Bool.false_eq_true, ↓reduceIte]
          fin_cases p <;> fin_cases q <;> try exact absurd rfl hpq
          all_goals try dsimp only
          all_goals solve
          | rfl | exact hTuv_f | exact hTwu
          | exact hnot_T u x (Ne.symm hxne.1) | exact hnot_T u y (Ne.symm hyne.1) | exact hnot_T u z (Ne.symm hzne.1)
          | exact hnot_T x y hxy | exact hnot_T x z hxz | exact hnot_T y z hyz
          | (have h1 := hclean_q x w hxS hwS (by rw [hqx, hqw]; decide) (hne_pair _ _ hxS hwS (Or.inl hxne)); rw [hqx, hqw] at h1; rw [h1]; rfl)
          | (have h1 := hclean_q y w hyS hwS (by rw [hqy, hqw]; decide) (hne_pair _ _ hyS hwS (Or.inl hyne)); rw [hqy, hqw] at h1; rw [h1]; rfl)
          | (have h1 := hclean_q z w hzS hwS (by rw [hqz, hqw]; decide) (hne_pair _ _ hzS hwS (Or.inl hzne)); rw [hqz, hqw] at h1; rw [h1]; rfl)
          | (have h1 := hclean_q w x hwS hxS (by rw [hqx, hqw]; decide) (hne_pair _ _ hwS hxS (Or.inr hxne)); rw [hqx, hqw] at h1; rw [h1]; rfl)
          | (have h1 := hclean_q w y hwS hyS (by rw [hqy, hqw]; decide) (hne_pair _ _ hwS hyS (Or.inr hyne)); rw [hqy, hqw] at h1; rw [h1]; rfl)
          | (have h1 := hclean_q w z hwS hzS (by rw [hqz, hqw]; decide) (hne_pair _ _ hwS hzS (Or.inr hzne)); rw [hqz, hqw] at h1; rw [h1]; rfl))
      -- Exactly 2 of `{x, y, z}` are in `A0out` and 1 is in `A0in` -> `S ∈ B_000`!
      have hmem_B000 : S ∈ B_000 := by
        have hfx : x ∈ (partFiber qPart 0).erase u := Finset.mem_erase.mpr ⟨hxne.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqx⟩⟩
        have hfy : y ∈ (partFiber qPart 0).erase u := Finset.mem_erase.mpr ⟨hyne.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqy⟩⟩
        have hfz : z ∈ (partFiber qPart 0).erase u := Finset.mem_erase.mpr ⟨hzne.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqz⟩⟩
        cases hux : T.adj u x <;> cases huy : T.adj u y <;> cases huz : T.adj u z <;> simp [hux, huy, huz] at hcnt2
        · refine Finset.mem_image.mpr ⟨({y, z}, x), Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun t ht => by
            simp at ht; rcases ht with rfl | rfl; exact Finset.mem_filter.mpr ⟨hfy, huy⟩; exact Finset.mem_filter.mpr ⟨hfz, huz⟩, by simp [hyz]⟩,
            Finset.mem_filter.mpr ⟨hfx, T.adj_of_ne_false (Ne.symm hxne.1) hux⟩⟩, hS_eq⟩
        · refine Finset.mem_image.mpr ⟨({x, z}, y), Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun t ht => by
            simp at ht; rcases ht with rfl | rfl; exact Finset.mem_filter.mpr ⟨hfx, hux⟩; exact Finset.mem_filter.mpr ⟨hfz, huz⟩, by simp [hxz]⟩,
            Finset.mem_filter.mpr ⟨hfy, T.adj_of_ne_false (Ne.symm hyne.1) huy⟩⟩, ?_⟩
          rw [← hS_eq]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨by rintro (rfl|rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl|rfl) <;> simp⟩
        · refine Finset.mem_image.mpr ⟨({x, y}, z), Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun t ht => by
            simp at ht; rcases ht with rfl | rfl; exact Finset.mem_filter.mpr ⟨hfx, hux⟩; exact Finset.mem_filter.mpr ⟨hfy, huy⟩, by simp [hxy]⟩,
            Finset.mem_filter.mpr ⟨hfz, T.adj_of_ne_false (Ne.symm hzne.1) huz⟩⟩, ?_⟩
          rw [← hS_eq]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨by rintro (rfl|rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl|rfl) <;> simp⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _ hmem_B000)
    -- Case 2: `(0, 3)` -> `B_111` (via `simFlip_nonrainbow_41.2`)
    · by_cases h03 : R1.card = 3
      · have hR1_eq : R1 = {x, y, z} := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [h03]; simp [hxy, hxz, hyz])
        have hqx : qPart x = 1 := (Finset.mem_filter.mp (hR1_eq.symm ▸ by simp : x ∈ R1)).2
        have hqy : qPart y = 1 := (Finset.mem_filter.mp (hR1_eq.symm ▸ by simp : y ∈ R1)).2
        have hqz : qPart z = 1 := (Finset.mem_filter.mp (hR1_eq.symm ▸ by simp : z ∈ R1)).2
        rcases hmk_t11 x y z hxS hyS hzS hxne.1 hxne.2 hyne.1 hyne.2 hzne.1 hzne.2 hxy hxz hyz with ⟨hf5, ht11⟩
        have hcnt1 := (simFlip_nonrainbow_41 (T.adj w x) (T.adj w y) (T.adj w z) (T.adj x y) (T.adj x z) (T.adj y z)).2 (by
          convert ht11 using 2; symm
          funext p q
          by_cases hpq : p = q
          · subst hpq; simp [Tournament.induced, T.irrefl]
          · have hbeq : (p == q) = false := beq_false_of_ne hpq
            simp only [Tournament.induced, hbeq, Bool.false_eq_true, ↓reduceIte]
            fin_cases p <;> fin_cases q <;> try exact absurd rfl hpq
            all_goals try dsimp only
            all_goals solve
            | rfl | exact hTuv_f | exact hTwu
            | exact hnot_T w x (Ne.symm hxne.2) | exact hnot_T w y (Ne.symm hyne.2) | exact hnot_T w z (Ne.symm hzne.2)
            | exact hnot_T x y hxy | exact hnot_T x z hxz | exact hnot_T y z hyz
            | (have h1 := hclean_q u x huS hxS (by rw [hqx, hqu]; decide) (hne_pair _ _ huS hxS (Or.inr hxne)); rw [hqx, hqu] at h1; rw [h1]; rfl)
            | (have h1 := hclean_q u y huS hyS (by rw [hqy, hqu]; decide) (hne_pair _ _ huS hyS (Or.inr hyne)); rw [hqy, hqu] at h1; rw [h1]; rfl)
            | (have h1 := hclean_q u z huS hzS (by rw [hqz, hqu]; decide) (hne_pair _ _ huS hzS (Or.inr hzne)); rw [hqz, hqu] at h1; rw [h1]; rfl)
            | (have h1 := hclean_q x u hxS huS (by rw [hqx, hqu]; decide) (hne_pair _ _ hxS huS (Or.inl hxne)); rw [hqx, hqu] at h1; rw [h1]; rfl)
            | (have h1 := hclean_q y u hyS huS (by rw [hqy, hqu]; decide) (hne_pair _ _ hyS huS (Or.inl hyne)); rw [hqy, hqu] at h1; rw [h1]; rfl)
            | (have h1 := hclean_q z u hzS huS (by rw [hqz, hqu]; decide) (hne_pair _ _ hzS huS (Or.inl hzne)); rw [hqz, hqu] at h1; rw [h1]; rfl))
        have hmem_B111 : S ∈ B_111 := by
          have hfx : x ∈ (partFiber qPart 1).erase w := Finset.mem_erase.mpr ⟨hxne.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqx⟩⟩
          have hfy : y ∈ (partFiber qPart 1).erase w := Finset.mem_erase.mpr ⟨hyne.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqy⟩⟩
          have hfz : z ∈ (partFiber qPart 1).erase w := Finset.mem_erase.mpr ⟨hzne.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqz⟩⟩
          cases hwx : T.adj w x <;> cases hwy : T.adj w y <;> cases hwz : T.adj w z <;> simp [hwx, hwy, hwz] at hcnt1
          · refine Finset.mem_image.mpr ⟨({x, y}, z), Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun t ht => by
              simp at ht; rcases ht with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨hfx, T.adj_of_ne_false (Ne.symm hxne.2) hwx⟩
              · exact Finset.mem_filter.mpr ⟨hfy, T.adj_of_ne_false (Ne.symm hyne.2) hwy⟩, by simp [hxy]⟩,
              Finset.mem_filter.mpr ⟨hfz, hwz⟩⟩, ?_⟩
            rw [← hS_eq]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨by rintro (rfl|rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl|rfl) <;> simp⟩
          · refine Finset.mem_image.mpr ⟨({x, z}, y), Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun t ht => by
              simp at ht; rcases ht with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨hfx, T.adj_of_ne_false (Ne.symm hxne.2) hwx⟩
              · exact Finset.mem_filter.mpr ⟨hfz, T.adj_of_ne_false (Ne.symm hzne.2) hwz⟩, by simp [hxz]⟩,
              Finset.mem_filter.mpr ⟨hfy, hwy⟩⟩, ?_⟩
            rw [← hS_eq]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨by rintro (rfl|rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl|rfl) <;> simp⟩
          · refine Finset.mem_image.mpr ⟨({y, z}, x), Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun t ht => by
              simp at ht; rcases ht with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨hfy, T.adj_of_ne_false (Ne.symm hyne.2) hwy⟩
              · exact Finset.mem_filter.mpr ⟨hfz, T.adj_of_ne_false (Ne.symm hzne.2) hwz⟩, by simp [hyz]⟩,
              Finset.mem_filter.mpr ⟨hfx, hwx⟩⟩, hS_eq⟩
        exact Finset.mem_union_right _ hmem_B111
      -- Case 3: `(2, 1)` or `(1, 2)` -> IMPOSSIBLE by `simFlip_nonrainbow_32_impossible`!
      · by_cases h21 : R0.card = 2 ∧ R1.card = 1
        · exfalso
          rcases Finset.card_eq_two.mp h21.1 with ⟨a, b, hab, hR0ab⟩
          rcases Finset.card_eq_one.mp h21.2 with ⟨c, hR1c⟩
          have ha0 := (Finset.mem_filter.mp (hR0ab.symm ▸ by simp : a ∈ R0)).2
          have hb0 := (Finset.mem_filter.mp (hR0ab.symm ▸ by simp : b ∈ R0)).2
          have hc1 := (Finset.mem_filter.mp (hR1c.symm ▸ by simp : c ∈ R1)).2
          have ha_er := (hmem_rem a).mp (Finset.mem_filter.mp (hR0ab.symm ▸ by simp : a ∈ R0)).1
          have hb_er := (hmem_rem b).mp (Finset.mem_filter.mp (hR0ab.symm ▸ by simp : b ∈ R0)).1
          have hc_er := (hmem_rem c).mp (Finset.mem_filter.mp (hR1c.symm ▸ by simp : c ∈ R1)).1
          have haS : a ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha_er)
          have hbS : b ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb_er)
          have hcS : c ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc_er)
          have hane : a ≠ u ∧ a ≠ w := ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase ha_er)).1, (Finset.mem_erase.mp ha_er).1⟩
          have hbne : b ≠ u ∧ b ≠ w := ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hb_er)).1, (Finset.mem_erase.mp hb_er).1⟩
          have hcne : c ≠ u ∧ c ≠ w := ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hc_er)).1, (Finset.mem_erase.mp hc_er).1⟩
          have hac : a ≠ c := fun h => by rw [h, hc1] at ha0; cases ha0
          have hbc : b ≠ c := fun h => by rw [h, hc1] at hb0; cases hb0
          rcases hmk_t11 a b c haS hbS hcS hane.1 hane.2 hbne.1 hbne.2 hcne.1 hcne.2 hab hac hbc with ⟨hf5, ht11⟩
          have hfalse : isT11Fn (T.induced (fun k : Fin 5 => match k with | 0 => u | 1 => w | 2 => a | 3 => b | 4 => c) hf5).adj = false := by
            convert (simFlip_nonrainbow_32_impossible (T.adj u a) (T.adj u b) (T.adj a b) (T.adj w c)).1 using 2
            funext p q
            by_cases hpq : p = q
            · subst hpq; simp [Tournament.induced, T.irrefl]
            · have hbeq : (p == q) = false := beq_false_of_ne hpq
              simp only [Tournament.induced, hbeq, Bool.false_eq_true, ↓reduceIte]
              fin_cases p <;> fin_cases q <;> try exact absurd rfl hpq
              all_goals try dsimp only
              all_goals solve
              | rfl | exact hTuv_f | exact hTwu
              | exact hnot_T u a (Ne.symm hane.1) | exact hnot_T u b (Ne.symm hbne.1) | exact hnot_T a b hab | exact hnot_T w c (Ne.symm hcne.2)
              | (have h1 := hclean_q u c huS hcS (by rw [hqu, hc1]; decide) (hne_pair _ _ huS hcS (Or.inr hcne)); rw [hqu, hc1] at h1; rw [h1]; rfl)
              | (have h1 := hclean_q c u hcS huS (by rw [hqu, hc1]; decide) (hne_pair _ _ hcS huS (Or.inl hcne)); rw [hqu, hc1] at h1; rw [h1]; rfl)
              | (have h1 := hclean_q a w haS hwS (by rw [ha0, hqw]; decide) (hne_pair _ _ haS hwS (Or.inl hane)); rw [ha0, hqw] at h1; rw [h1]; rfl)
              | (have h1 := hclean_q w a hwS haS (by rw [ha0, hqw]; decide) (hne_pair _ _ hwS haS (Or.inr hane)); rw [ha0, hqw] at h1; rw [h1]; rfl)
              | (have h1 := hclean_q a c haS hcS (by rw [ha0, hc1]; decide) (hne_pair _ _ haS hcS (Or.inl hane)); rw [ha0, hc1] at h1; rw [h1]; rfl)
              | (have h1 := hclean_q c a hcS haS (by rw [ha0, hc1]; decide) (hne_pair _ _ hcS haS (Or.inl hcne)); rw [ha0, hc1] at h1; rw [h1]; rfl)
              | (have h1 := hclean_q b w hbS hwS (by rw [hb0, hqw]; decide) (hne_pair _ _ hbS hwS (Or.inl hbne)); rw [hb0, hqw] at h1; rw [h1]; rfl)
              | (have h1 := hclean_q w b hwS hbS (by rw [hb0, hqw]; decide) (hne_pair _ _ hwS hbS (Or.inr hbne)); rw [hb0, hqw] at h1; rw [h1]; rfl)
              | (have h1 := hclean_q b c hbS hcS (by rw [hb0, hc1]; decide) (hne_pair _ _ hbS hcS (Or.inl hbne)); rw [hb0, hc1] at h1; rw [h1]; rfl)
              | (have h1 := hclean_q c b hcS hbS (by rw [hb0, hc1]; decide) (hne_pair _ _ hcS hbS (Or.inl hcne)); rw [hb0, hc1] at h1; rw [h1]; rfl)
          rw [hfalse] at ht11; cases ht11
        · by_cases h12 : R0.card = 1 ∧ R1.card = 2
          · exfalso
            rcases Finset.card_eq_two.mp h12.2 with ⟨a, b, hab, hR1ab⟩
            rcases Finset.card_eq_one.mp h12.1 with ⟨c, hR0c⟩
            have ha1 := (Finset.mem_filter.mp (hR1ab.symm ▸ by simp : a ∈ R1)).2
            have hb1 := (Finset.mem_filter.mp (hR1ab.symm ▸ by simp : b ∈ R1)).2
            have hc0 := (Finset.mem_filter.mp (hR0c.symm ▸ by simp : c ∈ R0)).2
            have ha_er := (hmem_rem a).mp (Finset.mem_filter.mp (hR1ab.symm ▸ by simp : a ∈ R1)).1
            have hb_er := (hmem_rem b).mp (Finset.mem_filter.mp (hR1ab.symm ▸ by simp : b ∈ R1)).1
            have hc_er := (hmem_rem c).mp (Finset.mem_filter.mp (hR0c.symm ▸ by simp : c ∈ R0)).1
            have haS : a ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha_er)
            have hbS : b ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb_er)
            have hcS : c ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc_er)
            have hane : a ≠ u ∧ a ≠ w := ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase ha_er)).1, (Finset.mem_erase.mp ha_er).1⟩
            have hbne : b ≠ u ∧ b ≠ w := ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hb_er)).1, (Finset.mem_erase.mp hb_er).1⟩
            have hcne : c ≠ u ∧ c ≠ w := ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hc_er)).1, (Finset.mem_erase.mp hc_er).1⟩
            have hac : a ≠ c := fun h => by rw [h, hc0] at ha1; cases ha1
            have hbc : b ≠ c := fun h => by rw [h, hc0] at hb1; cases hb1
            rcases hmk_t11 a b c haS hbS hcS hane.1 hane.2 hbne.1 hbne.2 hcne.1 hcne.2 hab hac hbc with ⟨hf5, ht11⟩
            have hfalse : isT11Fn (T.induced (fun k : Fin 5 => match k with | 0 => u | 1 => w | 2 => a | 3 => b | 4 => c) hf5).adj = false := by
              convert (simFlip_nonrainbow_32_impossible (T.adj w a) (T.adj w b) (T.adj a b) (T.adj u c)).2 using 2
              funext p q
              by_cases hpq : p = q
              · subst hpq; simp [Tournament.induced, T.irrefl]
              · have hbeq : (p == q) = false := beq_false_of_ne hpq
                simp only [Tournament.induced, hbeq, Bool.false_eq_true, ↓reduceIte]
                fin_cases p <;> fin_cases q <;> try exact absurd rfl hpq
                all_goals try dsimp only
                all_goals solve
                | rfl | exact hTuv_f | exact hTwu
                | exact hnot_T w a (Ne.symm hane.2) | exact hnot_T w b (Ne.symm hbne.2) | exact hnot_T a b hab | exact hnot_T u c (Ne.symm hcne.1)
                | (have h1 := hclean_q u a huS haS (by rw [hqu, ha1]; decide) (hne_pair _ _ huS haS (Or.inr hane)); rw [hqu, ha1] at h1; rw [h1]; rfl)
                | (have h1 := hclean_q a u haS huS (by rw [hqu, ha1]; decide) (hne_pair _ _ haS huS (Or.inl hane)); rw [hqu, ha1] at h1; rw [h1]; rfl)
                | (have h1 := hclean_q u b huS hbS (by rw [hqu, hb1]; decide) (hne_pair _ _ huS hbS (Or.inr hbne)); rw [hqu, hb1] at h1; rw [h1]; rfl)
                | (have h1 := hclean_q b u hbS huS (by rw [hqu, hb1]; decide) (hne_pair _ _ hbS huS (Or.inl hbne)); rw [hqu, hb1] at h1; rw [h1]; rfl)
                | (have h1 := hclean_q c w hcS hwS (by rw [hc0, hqw]; decide) (hne_pair _ _ hcS hwS (Or.inl hcne)); rw [hc0, hqw] at h1; rw [h1]; rfl)
                | (have h1 := hclean_q w c hwS hcS (by rw [hc0, hqw]; decide) (hne_pair _ _ hwS hcS (Or.inr hcne)); rw [hc0, hqw] at h1; rw [h1]; rfl)
                | (have h1 := hclean_q c a hcS haS (by rw [hc0, ha1]; decide) (hne_pair _ _ hcS haS (Or.inl hcne)); rw [hc0, ha1] at h1; rw [h1]; rfl)
                | (have h1 := hclean_q a c haS hcS (by rw [hc0, ha1]; decide) (hne_pair _ _ haS hcS (Or.inl hane)); rw [hc0, ha1] at h1; rw [h1]; rfl)
                | (have h1 := hclean_q c b hcS hbS (by rw [hc0, hb1]; decide) (hne_pair _ _ hcS hbS (Or.inl hcne)); rw [hc0, hb1] at h1; rw [h1]; rfl)
                | (have h1 := hclean_q b c hbS hcS (by rw [hc0, hb1]; decide) (hne_pair _ _ hbS hcS (Or.inl hbne)); rw [hc0, hb1] at h1; rw [h1]; rfl)
            rw [hfalse] at ht11; cases ht11
          -- Case 4: `(2, 0)` -> `B_003 ∪ B_005` (via `simFlip_nonrainbow_311.1`)
          · by_cases h20 : R0.card = 2
            · have hRo1 : Ro.card = 1 := by omega
              rcases Finset.card_eq_two.mp h20 with ⟨a, b, hab, hR0ab⟩
              rcases Finset.card_eq_one.mp hRo1 with ⟨c, hRoc⟩
              have ha0 := (Finset.mem_filter.mp (hR0ab.symm ▸ by simp : a ∈ R0)).2
              have hb0 := (Finset.mem_filter.mp (hR0ab.symm ▸ by simp : b ∈ R0)).2
              have hco := (Finset.mem_filter.mp (hRoc.symm ▸ by simp : c ∈ Ro)).2
              have ha_er := (hmem_rem a).mp (Finset.mem_filter.mp (hR0ab.symm ▸ by simp : a ∈ R0)).1
              have hb_er := (hmem_rem b).mp (Finset.mem_filter.mp (hR0ab.symm ▸ by simp : b ∈ R0)).1
              have hc_er := (hmem_rem c).mp (Finset.mem_filter.mp (hRoc.symm ▸ by simp : c ∈ Ro)).1
              have haS : a ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha_er)
              have hbS : b ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb_er)
              have hcS : c ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc_er)
              have hane : a ≠ u ∧ a ≠ w := ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase ha_er)).1, (Finset.mem_erase.mp ha_er).1⟩
              have hbne : b ≠ u ∧ b ≠ w := ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hb_er)).1, (Finset.mem_erase.mp hb_er).1⟩
              have hcne : c ≠ u ∧ c ≠ w := ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hc_er)).1, (Finset.mem_erase.mp hc_er).1⟩
              have hac : a ≠ c := fun h => hco.1 (h ▸ ha0)
              have hbc : b ≠ c := fun h => hco.1 (h ▸ hb0)
              rcases hmk_t11 a b c haS hbS hcS hane.1 hane.2 hbne.1 hbne.2 hcne.1 hcne.2 hab hac hbc with ⟨hf5, ht11⟩
              let f := qPart c
              let f5 : Fin 5 → Fin n | 0 => u | 1 => w | 2 => a | 3 => b | 4 => c
              have hf5S : ∀ k, f5 k ∈ S := fun k => by fin_cases k <;> assumption
              rcases (simFlip_nonrainbow_311 f (T.adj u a) (T.adj u b) (T.adj a b) hco.1 hco.2).1 (by
                convert ht11 using 2; symm
                funext p q
                have hcl_pq := hclean_f5 f5 rfl rfl hf5S hf5 p q
                fin_cases p <;> fin_cases q <;> dsimp only <;> simp only [Tournament.induced, T.irrefl, beq_self_eq_true, ↓reduceIte, Fin.reduceBEq, Bool.false_eq_true]
                all_goals solve
                  | rfl | exact hTuv_f | exact hTwu
                  | exact hnot_T u a (Ne.symm hane.1) | exact hnot_T u b (Ne.symm hbne.1) | exact hnot_T a b hab
                  | (simpa [f5, hqu, hqw, ha0, hb0] using hcl_pq (by simp [f5, hqu, hqw, ha0, hb0, hco.1, hco.2, Ne.symm hco.1, Ne.symm hco.2]) (by decide) (by decide))) with ⟨hf35, hne_ab⟩
              have hSabc : mkS3 a b c = S := by
                apply Finset.eq_of_subset_of_card_le
                · intro t ht; simp [mkS3] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption
                · rw [hScard]; simp [mkS3, huv, Ne.symm hane.1, Ne.symm hbne.1, Ne.symm hcne.1, Ne.symm hane.2, Ne.symm hbne.2, Ne.symm hcne.2, hab, hac, hbc]
              have hSbac : mkS3 b a c = S := by
                rw [← hSabc]; ext t; simp only [mkS3, Finset.mem_insert, Finset.mem_singleton]
                exact ⟨by rintro (rfl|rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl|rfl) <;> simp⟩
              have hfa : a ∈ (partFiber qPart 0).erase u := Finset.mem_erase.mpr ⟨hane.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0⟩⟩
              have hfb : b ∈ (partFiber qPart 0).erase u := Finset.mem_erase.mpr ⟨hbne.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb0⟩⟩
              have hpair_mem : (a, b) ∈ A0out ×ˢ A0in ∨ (b, a) ∈ A0out ×ˢ A0in := by
                cases hua : T.adj u a <;> cases hub : T.adj u b <;> simp [hua, hub] at hne_ab
                · exact Or.inr (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hfb, hub⟩, Finset.mem_filter.mpr ⟨hfa, T.adj_of_ne_false (Ne.symm hane.1) hua⟩⟩)
                · exact Or.inl (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hfa, hua⟩, Finset.mem_filter.mpr ⟨hfb, T.adj_of_ne_false (Ne.symm hbne.1) hub⟩⟩)
              rcases hf35 with hf3 | hf5_
              · have hmem : S ∈ B_003 := by
                  rcases hpair_mem with h1 | h2
                  · exact Finset.mem_image.mpr ⟨((a, b), c), Finset.mem_product.mpr ⟨h1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf3⟩⟩, hSabc⟩
                  · exact Finset.mem_image.mpr ⟨((b, a), c), Finset.mem_product.mpr ⟨h2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf3⟩⟩, hSbac⟩
                exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hmem)))))
              · have hmem : S ∈ B_005 := by
                  rcases hpair_mem with h1 | h2
                  · exact Finset.mem_image.mpr ⟨((a, b), c), Finset.mem_product.mpr ⟨h1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf5_⟩⟩, hSabc⟩
                  · exact Finset.mem_image.mpr ⟨((b, a), c), Finset.mem_product.mpr ⟨h2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf5_⟩⟩, hSbac⟩
                exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hmem))))
            -- Case 5: `(0, 2)` -> `B_113 ∪ B_115` (via `simFlip_nonrainbow_311.2`)
            · by_cases h02 : R1.card = 2
              · have hRo1 : Ro.card = 1 := by omega
                rcases Finset.card_eq_two.mp h02 with ⟨a, b, hab, hR1ab⟩
                rcases Finset.card_eq_one.mp hRo1 with ⟨c, hRoc⟩
                have ha1 := (Finset.mem_filter.mp (hR1ab.symm ▸ by simp : a ∈ R1)).2
                have hb1 := (Finset.mem_filter.mp (hR1ab.symm ▸ by simp : b ∈ R1)).2
                have hco := (Finset.mem_filter.mp (hRoc.symm ▸ by simp : c ∈ Ro)).2
                have ha_er := (hmem_rem a).mp (Finset.mem_filter.mp (hR1ab.symm ▸ by simp : a ∈ R1)).1
                have hb_er := (hmem_rem b).mp (Finset.mem_filter.mp (hR1ab.symm ▸ by simp : b ∈ R1)).1
                have hc_er := (hmem_rem c).mp (Finset.mem_filter.mp (hRoc.symm ▸ by simp : c ∈ Ro)).1
                have haS : a ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha_er)
                have hbS : b ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb_er)
                have hcS : c ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc_er)
                have hane : a ≠ u ∧ a ≠ w := ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase ha_er)).1, (Finset.mem_erase.mp ha_er).1⟩
                have hbne : b ≠ u ∧ b ≠ w := ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hb_er)).1, (Finset.mem_erase.mp hb_er).1⟩
                have hcne : c ≠ u ∧ c ≠ w := ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hc_er)).1, (Finset.mem_erase.mp hc_er).1⟩
                have hac : a ≠ c := fun h => hco.2 (h ▸ ha1)
                have hbc : b ≠ c := fun h => hco.2 (h ▸ hb1)
                rcases hmk_t11 a b c haS hbS hcS hane.1 hane.2 hbne.1 hbne.2 hcne.1 hcne.2 hab hac hbc with ⟨hf5, ht11⟩
                let f := qPart c
                let f5 : Fin 5 → Fin n | 0 => u | 1 => w | 2 => a | 3 => b | 4 => c
                have hf5S : ∀ k, f5 k ∈ S := fun k => by fin_cases k <;> assumption
                rcases (simFlip_nonrainbow_311 f (T.adj w a) (T.adj w b) (T.adj a b) hco.1 hco.2).2 (by
                  convert ht11 using 2; symm
                  funext p q
                  have hcl_pq := hclean_f5 f5 rfl rfl hf5S hf5 p q
                  fin_cases p <;> fin_cases q <;> dsimp only <;> simp only [Tournament.induced, T.irrefl, beq_self_eq_true, ↓reduceIte, Fin.reduceBEq, Bool.false_eq_true]
                  all_goals solve
                    | rfl | exact hTuv_f | exact hTwu
                    | exact hnot_T w a (Ne.symm hane.2) | exact hnot_T w b (Ne.symm hbne.2) | exact hnot_T a b hab
                    | (simpa [f5, hqu, hqw, ha1, hb1] using hcl_pq (by simp [f5, hqu, hqw, ha1, hb1, hco.1, hco.2, Ne.symm hco.1, Ne.symm hco.2]) (by decide) (by decide))) with ⟨hf35, hne_ab⟩
                have hSabc : mkS3 a b c = S := by
                  apply Finset.eq_of_subset_of_card_le
                  · intro t ht; simp [mkS3] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption
                  · rw [hScard]; simp [mkS3, huv, Ne.symm hane.1, Ne.symm hbne.1, Ne.symm hcne.1, Ne.symm hane.2, Ne.symm hbne.2, Ne.symm hcne.2, hab, hac, hbc]
                have hSbac : mkS3 b a c = S := by
                  rw [← hSabc]; ext t; simp only [mkS3, Finset.mem_insert, Finset.mem_singleton]
                  exact ⟨by rintro (rfl|rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl|rfl) <;> simp⟩
                have hfa : a ∈ (partFiber qPart 1).erase w := Finset.mem_erase.mpr ⟨hane.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1⟩⟩
                have hfb : b ∈ (partFiber qPart 1).erase w := Finset.mem_erase.mpr ⟨hbne.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb1⟩⟩
                have hpair_mem : (a, b) ∈ A1out ×ˢ A1in ∨ (b, a) ∈ A1out ×ˢ A1in := by
                  cases hwa : T.adj w a <;> cases hwb : T.adj w b <;> simp [hwa, hwb] at hne_ab
                  · exact Or.inr (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hfb, hwb⟩, Finset.mem_filter.mpr ⟨hfa, T.adj_of_ne_false (Ne.symm hane.2) hwa⟩⟩)
                  · exact Or.inl (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hfa, hwa⟩, Finset.mem_filter.mpr ⟨hfb, T.adj_of_ne_false (Ne.symm hbne.2) hwb⟩⟩)
                rcases hf35 with hf3 | hf5_
                · have hmem : S ∈ B_113 := by
                    rcases hpair_mem with h1 | h2
                    · exact Finset.mem_image.mpr ⟨((a, b), c), Finset.mem_product.mpr ⟨h1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf3⟩⟩, hSabc⟩
                    · exact Finset.mem_image.mpr ⟨((b, a), c), Finset.mem_product.mpr ⟨h2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf3⟩⟩, hSbac⟩
                  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hmem)))
                · have hmem : S ∈ B_115 := by
                    rcases hpair_mem with h1 | h2
                    · exact Finset.mem_image.mpr ⟨((a, b), c), Finset.mem_product.mpr ⟨h1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf5_⟩⟩, hSabc⟩
                    · exact Finset.mem_image.mpr ⟨((b, a), c), Finset.mem_product.mpr ⟨h2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf5_⟩⟩, hSbac⟩
                  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hmem))
              -- Case 6: `(1, 1)` -> `B_013 ∪ B_015` (via `simFlip_nonrainbow_221`)
              · by_cases h11 : R0.card = 1 ∧ R1.card = 1
                · have hRo1 : Ro.card = 1 := by omega
                  rcases Finset.card_eq_one.mp h11.1 with ⟨a, hR0a⟩
                  rcases Finset.card_eq_one.mp h11.2 with ⟨b, hR1b⟩
                  rcases Finset.card_eq_one.mp hRo1 with ⟨c, hRoc⟩
                  have ha0 := (Finset.mem_filter.mp (hR0a.symm ▸ by simp : a ∈ R0)).2
                  have hb1 := (Finset.mem_filter.mp (hR1b.symm ▸ by simp : b ∈ R1)).2
                  have hco := (Finset.mem_filter.mp (hRoc.symm ▸ by simp : c ∈ Ro)).2
                  have ha_er := (hmem_rem a).mp (Finset.mem_filter.mp (hR0a.symm ▸ by simp : a ∈ R0)).1
                  have hb_er := (hmem_rem b).mp (Finset.mem_filter.mp (hR1b.symm ▸ by simp : b ∈ R1)).1
                  have hc_er := (hmem_rem c).mp (Finset.mem_filter.mp (hRoc.symm ▸ by simp : c ∈ Ro)).1
                  have haS : a ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha_er)
                  have hbS : b ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb_er)
                  have hcS : c ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc_er)
                  have hane : a ≠ u ∧ a ≠ w := ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase ha_er)).1, (Finset.mem_erase.mp ha_er).1⟩
                  have hbne : b ≠ u ∧ b ≠ w := ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hb_er)).1, (Finset.mem_erase.mp hb_er).1⟩
                  have hcne : c ≠ u ∧ c ≠ w := ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hc_er)).1, (Finset.mem_erase.mp hc_er).1⟩
                  have hab : a ≠ b := fun h => by rw [h, hb1] at ha0; cases ha0
                  have hac : a ≠ c := fun h => hco.1 (h ▸ ha0)
                  have hbc : b ≠ c := fun h => hco.2 (h ▸ hb1)
                  rcases hmk_t11 a b c haS hbS hcS hane.1 hane.2 hbne.1 hbne.2 hcne.1 hcne.2 hab hac hbc with ⟨hf5, ht11⟩
                  let f := qPart c
                  let f5 : Fin 5 → Fin n | 0 => u | 1 => w | 2 => a | 3 => b | 4 => c
                  have hf5S : ∀ k, f5 k ∈ S := fun k => by fin_cases k <;> assumption
                  rcases simFlip_nonrainbow_221 f (T.adj u a) (T.adj w b) hco.1 hco.2 (by
                    convert ht11 using 2; symm
                    funext p q
                    have hcl_pq := hclean_f5 f5 rfl rfl hf5S hf5 p q
                    fin_cases p <;> fin_cases q <;> dsimp only <;> simp only [Tournament.induced, T.irrefl, beq_self_eq_true, ↓reduceIte, Fin.reduceBEq, Bool.false_eq_true]
                    all_goals solve
                      | rfl | exact hTuv_f | exact hTwu
                      | exact hnot_T u a (Ne.symm hane.1) | exact hnot_T w b (Ne.symm hbne.2)
                      | (simpa [f5, hqu, hqw, ha0, hb1] using hcl_pq (by simp [f5, hqu, hqw, ha0, hb1, hco.1, hco.2, Ne.symm hco.1, Ne.symm hco.2]) (by decide) (by decide))) with ⟨hf35, heq_ab⟩
                  have hSabc : mkS3 a b c = S := by
                    apply Finset.eq_of_subset_of_card_le
                    · intro t ht; simp [mkS3] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption
                    · rw [hScard]; simp [mkS3, huv, Ne.symm hane.1, Ne.symm hbne.1, Ne.symm hcne.1, Ne.symm hane.2, Ne.symm hbne.2, Ne.symm hcne.2, hab, hac, hbc]
                  have hfa : a ∈ (partFiber qPart 0).erase u := Finset.mem_erase.mpr ⟨hane.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0⟩⟩
                  have hfb : b ∈ (partFiber qPart 1).erase w := Finset.mem_erase.mpr ⟨hbne.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb1⟩⟩
                  have hab_mem : (a, b) ∈ (A0out ×ˢ A1out) ∪ (A0in ×ˢ A1in) := by
                    cases hua : T.adj u a <;> cases hwb : T.adj w b <;> simp [hua, hwb] at heq_ab
                    · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hfa, T.adj_of_ne_false (Ne.symm hane.1) hua⟩,
                        Finset.mem_filter.mpr ⟨hfb, T.adj_of_ne_false (Ne.symm hbne.2) hwb⟩⟩)
                    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hfa, hua⟩, Finset.mem_filter.mpr ⟨hfb, hwb⟩⟩)
                  rcases hf35 with hf3 | hf5_
                  · have hmem : S ∈ B_013 := Finset.mem_image.mpr ⟨((a, b), c), Finset.mem_product.mpr ⟨hab_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf3⟩⟩, hSabc⟩
                    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hmem)))))))
                  · have hmem : S ∈ B_015 := Finset.mem_image.mpr ⟨((a, b), c), Finset.mem_product.mpr ⟨hab_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf5_⟩⟩, hSabc⟩
                    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hmem))))))
                -- Case 7: `(1, 0)` -> `B_023 ∪ B_046 ∪ B_045` (via `simFlip_nonrainbow_2111.1`)
                · by_cases h10 : R0.card = 1
                  · have hRo2 : Ro.card = 2 := by omega
                    rcases Finset.card_eq_one.mp h10 with ⟨a, hR0a⟩
                    rcases Finset.card_eq_two.mp hRo2 with ⟨b, c, hbc, hRobc⟩
                    have ha0 := (Finset.mem_filter.mp (hR0a.symm ▸ by simp : a ∈ R0)).2
                    have hbo := (Finset.mem_filter.mp (hRobc.symm ▸ by simp : b ∈ Ro)).2
                    have hco := (Finset.mem_filter.mp (hRobc.symm ▸ by simp : c ∈ Ro)).2
                    have ha_er := (hmem_rem a).mp (Finset.mem_filter.mp (hR0a.symm ▸ by simp : a ∈ R0)).1
                    have hb_er := (hmem_rem b).mp (Finset.mem_filter.mp (hRobc.symm ▸ by simp : b ∈ Ro)).1
                    have hc_er := (hmem_rem c).mp (Finset.mem_filter.mp (hRobc.symm ▸ by simp : c ∈ Ro)).1
                    have haS : a ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha_er)
                    have hbS : b ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb_er)
                    have hcS : c ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc_er)
                    have hane : a ≠ u ∧ a ≠ w := ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase ha_er)).1, (Finset.mem_erase.mp ha_er).1⟩
                    have hbne : b ≠ u ∧ b ≠ w := ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hb_er)).1, (Finset.mem_erase.mp hb_er).1⟩
                    have hcne : c ≠ u ∧ c ≠ w := ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hc_er)).1, (Finset.mem_erase.mp hc_er).1⟩
                    have hab : a ≠ b := fun h => hbo.1 (h ▸ ha0)
                    have hac : a ≠ c := fun h => hco.1 (h ▸ ha0)
                    have hEq3 : ({b, c, a} : Finset (Fin n)) = {x, y, z} := by
                      apply Finset.eq_of_subset_of_card_le
                      · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                        rcases ht with ht | ht | ht <;> rw [ht]
                        · exact (Finset.mem_filter.mp (hRobc.symm ▸ by simp : b ∈ Ro)).1
                        · exact (Finset.mem_filter.mp (hRobc.symm ▸ by simp : c ∈ Ro)).1
                        · exact (Finset.mem_filter.mp (hR0a.symm ▸ by simp : a ∈ R0)).1
                      · simp [hxy, hxz, hyz, hbc, Ne.symm hab, Ne.symm hac]
                    have hqbc : qPart b ≠ qPart c := fun h => hno_rep_out b c a hEq3 hbc (Ne.symm hab) (Ne.symm hac) h hbo.1 hbo.2
                    rcases hmk_t11 a b c haS hbS hcS hane.1 hane.2 hbne.1 hbne.2 hcne.1 hcne.2 hab hac hbc with ⟨hf5, ht11⟩
                    let d := qPart b; let f := qPart c
                    let f5 : Fin 5 → Fin n | 0 => u | 1 => w | 2 => a | 3 => b | 4 => c
                    have hf5S : ∀ k, f5 k ∈ S := fun k => by fin_cases k <;> assumption
                    have hres := (simFlip_nonrainbow_2111 0 d f (T.adj u a) hbo.1 hbo.2 hco.1 hco.2 hqbc).1 (by
                      convert ht11 using 2; symm
                      funext p q
                      have hcl_pq := hclean_f5 f5 rfl rfl hf5S hf5 p q
                      fin_cases p <;> fin_cases q <;> dsimp only <;> simp only [Tournament.induced, T.irrefl, beq_self_eq_true, ↓reduceIte, Fin.reduceBEq, Bool.false_eq_true]
                      all_goals solve
                        | rfl | exact hTuv_f | exact hTwu | exact hnot_T u a (Ne.symm hane.1)
                        | (simpa [f5, hqu, hqw, ha0] using hcl_pq (by simp [f5, hqu, hqw, ha0, hbo.1, hbo.2, hco.1, hco.2, Ne.symm hbo.1, Ne.symm hbo.2, Ne.symm hco.1, Ne.symm hco.2, hqbc, Ne.symm hqbc]) (by decide) (by decide)))
                    have hSabc : mkS3 a b c = S := by
                      apply Finset.eq_of_subset_of_card_le
                      · intro t ht; simp [mkS3] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption
                      · rw [hScard]; simp [mkS3, huv, Ne.symm hane.1, Ne.symm hbne.1, Ne.symm hcne.1, Ne.symm hane.2, Ne.symm hbne.2, Ne.symm hcne.2, hab, hac, hbc]
                    have hSacb : mkS3 a c b = S := by
                      rw [← hSabc]; ext t; simp only [mkS3, Finset.mem_insert, Finset.mem_singleton]
                      exact ⟨by rintro (rfl|rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl|rfl) <;> simp⟩
                    have hfa : a ∈ (partFiber qPart 0).erase u := Finset.mem_erase.mpr ⟨hane.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0⟩⟩
                    rcases hres with ⟨(⟨hd2, hf3⟩ | ⟨hd3, hf2⟩ | ⟨hd4, hf6⟩ | ⟨hd6, hf4⟩), hua⟩ | ⟨(⟨hd4, hf5_⟩ | ⟨hd5, hf4⟩), hua⟩
                    · have hm : S ∈ B_023 := Finset.mem_image.mpr ⟨((a, b), c), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hfa, hua⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd2⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf3⟩⟩, hSabc⟩
                      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hm))))))))))))
                    · have hm : S ∈ B_023 := Finset.mem_image.mpr ⟨((a, c), b), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hfa, hua⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf2⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd3⟩⟩, hSacb⟩
                      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hm))))))))))))
                    · have hm : S ∈ B_046 := Finset.mem_image.mpr ⟨((a, b), c), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hfa, hua⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd4⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf6⟩⟩, hSabc⟩
                      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hm))))))))))))
                    · have hm : S ∈ B_046 := Finset.mem_image.mpr ⟨((a, c), b), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hfa, hua⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf4⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd6⟩⟩, hSacb⟩
                      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hm))))))))))))
                    · have hm : S ∈ B_045 := Finset.mem_image.mpr ⟨((a, b), c), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hfa, T.adj_of_ne_false (Ne.symm hane.1) hua⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd4⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf5_⟩⟩, hSabc⟩
                      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hm)))))))))))
                    · have hm : S ∈ B_045 := Finset.mem_image.mpr ⟨((a, c), b), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hfa, T.adj_of_ne_false (Ne.symm hane.1) hua⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf4⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd5⟩⟩, hSacb⟩
                      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hm)))))))))))
                  -- Case 8: `(0, 1)` -> `B_134 ∪ B_124 ∪ B_156` (via `simFlip_nonrainbow_2111.2`)
                  · have h01 : R1.card = 1 := by omega
                    have hRo2 : Ro.card = 2 := by omega
                    rcases Finset.card_eq_one.mp h01 with ⟨a, hR1a⟩
                    rcases Finset.card_eq_two.mp hRo2 with ⟨b, c, hbc, hRobc⟩
                    have ha1 := (Finset.mem_filter.mp (hR1a.symm ▸ by simp : a ∈ R1)).2
                    have hbo := (Finset.mem_filter.mp (hRobc.symm ▸ by simp : b ∈ Ro)).2
                    have hco := (Finset.mem_filter.mp (hRobc.symm ▸ by simp : c ∈ Ro)).2
                    have ha_er := (hmem_rem a).mp (Finset.mem_filter.mp (hR1a.symm ▸ by simp : a ∈ R1)).1
                    have hb_er := (hmem_rem b).mp (Finset.mem_filter.mp (hRobc.symm ▸ by simp : b ∈ Ro)).1
                    have hc_er := (hmem_rem c).mp (Finset.mem_filter.mp (hRobc.symm ▸ by simp : c ∈ Ro)).1
                    have haS : a ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha_er)
                    have hbS : b ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb_er)
                    have hcS : c ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc_er)
                    have hane : a ≠ u ∧ a ≠ w := ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase ha_er)).1, (Finset.mem_erase.mp ha_er).1⟩
                    have hbne : b ≠ u ∧ b ≠ w := ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hb_er)).1, (Finset.mem_erase.mp hb_er).1⟩
                    have hcne : c ≠ u ∧ c ≠ w := ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hc_er)).1, (Finset.mem_erase.mp hc_er).1⟩
                    have hab : a ≠ b := fun h => hbo.2 (h ▸ ha1)
                    have hac : a ≠ c := fun h => hco.2 (h ▸ ha1)
                    have hEq3 : ({b, c, a} : Finset (Fin n)) = {x, y, z} := by
                      apply Finset.eq_of_subset_of_card_le
                      · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                        rcases ht with ht | ht | ht <;> rw [ht]
                        · exact (Finset.mem_filter.mp (hRobc.symm ▸ by simp : b ∈ Ro)).1
                        · exact (Finset.mem_filter.mp (hRobc.symm ▸ by simp : c ∈ Ro)).1
                        · exact (Finset.mem_filter.mp (hR1a.symm ▸ by simp : a ∈ R1)).1
                      · simp [hxy, hxz, hyz, hbc, Ne.symm hab, Ne.symm hac]
                    have hqbc : qPart b ≠ qPart c := fun h => hno_rep_out b c a hEq3 hbc (Ne.symm hab) (Ne.symm hac) h hbo.1 hbo.2
                    rcases hmk_t11 a b c haS hbS hcS hane.1 hane.2 hbne.1 hbne.2 hcne.1 hcne.2 hab hac hbc with ⟨hf5, ht11⟩
                    let d := qPart b; let f := qPart c
                    let f5 : Fin 5 → Fin n | 0 => u | 1 => w | 2 => a | 3 => b | 4 => c
                    have hf5S : ∀ k, f5 k ∈ S := fun k => by fin_cases k <;> assumption
                    have hres := (simFlip_nonrainbow_2111 1 d f (T.adj w a) hbo.1 hbo.2 hco.1 hco.2 hqbc).2 (by
                      convert ht11 using 2; symm
                      funext p q
                      have hcl_pq := hclean_f5 f5 rfl rfl hf5S hf5 p q
                      fin_cases p <;> fin_cases q <;> dsimp only <;> simp only [Tournament.induced, T.irrefl, beq_self_eq_true, ↓reduceIte, Fin.reduceBEq, Bool.false_eq_true]
                      all_goals solve
                        | rfl | exact hTuv_f | exact hTwu | exact hnot_T w a (Ne.symm hane.2)
                        | (simpa [f5, hqu, hqw, ha1] using hcl_pq (by simp [f5, hqu, hqw, ha1, hbo.1, hbo.2, hco.1, hco.2, Ne.symm hbo.1, Ne.symm hbo.2, Ne.symm hco.1, Ne.symm hco.2, hqbc, Ne.symm hqbc]) (by decide) (by decide)))
                    have hSabc : mkS3 a b c = S := by
                      apply Finset.eq_of_subset_of_card_le
                      · intro t ht; simp [mkS3] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption
                      · rw [hScard]; simp [mkS3, huv, Ne.symm hane.1, Ne.symm hbne.1, Ne.symm hcne.1, Ne.symm hane.2, Ne.symm hbne.2, Ne.symm hcne.2, hab, hac, hbc]
                    have hSacb : mkS3 a c b = S := by
                      rw [← hSabc]; ext t; simp only [mkS3, Finset.mem_insert, Finset.mem_singleton]
                      exact ⟨by rintro (rfl|rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl|rfl) <;> simp⟩
                    have hfa : a ∈ (partFiber qPart 1).erase w := Finset.mem_erase.mpr ⟨hane.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1⟩⟩
                    rcases hres with ⟨(⟨hd3, hf4⟩ | ⟨hd4, hf3⟩), hwa⟩ | ⟨(⟨hd2, hf4⟩ | ⟨hd4, hf2⟩ | ⟨hd5, hf6⟩ | ⟨hd6, hf5_⟩), hwa⟩
                    · have hm : S ∈ B_134 := Finset.mem_image.mpr ⟨((a, b), c), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hfa, hwa⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd3⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf4⟩⟩, hSabc⟩
                      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hm))))))))))
                    · have hm : S ∈ B_134 := Finset.mem_image.mpr ⟨((a, c), b), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hfa, hwa⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf3⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd4⟩⟩, hSacb⟩
                      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hm))))))))))
                    · have hm : S ∈ B_124 := Finset.mem_image.mpr ⟨((a, b), c), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hfa, T.adj_of_ne_false (Ne.symm hane.2) hwa⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd2⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf4⟩⟩, hSabc⟩
                      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hm)))))))))
                    · have hm : S ∈ B_124 := Finset.mem_image.mpr ⟨((a, c), b), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hfa, T.adj_of_ne_false (Ne.symm hane.2) hwa⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf2⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd4⟩⟩, hSacb⟩
                      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hm)))))))))
                    · have hm : S ∈ B_156 := Finset.mem_image.mpr ⟨((a, b), c), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hfa, T.adj_of_ne_false (Ne.symm hane.2) hwa⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd5⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf6⟩⟩, hSabc⟩
                      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hm))))))))
                    · have hm : S ∈ B_156 := Finset.mem_image.mpr ⟨((a, c), b), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hfa, T.adj_of_ne_false (Ne.symm hane.2) hwa⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf5_⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd6⟩⟩, hSacb⟩
                      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hm))))))))
  -- Sum the cardinalities of the 14 boxes!
  have hNR_le : 6 * (NR1E.card : ℝ) ≤ (n : ℝ) ^ 3 * (
      6 * p0 * W 0 * (W 2 * W 3 + W 4 * W 6)
      + 6 * (1 - p0) * W 0 * W 4 * W 5
      + 6 * p1 * W 1 * W 3 * W 4
      + 6 * (1 - p1) * W 1 * (W 2 * W 4 + W 5 * W 6)
      + 6 * (p0 * p1 + (1 - p0) * (1 - p1)) * W 0 * W 1 * (W 3 + W 5)
      + 6 * p0 * (1 - p0) * W 0 ^ 2 * (W 3 + W 5)
      + 6 * p1 * (1 - p1) * W 1 ^ 2 * (W 3 + W 5)
      + 3 * p0 ^ 2 * (1 - p0) * W 0 ^ 3
      + 3 * p1 * (1 - p1) ^ 2 * W 1 ^ 3) := by
    have hcard_un : NR1E.card ≤ B_023.card + B_046.card + B_045.card + B_134.card + B_124.card + B_156.card +
        B_013.card + B_015.card + B_003.card + B_005.card + B_113.card + B_115.card + B_000.card + B_111.card := by
      have h1 := Finset.card_le_card hNR_cov
      have u1 := Finset.card_union_le (B_023 ∪ B_046 ∪ B_045 ∪ B_134 ∪ B_124 ∪ B_156 ∪ B_013 ∪ B_015 ∪ B_003 ∪ B_005 ∪ B_113 ∪ B_115 ∪ B_000) B_111
      have u2 := Finset.card_union_le (B_023 ∪ B_046 ∪ B_045 ∪ B_134 ∪ B_124 ∪ B_156 ∪ B_013 ∪ B_015 ∪ B_003 ∪ B_005 ∪ B_113 ∪ B_115) B_000
      have u3 := Finset.card_union_le (B_023 ∪ B_046 ∪ B_045 ∪ B_134 ∪ B_124 ∪ B_156 ∪ B_013 ∪ B_015 ∪ B_003 ∪ B_005 ∪ B_113) B_115
      have u4 := Finset.card_union_le (B_023 ∪ B_046 ∪ B_045 ∪ B_134 ∪ B_124 ∪ B_156 ∪ B_013 ∪ B_015 ∪ B_003 ∪ B_005) B_113
      have u5 := Finset.card_union_le (B_023 ∪ B_046 ∪ B_045 ∪ B_134 ∪ B_124 ∪ B_156 ∪ B_013 ∪ B_015 ∪ B_003) B_005
      have u6 := Finset.card_union_le (B_023 ∪ B_046 ∪ B_045 ∪ B_134 ∪ B_124 ∪ B_156 ∪ B_013 ∪ B_015) B_003
      have u7 := Finset.card_union_le (B_023 ∪ B_046 ∪ B_045 ∪ B_134 ∪ B_124 ∪ B_156 ∪ B_013) B_015
      have u8 := Finset.card_union_le (B_023 ∪ B_046 ∪ B_045 ∪ B_134 ∪ B_124 ∪ B_156) B_013
      have u9 := Finset.card_union_le (B_023 ∪ B_046 ∪ B_045 ∪ B_134 ∪ B_124) B_156
      have u10 := Finset.card_union_le (B_023 ∪ B_046 ∪ B_045 ∪ B_134) B_124
      have u11 := Finset.card_union_le (B_023 ∪ B_046 ∪ B_045) B_134
      have u12 := Finset.card_union_le (B_023 ∪ B_046) B_045
      have u13 := Finset.card_union_le B_023 B_046
      omega
    have hWnn : ∀ r : Fin 7, 0 ≤ (n : ℝ) * W r := fun r => by rw [← hW_card r]; exact Nat.cast_nonneg _
    have hch2 : ∀ m : ℕ, (Nat.choose m 2 : ℝ) ≤ (m : ℝ) ^ 2 / 2 := fun m => by
      have h := Nat.descFactorial_eq_factorial_mul_choose m 2
      have h2 : 2 * Nat.choose m 2 ≤ m ^ 2 := by simpa [Nat.factorial] using h.symm.trans_le (Nat.descFactorial_le_pow m 2)
      have h2R : 2 * (Nat.choose m 2 : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast h2
      linarith
    have hb_023 : (B_023.card : ℝ) ≤ (n : ℝ) ^ 3 * (p0 * W 0 * W 2 * W 3) := by
      have h1 : (B_023.card : ℝ) ≤ (A0out.card : ℝ) * ((F 2).card : ℝ) * ((F 3).card : ℝ) := by
        exact_mod_cast le_trans Finset.card_image_le (by simp [Finset.card_product])
      rw [hA0out_eq, hW_card 2, hW_card 3] at h1; linarith
    have hb_046 : (B_046.card : ℝ) ≤ (n : ℝ) ^ 3 * (p0 * W 0 * W 4 * W 6) := by
      have h1 : (B_046.card : ℝ) ≤ (A0out.card : ℝ) * ((F 4).card : ℝ) * ((F 6).card : ℝ) := by
        exact_mod_cast le_trans Finset.card_image_le (by simp [Finset.card_product])
      rw [hA0out_eq, hW_card 4, hW_card 6] at h1; linarith
    have hb_045 : (B_045.card : ℝ) ≤ (n : ℝ) ^ 3 * ((1 - p0) * W 0 * W 4 * W 5) := by
      have h1 : (B_045.card : ℝ) ≤ (A0in.card : ℝ) * ((F 4).card : ℝ) * ((F 5).card : ℝ) := by
        exact_mod_cast le_trans Finset.card_image_le (by simp [Finset.card_product])
      rw [hW_card 4, hW_card 5] at h1
      calc (B_045.card : ℝ) ≤ (A0in.card : ℝ) * ((n : ℝ) * W 4 * ((n : ℝ) * W 5)) := by linarith
        _ ≤ ((n : ℝ) * W 0 * (1 - p0)) * ((n : ℝ) * W 4 * ((n : ℝ) * W 5)) :=
              mul_le_mul_of_nonneg_right hA0in_le (mul_nonneg (hWnn 4) (hWnn 5))
        _ = (n : ℝ) ^ 3 * ((1 - p0) * W 0 * W 4 * W 5) := by ring
    have hb_134 : (B_134.card : ℝ) ≤ (n : ℝ) ^ 3 * (p1 * W 1 * W 3 * W 4) := by
      have h1 : (B_134.card : ℝ) ≤ (A1out.card : ℝ) * ((F 3).card : ℝ) * ((F 4).card : ℝ) := by
        exact_mod_cast le_trans Finset.card_image_le (by simp [Finset.card_product])
      rw [hA1out_eq, hW_card 3, hW_card 4] at h1; linarith
    have hb_124 : (B_124.card : ℝ) ≤ (n : ℝ) ^ 3 * ((1 - p1) * W 1 * W 2 * W 4) := by
      have h1 : (B_124.card : ℝ) ≤ (A1in.card : ℝ) * ((F 2).card : ℝ) * ((F 4).card : ℝ) := by
        exact_mod_cast le_trans Finset.card_image_le (by simp [Finset.card_product])
      rw [hW_card 2, hW_card 4] at h1
      calc (B_124.card : ℝ) ≤ (A1in.card : ℝ) * ((n : ℝ) * W 2 * ((n : ℝ) * W 4)) := by linarith
        _ ≤ ((n : ℝ) * W 1 * (1 - p1)) * ((n : ℝ) * W 2 * ((n : ℝ) * W 4)) :=
              mul_le_mul_of_nonneg_right hA1in_le (mul_nonneg (hWnn 2) (hWnn 4))
        _ = (n : ℝ) ^ 3 * ((1 - p1) * W 1 * W 2 * W 4) := by ring
    have hb_156 : (B_156.card : ℝ) ≤ (n : ℝ) ^ 3 * ((1 - p1) * W 1 * W 5 * W 6) := by
      have h1 : (B_156.card : ℝ) ≤ (A1in.card : ℝ) * ((F 5).card : ℝ) * ((F 6).card : ℝ) := by
        exact_mod_cast le_trans Finset.card_image_le (by simp [Finset.card_product])
      rw [hW_card 5, hW_card 6] at h1
      calc (B_156.card : ℝ) ≤ (A1in.card : ℝ) * ((n : ℝ) * W 5 * ((n : ℝ) * W 6)) := by linarith
        _ ≤ ((n : ℝ) * W 1 * (1 - p1)) * ((n : ℝ) * W 5 * ((n : ℝ) * W 6)) :=
              mul_le_mul_of_nonneg_right hA1in_le (mul_nonneg (hWnn 5) (hWnn 6))
        _ = (n : ℝ) ^ 3 * ((1 - p1) * W 1 * W 5 * W 6) := by ring
    have hb_01 : ∀ r : Fin 7, ((((A0out ×ˢ A1out) ∪ (A0in ×ˢ A1in)) ×ˢ F r).image fun t => mkS3 t.1.1 t.1.2 t.2).card ≤
        (A0out.card * A1out.card + A0in.card * A1in.card) * (F r).card := fun r =>
      le_trans Finset.card_image_le (by
        rw [Finset.card_product]
        exact Nat.mul_le_mul_right _ (le_trans (Finset.card_union_le _ _) (by simp [Finset.card_product])))
    have hprod_01 : (A0out.card : ℝ) * (A1out.card : ℝ) + (A0in.card : ℝ) * (A1in.card : ℝ) ≤
        (n : ℝ) ^ 2 * ((p0 * p1 + (1 - p0) * (1 - p1)) * W 0 * W 1) := by
      have h1 := mul_le_mul hA0in_le hA1in_le (Nat.cast_nonneg _) (mul_nonneg (hWnn 0) (by linarith))
      rw [hA0out_eq, hA1out_eq]; linarith
    have hb_013 : (B_013.card : ℝ) ≤ (n : ℝ) ^ 3 * ((p0 * p1 + (1 - p0) * (1 - p1)) * W 0 * W 1 * W 3) := by
      have h1 : (B_013.card : ℝ) ≤ ((A0out.card : ℝ) * (A1out.card : ℝ) + (A0in.card : ℝ) * (A1in.card : ℝ)) * ((F 3).card : ℝ) := by
        exact_mod_cast hb_01 3
      rw [hW_card 3] at h1
      calc (B_013.card : ℝ) ≤ _ := h1
        _ ≤ (n : ℝ) ^ 2 * ((p0 * p1 + (1 - p0) * (1 - p1)) * W 0 * W 1) * ((n : ℝ) * W 3) :=
              mul_le_mul_of_nonneg_right hprod_01 (hWnn 3)
        _ = _ := by ring
    have hb_015 : (B_015.card : ℝ) ≤ (n : ℝ) ^ 3 * ((p0 * p1 + (1 - p0) * (1 - p1)) * W 0 * W 1 * W 5) := by
      have h1 : (B_015.card : ℝ) ≤ ((A0out.card : ℝ) * (A1out.card : ℝ) + (A0in.card : ℝ) * (A1in.card : ℝ)) * ((F 5).card : ℝ) := by
        exact_mod_cast hb_01 5
      rw [hW_card 5] at h1
      calc (B_015.card : ℝ) ≤ _ := h1
        _ ≤ (n : ℝ) ^ 2 * ((p0 * p1 + (1 - p0) * (1 - p1)) * W 0 * W 1) * ((n : ℝ) * W 5) :=
              mul_le_mul_of_nonneg_right hprod_01 (hWnn 5)
        _ = _ := by ring
    have hb_003 : (B_003.card : ℝ) ≤ (n : ℝ) ^ 3 * (p0 * (1 - p0) * W 0 ^ 2 * W 3) := by
      have h1 : (B_003.card : ℝ) ≤ (A0out.card : ℝ) * (A0in.card : ℝ) * ((F 3).card : ℝ) := by
        exact_mod_cast le_trans Finset.card_image_le (by simp [Finset.card_product])
      rw [hA0out_eq, hW_card 3] at h1
      calc (B_003.card : ℝ) ≤ (A0in.card : ℝ) * ((n : ℝ) * W 0 * p0 * ((n : ℝ) * W 3)) := by linarith
        _ ≤ ((n : ℝ) * W 0 * (1 - p0)) * ((n : ℝ) * W 0 * p0 * ((n : ℝ) * W 3)) :=
              mul_le_mul_of_nonneg_right hA0in_le (mul_nonneg (mul_nonneg (hWnn 0) hp0_mem.1) (hWnn 3))
        _ = _ := by ring
    have hb_005 : (B_005.card : ℝ) ≤ (n : ℝ) ^ 3 * (p0 * (1 - p0) * W 0 ^ 2 * W 5) := by
      have h1 : (B_005.card : ℝ) ≤ (A0out.card : ℝ) * (A0in.card : ℝ) * ((F 5).card : ℝ) := by
        exact_mod_cast le_trans Finset.card_image_le (by simp [Finset.card_product])
      rw [hA0out_eq, hW_card 5] at h1
      calc (B_005.card : ℝ) ≤ (A0in.card : ℝ) * ((n : ℝ) * W 0 * p0 * ((n : ℝ) * W 5)) := by linarith
        _ ≤ ((n : ℝ) * W 0 * (1 - p0)) * ((n : ℝ) * W 0 * p0 * ((n : ℝ) * W 5)) :=
              mul_le_mul_of_nonneg_right hA0in_le (mul_nonneg (mul_nonneg (hWnn 0) hp0_mem.1) (hWnn 5))
        _ = _ := by ring
    have hb_113 : (B_113.card : ℝ) ≤ (n : ℝ) ^ 3 * (p1 * (1 - p1) * W 1 ^ 2 * W 3) := by
      have h1 : (B_113.card : ℝ) ≤ (A1out.card : ℝ) * (A1in.card : ℝ) * ((F 3).card : ℝ) := by
        exact_mod_cast le_trans Finset.card_image_le (by simp [Finset.card_product])
      rw [hA1out_eq, hW_card 3] at h1
      calc (B_113.card : ℝ) ≤ (A1in.card : ℝ) * ((n : ℝ) * W 1 * p1 * ((n : ℝ) * W 3)) := by linarith
        _ ≤ ((n : ℝ) * W 1 * (1 - p1)) * ((n : ℝ) * W 1 * p1 * ((n : ℝ) * W 3)) :=
              mul_le_mul_of_nonneg_right hA1in_le (mul_nonneg (mul_nonneg (hWnn 1) hp1_mem.1) (hWnn 3))
        _ = _ := by ring
    have hb_115 : (B_115.card : ℝ) ≤ (n : ℝ) ^ 3 * (p1 * (1 - p1) * W 1 ^ 2 * W 5) := by
      have h1 : (B_115.card : ℝ) ≤ (A1out.card : ℝ) * (A1in.card : ℝ) * ((F 5).card : ℝ) := by
        exact_mod_cast le_trans Finset.card_image_le (by simp [Finset.card_product])
      rw [hA1out_eq, hW_card 5] at h1
      calc (B_115.card : ℝ) ≤ (A1in.card : ℝ) * ((n : ℝ) * W 1 * p1 * ((n : ℝ) * W 5)) := by linarith
        _ ≤ ((n : ℝ) * W 1 * (1 - p1)) * ((n : ℝ) * W 1 * p1 * ((n : ℝ) * W 5)) :=
              mul_le_mul_of_nonneg_right hA1in_le (mul_nonneg (mul_nonneg (hWnn 1) hp1_mem.1) (hWnn 5))
        _ = _ := by ring
    have hb_000 : (B_000.card : ℝ) ≤ (n : ℝ) ^ 3 * ((1 / 2) * p0 ^ 2 * (1 - p0) * W 0 ^ 3) := by
      have h1 : (B_000.card : ℝ) ≤ (Nat.choose A0out.card 2 : ℝ) * (A0in.card : ℝ) := by
        exact_mod_cast le_trans Finset.card_image_le (by simp [Finset.card_product, Finset.card_powersetCard])
      have h2 := mul_le_mul (hch2 A0out.card) hA0in_le (Nat.cast_nonneg _) (div_nonneg (sq_nonneg _) (by norm_num))
      rw [hA0out_eq] at h2; linarith
    have hb_111 : (B_111.card : ℝ) ≤ (n : ℝ) ^ 3 * ((1 / 2) * p1 * (1 - p1) ^ 2 * W 1 ^ 3) := by
      have h1 : (B_111.card : ℝ) ≤ (Nat.choose A1in.card 2 : ℝ) * (A1out.card : ℝ) := by
        exact_mod_cast le_trans Finset.card_image_le (by simp [Finset.card_product, Finset.card_powersetCard])
      have hA1in_sq : (A1in.card : ℝ) ^ 2 / 2 ≤ ((n : ℝ) * W 1 * (1 - p1)) ^ 2 / 2 := by
        have hsq := mul_le_mul hA1in_le hA1in_le (Nat.cast_nonneg _) (mul_nonneg (hWnn 1) (by linarith))
        linarith [show (A1in.card : ℝ) ^ 2 = (A1in.card : ℝ) * (A1in.card : ℝ) by ring,
                  show ((n : ℝ) * W 1 * (1 - p1)) ^ 2 = ((n : ℝ) * W 1 * (1 - p1)) * ((n : ℝ) * W 1 * (1 - p1)) by ring]
      have h2 := mul_le_mul (le_trans (hch2 A1in.card) hA1in_sq) (le_of_eq hA1out_eq) (Nat.cast_nonneg _) (div_nonneg (sq_nonneg _) (by norm_num))
      linarith
    have hcard_R : (NR1E.card : ℝ) ≤ (B_023.card : ℝ) + (B_046.card : ℝ) + (B_045.card : ℝ) +
        (B_134.card : ℝ) + (B_124.card : ℝ) + (B_156.card : ℝ) + (B_013.card : ℝ) + (B_015.card : ℝ) +
        (B_003.card : ℝ) + (B_005.card : ℝ) + (B_113.card : ℝ) + (B_115.card : ℝ) + (B_000.card : ℝ) + (B_111.card : ℝ) := by
      exact_mod_cast hcard_un
    linarith
  have hpoly := simFlip_singleArc_poly_lb hW_sum hDA0 hW_bal hp0_mem hp1_mem
  have hmul := mul_le_mul_of_nonneg_left hpoly (pow_nonneg (le_of_lt hn_pos) 3)
  linarith

/-! ### Main Stage B Simultaneous-Flip Theorem -/

set_option maxHeartbeats 4000000 in
/-- **Main Stage B Simultaneous-Flip Closure**:
If a clean 7-partition `part : Fin n → Fin 7` has `E_bad > 0` bad crossing arcs and
satisfies the strict margin inequality, then `countT11 T < countT11 (cleanBlowupOf T part)`. -/
theorem simFlip_countT11_strict_increase {n : ℕ} (hn : 0 < n)
    (T : Tournament n) (part : Fin n → Fin 7)
    (hbad_pos : 0 < (badEdges T part).card)
    {DA eaA dmax : ℝ}
    (hDA0 : 0 ≤ DA) (hdmax0 : 0 ≤ dmax)
    (hbal : ∑ r : Fin 7, (((partFiber part r).card : ℝ) / (n : ℝ) - 1 / 7) ^ 2 ≤ DA ^ 2)
    (heaA : 2 * ((badEdges T part).card : ℝ) / (n : ℝ) ^ 2 ≤ eaA)
    (hdmax : ∀ u : Fin n, ((badNeighOf T part u).card : ℝ) ≤ dmax * (n : ℝ))
    (hmargin : 3 * eaA + 2 * dmax ^ 2 + 129 * (1 / 7 + DA) ^ 2 * dmax <
      2836 / 34300 - (121 / 100) * DA - 16 * DA ^ 2 - 100 * DA ^ 3) :
    countT11 T < countT11 (cleanBlowupOf T part) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hE_pos : (0 : ℝ) < ((badEdges T part).card : ℝ) := Nat.cast_pos.mpr hbad_pos
  let T' := cleanBlowupOf T part
  let All5 := (Finset.univ : Finset (Fin n)).powersetCard 5
  let Ebad := badEdges T part
  let badIn (S : Finset (Fin n)) : Finset (Fin n × Fin n) := Ebad.filter fun e => e.1 ∈ S ∧ e.2 ∈ S
  let diff5 (S : Finset (Fin n)) : ℝ :=
    (if T.Induces T11 S then (1 : ℝ) else 0) - (if T'.Induces T11 S then (1 : ℝ) else 0)
  have hdiff_eq : (countT11 T : ℝ) - (countT11 T' : ℝ) = ∑ S ∈ All5, diff5 S := by
    unfold countT11 Tournament.countCopy
    simp only [Finset.card_filter, Nat.cast_sum, diff5, Finset.sum_sub_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
  -- Partition `All5` into `k = 0` (`diff = 0`), `k = 1`, and `k ≥ 2`!
  let K0 := All5.filter fun S => (badIn S).card = 0
  let K1 := All5.filter fun S => (badIn S).card = 1
  let K2 := All5.filter fun S => 2 ≤ (badIn S).card
  have hK0_zero : ∑ S ∈ K0, diff5 S = 0 := by
    apply Finset.sum_eq_zero; intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hS5, h0⟩
    have hcleanS : ∀ a ∈ S, ∀ b ∈ S, T'.adj a b = T.adj a b := by
      intro a ha b hb; dsimp only [T', cleanBlowupOf]
      by_cases hp : part a = part b
      · rw [if_pos hp]
      · rw [if_neg hp]
        have hne : a ≠ b := fun h => hp (by rw [h])
        by_contra hbad
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · have he : (a, b) ∈ badIn S := Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hp, Ne.symm hbad⟩, ha, hb⟩
          have := Finset.card_pos.mpr ⟨(a, b), he⟩; omega
        · have hbad' : T.adj b a ≠ P7.adj (part b) (part a) := flip_ne_adj' T part hp (Ne.symm hbad)
          have he : (b, a) ∈ badIn S := Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, Ne.symm hp, hbad'⟩, hb, ha⟩
          have := Finset.card_pos.mpr ⟨(b, a), he⟩; omega
    have hiff : T.Induces T11 S ↔ T'.Induces T11 S := by
      constructor <;> rintro ⟨f, ⟨hf_inj, hf_adj⟩, hf_img⟩ <;> refine ⟨f, ⟨hf_inj, fun a b => ?_⟩, hf_img⟩
      · rw [hcleanS (f a) (hf_img ▸ Finset.mem_image_of_mem f (Finset.mem_univ a))
              (f b) (hf_img ▸ Finset.mem_image_of_mem f (Finset.mem_univ b))]; exact hf_adj a b
      · rw [← hcleanS (f a) (hf_img ▸ Finset.mem_image_of_mem f (Finset.mem_univ a))
              (f b) (hf_img ▸ Finset.mem_image_of_mem f (Finset.mem_univ b))]; exact hf_adj a b
    dsimp only [diff5]; by_cases h : T.Induces T11 S
    · rw [if_pos h, if_pos (hiff.mp h), sub_self]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h')), sub_self]
  have hAll_split : ∑ S ∈ All5, diff5 S = (∑ S ∈ K1, diff5 S) + (∑ S ∈ K2, diff5 S) := by
    have h1 := Finset.sum_filter_add_sum_filter_not All5 (fun S => (badIn S).card = 0) diff5
    have h2 := Finset.sum_filter_add_sum_filter_not (All5.filter fun S => ¬ (badIn S).card = 0) (fun S => (badIn S).card = 1) diff5
    have hK1_eq : (All5.filter fun S => ¬ (badIn S).card = 0).filter (fun S => (badIn S).card = 1) = K1 := by
      ext S; simp only [K1, Finset.mem_filter]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, by omega⟩, h2⟩⟩
    have hK2_eq : (All5.filter fun S => ¬ (badIn S).card = 0).filter (fun S => ¬ (badIn S).card = 1) = K2 := by
      ext S; simp only [K2, Finset.mem_filter]
      exact ⟨fun ⟨⟨h1, h0⟩, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, by omega⟩, by omega⟩⟩
    rw [hK0_zero, zero_add] at h1; rw [hK1_eq, hK2_eq] at h2; linarith
  -- Define `isRain S` and the exact inclusion-exclusion excess on `K2`:
  --   * On `K1`: if `isRain S`, `diff5 S = -1 = -(badIn S).card`; if `¬ isRain S`, `diff5 S = 1_T(S)` (since `1_{T'}(S) = 0` for non-mono non-rainbow!).
  --   * On `K2`: write `diff5 S = -(if isRain S then (badIn S).card else 0) + excess S`, where:
  --       - `excess S = (if isRain S then (badIn S).card - 1 + 1_T(S) else 1_T(S))`!
  --     Then `∑_{S ∈ K1 ∪ K2} diff5 S = ∑_{e ∈ Ebad} (|NR1(e)| - |Rain(e)|) + ∑_{S ∈ K2} excess S`!!
  let isRain (S : Finset (Fin n)) : Prop := ∀ x ∈ S, ∀ y ∈ S, part x = part y → x = y
  let excess (S : Finset (Fin n)) : ℝ :=
    if isRain S then ((badIn S).card : ℝ) - 1 + (if T.Induces T11 S then 1 else 0)
    else (if T.Induces T11 S then 1 else 0)
  have hT'_of_bad : ∀ S ∈ All5, 1 ≤ (badIn S).card →
      (T'.Induces T11 S ↔ isRain S) := by
    intro S hS h1
    have hScard := (Finset.mem_powersetCard.mp hS).2
    constructor
    · intro hT'
      rcases clean_blowup_T11_dichotomy T' part (cleanBlowupOf_isClean T part) hT' with ⟨r, hr⟩ | hrain
      · exfalso
        rcases Finset.card_pos.mp (by omega : 0 < (badIn S).card) with ⟨e, he⟩
        rcases Finset.mem_filter.mp he with ⟨heB, he1S, he2S⟩
        have hne_p := (Finset.mem_filter.mp heB).2.2.1
        exact hne_p ((hr e.1 he1S).trans (hr e.2 he2S).symm)
      · exact hrain
    · intro hrain
      exact clean_blowup_rainbow_induces_T11 T' part (cleanBlowupOf_isClean T part) hScard hrain
  have hK1_rain_false : ∀ S ∈ K1, isRain S → ¬ T.Induces T11 S := by
    intro S hS hrain hT11
    rcases Finset.mem_filter.mp hS with ⟨hS5, h1⟩
    rcases Finset.card_eq_one.mp h1 with ⟨e, he_eq⟩
    have he_mem : e ∈ badIn S := by rw [he_eq]; simp
    rcases Finset.mem_filter.mp he_mem with ⟨heB, he1S, he2S⟩
    rcases (Finset.mem_filter.mp heB).2 with ⟨hlt, hpne, hbad⟩
    have hScard := (Finset.mem_powersetCard.mp hS5).2
    -- Orient `(u, w)` so `P7.adj (part u) (part w) = true` and `T.adj w u = true`!
    have hex_uw : ∃ u w : Fin n, u ∈ S ∧ w ∈ S ∧ P7.adj (part u) (part w) = true ∧ T.adj w u = true ∧ ({u, w} : Finset (Fin n)) = {e.1, e.2} := by
      have hne12 : e.1 ≠ e.2 := fun h => hpne (by rw [h])
      rcases P7.total_cases (part e.1) (part e.2) hpne with ⟨p1, p2⟩ | ⟨p1, p2⟩
      · have ht : T.adj e.1 e.2 = false := by rw [ne_bool_eq_not hbad, p1]; rfl
        exact ⟨e.1, e.2, he1S, he2S, p1, T.adj_of_ne_false hne12 ht, rfl⟩
      · have ht1 : T.adj e.1 e.2 = true := by rw [ne_bool_eq_not hbad, p1]; rfl
        exact ⟨e.2, e.1, he2S, he1S, p2, T.adj_of_ne_false (Ne.symm hne12) (T.adj_antisymm ht1), Finset.pair_comm _ _⟩
    rcases hex_uw with ⟨u, w, huS, hwS, hpuw, hTwu, hpair_eq⟩
    have huv : u ≠ w := fun h => by rw [h, P7.irrefl] at hpuw; cases hpuw
    rcases p7_arc_transitive (part u) (part w) hpuw with ⟨a, b, hσ_inj, hσ_adj, hσ0, hσ1⟩
    dsimp only at hσ_inj hσ_adj hσ0 hσ1
    let σFn : Fin 7 → Fin 7 := fun x =>
      ⟨((match a with | ⟨0, _⟩ => (1 : Fin 7) | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 4).val * x.val + b.val) % 7,
        Nat.mod_lt _ (by decide)⟩
    have hσ_inj' : Function.Injective σFn := fun x y h => hσ_inj x y h
    let σ : Equiv.Perm (Fin 7) := Equiv.ofBijective σFn (Finite.injective_iff_bijective.mp hσ_inj')
    have hσ_eq : ∀ x y : Fin 7, P7.adj (σ x) (σ y) = P7.adj x y := fun x y => hσ_adj x y
    have hσ_0 : σ 0 = part u := hσ0
    have hσ_1 : σ 1 = part w := hσ1
    let qPart : Fin n → Fin 7 := fun x => σ.symm (part x)
    have hqu : qPart u = 0 := by dsimp [qPart]; rw [← hσ_0, Equiv.symm_apply_apply]
    have hqw : qPart w = 1 := by dsimp [qPart]; rw [← hσ_1, Equiv.symm_apply_apply]
    have hqAdj : ∀ x y : Fin n, P7.adj (qPart x) (qPart y) = P7.adj (part x) (part y) := fun x y => by
      dsimp [qPart]; rw [← hσ_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hw_er : w ∈ S.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, hwS⟩
    have hrem3 : ((S.erase u).erase w).card = 3 := by
      rw [Finset.card_erase_of_mem hw_er, Finset.card_erase_of_mem huS, hScard]
    rcases Finset.card_eq_three.mp hrem3 with ⟨x, y, z, hxy, hxz, hyz, hrem_eq⟩
    have hx_er : x ∈ (S.erase u).erase w := hrem_eq.symm ▸ by simp
    have hy_er : y ∈ (S.erase u).erase w := hrem_eq.symm ▸ by simp
    have hz_er : z ∈ (S.erase u).erase w := hrem_eq.symm ▸ by simp
    have hxS : x ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx_er)
    have hyS : y ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy_er)
    have hzS : z ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz_er)
    have hxne : x ≠ u ∧ x ≠ w := ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hx_er)).1, (Finset.mem_erase.mp hx_er).1⟩
    have hyne : y ≠ u ∧ y ≠ w := ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hy_er)).1, (Finset.mem_erase.mp hy_er).1⟩
    have hzne : z ≠ u ∧ z ≠ w := ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hz_er)).1, (Finset.mem_erase.mp hz_er).1⟩
    let f5 : Fin 5 → Fin n | 0 => u | 1 => w | 2 => x | 3 => y | 4 => z
    have hf5 : Function.Injective f5 := by
      intro p q hpq; fin_cases p <;> fin_cases q <;> simp [f5] at hpq ⊢ <;>
        first | rfl | exact absurd hpq huv | exact absurd hpq.symm huv |
                exact absurd hpq hxne.1 | exact absurd hpq.symm hxne.1 | exact absurd hpq hxne.2 | exact absurd hpq.symm hxne.2 |
                exact absurd hpq hyne.1 | exact absurd hpq.symm hyne.1 | exact absurd hpq hyne.2 | exact absurd hpq.symm hyne.2 |
                exact absurd hpq hzne.1 | exact absurd hpq.symm hzne.1 | exact absurd hpq hzne.2 | exact absurd hpq.symm hzne.2 |
                exact absurd hpq hxy | exact absurd hpq.symm hxy | exact absurd hpq hxz | exact absurd hpq.symm hxz |
                exact absurd hpq hyz | exact absurd hpq.symm hyz
    have himg : Finset.univ.image f5 = S := by
      apply Finset.eq_of_subset_of_card_le
      · intro t ht; rcases Finset.mem_image.mp ht with ⟨k, _, rfl⟩; fin_cases k <;> assumption
      · rw [hScard, Finset.card_image_of_injective _ hf5, Finset.card_fin]
    have ht11 := (induces_T11_iff_isT11Fn T S f5 hf5 himg).mp hT11
    have hq_inj : ∀ p q : Fin 5, p ≠ q → qPart (f5 p) ≠ qPart (f5 q) := fun p q hpq h =>
      hpq (hf5 (hrain (f5 p) (himg ▸ Finset.mem_image_of_mem f5 (Finset.mem_univ p))
        (f5 q) (himg ▸ Finset.mem_image_of_mem f5 (Finset.mem_univ q)) (σ.symm.injective h)))
    have hclean_other : ∀ p q : Fin 5, p ≠ q → ¬ (p = 0 ∧ q = 1) → ¬ (p = 1 ∧ q = 0) →
        T.adj (f5 p) (f5 q) = P7.adj (qPart (f5 p)) (qPart (f5 q)) := by
      intro p q hpq h01 h10
      rw [hqAdj]
      have hpS : f5 p ∈ S := himg ▸ Finset.mem_image_of_mem f5 (Finset.mem_univ p)
      have hqS : f5 q ∈ S := himg ▸ Finset.mem_image_of_mem f5 (Finset.mem_univ q)
      have hne_fg : f5 p ≠ f5 q := hf5.ne hpq
      have hne_part : part (f5 p) ≠ part (f5 q) := fun h => hne_fg (hrain _ hpS _ hqS h)
      have hne_pair : ({f5 p, f5 q} : Finset (Fin n)) ≠ {e.1, e.2} := by
        rw [← hpair_eq]; intro hEq
        have hm := Finset.ext_iff.mp hEq
        fin_cases p <;> fin_cases q <;> simp [f5] at hpq h01 h10 hm
        all_goals first
          | exact Or.elim ((hm x).mp (Or.inr rfl)) hxne.1 hxne.2
          | exact Or.elim ((hm y).mp (Or.inr rfl)) hyne.1 hyne.2
          | exact Or.elim ((hm z).mp (Or.inr rfl)) hzne.1 hzne.2
          | exact Or.elim ((hm x).mp (Or.inl rfl)) hxne.1 hxne.2
          | exact Or.elim ((hm y).mp (Or.inl rfl)) hyne.1 hyne.2
          | exact Or.elim ((hm z).mp (Or.inl rfl)) hzne.1 hzne.2
      by_contra hbad'
      rcases lt_or_gt_of_ne (fun h => hne_fg (Fin.ext h)) with hlt' | hgt'
      · have hmem' : (f5 p, f5 q) ∈ badIn S := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt', hne_part, hbad'⟩, hpS, hqS⟩
        rw [he_eq, Finset.mem_singleton] at hmem'
        rcases Prod.mk.inj hmem' with ⟨h1, h2⟩
        exact hne_pair (by rw [h1, h2])
      · have hbad'' : T.adj (f5 q) (f5 p) ≠ P7.adj (part (f5 q)) (part (f5 p)) := flip_ne_adj' T part hne_part hbad'
        have hmem' : (f5 q, f5 p) ∈ badIn S := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt', Ne.symm hne_part, hbad''⟩, hqS, hpS⟩
        rw [he_eq, Finset.mem_singleton] at hmem'
        rcases Prod.mk.inj hmem' with ⟨h1, h2⟩
        exact hne_pair (by rw [Finset.pair_comm, h1, h2])
    have hfalse : isT11Fn (T.induced f5 hf5).adj = false := by
      convert simFlip_rainbow_all_lost (qPart x) (qPart y) (qPart z)
        (by simpa [f5, hqu] using hq_inj 2 0 (by decide)) (by simpa [f5, hqw] using hq_inj 2 1 (by decide))
        (by simpa [f5, hqu] using hq_inj 3 0 (by decide)) (by simpa [f5, hqw] using hq_inj 3 1 (by decide))
        (by simpa [f5, hqu] using hq_inj 4 0 (by decide)) (by simpa [f5, hqw] using hq_inj 4 1 (by decide))
        (by simpa [f5] using hq_inj 2 3 (by decide)) (by simpa [f5] using hq_inj 2 4 (by decide))
        (by simpa [f5] using hq_inj 3 4 (by decide)) using 2
      funext p q
      by_cases hpq : p = q
      · subst hpq; simp [Tournament.induced, T.irrefl]
      · have hbeq : (p == q) = false := beq_false_of_ne hpq
        simp only [Tournament.induced, hbeq, Bool.false_eq_true, ↓reduceIte]
        by_cases h01 : p = 0 ∧ q = 1
        · rcases h01 with ⟨rfl, rfl⟩; simp [f5, T.adj_antisymm hTwu]
        · by_cases h10 : p = 1 ∧ q = 0
          · rcases h10 with ⟨rfl, rfl⟩; simp [f5, hTwu]
          · have h01b : (p == 0 && q == 1) = false := by
              rcases Bool.eq_false_or_eq_true (p == 0 && q == 1) with h | h
              · simp only [Bool.and_eq_true, beq_iff_eq] at h; exact absurd h h01
              · exact h
            have h10b : (p == 1 && q == 0) = false := by
              rcases Bool.eq_false_or_eq_true (p == 1 && q == 0) with h | h
              · simp only [Bool.and_eq_true, beq_iff_eq] at h; exact absurd h h10
              · exact h
            rw [if_neg (by simp [h01b]), if_neg (by simp [h10b])]
            have hcl := hclean_other p q hpq h01 h10
            fin_cases p <;> fin_cases q <;> simp only [f5, hqu, hqw] at hcl ⊢ <;> exact hcl
    rw [hfalse] at ht11; cases ht11
  -- Exact decomposition: `∑_{K1} diff5 + ∑_{K2} diff5 = ∑_{e ∈ Ebad} (|NR1(e)| - |Rain(e)|) + ∑_{K2} excess`!
  let RainOf (e : Fin n × Fin n) : Finset (Finset (Fin n)) :=
    All5.filter fun S => e.1 ∈ S ∧ e.2 ∈ S ∧ isRain S
  let NR1Of (e : Fin n × Fin n) : Finset (Finset (Fin n)) :=
    All5.filter fun S => e.1 ∈ S ∧ e.2 ∈ S ∧ ¬ isRain S ∧
      (∀ x ∈ S, ∀ y ∈ S, part x ≠ part y → ({x, y} : Finset (Fin n)) ≠ {e.1, e.2} → T.adj x y = P7.adj (part x) (part y)) ∧
      T.Induces T11 S
  have hdecomp_main : (∑ S ∈ K1, diff5 S) + (∑ S ∈ K2, diff5 S) =
      (∑ e ∈ Ebad, (((NR1Of e).card : ℝ) - (RainOf e).card)) + ∑ S ∈ K2, excess S := by
    -- 1. `∑_{e ∈ Ebad} |RainOf e| = ∑_{S ∈ K1} (if isRain S then 1 else 0) + ∑_{S ∈ K2} (if isRain S then (badIn S).card else 0)`!
    have hsum_rain : ∑ e ∈ Ebad, ((RainOf e).card : ℝ) =
        (∑ S ∈ K1, if isRain S then (1 : ℝ) else 0) + ∑ S ∈ K2, if isRain S then ((badIn S).card : ℝ) else 0 := by
      have hnat : ∑ e ∈ Ebad, (RainOf e).card = ∑ S ∈ All5, if isRain S then (badIn S).card else 0 := by
        simp only [RainOf, badIn, Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hr : isRain S <;> simp [hr]
      have hR : ∑ e ∈ Ebad, ((RainOf e).card : ℝ) = ∑ S ∈ All5, if isRain S then ((badIn S).card : ℝ) else 0 := by
        rw [← Nat.cast_sum, hnat, Nat.cast_sum]
        refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
      rw [hR]
      have h1 := Finset.sum_filter_add_sum_filter_not All5 (fun S => (badIn S).card = 0)
        (fun S => if isRain S then ((badIn S).card : ℝ) else 0)
      have h2 := Finset.sum_filter_add_sum_filter_not (All5.filter fun S => ¬ (badIn S).card = 0) (fun S => (badIn S).card = 1)
        (fun S => if isRain S then ((badIn S).card : ℝ) else 0)
      have h0 : ∑ S ∈ K0, (if isRain S then ((badIn S).card : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun S hS => by rw [(Finset.mem_filter.mp hS).2]; simp
      have hK1_eq : (All5.filter fun S => ¬ (badIn S).card = 0).filter (fun S => (badIn S).card = 1) = K1 := by
        ext S; simp only [K1, Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, by omega⟩, h2⟩⟩
      have hK2_eq : (All5.filter fun S => ¬ (badIn S).card = 0).filter (fun S => ¬ (badIn S).card = 1) = K2 := by
        ext S; simp only [K2, Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, h0⟩, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, by omega⟩, by omega⟩⟩
      have h1_eq : ∑ S ∈ K1, (if isRain S then ((badIn S).card : ℝ) else 0) = ∑ S ∈ K1, if isRain S then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2]; simp
      rw [h0, zero_add] at h1; rw [hK1_eq, hK2_eq, h1_eq] at h2; linarith
    -- 2. `∑_{e ∈ Ebad} |NR1Of e| = ∑_{S ∈ K1} (if ¬ isRain S ∧ T.Induces T11 S then 1 else 0)`!
    have hsum_nr1 : ∑ e ∈ Ebad, ((NR1Of e).card : ℝ) =
        ∑ S ∈ K1, if ¬ isRain S ∧ T.Induces T11 S then (1 : ℝ) else 0 := by
      have hnat : ∑ e ∈ Ebad, (NR1Of e).card = (K1.filter fun S => ¬ isRain S ∧ T.Induces T11 S).card := by
        -- For every `e ∈ Ebad`, `S ∈ NR1Of e ↔ S ∈ K1 ∧ e ∈ badIn S ∧ ¬ isRain S ∧ T.Induces T11 S`!
        have hmem_iff : ∀ e ∈ Ebad, ∀ S ∈ All5, S ∈ NR1Of e ↔ e ∈ badIn S ∧ (badIn S).card = 1 ∧ ¬ isRain S ∧ T.Induces T11 S := by
          intro e he S hS
          simp only [NR1Of, badIn, Finset.mem_filter, hS, he, true_and]
          constructor
          · rintro ⟨he1, he2, hnr, hcl, ht⟩
            have hsing : Ebad.filter (fun e' => e'.1 ∈ S ∧ e'.2 ∈ S) = {e} := by
              ext e'; simp only [Finset.mem_filter, Finset.mem_singleton]
              constructor
              · rintro ⟨he'B, he'1, he'2⟩
                rcases (Finset.mem_filter.mp he'B).2 with ⟨hlt', hp', hbad'⟩
                by_contra hne'
                have hne_pair : ({e'.1, e'.2} : Finset (Fin n)) ≠ {e.1, e.2} := by
                  intro hEq
                  have h1 : e'.1 ∈ ({e.1, e.2} : Finset (Fin n)) := hEq ▸ by simp
                  have h2 : e'.2 ∈ ({e.1, e.2} : Finset (Fin n)) := hEq ▸ by simp
                  have hlt := (Finset.mem_filter.mp he).2.1
                  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
                  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
                  · have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2; omega
                  · exact hne' (Prod.ext h1 h2)
                  · have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2; omega
                  · have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2; omega
                exact hbad' (hcl e'.1 he'1 e'.2 he'2 hp' hne_pair)
              · rintro rfl; exact ⟨he, he1, he2⟩
            exact ⟨⟨he1, he2⟩, by rw [hsing]; simp, hnr, ht⟩
          · rintro ⟨⟨he1, he2⟩, hcard1, hnr, ht⟩
            have hsing : Ebad.filter (fun e' => e'.1 ∈ S ∧ e'.2 ∈ S) = {e} := by
              rcases Finset.card_eq_one.mp hcard1 with ⟨e0, he0⟩
              have hmem : e ∈ Ebad.filter (fun e' => e'.1 ∈ S ∧ e'.2 ∈ S) := Finset.mem_filter.mpr ⟨he, he1, he2⟩
              rw [he0, Finset.mem_singleton] at hmem; rw [he0, hmem]
            refine ⟨he1, he2, hnr, fun x hx y hy hpxy hne_pair => ?_, ht⟩
            by_contra hbad'
            have hne_xy : x ≠ y := fun h => hpxy (by rw [h])
            rcases lt_or_gt_of_ne (fun h => hne_xy (Fin.ext h)) with hlt' | hgt'
            · have hmem : (x, y) ∈ Ebad.filter (fun e' => e'.1 ∈ S ∧ e'.2 ∈ S) :=
                Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt', hpxy, hbad'⟩, hx, hy⟩
              rw [hsing, Finset.mem_singleton] at hmem
              rcases Prod.mk.inj hmem with ⟨h1, h2⟩
              exact hne_pair (by rw [h1, h2])
            · have hbad'' : T.adj y x ≠ P7.adj (part y) (part x) := flip_ne_adj' T part hpxy hbad'
              have hmem : (y, x) ∈ Ebad.filter (fun e' => e'.1 ∈ S ∧ e'.2 ∈ S) :=
                Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt', Ne.symm hpxy, hbad''⟩, hy, hx⟩
              rw [hsing, Finset.mem_singleton] at hmem
              rcases Prod.mk.inj hmem with ⟨h1, h2⟩
              exact hne_pair (by rw [Finset.pair_comm, h1, h2])
        have hstep : ∑ e ∈ Ebad, (NR1Of e).card = ∑ e ∈ Ebad, ∑ S ∈ All5, if e ∈ badIn S ∧ (badIn S).card = 1 ∧ ¬ isRain S ∧ T.Induces T11 S then 1 else 0 := by
          refine Finset.sum_congr rfl fun e he => ?_
          have hfilt : NR1Of e = All5.filter (fun S => e ∈ badIn S ∧ (badIn S).card = 1 ∧ ¬ isRain S ∧ T.Induces T11 S) := by
            ext S; simp only [Finset.mem_filter]
            by_cases hS : S ∈ All5
            · simp only [hS, true_and]; exact hmem_iff e he S hS
            · simp only [hS, false_and, iff_false]; intro h; exact hS (Finset.mem_filter.mp h).1
          rw [hfilt, Finset.card_filter]
        rw [hstep, Finset.sum_comm]
        have hK1_filt : (K1.filter fun S => ¬ isRain S ∧ T.Induces T11 S).card =
            ∑ S ∈ All5, if (badIn S).card = 1 ∧ ¬ isRain S ∧ T.Induces T11 S then 1 else 0 := by
          simp only [K1, Finset.filter_filter, Finset.card_filter]
        rw [hK1_filt]
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hcond : (badIn S).card = 1 ∧ ¬ isRain S ∧ T.Induces T11 S
        · have hcongr : ∑ e ∈ Ebad, (if e ∈ badIn S ∧ (badIn S).card = 1 ∧ ¬ isRain S ∧ T.Induces T11 S then 1 else 0) =
              ∑ e ∈ Ebad, (if e ∈ badIn S then 1 else 0) :=
            Finset.sum_congr rfl fun e _ => by simp [hcond]
          rw [hcongr, ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset _ _), if_pos hcond, hcond.1]
        · rw [if_neg hcond]; apply Finset.sum_eq_zero; intro e _; simp [hcond]
      rw [← Nat.cast_sum, hnat, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
    -- 3. Combine on `K1` and `K2`!
    have hK1_eq : ∑ S ∈ K1, diff5 S =
        (∑ S ∈ K1, if ¬ isRain S ∧ T.Induces T11 S then (1 : ℝ) else 0) -
        (∑ S ∈ K1, if isRain S then (1 : ℝ) else 0) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun S hS => ?_
      have hS5 := (Finset.mem_filter.mp hS).1; have h1 := (Finset.mem_filter.mp hS).2
      have hiff := hT'_of_bad S hS5 (by omega)
      dsimp only [diff5]
      by_cases hr : isRain S
      · rw [if_pos (hiff.mpr hr), if_neg (hK1_rain_false S hS hr), if_neg (by tauto), if_pos hr]
      · rw [if_neg (fun h => hr (hiff.mp h)), if_neg hr]
        by_cases ht : T.Induces T11 S <;> simp [hr, ht]
    have hK2_eq : ∑ S ∈ K2, diff5 S =
        (∑ S ∈ K2, excess S) - ∑ S ∈ K2, if isRain S then ((badIn S).card : ℝ) else 0 := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun S hS => ?_
      have hS5 := (Finset.mem_filter.mp hS).1; have h2 := (Finset.mem_filter.mp hS).2
      have hiff := hT'_of_bad S hS5 (by omega)
      dsimp only [diff5, excess]
      by_cases hr : isRain S
      · rw [if_pos (hiff.mpr hr), if_pos hr, if_pos hr]; ring
      · rw [if_neg (fun h => hr (hiff.mp h)), if_neg hr, if_neg hr]
    rw [hK1_eq, hK2_eq, Finset.sum_sub_distrib, hsum_nr1, hsum_rain]; ring
  -- Bound the `k = 1` sum using `simFlip_singleArc_drop` for EVERY `e ∈ Ebad`!
  have hK1_sum : 6 * (∑ e ∈ Ebad, (((NR1Of e).card : ℝ) - (RainOf e).card)) ≤
      -(Ebad.card : ℝ) * (n : ℝ) ^ 3 * (2836 / 34300 - (121 / 100) * DA - 16 * DA ^ 2 - 100 * DA ^ 3) := by
    have hpt : ∀ e ∈ Ebad, 6 * (((NR1Of e).card : ℝ) - (RainOf e).card) ≤
        -((n : ℝ) ^ 3 * (2836 / 34300 - (121 / 100) * DA - 16 * DA ^ 2 - 100 * DA ^ 3)) := by
      intro e he
      rcases (Finset.mem_filter.mp he).2 with ⟨hlt, hpne, hbad⟩
      have hne12 : e.1 ≠ e.2 := fun h => hpne (by rw [h])
      rcases P7.total_cases (part e.1) (part e.2) hpne with ⟨p1, p2⟩ | ⟨p1, p2⟩
      · have hTwu : T.adj e.2 e.1 = true := T.adj_of_ne_false hne12 (by rw [ne_bool_eq_not hbad, p1]; rfl)
        have hdrop := simFlip_singleArc_drop hn T part p1 hTwu hDA0 hbal
        linarith
      · have hTwu : T.adj e.1 e.2 = true := by rw [ne_bool_eq_not hbad, p1]; rfl
        have hdrop := simFlip_singleArc_drop hn T part p2 hTwu hDA0 hbal
        have hReq : RainOf e = All5.filter (fun S => e.2 ∈ S ∧ e.1 ∈ S ∧ isRain S) := by
          ext S; simp only [RainOf, Finset.mem_filter]
          exact ⟨fun ⟨hS, h1, h2, hr⟩ => ⟨hS, h2, h1, hr⟩, fun ⟨hS, h2, h1, hr⟩ => ⟨hS, h1, h2, hr⟩⟩
        have hNReq : NR1Of e = All5.filter (fun S => e.2 ∈ S ∧ e.1 ∈ S ∧ ¬ isRain S ∧
            (∀ x ∈ S, ∀ y ∈ S, part x ≠ part y → ({x, y} : Finset (Fin n)) ≠ {e.2, e.1} → T.adj x y = P7.adj (part x) (part y)) ∧
            T.Induces T11 S) := by
          ext S; simp only [NR1Of, Finset.mem_filter, Finset.pair_comm e.1 e.2]
          exact ⟨fun ⟨hS, h1, h2, hrest⟩ => ⟨hS, h2, h1, hrest⟩, fun ⟨hS, h2, h1, hrest⟩ => ⟨hS, h1, h2, hrest⟩⟩
        rw [hReq, hNReq]; linarith
    rw [Finset.mul_sum]
    calc ∑ e ∈ Ebad, 6 * (((NR1Of e).card : ℝ) - (RainOf e).card)
        ≤ ∑ _e ∈ Ebad, -((n : ℝ) ^ 3 * (2836 / 34300 - (121 / 100) * DA - 16 * DA ^ 2 - 100 * DA ^ 3)) :=
            Finset.sum_le_sum hpt
      _ = -(Ebad.card : ℝ) * (n : ℝ) ^ 3 * (2836 / 34300 - (121 / 100) * DA - 16 * DA ^ 2 - 100 * DA ^ 3) := by
            simp; ring
  -- Now bound `6 * ∑ S ∈ K2, excess S ≤ (Ebad.card : ℝ) * n^3 * (3 * eaA + 2 * dmax^2 + 129 * (1/7 + DA)^2 * dmax)`!
  -- Cover `excess S` for EVERY `S ∈ K2` by the 3 elementary pair/star sums:
  --   1. `DisjSum`: `∑_{p = {e1, e2} ⊆ Ebad disjoint} ∑_{y ∈ V} 2` (covers weight `2` for EVERY disjoint pair `{e1, e2} ⊆ badIn S`!)
  --   2. `Star3Sum`: `∑_{u ∈ V} ∑_{{w1,w2,w3} ⊆ badNeighOf u} ∑_{y ∈ V} 1` (covers 3-stars for non-rainbow `S`!)
  --   3. `Path2Sum`: `∑_{u ∈ V} ∑_{{w1,w2} ⊆ badNeighOf u} ∑_{{x, y} ⊆ V \ {u,w1,w2}} twoPathTotalWeight (part u) (part w1) (part w2) (part x) (part y)`!
  have hK2_sum : 6 * (∑ S ∈ K2, excess S) ≤
      (Ebad.card : ℝ) * (n : ℝ) ^ 3 * (3 * eaA + 2 * dmax ^ 2 + 129 * (1 / 7 + DA) ^ 2 * dmax) := by
    -- Define the three per-subset credit functions `cDisj S`, `cStar S`, `cPath S`:
    let disjPairsIn (S : Finset (Fin n)) : Finset (Finset (Fin n × Fin n)) :=
      ((badIn S).powersetCard 2).filter fun P =>
        ∃ e1 ∈ P, ∃ e2 ∈ P, e1 ≠ e2 ∧ e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2
    let star3In (S : Finset (Fin n)) : Finset (Fin n × Finset (Fin n)) :=
      (Finset.univ : Finset (Fin n)).biUnion fun u =>
        (((badNeighOf T part u).powersetCard 3).filter fun W3 => u ∈ S ∧ W3 ⊆ S).image fun W3 => (u, W3)
    let path2In (S : Finset (Fin n)) : Finset (Fin n × Finset (Fin n)) :=
      (Finset.univ : Finset (Fin n)).biUnion fun u =>
        (((badNeighOf T part u).powersetCard 2).filter fun W2 => u ∈ S ∧ W2 ⊆ S).image fun W2 => (u, W2)
    -- Weight of a 2-path `(u, {w1, w2})` on `S`: `twoPathTotalWeight (part u) (part w1) (part w2) (part x) (part y)`!
    -- Wait: to keep it symmetric in `{w1, w2}` and `{x, y}`, define `p2W (u : Fin n) (W2 : Finset (Fin n)) (S : Finset (Fin n)) : ℝ`:
    -- take the max over ordered `(w1, w2)` of `W2` and `(x, y)` of `S \ ({u} ∪ W2)` — NO, even cleaner:
    -- just sum over ALL ordered 2-paths `(u, w1, w2)` (`w1.val < w2.val`) and ALL ordered pairs `(x, y)` (`x ≠ y`, `S = {u, w1, w2, x, y}`),
    -- dividing by `2` (since each unordered `{x, y}` has `2` ordered pairs `(x, y)` and `(y, x)`).
    let p2W (S : Finset (Fin n)) (u w1 w2 : Fin n) : ℝ :=
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun xy =>
        xy.1 ≠ xy.2 ∧ xy.1 ≠ u ∧ xy.1 ≠ w1 ∧ xy.1 ≠ w2 ∧ xy.2 ≠ u ∧ xy.2 ≠ w1 ∧ xy.2 ≠ w2 ∧
        ({u, w1, w2, xy.1, xy.2} : Finset (Fin n)) = S).sum
        fun xy => (twoPathTotalWeight (part u) (part w1) (part w2) (part xy.1) (part xy.2) : ℝ) / 2
    let ordPath2 (S : Finset (Fin n)) : Finset (Fin n × Fin n × Fin n) :=
      (Finset.univ : Finset (Fin n × Fin n × Fin n)).filter fun t =>
        t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S ∧ t.2.1.val < t.2.2.val ∧
        t.2.1 ∈ badNeighOf T part t.1 ∧ t.2.2 ∈ badNeighOf T part t.1
    -- KEY POINTWISE INEQUALITY: for EVERY `S ∈ K2`,
    --   `excess S ≤ 2 * (disjPairsIn S).card + (star3In S).card + ∑ t ∈ ordPath2 S, p2W S t.1 t.2.1 t.2.2`!!
    have hpt_K2 : ∀ S ∈ K2, excess S ≤
        2 * ((disjPairsIn S).card : ℝ) + ((star3In S).card : ℝ) +
        ∑ t ∈ ordPath2 S, p2W S t.1 t.2.1 t.2.2 := by
      intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hS5, hk2⟩
      have hScard := (Finset.mem_powersetCard.mp hS5).2
      have hdisj_nn : (0 : ℝ) ≤ 2 * ((disjPairsIn S).card : ℝ) := by positivity
      have hstar_nn : (0 : ℝ) ≤ ((star3In S).card : ℝ) := by positivity
      have hp2W_nonneg : ∀ (u w1 w2 : Fin n), 0 ≤ p2W S u w1 w2 := fun u w1 w2 =>
        Finset.sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (by norm_num)
      have hpath_nn : (0 : ℝ) ≤ ∑ t ∈ ordPath2 S, p2W S t.1 t.2.1 t.2.2 :=
        Finset.sum_nonneg fun t _ => hp2W_nonneg t.1 t.2.1 t.2.2
      -- Helper: every pair of distinct bad edges `{e1, e2} ⊆ badIn S` is EITHER in `disjPairsIn S` OR corresponds to a unique `t ∈ ordPath2 S`!
      have hp2_ge_1_of_rain : isRain S → ∀ t ∈ ordPath2 S, (1 : ℝ) ≤ p2W S t.1 t.2.1 t.2.2 := by
        intro hrain t ht
        rcases Finset.mem_filter.mp ht with ⟨_, huS, hw1S, hw2S, hlt12, hw1B, hw2B⟩
        have hne12 : t.2.1 ≠ t.2.2 := fun h => by rw [h] at hlt12; exact lt_irrefl _ hlt12
        have hneu1 : t.1 ≠ t.2.1 := fun h => (Finset.mem_filter.mp hw1B).2.1 (by rw [h])
        have hneu2 : t.1 ≠ t.2.2 := fun h => (Finset.mem_filter.mp hw2B).2.1 (by rw [h])
        have hw1_er : t.2.1 ∈ S.erase t.1 := Finset.mem_erase.mpr ⟨Ne.symm hneu1, hw1S⟩
        have hw2_er : t.2.2 ∈ (S.erase t.1).erase t.2.1 := Finset.mem_erase.mpr ⟨Ne.symm hne12, Finset.mem_erase.mpr ⟨Ne.symm hneu2, hw2S⟩⟩
        have hrem2 : (((S.erase t.1).erase t.2.1).erase t.2.2).card = 2 := by
          rw [Finset.card_erase_of_mem hw2_er, Finset.card_erase_of_mem hw1_er, Finset.card_erase_of_mem huS, hScard]
        rcases Finset.card_eq_two.mp hrem2 with ⟨x, y, hxy, hrem_eq⟩
        have hx_er : x ∈ ((S.erase t.1).erase t.2.1).erase t.2.2 := hrem_eq.symm ▸ by simp
        have hy_er : y ∈ ((S.erase t.1).erase t.2.1).erase t.2.2 := hrem_eq.symm ▸ by simp
        have hxS : x ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx_er))
        have hyS : y ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy_er))
        have hSxy : ({t.1, t.2.1, t.2.2, x, y} : Finset (Fin n)) = S := by
          have h1 : insert t.1 (insert t.2.1 (insert t.2.2 ({x, y} : Finset (Fin n)))) = S := by
            rw [← hrem_eq, Finset.insert_erase hw2_er, Finset.insert_erase hw1_er, Finset.insert_erase huS]
          simpa using h1
        have hSyx : ({t.1, t.2.1, t.2.2, y, x} : Finset (Fin n)) = S := by
          rw [← hSxy]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨by rintro (rfl|rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl|rfl) <;> simp⟩
        have hmem1 : (x, y) ∈ (Finset.univ : Finset (Fin n × Fin n)).filter fun xy =>
            xy.1 ≠ xy.2 ∧ xy.1 ≠ t.1 ∧ xy.1 ≠ t.2.1 ∧ xy.1 ≠ t.2.2 ∧ xy.2 ≠ t.1 ∧ xy.2 ≠ t.2.1 ∧ xy.2 ≠ t.2.2 ∧
            ({t.1, t.2.1, t.2.2, xy.1, xy.2} : Finset (Fin n)) = S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy,
            (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx_er))).1,
            (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx_er)).1, (Finset.mem_erase.mp hx_er).1,
            (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy_er))).1,
            (Finset.mem_erase.mp (Finset.mem_of_mem_erase hy_er)).1, (Finset.mem_erase.mp hy_er).1, hSxy⟩
        have hmem2 : (y, x) ∈ (Finset.univ : Finset (Fin n × Fin n)).filter fun xy =>
            xy.1 ≠ xy.2 ∧ xy.1 ≠ t.1 ∧ xy.1 ≠ t.2.1 ∧ xy.1 ≠ t.2.2 ∧ xy.2 ≠ t.1 ∧ xy.2 ≠ t.2.1 ∧ xy.2 ≠ t.2.2 ∧
            ({t.1, t.2.1, t.2.2, xy.1, xy.2} : Finset (Fin n)) = S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hxy,
            (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy_er))).1,
            (Finset.mem_erase.mp (Finset.mem_of_mem_erase hy_er)).1, (Finset.mem_erase.mp hy_er).1,
            (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx_er))).1,
            (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx_er)).1, (Finset.mem_erase.mp hx_er).1, hSyx⟩
        have hsub2 : ({(x, y), (y, x)} : Finset (Fin n × Fin n)) ⊆ _ := fun p hp => by
          simp at hp; rcases hp with rfl | rfl; exact hmem1; exact hmem2
        have hge2 := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun xy : Fin n × Fin n => (twoPathTotalWeight (part t.1) (part t.2.1) (part t.2.2) (part xy.1) (part xy.2) : ℝ) / 2)
          hsub2 (fun _ _ _ => div_nonneg (Nat.cast_nonneg _) (by norm_num))
        have hne_pair : (x, y) ≠ (y, x) := fun h => hxy (Prod.mk.inj h).1
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_singleton, hne_pair, not_false_eq_true] at hge2
        have htw1_both : 1 ≤ twoPathTotalWeight (part t.1) (part t.2.1) (part t.2.2) (part x) (part y) ∧
            1 ≤ twoPathTotalWeight (part t.1) (part t.2.1) (part t.2.2) (part y) (part x) := by
          have hp_dist : part t.1 ≠ part t.2.1 ∧ part t.1 ≠ part t.2.2 ∧ part t.1 ≠ part x ∧ part t.1 ≠ part y ∧
              part t.2.1 ≠ part t.2.2 ∧ part t.2.1 ≠ part x ∧ part t.2.1 ≠ part y ∧ part t.2.2 ≠ part x ∧
              part t.2.2 ≠ part y ∧ part x ≠ part y :=
            ⟨fun h => hneu1 (hrain _ huS _ hw1S h), fun h => hneu2 (hrain _ huS _ hw2S h),
             fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx_er))).1 (hrain _ hxS _ huS h.symm),
             fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy_er))).1 (hrain _ hyS _ huS h.symm),
             fun h => hne12 (hrain _ hw1S _ hw2S h),
             fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx_er)).1 (hrain _ hxS _ hw1S h.symm),
             fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase hy_er)).1 (hrain _ hyS _ hw1S h.symm),
             fun h => (Finset.mem_erase.mp hx_er).1 (hrain _ hxS _ hw2S h.symm),
             fun h => (Finset.mem_erase.mp hy_er).1 (hrain _ hyS _ hw2S h.symm),
             fun h => hxy (hrain _ hxS _ hyS h)⟩
          constructor
          · unfold twoPathTotalWeight
            have hisR : (part t.1 != part t.2.1 && part t.1 != part t.2.2 && part t.1 != part x && part t.1 != part y &&
                part t.2.1 != part t.2.2 && part t.2.1 != part x && part t.2.1 != part y && part t.2.2 != part x &&
                part t.2.2 != part y && part x != part y) = true := by
              simp [hp_dist]
            simp [hisR]
          · unfold twoPathTotalWeight
            have hisR : (part t.1 != part t.2.1 && part t.1 != part t.2.2 && part t.1 != part y && part t.1 != part x &&
                part t.2.1 != part t.2.2 && part t.2.1 != part y && part t.2.1 != part x && part t.2.2 != part y &&
                part t.2.2 != part x && part y != part x) = true := by
              simp [hp_dist, Ne.symm hp_dist.2.2.2.2.2.2.2.2.2]
            simp [hisR]
        have htw1R : (1 : ℝ) ≤ (twoPathTotalWeight (part t.1) (part t.2.1) (part t.2.2) (part x) (part y) : ℝ) := by exact_mod_cast htw1_both.1
        have htw2R : (1 : ℝ) ≤ (twoPathTotalWeight (part t.1) (part t.2.1) (part t.2.2) (part y) (part x) : ℝ) := by exact_mod_cast htw1_both.2
        dsimp only [p2W]; linarith
      -- Also: `C((badIn S).card, 2) ≤ (disjPairsIn S).card + (ordPath2 S).card`!
      have hpairs_le : Nat.choose (badIn S).card 2 ≤ (disjPairsIn S).card + (ordPath2 S).card := by
        let NonDisj := ((badIn S).powersetCard 2).filter fun P =>
          ¬ (∃ e1 ∈ P, ∃ e2 ∈ P, e1 ≠ e2 ∧ e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2)
        have hsp := card_filter_add_not
          (s := (badIn S).powersetCard 2)
          (p := fun P => ∃ e1 ∈ P, ∃ e2 ∈ P, e1 ≠ e2 ∧ e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2)
        rw [Finset.card_powersetCard] at hsp
        have hnd_le : NonDisj.card ≤ (ordPath2 S).card := by
          -- Every `P = {e1, e2} ∈ NonDisj` shares a UNIQUE vertex `u`, with 2 distinct neighbors `w1 < w2` in `badNeighOf u`!
          have hinj_map : ∀ P ∈ NonDisj, ∃ t ∈ ordPath2 S,
              let e1 := if t.1.val < t.2.1.val then (t.1, t.2.1) else (t.2.1, t.1)
              let e2 := if t.1.val < t.2.2.val then (t.1, t.2.2) else (t.2.2, t.1)
              P = {e1, e2} := by
            intro P hP
            rcases Finset.mem_filter.mp hP with ⟨hP2, hNotDisj⟩
            rcases Finset.mem_powersetCard.mp hP2 with ⟨hPsub, hPcard⟩
            rcases Finset.card_eq_two.mp hPcard with ⟨e1, e2, he12, rfl⟩
            have he1B := hPsub (by simp : e1 ∈ ({e1, e2} : Finset _))
            have he2B := hPsub (by simp : e2 ∈ ({e1, e2} : Finset _))
            rcases Finset.mem_filter.mp he1B with ⟨he1E, he11S, he12S⟩
            rcases Finset.mem_filter.mp he2B with ⟨he2E, he21S, he22S⟩
            rcases (Finset.mem_filter.mp he1E).2 with ⟨hlt1, hp1, hb1⟩
            rcases (Finset.mem_filter.mp he2E).2 with ⟨hlt2, hp2, hb2⟩
            have hsh : e1.1 = e2.1 ∨ e1.1 = e2.2 ∨ e1.2 = e2.1 ∨ e1.2 = e2.2 := by
              by_contra h; push_neg at h
              exact hNotDisj ⟨e1, by simp, e2, by simp, he12, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
            have hmk_bad : ∀ a b : Fin n, a.val < b.val → part a ≠ part b → T.adj a b ≠ P7.adj (part a) (part b) →
                b ∈ badNeighOf T part a ∧ a ∈ badNeighOf T part b := by
              intro a b hlt hp hb
              exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hb⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hp, flip_ne_adj' T part hp hb⟩⟩
            have hb1' := hmk_bad e1.1 e1.2 hlt1 hp1 hb1
            have hb2' := hmk_bad e2.1 e2.2 hlt2 hp2 hb2
            have hbuild : ∀ u a b : Fin n, u ∈ S → a ∈ S → b ∈ S → a ≠ b →
                a ∈ badNeighOf T part u → b ∈ badNeighOf T part u →
                ({e1, e2} : Finset (Fin n × Fin n)) =
                  {if u.val < a.val then (u, a) else (a, u), if u.val < b.val then (u, b) else (b, u)} →
                ∃ t ∈ ordPath2 S,
                  ({e1, e2} : Finset (Fin n × Fin n)) =
                    {if t.1.val < t.2.1.val then (t.1, t.2.1) else (t.2.1, t.1),
                     if t.1.val < t.2.2.val then (t.1, t.2.2) else (t.2.2, t.1)} := by
              intro u a b huS haS hbS hab haB hbB hEq
              rcases lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with hlt | hgt
              · exact ⟨(u, a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS, haS, hbS, hlt, haB, hbB⟩, hEq⟩
              · exact ⟨(u, b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS, hbS, haS, hgt, hbB, haB⟩, by rw [hEq, Finset.pair_comm]⟩
            rcases hsh with h | h | h | h
            · have hne : e1.2 ≠ e2.2 := fun h2 => he12 (Prod.ext h h2)
              exact hbuild e1.1 e1.2 e2.2 he11S he12S he22S hne hb1'.1 (h ▸ hb2'.1) (by
                have h2 : e1.1.val < e2.2.val := h ▸ hlt2
                rw [if_pos hlt1, if_pos h2, show (e1.1, e1.2) = e1 from rfl, show (e1.1, e2.2) = e2 from Prod.ext h rfl])
            · have hne : e1.2 ≠ e2.1 := fun h2 => by
                have hv1 := congrArg Fin.val h; have hv2 := congrArg Fin.val h2; omega
              exact hbuild e1.1 e1.2 e2.1 he11S he12S he21S hne hb1'.1 (h ▸ hb2'.2) (by
                have h2 : ¬ (e1.1.val < e2.1.val) := by have hv := congrArg Fin.val h; omega
                rw [if_pos hlt1, if_neg h2, show (e1.1, e1.2) = e1 from rfl, show (e2.1, e1.1) = e2 from Prod.ext rfl h])
            · have hne : e1.1 ≠ e2.2 := fun h2 => by
                have hv1 := congrArg Fin.val h; have hv2 := congrArg Fin.val h2; omega
              exact hbuild e1.2 e1.1 e2.2 he12S he11S he22S hne hb1'.2 (h ▸ hb2'.1) (by
                have h1 : ¬ (e1.2.val < e1.1.val) := by omega
                have h2 : e1.2.val < e2.2.val := h ▸ hlt2
                rw [if_neg h1, if_pos h2, show (e1.1, e1.2) = e1 from rfl, show (e1.2, e2.2) = e2 from Prod.ext h rfl])
            · have hne : e1.1 ≠ e2.1 := fun h2 => he12 (Prod.ext h2 h)
              exact hbuild e1.2 e1.1 e2.1 he12S he11S he21S hne hb1'.2 (h ▸ hb2'.2) (by
                have h1 : ¬ (e1.2.val < e1.1.val) := by omega
                have h2 : ¬ (e1.2.val < e2.1.val) := by have hv := congrArg Fin.val h; omega
                rw [if_neg h1, if_neg h2, show (e1.1, e1.2) = e1 from rfl, show (e2.1, e1.2) = e2 from Prod.ext rfl h])
          have hsub : NonDisj ⊆ (ordPath2 S).image fun t =>
              ({if t.1.val < t.2.1.val then (t.1, t.2.1) else (t.2.1, t.1),
                if t.1.val < t.2.2.val then (t.1, t.2.2) else (t.2.2, t.1)} : Finset (Fin n × Fin n)) := by
            intro P hP; rcases hinj_map P hP with ⟨t, ht, hEq⟩
            exact Finset.mem_image.mpr ⟨t, ht, hEq.symm⟩
          exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
        change (disjPairsIn S).card + NonDisj.card = Nat.choose (badIn S).card 2 at hsp
        omega
      -- Now split into `isRain S` vs `¬ isRain S`!
      by_cases hrain : isRain S
      · dsimp only [excess]; rw [if_pos hrain]
        by_cases hk3 : 3 ≤ (badIn S).card
        · -- For `k ≥ 3`: `k - 1 + 1_T ≤ k ≤ C(k, 2) ≤ |disjPairsIn S| + |ordPath2 S| ≤ 2*|disjPairsIn S| + ∑ p2W`!
          have hk_le_ch : (badIn S).card ≤ Nat.choose (badIn S).card 2 := by
            have h := Nat.choose_two_right (badIn S).card
            have h2 : 2 ≤ (badIn S).card - 1 := by omega
            have h3 : (badIn S).card * 2 ≤ (badIn S).card * ((badIn S).card - 1) := Nat.mul_le_mul_left _ h2
            rw [h]; omega
          have hsum_p2 : ((ordPath2 S).card : ℝ) ≤ ∑ t ∈ ordPath2 S, p2W S t.1 t.2.1 t.2.2 := by
            calc ((ordPath2 S).card : ℝ) = ∑ _t ∈ ordPath2 S, (1 : ℝ) := by simp
              _ ≤ ∑ t ∈ ordPath2 S, p2W S t.1 t.2.1 t.2.2 := Finset.sum_le_sum fun t ht => hp2_ge_1_of_rain hrain t ht
          have hchR : ((badIn S).card : ℝ) ≤ ((disjPairsIn S).card : ℝ) + ((ordPath2 S).card : ℝ) := by
            exact_mod_cast le_trans hk_le_ch hpairs_le
          split_ifs <;> linarith
        · -- `k = 2`: EITHER 1 disjoint pair (`2 * 1 = 2 ≥ 1 + 1_T`) OR 1 two-path `t ∈ ordPath2 S` (`p2W = 1 + 1_T`!)
          have hk_eq2 : (badIn S).card = 2 := by omega
          by_cases hdisj1 : 1 ≤ (disjPairsIn S).card
          · have h1R : (1 : ℝ) ≤ ((disjPairsIn S).card : ℝ) := by exact_mod_cast hdisj1
            rw [hk_eq2]; push_cast; split_ifs <;> linarith
          · have hdisj0 : (disjPairsIn S).card = 0 := by omega
            have hpath1 : 1 ≤ (ordPath2 S).card := by
              have hch : Nat.choose 2 2 = 1 := by decide
              rw [hk_eq2, hch, hdisj0, zero_add] at hpairs_le; exact hpairs_le
            rcases Finset.card_pos.mp (by omega : 0 < (ordPath2 S).card) with ⟨t, ht⟩
            have hsingle : p2W S t.1 t.2.1 t.2.2 ≤ ∑ t' ∈ ordPath2 S, p2W S t'.1 t'.2.1 t'.2.2 := by
              have h1 : ∑ t' ∈ ({t} : Finset (Fin n × Fin n × Fin n)), p2W S t'.1 t'.2.1 t'.2.2 ≤
                  ∑ t' ∈ ordPath2 S, p2W S t'.1 t'.2.1 t'.2.2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.singleton_subset_iff.mpr ht)
                  (fun t' _ _ => hp2W_nonneg t'.1 t'.2.1 t'.2.2)
              simpa only [Finset.sum_singleton] using h1
            -- If `¬ T.Induces T11 S`, then `excess S = 2 - 1 + 0 = 1 ≤ p2W` by `hp2_ge_1_of_rain`!
            -- If `T.Induces T11 S`, then `p2W = 2` (since the ONLY 2 bad edges in `S` are `(t.1, t.2.1)` and `(t.1, t.2.2)`!)!
            by_cases hT11 : T.Induces T11 S
            · rw [hk_eq2, if_pos hT11]; push_cast
              have hp2_ge2 : (2 : ℝ) ≤ p2W S t.1 t.2.1 t.2.2 := by
                rcases Finset.mem_filter.mp ht with ⟨_, huS, hw1S, hw2S, hlt12, hw1B, hw2B⟩
                have hne12 : t.2.1 ≠ t.2.2 := fun h => by rw [h] at hlt12; exact lt_irrefl _ hlt12
                have hneu1 : t.1 ≠ t.2.1 := fun h => (Finset.mem_filter.mp hw1B).2.1 (by rw [h])
                have hneu2 : t.1 ≠ t.2.2 := fun h => (Finset.mem_filter.mp hw2B).2.1 (by rw [h])
                have hw1_er : t.2.1 ∈ S.erase t.1 := Finset.mem_erase.mpr ⟨Ne.symm hneu1, hw1S⟩
                have hw2_er : t.2.2 ∈ (S.erase t.1).erase t.2.1 := Finset.mem_erase.mpr ⟨Ne.symm hne12, Finset.mem_erase.mpr ⟨Ne.symm hneu2, hw2S⟩⟩
                have hrem2 : (((S.erase t.1).erase t.2.1).erase t.2.2).card = 2 := by
                  rw [Finset.card_erase_of_mem hw2_er, Finset.card_erase_of_mem hw1_er, Finset.card_erase_of_mem huS, hScard]
                rcases Finset.card_eq_two.mp hrem2 with ⟨x, y, hxy, hrem_eq⟩
                have hx_er : x ∈ ((S.erase t.1).erase t.2.1).erase t.2.2 := hrem_eq.symm ▸ by simp
                have hy_er : y ∈ ((S.erase t.1).erase t.2.1).erase t.2.2 := hrem_eq.symm ▸ by simp
                have hxS : x ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx_er))
                have hyS : y ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy_er))
                have hSxy : ({t.1, t.2.1, t.2.2, x, y} : Finset (Fin n)) = S := by
                  have h1 : insert t.1 (insert t.2.1 (insert t.2.2 ({x, y} : Finset (Fin n)))) = S := by
                    rw [← hrem_eq, Finset.insert_erase hw2_er, Finset.insert_erase hw1_er, Finset.insert_erase huS]
                  simpa using h1
                have hSyx : ({t.1, t.2.1, t.2.2, y, x} : Finset (Fin n)) = S := by
                  rw [← hSxy]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
                  exact ⟨by rintro (rfl|rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl|rfl) <;> simp⟩
                -- Since `badIn S` has card 2, its ONLY 2 elements are the 2 edges `(t.1, t.2.1)` and `(t.1, t.2.2)`!
                let eA : Fin n × Fin n := if t.1.val < t.2.1.val then (t.1, t.2.1) else (t.2.1, t.1)
                let eB : Fin n × Fin n := if t.1.val < t.2.2.val then (t.1, t.2.2) else (t.2.2, t.1)
                have hmem_e : ∀ w : Fin n, w ∈ S → w ∈ badNeighOf T part t.1 →
                    (if t.1.val < w.val then (t.1, w) else (w, t.1)) ∈ badIn S := by
                  intro w hwS hwB
                  rcases (Finset.mem_filter.mp hwB).2 with ⟨hp, hb⟩
                  have hne : t.1 ≠ w := fun h => hp (by rw [h])
                  split_ifs with hlt
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hp, hb⟩, huS, hwS⟩
                  · have hgt : w.val < t.1.val := by have : t.1.val ≠ w.val := fun h => hne (Fin.ext h); omega
                    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, Ne.symm hp, flip_ne_adj' T part hp hb⟩, hwS, huS⟩
                have heAB : eA ≠ eB := by
                  intro hEq; dsimp only [eA, eB] at hEq
                  split_ifs at hEq with h1 h2 h2
                  · exact hne12 (Prod.mk.inj hEq).2
                  · have hv := congrArg Fin.val (Prod.mk.inj hEq).1; omega
                  · have hv := congrArg Fin.val (Prod.mk.inj hEq).2; omega
                  · exact hne12 (Prod.mk.inj hEq).1
                have hbad_eq : badIn S = {eA, eB} := Finset.eq_of_subset_of_card_le
                  (fun e he => by simp at he; rcases he with rfl | rfl; exact hmem_e _ hw1S hw1B; exact hmem_e _ hw2S hw2B)
                  (by rw [hk_eq2]; simp [heAB]) |>.symm
                -- Show `twoPathTotalWeight (part t.1) (part t.2.1) (part t.2.2) (part a) (part b) = 2` for both `(x, y)` and `(y, x)`!
                have htw2_of : ∀ a b : Fin n,
                    a ∈ ((S.erase t.1).erase t.2.1).erase t.2.2 →
                    b ∈ ((S.erase t.1).erase t.2.1).erase t.2.2 → a ≠ b →
                    twoPathTotalWeight (part t.1) (part t.2.1) (part t.2.2) (part a) (part b) = 2 := by
                  intro a b ha_er hb_er hab
                  have haS : a ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha_er))
                  have hbS : b ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb_er))
                  let f5 : Fin 5 → Fin n | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2 | 3 => a | 4 => b
                  have hf5 : Function.Injective f5 := by
                    intro p q hpq; fin_cases p <;> fin_cases q <;> simp [f5] at hpq ⊢ <;>
                      first | rfl | exact absurd hpq hneu1 | exact absurd hpq.symm hneu1 | exact absurd hpq hneu2 | exact absurd hpq.symm hneu2 |
                              exact absurd hpq hne12 | exact absurd hpq.symm hne12 | exact absurd hpq hab | exact absurd hpq.symm hab |
                              exact absurd hpq (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha_er))).1 |
                              exact absurd hpq.symm (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha_er))).1 |
                              exact absurd hpq (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha_er)).1 |
                              exact absurd hpq.symm (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha_er)).1 |
                              exact absurd hpq (Finset.mem_erase.mp ha_er).1 | exact absurd hpq.symm (Finset.mem_erase.mp ha_er).1 |
                              exact absurd hpq (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb_er))).1 |
                              exact absurd hpq.symm (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb_er))).1 |
                              exact absurd hpq (Finset.mem_erase.mp (Finset.mem_of_mem_erase hb_er)).1 |
                              exact absurd hpq.symm (Finset.mem_erase.mp (Finset.mem_of_mem_erase hb_er)).1 |
                              exact absurd hpq (Finset.mem_erase.mp hb_er).1 | exact absurd hpq.symm (Finset.mem_erase.mp hb_er).1
                  have himg : Finset.univ.image f5 = S := by
                    apply Finset.eq_of_subset_of_card_le
                    · intro z hz; rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩; fin_cases k <;> assumption
                    · rw [hScard, Finset.card_image_of_injective _ hf5, Finset.card_fin]
                  have ht11 := (induces_T11_iff_isT11Fn T S f5 hf5 himg).mp hT11
                  have hp_dist : part t.1 ≠ part t.2.1 ∧ part t.1 ≠ part t.2.2 ∧ part t.1 ≠ part a ∧ part t.1 ≠ part b ∧
                      part t.2.1 ≠ part t.2.2 ∧ part t.2.1 ≠ part a ∧ part t.2.1 ≠ part b ∧ part t.2.2 ≠ part a ∧
                      part t.2.2 ≠ part b ∧ part a ≠ part b :=
                    ⟨fun h => hneu1 (hrain _ huS _ hw1S h), fun h => hneu2 (hrain _ huS _ hw2S h),
                     fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha_er))).1 (hrain _ haS _ huS h.symm),
                     fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb_er))).1 (hrain _ hbS _ huS h.symm),
                     fun h => hne12 (hrain _ hw1S _ hw2S h),
                     fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha_er)).1 (hrain _ haS _ hw1S h.symm),
                     fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase hb_er)).1 (hrain _ hbS _ hw1S h.symm),
                     fun h => (Finset.mem_erase.mp ha_er).1 (hrain _ haS _ hw2S h.symm),
                     fun h => (Finset.mem_erase.mp hb_er).1 (hrain _ hbS _ hw2S h.symm),
                     fun h => hab (hrain _ haS _ hbS h)⟩
                  unfold twoPathTotalWeight
                  have hisR : (part t.1 != part t.2.1 && part t.1 != part t.2.2 && part t.1 != part a && part t.1 != part b &&
                      part t.2.1 != part t.2.2 && part t.2.1 != part a && part t.2.1 != part b && part t.2.2 != part a &&
                      part t.2.2 != part b && part a != part b) = true := by simp [hp_dist]
                  simp only [hisR, ↓reduceIte]
                  rw [if_pos (by
                    convert ht11 using 2; symm
                    funext p q
                    by_cases hpq : p = q
                    · subst hpq; simp [Tournament.induced, T.irrefl]
                    · have hne_fg : f5 p ≠ f5 q := hf5.ne hpq
                      have hpS : f5 p ∈ S := himg ▸ Finset.mem_image_of_mem f5 (Finset.mem_univ p)
                      have hqS : f5 q ∈ S := himg ▸ Finset.mem_image_of_mem f5 (Finset.mem_univ q)
                      have hne_part : part (f5 p) ≠ part (f5 q) := fun h => hne_fg (hrain _ hpS _ hqS h)
                      have hbeq : (p == q) = false := beq_false_of_ne hpq
                      simp only [Tournament.induced, hbeq, Bool.false_eq_true, ↓reduceIte]
                      by_cases hfl : ((p == 0 && q == 1) || (p == 1 && q == 0) || (p == 0 && q == 2) || (p == 2 && q == 0)) = true
                      · rw [if_pos hfl]
                        suffices h : T.adj (f5 p) (f5 q) = !P7.adj (part (f5 p)) (part (f5 q)) by
                          exact h.trans (congrArg Bool.not (congrArg₂ P7.adj (by fin_cases p <;> rfl) (by fin_cases q <;> rfl)))
                        have hbad_pq : T.adj (f5 p) (f5 q) ≠ P7.adj (part (f5 p)) (part (f5 q)) := by
                          have h1 := (Finset.mem_filter.mp hw1B).2.2
                          have h2 := (Finset.mem_filter.mp hw2B).2.2
                          fin_cases p <;> fin_cases q <;> simp at hfl
                          · exact h1
                          · exact h2
                          · exact flip_ne_adj' T part (Finset.mem_filter.mp hw1B).2.1 h1
                          · exact flip_ne_adj' T part (Finset.mem_filter.mp hw2B).2.1 h2
                        exact ne_bool_eq_not hbad_pq
                      · rw [if_neg hfl]
                        suffices h : T.adj (f5 p) (f5 q) = P7.adj (part (f5 p)) (part (f5 q)) by
                          exact h.trans (congrArg₂ P7.adj (by fin_cases p <;> rfl) (by fin_cases q <;> rfl))
                        by_contra hbad'
                        have hnot_pair : ({f5 p, f5 q} : Finset (Fin n)) ≠ {t.1, t.2.1} ∧ ({f5 p, f5 q} : Finset (Fin n)) ≠ {t.1, t.2.2} := by
                          have : ∀ u1 u2 : Fin 5, u1 ≠ u2 → ({f5 p, f5 q} : Finset (Fin n)) = {f5 u1, f5 u2} → (p = u1 ∧ q = u2) ∨ (p = u2 ∧ q = u1) := by
                            intro u1 u2 _ hEq
                            have m1 : f5 p ∈ ({f5 u1, f5 u2} : Finset (Fin n)) := hEq ▸ by simp
                            have m2 : f5 q ∈ ({f5 u1, f5 u2} : Finset (Fin n)) := hEq ▸ by simp
                            simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2
                            rcases m1 with h1 | h1 <;> rcases m2 with h2 | h2
                            · exact absurd (hf5 (h1.trans h2.symm)) hpq
                            · exact Or.inl ⟨hf5 h1, hf5 h2⟩
                            · exact Or.inr ⟨hf5 h1, hf5 h2⟩
                            · exact absurd (hf5 (h1.trans h2.symm)) hpq
                          constructor <;> intro hEq
                          · rcases this 0 1 (by decide) hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hfl
                          · rcases this 0 2 (by decide) hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hfl
                        have heA_set : ({eA.1, eA.2} : Finset (Fin n)) = {t.1, t.2.1} := by dsimp [eA]; split_ifs <;> [rfl; exact Finset.pair_comm _ _]
                        have heB_set : ({eB.1, eB.2} : Finset (Fin n)) = {t.1, t.2.2} := by dsimp [eB]; split_ifs <;> [rfl; exact Finset.pair_comm _ _]
                        rcases lt_or_gt_of_ne (fun h => hne_fg (Fin.ext h)) with hlt' | hgt'
                        · have hm : (f5 p, f5 q) ∈ badIn S := Finset.mem_filter.mpr
                            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt', hne_part, hbad'⟩, hpS, hqS⟩
                          rw [hbad_eq, Finset.mem_insert, Finset.mem_singleton] at hm
                          rcases hm with h1 | h2
                          · exact hnot_pair.1 (by rw [← heA_set, ← h1])
                          · exact hnot_pair.2 (by rw [← heB_set, ← h2])
                        · have hbad'' : T.adj (f5 q) (f5 p) ≠ P7.adj (part (f5 q)) (part (f5 p)) := flip_ne_adj' T part hne_part hbad'
                          have hm : (f5 q, f5 p) ∈ badIn S := Finset.mem_filter.mpr
                            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt', Ne.symm hne_part, hbad''⟩, hqS, hpS⟩
                          rw [hbad_eq, Finset.mem_insert, Finset.mem_singleton] at hm
                          rcases hm with h1 | h2
                          · exact hnot_pair.1 (by rw [← heA_set, Finset.pair_comm, ← h1])
                          · exact hnot_pair.2 (by rw [← heB_set, Finset.pair_comm, ← h2]))]
                have htw2_xy := htw2_of x y hx_er hy_er hxy
                have htw2_yx := htw2_of y x hy_er hx_er (Ne.symm hxy)
                have hmem1 : (x, y) ∈ (Finset.univ : Finset (Fin n × Fin n)).filter fun xy =>
                    xy.1 ≠ xy.2 ∧ xy.1 ≠ t.1 ∧ xy.1 ≠ t.2.1 ∧ xy.1 ≠ t.2.2 ∧ xy.2 ≠ t.1 ∧ xy.2 ≠ t.2.1 ∧ xy.2 ≠ t.2.2 ∧
                    ({t.1, t.2.1, t.2.2, xy.1, xy.2} : Finset (Fin n)) = S :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy,
                    (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx_er))).1,
                    (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx_er)).1, (Finset.mem_erase.mp hx_er).1,
                    (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy_er))).1,
                    (Finset.mem_erase.mp (Finset.mem_of_mem_erase hy_er)).1, (Finset.mem_erase.mp hy_er).1, hSxy⟩
                have hmem2 : (y, x) ∈ (Finset.univ : Finset (Fin n × Fin n)).filter fun xy =>
                    xy.1 ≠ xy.2 ∧ xy.1 ≠ t.1 ∧ xy.1 ≠ t.2.1 ∧ xy.1 ≠ t.2.2 ∧ xy.2 ≠ t.1 ∧ xy.2 ≠ t.2.1 ∧ xy.2 ≠ t.2.2 ∧
                    ({t.1, t.2.1, t.2.2, xy.1, xy.2} : Finset (Fin n)) = S :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hxy,
                    (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy_er))).1,
                    (Finset.mem_erase.mp (Finset.mem_of_mem_erase hy_er)).1, (Finset.mem_erase.mp hy_er).1,
                    (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx_er))).1,
                    (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx_er)).1, (Finset.mem_erase.mp hx_er).1, hSyx⟩
                have hsub2 : ({(x, y), (y, x)} : Finset (Fin n × Fin n)) ⊆ _ := fun p hp => by
                  simp at hp; rcases hp with rfl | rfl; exact hmem1; exact hmem2
                have hge2 := Finset.sum_le_sum_of_subset_of_nonneg
                  (f := fun xy : Fin n × Fin n => (twoPathTotalWeight (part t.1) (part t.2.1) (part t.2.2) (part xy.1) (part xy.2) : ℝ) / 2)
                  hsub2 (fun _ _ _ => div_nonneg (Nat.cast_nonneg _) (by norm_num))
                have hne_pair : (x, y) ≠ (y, x) := fun h => hxy (Prod.mk.inj h).1
                simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_singleton, hne_pair, not_false_eq_true] at hge2
                rw [htw2_xy, htw2_yx] at hge2
                dsimp only [p2W]; norm_num at hge2 ⊢; linarith
              linarith
            · rw [hk_eq2, if_neg hT11]; push_cast
              have := hp2_ge_1_of_rain hrain t ht; linarith
      · -- `¬ isRain S`: `excess S = if T.Induces T11 S then 1 else 0`!
        dsimp only [excess]; rw [if_neg hrain]
        by_cases hT11 : T.Induces T11 S
        · rw [if_pos hT11]
          -- Case split: either `disjPairsIn S` nonempty (gives `≥ 2 ≥ 1`), OR `star3In S` nonempty (gives `≥ 1`),
          -- OR ALL bad edges in `S` lie inside a triangle `{u, w1, w2}` (`badIn S ⊆ pairs({u, w1, w2})`)!
          -- In that final case, `twoPathCanT11_of_adj` proves `twoPathTotalWeight = 1`, so `p2W ≥ 1`!
          by_cases hdisj1 : 1 ≤ (disjPairsIn S).card
          · have h1R : (1 : ℝ) ≤ ((disjPairsIn S).card : ℝ) := by exact_mod_cast hdisj1
            linarith
          · by_cases hstar1 : 1 ≤ (star3In S).card
            · have h1R : (1 : ℝ) ≤ ((star3In S).card : ℝ) := by exact_mod_cast hstar1
              linarith
            · have hdisj0 : (disjPairsIn S).card = 0 := by omega
              have hstar0 : (star3In S).card = 0 := by omega
              have hch1 : 1 ≤ Nat.choose (badIn S).card 2 := by
                have h := Nat.choose_two_right (badIn S).card
                have h2 : 1 ≤ (badIn S).card - 1 := by omega
                have h3 : 2 * 1 ≤ (badIn S).card * ((badIn S).card - 1) := Nat.mul_le_mul hk2 h2
                rw [h]; omega
              have hpath1 : 1 ≤ (ordPath2 S).card := by omega
              rcases Finset.card_pos.mp (by omega : 0 < (ordPath2 S).card) with ⟨t, ht⟩
              have hsingle : p2W S t.1 t.2.1 t.2.2 ≤ ∑ t' ∈ ordPath2 S, p2W S t'.1 t'.2.1 t'.2.2 := by
                have h1 : ∑ t' ∈ ({t} : Finset (Fin n × Fin n × Fin n)), p2W S t'.1 t'.2.1 t'.2.2 ≤
                    ∑ t' ∈ ordPath2 S, p2W S t'.1 t'.2.1 t'.2.2 :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.singleton_subset_iff.mpr ht)
                    (fun t' _ _ => hp2W_nonneg t'.1 t'.2.1 t'.2.2)
                simpa only [Finset.sum_singleton] using h1
              rcases Finset.mem_filter.mp ht with ⟨_, huS, hw1S, hw2S, hlt12, hw1B, hw2B⟩
              have hne12 : t.2.1 ≠ t.2.2 := fun h => by rw [h] at hlt12; exact lt_irrefl _ hlt12
              have hneu1 : t.1 ≠ t.2.1 := fun h => (Finset.mem_filter.mp hw1B).2.1 (by rw [h])
              have hneu2 : t.1 ≠ t.2.2 := fun h => (Finset.mem_filter.mp hw2B).2.1 (by rw [h])
              have hw1_er : t.2.1 ∈ S.erase t.1 := Finset.mem_erase.mpr ⟨Ne.symm hneu1, hw1S⟩
              have hw2_er : t.2.2 ∈ (S.erase t.1).erase t.2.1 := Finset.mem_erase.mpr ⟨Ne.symm hne12, Finset.mem_erase.mpr ⟨Ne.symm hneu2, hw2S⟩⟩
              have hrem2 : (((S.erase t.1).erase t.2.1).erase t.2.2).card = 2 := by
                rw [Finset.card_erase_of_mem hw2_er, Finset.card_erase_of_mem hw1_er, Finset.card_erase_of_mem huS, hScard]
              rcases Finset.card_eq_two.mp hrem2 with ⟨x, y, hxy, hrem_eq⟩
              have hx_er : x ∈ ((S.erase t.1).erase t.2.1).erase t.2.2 := hrem_eq.symm ▸ by simp
              have hy_er : y ∈ ((S.erase t.1).erase t.2.1).erase t.2.2 := hrem_eq.symm ▸ by simp
              have hxS : x ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx_er))
              have hyS : y ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy_er))
              have hSxy : ({t.1, t.2.1, t.2.2, x, y} : Finset (Fin n)) = S := by
                have h1 : insert t.1 (insert t.2.1 (insert t.2.2 ({x, y} : Finset (Fin n)))) = S := by
                  rw [← hrem_eq, Finset.insert_erase hw2_er, Finset.insert_erase hw1_er, Finset.insert_erase huS]
                simpa using h1
              have hSyx : ({t.1, t.2.1, t.2.2, y, x} : Finset (Fin n)) = S := by
                rw [← hSxy]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
                exact ⟨by rintro (rfl|rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl|rfl) <;> simp⟩
              -- Since `disjPairsIn S = ∅` and `star3In S = ∅`, NO bad edge in `S` can touch `x` or `y`!
              have hno_bad_xy : ∀ z ∈ ({x, y} : Finset (Fin n)), ∀ q ∈ S, part z ≠ part q → T.adj z q = P7.adj (part z) (part q) := by
                intro z hz q hq hpzq
                by_contra hbad_zq
                have hne_zq : z ≠ q := fun h => hpzq (by rw [h])
                have hzS : z ∈ S := by simp at hz; rcases hz with rfl | rfl <;> assumption
                have hzne : z ≠ t.1 ∧ z ≠ t.2.1 ∧ z ≠ t.2.2 := by
                  simp at hz; rcases hz with rfl | rfl
                  · exact ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx_er))).1,
                           (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx_er)).1, (Finset.mem_erase.mp hx_er).1⟩
                  · exact ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy_er))).1,
                           (Finset.mem_erase.mp (Finset.mem_of_mem_erase hy_er)).1, (Finset.mem_erase.mp hy_er).1⟩
                have hmk_e : ∀ a b : Fin n, a ∈ S → b ∈ S → part a ≠ part b → T.adj a b ≠ P7.adj (part a) (part b) →
                    (if a.val < b.val then (a, b) else (b, a)) ∈ badIn S := by
                  intro a b haS hbS hp hb
                  have hne : a ≠ b := fun h => hp (by rw [h])
                  split_ifs with hlt
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hp, hb⟩, haS, hbS⟩
                  · have hgt : b.val < a.val := by have : a.val ≠ b.val := fun h => hne (Fin.ext h); omega
                    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, Ne.symm hp, flip_ne_adj' T part hp hb⟩, hbS, haS⟩
                have ezq_mem := hmk_e z q hzS hq hpzq hbad_zq
                have e1_mem := hmk_e t.1 t.2.1 huS hw1S (Finset.mem_filter.mp hw1B).2.1 (Finset.mem_filter.mp hw1B).2.2
                have e2_mem := hmk_e t.1 t.2.2 huS hw2S (Finset.mem_filter.mp hw2B).2.1 (Finset.mem_filter.mp hw2B).2.2
                -- If `q = t.1`, then `t.1` has 3 bad neighbors `{t.2.1, t.2.2, z}` in `S` -> `star3In S` nonempty!
                by_cases hqt1 : q = t.1
                · subst hqt1
                  have hzB : z ∈ badNeighOf T part t.1 :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hpzq, flip_ne_adj' T part hpzq hbad_zq⟩
                  have hst_mem : (t.1, ({t.2.1, t.2.2, z} : Finset (Fin n))) ∈ star3In S :=
                    Finset.mem_biUnion.mpr ⟨t.1, Finset.mem_univ _, Finset.mem_image.mpr ⟨{t.2.1, t.2.2, z},
                      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun v hv => by
                          simp at hv; rcases hv with rfl | rfl | rfl <;> assumption,
                        by simp [hne12, Ne.symm hzne.2.1, Ne.symm hzne.2.2]⟩, huS,
                        fun v hv => by simp at hv; rcases hv with rfl | rfl | rfl <;> assumption⟩, rfl⟩⟩
                  have := Finset.card_pos.mpr ⟨_, hst_mem⟩; omega
                · -- Otherwise `q ≠ t.1`, so `ezq` is disjoint from EITHER `e1 = {t.1, t.2.1}` OR `e2 = {t.1, t.2.2}` -> `disjPairsIn S` nonempty!
                  have hdisj_ex : ∃ e0 ∈ badIn S,
                      let ezq := if z.val < q.val then (z, q) else (q, z)
                      e0 ≠ ezq ∧ e0.1 ≠ ezq.1 ∧ e0.1 ≠ ezq.2 ∧ e0.2 ≠ ezq.1 ∧ e0.2 ≠ ezq.2 := by
                    by_cases hqw1 : q = t.2.1
                    · refine ⟨if t.1.val < t.2.2.val then (t.1, t.2.2) else (t.2.2, t.1), e2_mem, ?_⟩
                      have hne_q2 : q ≠ t.2.2 := hqw1 ▸ hne12
                      dsimp only; split_ifs <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩
                      all_goals first
                        | exact fun h => hzne.1 (Prod.mk.inj h).1.symm | exact fun h => hzne.2.2 (Prod.mk.inj h).1.symm
                        | exact fun h => hqt1 (Prod.mk.inj h).1.symm | exact fun h => hne_q2 (Prod.mk.inj h).1.symm
                        | exact Ne.symm hzne.1 | exact hzne.1 | exact Ne.symm hqt1 | exact hqt1
                        | exact Ne.symm hzne.2.2 | exact hzne.2.2 | exact Ne.symm hne_q2 | exact hne_q2
                    · refine ⟨if t.1.val < t.2.1.val then (t.1, t.2.1) else (t.2.1, t.1), e1_mem, ?_⟩
                      dsimp only; split_ifs <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩
                      all_goals first
                        | exact fun h => hzne.1 (Prod.mk.inj h).1.symm | exact fun h => hzne.2.1 (Prod.mk.inj h).1.symm
                        | exact fun h => hqt1 (Prod.mk.inj h).1.symm | exact fun h => hqw1 (Prod.mk.inj h).1.symm
                        | exact Ne.symm hzne.1 | exact hzne.1 | exact Ne.symm hqt1 | exact hqt1
                        | exact Ne.symm hzne.2.1 | exact hzne.2.1 | exact Ne.symm hqw1 | exact hqw1
                  rcases hdisj_ex with ⟨e0, he0, hne0, h1, h2, h3, h4⟩
                  let ezq := if z.val < q.val then (z, q) else (q, z)
                  have hd_mem : ({e0, ezq} : Finset (Fin n × Fin n)) ∈ disjPairsIn S :=
                    Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun e he => by simp at he; rcases he with rfl | rfl <;> assumption,
                      Finset.card_pair hne0⟩, e0, by simp, ezq, by simp, hne0, h1, h2, h3, h4⟩
                  have := Finset.card_pos.mpr ⟨_, hd_mem⟩; omega
              -- Now invoke `twoPathCanT11_of_adj` for both `(x, y)` and `(y, x)`!
              have htw1_of : ∀ a b : Fin n,
                  a ∈ ((S.erase t.1).erase t.2.1).erase t.2.2 →
                  b ∈ ((S.erase t.1).erase t.2.1).erase t.2.2 → a ≠ b →
                  ({t.1, t.2.1, t.2.2, a, b} : Finset (Fin n)) = S →
                  a ∈ ({x, y} : Finset (Fin n)) → b ∈ ({x, y} : Finset (Fin n)) →
                  twoPathTotalWeight (part t.1) (part t.2.1) (part t.2.2) (part a) (part b) = 1 := by
                intro a b ha_er hb_er hab hSab ha_xy hb_xy
                have haS : a ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha_er))
                have hbS : b ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb_er))
                let f5 : Fin 5 → Fin n | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2 | 3 => a | 4 => b
                have hf5 : Function.Injective f5 := by
                  intro p q hpq; fin_cases p <;> fin_cases q <;> simp [f5] at hpq ⊢ <;>
                    first | rfl | exact absurd hpq hneu1 | exact absurd hpq.symm hneu1 | exact absurd hpq hneu2 | exact absurd hpq.symm hneu2 |
                            exact absurd hpq hne12 | exact absurd hpq.symm hne12 | exact absurd hpq hab | exact absurd hpq.symm hab |
                            exact absurd hpq (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha_er))).1 |
                            exact absurd hpq.symm (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha_er))).1 |
                            exact absurd hpq (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha_er)).1 |
                            exact absurd hpq.symm (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha_er)).1 |
                            exact absurd hpq (Finset.mem_erase.mp ha_er).1 | exact absurd hpq.symm (Finset.mem_erase.mp ha_er).1 |
                            exact absurd hpq (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb_er))).1 |
                            exact absurd hpq.symm (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb_er))).1 |
                            exact absurd hpq (Finset.mem_erase.mp (Finset.mem_of_mem_erase hb_er)).1 |
                            exact absurd hpq.symm (Finset.mem_erase.mp (Finset.mem_of_mem_erase hb_er)).1 |
                            exact absurd hpq (Finset.mem_erase.mp hb_er).1 | exact absurd hpq.symm (Finset.mem_erase.mp hb_er).1
                have himg : Finset.univ.image f5 = S := by
                  apply Finset.eq_of_subset_of_card_le
                  · intro z hz; rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩; fin_cases k <;> assumption
                  · rw [hScard, Finset.card_image_of_injective _ hf5, Finset.card_fin]
                have ht11 := (induces_T11_iff_isT11Fn T S f5 hf5 himg).mp hT11
                have hnonRain5 : ¬ (part t.1 ≠ part t.2.1 ∧ part t.1 ≠ part t.2.2 ∧ part t.1 ≠ part a ∧ part t.1 ≠ part b ∧
                    part t.2.1 ≠ part t.2.2 ∧ part t.2.1 ≠ part a ∧ part t.2.1 ≠ part b ∧ part t.2.2 ≠ part a ∧
                    part t.2.2 ≠ part b ∧ part a ≠ part b) := by
                  intro hd; apply hrain; intro v hv w hw hp
                  rw [← hSab] at hv hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
                  rcases hv with rfl | rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl | rfl <;>
                    first | rfl | exact absurd hp hd.1 | exact absurd hp.symm hd.1 | exact absurd hp hd.2.1 | exact absurd hp.symm hd.2.1
                          | exact absurd hp hd.2.2.1 | exact absurd hp.symm hd.2.2.1 | exact absurd hp hd.2.2.2.1 | exact absurd hp.symm hd.2.2.2.1
                          | exact absurd hp hd.2.2.2.2.1 | exact absurd hp.symm hd.2.2.2.2.1 | exact absurd hp hd.2.2.2.2.2.1 | exact absurd hp.symm hd.2.2.2.2.2.1
                          | exact absurd hp hd.2.2.2.2.2.2.1 | exact absurd hp.symm hd.2.2.2.2.2.2.1 | exact absurd hp hd.2.2.2.2.2.2.2.1 | exact absurd hp.symm hd.2.2.2.2.2.2.2.1
                          | exact absurd hp hd.2.2.2.2.2.2.2.2.1 | exact absurd hp.symm hd.2.2.2.2.2.2.2.2.1 | exact absurd hp hd.2.2.2.2.2.2.2.2.2 | exact absurd hp.symm hd.2.2.2.2.2.2.2.2.2
                have hcan : twoPathCanT11 (part t.1) (part t.2.1) (part t.2.2) (part a) (part b) = true :=
                  twoPathCanT11_of_adj (part t.1) (part t.2.1) (part t.2.2) (part a) (part b) (T.induced f5 hf5).adj hnonRain5
                    (fun p => (T.induced f5 hf5).irrefl p)
                    (fun p q hpq => (T.induced f5 hf5).total q p (Ne.symm hpq))
                    (ne_bool_eq_not (Finset.mem_filter.mp hw1B).2.2)
                    (ne_bool_eq_not (Finset.mem_filter.mp hw2B).2.2)
                    (by
                      intro p q hpq h1 h2 h3 parts hpne
                      have hrev : ∀ z ∈ ({x, y} : Finset (Fin n)), ∀ q' ∈ S, part q' ≠ part z → T.adj q' z = P7.adj (part q') (part z) := by
                        intro z hz q' hq' hne'
                        have hcl := hno_bad_xy z hz q' hq' (Ne.symm hne')
                        have hne_v : z ≠ q' := fun h => hne' (by rw [h])
                        rw [T.total q' z (Ne.symm hne_v), P7.total (part q') (part z) hne', hcl]
                      fin_cases p <;> fin_cases q <;> simp [Tournament.induced, f5, parts] at hpq h1 h2 h3 hpne ⊢
                      all_goals first
                        | exact hrev a ha_xy _ (by assumption) hpne
                        | exact hrev b hb_xy _ (by assumption) hpne
                        | exact hno_bad_xy a ha_xy _ (by assumption) hpne)
                    ht11
                unfold twoPathTotalWeight
                have hisRF : (part t.1 != part t.2.1 && part t.1 != part t.2.2 && part t.1 != part a && part t.1 != part b &&
                    part t.2.1 != part t.2.2 && part t.2.1 != part a && part t.2.1 != part b && part t.2.2 != part a &&
                    part t.2.2 != part b && part a != part b) = false := by
                  by_contra ht'; have htr := Bool.eq_true_of_not_eq_false ht'
                  simp only [Bool.and_eq_true, bne_iff_ne] at htr
                  exact hnonRain5 ⟨htr.1.1.1.1.1.1.1.1.1, htr.1.1.1.1.1.1.1.1.2, htr.1.1.1.1.1.1.1.2, htr.1.1.1.1.1.1.2,
                    htr.1.1.1.1.1.2, htr.1.1.1.1.2, htr.1.1.1.2, htr.1.1.2, htr.1.2, htr.2⟩
                rw [if_neg (by simp [hisRF]), if_pos hcan]
              have htw1_xy := htw1_of x y hx_er hy_er hxy hSxy (by simp) (by simp)
              have htw1_yx := htw1_of y x hy_er hx_er (Ne.symm hxy) hSyx (by simp) (by simp)
              have hmem1 : (x, y) ∈ (Finset.univ : Finset (Fin n × Fin n)).filter fun xy =>
                  xy.1 ≠ xy.2 ∧ xy.1 ≠ t.1 ∧ xy.1 ≠ t.2.1 ∧ xy.1 ≠ t.2.2 ∧ xy.2 ≠ t.1 ∧ xy.2 ≠ t.2.1 ∧ xy.2 ≠ t.2.2 ∧
                  ({t.1, t.2.1, t.2.2, xy.1, xy.2} : Finset (Fin n)) = S :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy,
                  (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx_er))).1,
                  (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx_er)).1, (Finset.mem_erase.mp hx_er).1,
                  (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy_er))).1,
                  (Finset.mem_erase.mp (Finset.mem_of_mem_erase hy_er)).1, (Finset.mem_erase.mp hy_er).1, hSxy⟩
              have hmem2 : (y, x) ∈ (Finset.univ : Finset (Fin n × Fin n)).filter fun xy =>
                  xy.1 ≠ xy.2 ∧ xy.1 ≠ t.1 ∧ xy.1 ≠ t.2.1 ∧ xy.1 ≠ t.2.2 ∧ xy.2 ≠ t.1 ∧ xy.2 ≠ t.2.1 ∧ xy.2 ≠ t.2.2 ∧
                  ({t.1, t.2.1, t.2.2, xy.1, xy.2} : Finset (Fin n)) = S :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hxy,
                  (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy_er))).1,
                  (Finset.mem_erase.mp (Finset.mem_of_mem_erase hy_er)).1, (Finset.mem_erase.mp hy_er).1,
                  (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx_er))).1,
                  (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx_er)).1, (Finset.mem_erase.mp hx_er).1, hSyx⟩
              have hsub2 : ({(x, y), (y, x)} : Finset (Fin n × Fin n)) ⊆ _ := fun p hp => by
                simp at hp; rcases hp with rfl | rfl; exact hmem1; exact hmem2
              have hge2 := Finset.sum_le_sum_of_subset_of_nonneg
                (f := fun xy : Fin n × Fin n => (twoPathTotalWeight (part t.1) (part t.2.1) (part t.2.2) (part xy.1) (part xy.2) : ℝ) / 2)
                hsub2 (fun _ _ _ => div_nonneg (Nat.cast_nonneg _) (by norm_num))
              have hne_pair : (x, y) ≠ (y, x) := fun h => hxy (Prod.mk.inj h).1
              simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_singleton, hne_pair, not_false_eq_true] at hge2
              rw [htw1_xy, htw1_yx] at hge2
              have hp2_ge1 : (1 : ℝ) ≤ p2W S t.1 t.2.1 t.2.2 := by dsimp only [p2W]; norm_num at hge2 ⊢; linarith
              linarith
        · rw [if_neg hT11]; linarith
    -- Now sum `hpt_K2` over `S ∈ K2` and bound each of the 3 global sums!
    -- Sum 1 (`disjPairsIn`): `∑_{S ∈ K2} (disjPairsIn S).card ≤ C(|Ebad|, 2) * n ≤ (1/2) * |Ebad|^2 * n` -> `6 * 2 * ... ≤ 3 * eaA * |Ebad| * n^3`!
    have hSum1 : 6 * (∑ S ∈ K2, 2 * ((disjPairsIn S).card : ℝ)) ≤ (Ebad.card : ℝ) * (n : ℝ) ^ 3 * (3 * eaA) := by
      let AllDisj := (Ebad.powersetCard 2).filter fun P =>
        ∃ e1 ∈ P, ∃ e2 ∈ P, e1 ≠ e2 ∧ e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2
      have hnat : ∑ S ∈ K2, (disjPairsIn S).card ≤ AllDisj.card * n := by
        have h1 : ∑ S ∈ K2, (disjPairsIn S).card = ∑ S ∈ K2, ∑ P ∈ AllDisj, if P ∈ disjPairsIn S then 1 else 0 := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [← Finset.card_filter]; congr 1; ext P
          simp only [disjPairsIn, AllDisj, Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨fun ⟨⟨hs, hc⟩, hex⟩ => ⟨⟨⟨Finset.Subset.trans hs (Finset.filter_subset _ _), hc⟩, hex⟩, ⟨hs, hc⟩, hex⟩,
                 fun ⟨_, h⟩ => h⟩
        rw [h1, Finset.sum_comm]
        calc ∑ P ∈ AllDisj, ∑ S ∈ K2, (if P ∈ disjPairsIn S then 1 else 0)
            ≤ ∑ _P ∈ AllDisj, n := Finset.sum_le_sum fun P hP => by
                rcases (Finset.mem_filter.mp hP).2 with ⟨e1, he1, e2, he2, hne12, d1, d2, d3, d4⟩
                rw [← Finset.card_filter]
                have hcov : (K2.filter fun S => P ∈ disjPairsIn S) ⊆
                    (Finset.univ : Finset (Fin n)).image fun y => ({e1.1, e1.2, e2.1, e2.2, y} : Finset (Fin n)) := by
                  intro S hS
                  rcases Finset.mem_filter.mp hS with ⟨hSK2, hPd⟩
                  have hScard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSK2).1).2
                  have hPsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hPd).1).1
                  have he1S := Finset.mem_filter.mp (hPsub he1)
                  have he2S := Finset.mem_filter.mp (hPsub he2)
                  have hlt1 := (Finset.mem_filter.mp he1S.1).2.1
                  have hlt2 := (Finset.mem_filter.mp he2S.1).2.1
                  have hne_1 : e1.1 ≠ e1.2 := fun h => by rw [h] at hlt1; exact lt_irrefl _ hlt1
                  have hne_2 : e2.1 ≠ e2.2 := fun h => by rw [h] at hlt2; exact lt_irrefl _ hlt2
                  have hcard4 : ({e1.1, e1.2, e2.1, e2.2} : Finset (Fin n)).card = 4 := by
                    simp [hne_1, hne_2, d1, d2, d3, d4]
                  have hsub4 : ({e1.1, e1.2, e2.1, e2.2} : Finset (Fin n)) ⊆ S := fun z hz => by
                    simp at hz; rcases hz with rfl | rfl | rfl | rfl; exact he1S.2.1; exact he1S.2.2; exact he2S.2.1; exact he2S.2.2
                  have hdiff1 : (S \ {e1.1, e1.2, e2.1, e2.2}).card = 1 := by
                    rw [Finset.card_sdiff_of_subset hsub4, hScard, hcard4]
                  rcases Finset.card_eq_one.mp hdiff1 with ⟨y, hy⟩
                  refine Finset.mem_image.mpr ⟨y, Finset.mem_univ _, ?_⟩
                  have hU : ({e1.1, e1.2, e2.1, e2.2} : Finset (Fin n)) ∪ {y} = S := by
                    rw [← hy, Finset.union_sdiff_of_subset hsub4]
                  rw [← hU]; ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
                  exact ⟨by rintro (rfl|rfl|rfl|rfl|rfl) <;> simp, by rintro ((rfl|rfl|rfl|rfl)|rfl) <;> simp⟩
                exact le_trans (Finset.card_le_card hcov) (le_trans Finset.card_image_le (by simp))
          _ = AllDisj.card * n := by simp
      have hAD_le : 2 * AllDisj.card ≤ Ebad.card ^ 2 := by
        have h1 : AllDisj.card ≤ Nat.choose Ebad.card 2 := by
          calc AllDisj.card ≤ (Ebad.powersetCard 2).card := Finset.card_filter_le _ _
            _ = Nat.choose Ebad.card 2 := Finset.card_powersetCard 2 Ebad
        have h2 := Nat.descFactorial_eq_factorial_mul_choose Ebad.card 2
        have h3 : 2 * Nat.choose Ebad.card 2 ≤ Ebad.card ^ 2 := by simpa [Nat.factorial] using h2.symm.trans_le (Nat.descFactorial_le_pow Ebad.card 2)
        omega
      have hR : 12 * (∑ S ∈ K2, ((disjPairsIn S).card : ℝ)) ≤ 6 * (Ebad.card : ℝ) ^ 2 * (n : ℝ) := by
        have h1 : 2 * ∑ S ∈ K2, (disjPairsIn S).card ≤ Ebad.card ^ 2 * n :=
          calc 2 * ∑ S ∈ K2, (disjPairsIn S).card ≤ 2 * (AllDisj.card * n) := Nat.mul_le_mul_left 2 hnat
            _ = (2 * AllDisj.card) * n := by ring
            _ ≤ Ebad.card ^ 2 * n := Nat.mul_le_mul_right n hAD_le
        have h2 : 2 * (∑ S ∈ K2, ((disjPairsIn S).card : ℝ)) ≤ (Ebad.card : ℝ) ^ 2 * (n : ℝ) := by exact_mod_cast h1
        linarith
      have hmul_eaA : 2 * (Ebad.card : ℝ) ≤ eaA * (n : ℝ) ^ 2 := (div_le_iff₀ (pow_pos hn_pos 2)).mp heaA
      have hrew : 6 * (∑ S ∈ K2, 2 * ((disjPairsIn S).card : ℝ)) = 12 * (∑ S ∈ K2, ((disjPairsIn S).card : ℝ)) := by
        rw [← Finset.mul_sum]; ring
      rw [hrew]
      have hmul2 := mul_le_mul_of_nonneg_left hmul_eaA (mul_nonneg (show (0 : ℝ) ≤ 3 by norm_num) (mul_nonneg (le_of_lt hE_pos) (le_of_lt hn_pos)))
      have hring1 : 3 * ((Ebad.card : ℝ) * (n : ℝ)) * (2 * (Ebad.card : ℝ)) = 6 * (Ebad.card : ℝ) ^ 2 * (n : ℝ) := by ring
      have hring2 : 3 * ((Ebad.card : ℝ) * (n : ℝ)) * (eaA * (n : ℝ) ^ 2) = (Ebad.card : ℝ) * (n : ℝ) ^ 3 * (3 * eaA) := by ring
      linarith
    -- Sum 2 (`star3In`): `6 * ∑_{S ∈ K2} (star3In S).card ≤ 6 * (∑_u C(d(u), 3) * n) ≤ 2 * dmax^2 * |Ebad| * n^3`!
    have hSum2 : 6 * (∑ S ∈ K2, ((star3In S).card : ℝ)) ≤ (Ebad.card : ℝ) * (n : ℝ) ^ 3 * (2 * dmax ^ 2) := by
      have hnat : ∑ S ∈ K2, (star3In S).card ≤ ∑ u : Fin n, Nat.choose (badNeighOf T part u).card 3 * n := by
        let AllSt := (Finset.univ : Finset (Fin n)).biUnion fun u =>
          ((badNeighOf T part u).powersetCard 3).image fun W3 => (u, W3)
        have h1 : ∑ S ∈ K2, (star3In S).card = ∑ S ∈ K2, ∑ st ∈ AllSt, if st ∈ star3In S then 1 else 0 := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [← Finset.card_filter]; congr 1; ext st
          simp only [star3In, AllSt, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨u, W3, ⟨hW3, huS, hsub⟩, rfl⟩; exact ⟨⟨u, W3, hW3, rfl⟩, u, W3, ⟨hW3, huS, hsub⟩, rfl⟩
          · rintro ⟨_, h⟩; exact h
        rw [h1, Finset.sum_comm]
        have hper : ∀ st ∈ AllSt, (∑ S ∈ K2, if st ∈ star3In S then 1 else 0) ≤ n := by
          intro st hst; rw [← Finset.card_filter]
          have hcov : (K2.filter fun S => st ∈ star3In S) ⊆
              (Finset.univ : Finset (Fin n)).image fun y => insert st.1 (insert y st.2) := by
            intro S hS
            rcases Finset.mem_filter.mp hS with ⟨hSK2, hstS⟩
            have hScard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSK2).1).2
            rcases Finset.mem_biUnion.mp hstS with ⟨u, _, himg⟩
            rcases Finset.mem_image.mp himg with ⟨W3, hW3, hEq⟩
            rcases Finset.mem_filter.mp hW3 with ⟨hW3p, huS, hW3sub⟩
            rcases Finset.mem_powersetCard.mp hW3p with ⟨hW3B, hW3c⟩
            have hu_not : u ∉ W3 := fun h => (Finset.mem_filter.mp (hW3B h)).2.1 rfl
            have hsub4 : insert u W3 ⊆ S := Finset.insert_subset huS hW3sub
            have hcard4 : (insert u W3).card = 4 := by rw [Finset.card_insert_of_notMem hu_not, hW3c]
            have hdiff1 : (S \ insert u W3).card = 1 := by rw [Finset.card_sdiff_of_subset hsub4, hScard, hcard4]
            rcases Finset.card_eq_one.mp hdiff1 with ⟨y, hy⟩
            refine Finset.mem_image.mpr ⟨y, Finset.mem_univ _, ?_⟩
            have hU : insert u W3 ∪ {y} = S := by rw [← hy, Finset.union_sdiff_of_subset hsub4]
            rw [← hEq, ← hU]; ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
          exact le_trans (Finset.card_le_card hcov) (le_trans Finset.card_image_le (by simp))
        have hdisj : ∀ u1 u2 : Fin n, u1 ≠ u2 →
            Disjoint (((badNeighOf T part u1).powersetCard 3).image fun W3 => (u1, W3))
                     (((badNeighOf T part u2).powersetCard 3).image fun W3 => (u2, W3)) := by
          intro u1 u2 hne; rw [Finset.disjoint_left]; intro p h1 h2
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
          exact hne (Prod.mk.inj h).1.symm
        calc ∑ st ∈ AllSt, ∑ S ∈ K2, (if st ∈ star3In S then 1 else 0)
            ≤ ∑ _st ∈ AllSt, n := Finset.sum_le_sum hper
          _ = AllSt.card * n := by simp
          _ = (∑ u : Fin n, (((badNeighOf T part u).powersetCard 3).image fun W3 => (u, W3)).card) * n := by
                rw [Finset.card_biUnion (fun u1 _ u2 _ h => hdisj u1 u2 h)]
          _ ≤ (∑ u : Fin n, Nat.choose (badNeighOf T part u).card 3) * n :=
                Nat.mul_le_mul_right n (Finset.sum_le_sum fun u _ => le_trans Finset.card_image_le (by simp [Finset.card_powersetCard]))
          _ = ∑ u : Fin n, Nat.choose (badNeighOf T part u).card 3 * n := Finset.sum_mul _ _ _
      have hch3 : ∀ m : ℕ, 6 * Nat.choose m 3 ≤ m ^ 3 := fun m => by
        have h := Nat.descFactorial_eq_factorial_mul_choose m 3
        simpa [Nat.factorial] using h.symm.trans_le (Nat.descFactorial_le_pow m 3)
      have h6nat : 6 * ∑ S ∈ K2, (star3In S).card ≤ n * ∑ u : Fin n, (badNeighOf T part u).card ^ 3 := by
        calc 6 * ∑ S ∈ K2, (star3In S).card
            ≤ 6 * ∑ u : Fin n, Nat.choose (badNeighOf T part u).card 3 * n := Nat.mul_le_mul_left 6 hnat
          _ = ∑ u : Fin n, (6 * Nat.choose (badNeighOf T part u).card 3) * n := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ ∑ u : Fin n, (badNeighOf T part u).card ^ 3 * n := Finset.sum_le_sum fun u _ => Nat.mul_le_mul_right n (hch3 _)
          _ = n * ∑ u : Fin n, (badNeighOf T part u).card ^ 3 := by rw [← Finset.sum_mul, mul_comm]
      have h6R : 6 * (∑ S ∈ K2, ((star3In S).card : ℝ)) ≤ (n : ℝ) * ∑ u : Fin n, ((badNeighOf T part u).card : ℝ) ^ 3 := by
        exact_mod_cast h6nat
      have hcub_le : ∑ u : Fin n, ((badNeighOf T part u).card : ℝ) ^ 3 ≤
          (dmax * (n : ℝ)) ^ 2 * (2 * (Ebad.card : ℝ)) := by
        have hsum_d : ∑ u : Fin n, ((badNeighOf T part u).card : ℝ) = 2 * (Ebad.card : ℝ) := by
          exact_mod_cast sum_card_badNeighOf_eq T part
        calc ∑ u : Fin n, ((badNeighOf T part u).card : ℝ) ^ 3
            ≤ ∑ u : Fin n, (dmax * (n : ℝ)) ^ 2 * ((badNeighOf T part u).card : ℝ) :=
              Finset.sum_le_sum fun u _ => by
                have hdu := hdmax u; have hnn : (0 : ℝ) ≤ (badNeighOf T part u).card := Nat.cast_nonneg _
                have hdn : 0 ≤ dmax * (n : ℝ) := mul_nonneg hdmax0 (le_of_lt hn_pos)
                have hsq : ((badNeighOf T part u).card : ℝ) ^ 2 ≤ (dmax * (n : ℝ)) ^ 2 := by
                  simpa only [sq] using mul_le_mul hdu hdu hnn hdn
                calc ((badNeighOf T part u).card : ℝ) ^ 3 = ((badNeighOf T part u).card : ℝ) ^ 2 * ((badNeighOf T part u).card : ℝ) := by ring
                  _ ≤ (dmax * (n : ℝ)) ^ 2 * ((badNeighOf T part u).card : ℝ) := mul_le_mul_of_nonneg_right hsq hnn
          _ = (dmax * (n : ℝ)) ^ 2 * ∑ u : Fin n, ((badNeighOf T part u).card : ℝ) := (Finset.mul_sum _ _ _).symm
          _ = (dmax * (n : ℝ)) ^ 2 * (2 * (Ebad.card : ℝ)) := by rw [hsum_d]
      calc 6 * (∑ S ∈ K2, ((star3In S).card : ℝ))
          ≤ (n : ℝ) * ∑ u : Fin n, ((badNeighOf T part u).card : ℝ) ^ 3 := h6R
        _ ≤ (n : ℝ) * ((dmax * (n : ℝ)) ^ 2 * (2 * (Ebad.card : ℝ))) := mul_le_mul_of_nonneg_left hcub_le (le_of_lt hn_pos)
        _ = (Ebad.card : ℝ) * (n : ℝ) ^ 3 * (2 * dmax ^ 2) := by ring
    -- Sum 3 (`ordPath2`): `6 * ∑_{S ∈ K2} ∑_{t ∈ ordPath2 S} p2W S t ≤ 129 * (1/7 + DA)^2 * dmax * |Ebad| * n^3`!
    have hSum3 : 6 * (∑ S ∈ K2, ∑ t ∈ ordPath2 S, p2W S t.1 t.2.1 t.2.2) ≤
        (Ebad.card : ℝ) * (n : ℝ) ^ 3 * (129 * (1 / 7 + DA) ^ 2 * dmax) := by
      let AllP2 := (Finset.univ : Finset (Fin n × Fin n × Fin n)).filter fun t =>
        t.2.1.val < t.2.2.val ∧ t.2.1 ∈ badNeighOf T part t.1 ∧ t.2.2 ∈ badNeighOf T part t.1
      have hfib_le : ∀ r : Fin 7, ((partFiber part r).card : ℝ) ≤ (1 / 7 + DA) * (n : ℝ) := fun r => by
        have hsq : (((partFiber part r).card : ℝ) / (n : ℝ) - 1 / 7) ^ 2 ≤ DA ^ 2 :=
          le_trans (Finset.single_le_sum
            (f := fun j : Fin 7 => (((partFiber part j).card : ℝ) / (n : ℝ) - 1 / 7) ^ 2)
            (fun j _ => sq_nonneg _) (Finset.mem_univ r)) hbal
        have hle : ((partFiber part r).card : ℝ) / (n : ℝ) - 1 / 7 ≤ DA :=
          (abs_le.mp (abs_le_of_sq_le_sq hsq hDA0)).2
        have h1 : ((partFiber part r).card : ℝ) / (n : ℝ) ≤ 1 / 7 + DA := by linarith
        rwa [div_le_iff₀ hn_pos] at h1
      -- Swap sums: for each `t = (u, w1, w2) ∈ AllP2`, summing `p2W S u w1 w2` over all `S ∈ K2` with `t ∈ ordPath2 S`
      -- is bounded by `∑_{x, y ∈ Fin n} twoPathTotalWeight (part u) (part w1) (part w2) (part x) (part y) / 2 ≤ (43/2) * ((1/7+DA)*n)^2`!
      have hswap : ∑ S ∈ K2, ∑ t ∈ ordPath2 S, p2W S t.1 t.2.1 t.2.2 ≤
          ∑ t ∈ AllP2, (43 / 2 : ℝ) * ((1 / 7 + DA) * (n : ℝ)) ^ 2 := by
        have h1 : ∑ S ∈ K2, ∑ t ∈ ordPath2 S, p2W S t.1 t.2.1 t.2.2 =
            ∑ t ∈ AllP2, ∑ S ∈ K2, if t ∈ ordPath2 S then p2W S t.1 t.2.1 t.2.2 else 0 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun S _ => ?_
          rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
          ext t; simp only [AllP2, ordPath2, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨h4, h5, h6, h1, h2, h3⟩ => ⟨⟨h1, h2, h3⟩, h4, h5, h6, h1, h2, h3⟩,
                 fun ⟨_, h⟩ => h⟩
        rw [h1]; apply Finset.sum_le_sum; intro t ht
        rcases (Finset.mem_filter.mp ht).2 with ⟨_, hw1B, hw2B⟩
        have hp1 : part t.2.1 ≠ part t.1 := Ne.symm (Finset.mem_filter.mp hw1B).2.1
        have hp2 : part t.2.2 ≠ part t.1 := Ne.symm (Finset.mem_filter.mp hw2B).2.1
        -- Every ordered pair `xy : Fin n × Fin n` matches AT MOST ONE `S ∈ K2` (namely `S = {t.1, t.2.1, t.2.2, xy.1, xy.2}`)!
        have hinner : ∑ S ∈ K2, (if t ∈ ordPath2 S then p2W S t.1 t.2.1 t.2.2 else 0) ≤
            ∑ xy : Fin n × Fin n, (twoPathTotalWeight (part t.1) (part t.2.1) (part t.2.2) (part xy.1) (part xy.2) : ℝ) / 2 := by
          calc ∑ S ∈ K2, (if t ∈ ordPath2 S then p2W S t.1 t.2.1 t.2.2 else 0)
              ≤ ∑ S ∈ K2, ∑ xy : Fin n × Fin n,
                  if ({t.1, t.2.1, t.2.2, xy.1, xy.2} : Finset (Fin n)) = S then
                    (twoPathTotalWeight (part t.1) (part t.2.1) (part t.2.2) (part xy.1) (part xy.2) : ℝ) / 2
                  else 0 := by
                apply Finset.sum_le_sum; intro S _
                by_cases htm : t ∈ ordPath2 S
                · rw [if_pos htm]; dsimp only [p2W]
                  rw [← Finset.sum_filter]
                  exact Finset.sum_le_sum_of_subset_of_nonneg (fun xy hxy => by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢; exact hxy.2.2.2.2.2.2.2)
                    (fun _ _ _ => by positivity)
                · rw [if_neg htm]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
            _ = ∑ xy : Fin n × Fin n, ∑ S ∈ K2,
                  if ({t.1, t.2.1, t.2.2, xy.1, xy.2} : Finset (Fin n)) = S then
                    (twoPathTotalWeight (part t.1) (part t.2.1) (part t.2.2) (part xy.1) (part xy.2) : ℝ) / 2
                  else 0 := Finset.sum_comm
            _ ≤ ∑ xy : Fin n × Fin n, (twoPathTotalWeight (part t.1) (part t.2.1) (part t.2.2) (part xy.1) (part xy.2) : ℝ) / 2 := by
                apply Finset.sum_le_sum; intro xy _
                rw [Finset.sum_ite_eq]; split_ifs
                · exact le_refl _
                · exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
        -- Group `Fin n × Fin n` by `(part xy.1, part xy.2) ∈ Fin 7 × Fin 7`!
        have hgrp : ∑ xy : Fin n × Fin n, (twoPathTotalWeight (part t.1) (part t.2.1) (part t.2.2) (part xy.1) (part xy.2) : ℝ) =
            ∑ d : Fin 7, ∑ f : Fin 7, ((partFiber part d).card : ℝ) * ((partFiber part f).card : ℝ) *
              (twoPathTotalWeight (part t.1) (part t.2.1) (part t.2.2) d f : ℝ) := by
          have huniv : (Finset.univ : Finset (Fin n × Fin n)) =
              (Finset.univ : Finset (Fin 7 × Fin 7)).biUnion fun df => partFiber part df.1 ×ˢ partFiber part df.2 := by
            ext xy; simp [partFiber]
          have hdisj : ∀ df1 df2 : Fin 7 × Fin 7, df1 ≠ df2 →
              Disjoint (partFiber part df1.1 ×ˢ partFiber part df1.2) (partFiber part df2.1 ×ˢ partFiber part df2.2) := by
            intro df1 df2 hne; rw [Finset.disjoint_left]; intro xy h1 h2
            rcases Finset.mem_product.mp h1 with ⟨a1, b1⟩; rcases Finset.mem_product.mp h2 with ⟨a2, b2⟩
            exact hne (Prod.ext ((Finset.mem_filter.mp a1).2.symm.trans (Finset.mem_filter.mp a2).2)
                                ((Finset.mem_filter.mp b1).2.symm.trans (Finset.mem_filter.mp b2).2))
          conv_lhs => rw [huniv]
          rw [Finset.sum_biUnion (fun df1 _ df2 _ hne => hdisj df1 df2 hne), Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun f _ => ?_
          have hcon : ∑ xy ∈ partFiber part d ×ˢ partFiber part f,
              (twoPathTotalWeight (part t.1) (part t.2.1) (part t.2.2) (part xy.1) (part xy.2) : ℝ) =
              ∑ _xy ∈ partFiber part d ×ˢ partFiber part f,
              (twoPathTotalWeight (part t.1) (part t.2.1) (part t.2.2) d f : ℝ) :=
            Finset.sum_congr rfl fun xy hxy => by
              rcases Finset.mem_product.mp hxy with ⟨h1, h2⟩
              rw [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
          rw [hcon, Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.cast_mul]
        have h43 : ((∑ d : Fin 7, ∑ f : Fin 7, twoPathTotalWeight (part t.1) (part t.2.1) (part t.2.2) d f : ℕ) : ℝ) ≤ 43 := by
          exact_mod_cast twoPathTotalWeight_sum_le hp1 hp2
        have h43_bound : ∑ d : Fin 7, ∑ f : Fin 7, ((partFiber part d).card : ℝ) * ((partFiber part f).card : ℝ) *
            (twoPathTotalWeight (part t.1) (part t.2.1) (part t.2.2) d f : ℝ) ≤ 43 * ((1 / 7 + DA) * (n : ℝ)) ^ 2 := by
          calc _ ≤ ∑ d : Fin 7, ∑ f : Fin 7, ((1 / 7 + DA) * (n : ℝ)) ^ 2 *
                (twoPathTotalWeight (part t.1) (part t.2.1) (part t.2.2) d f : ℝ) :=
                Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun f _ =>
                  mul_le_mul_of_nonneg_right (by
                    simpa only [sq] using mul_le_mul (hfib_le d) (hfib_le f) (Nat.cast_nonneg _)
                      (mul_nonneg (by linarith) (le_of_lt hn_pos))) (Nat.cast_nonneg _)
            _ = ((1 / 7 + DA) * (n : ℝ)) ^ 2 * ∑ d : Fin 7, ∑ f : Fin 7, (twoPathTotalWeight (part t.1) (part t.2.1) (part t.2.2) d f : ℝ) := by
                simp only [← Finset.mul_sum]
            _ ≤ ((1 / 7 + DA) * (n : ℝ)) ^ 2 * 43 :=
                mul_le_mul_of_nonneg_left (by simpa [Nat.cast_sum] using h43) (by positivity)
            _ = 43 * ((1 / 7 + DA) * (n : ℝ)) ^ 2 := by ring
        rw [← Finset.sum_div, hgrp] at hinner
        linarith
      -- Bound `AllP2.card ≤ dmax * n * Ebad.card`!
      have hAllP2_le : (AllP2.card : ℝ) ≤ dmax * (n : ℝ) * (Ebad.card : ℝ) := by
        have hnat : 2 * AllP2.card ≤ ∑ u : Fin n, (badNeighOf T part u).card ^ 2 := by
          have hcard : AllP2.card = ∑ u : Fin n, Nat.choose (badNeighOf T part u).card 2 := by
            have hbi : AllP2.card = ∑ u : Fin n, (AllP2.filter fun t => t.1 = u).card :=
              Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
            rw [hbi]; refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.card_powersetCard 2 (badNeighOf T part u)]
            refine Finset.card_bij (fun t _ => ({t.2.1, t.2.2} : Finset (Fin n))) ?_ ?_ ?_
            · intro t ht
              rcases Finset.mem_filter.mp ht with ⟨htA, rfl⟩
              rcases (Finset.mem_filter.mp htA).2 with ⟨hlt, h1, h2⟩
              have hne : t.2.1 ≠ t.2.2 := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
              exact Finset.mem_powersetCard.mpr ⟨fun z hz => by simp at hz; rcases hz with rfl | rfl <;> assumption, by simp [hne]⟩
            · intro t1 ht1 t2 ht2 hEq
              rcases Finset.mem_filter.mp ht1 with ⟨ht1A, hu1⟩
              rcases Finset.mem_filter.mp ht2 with ⟨ht2A, hu2⟩
              have hlt1 := (Finset.mem_filter.mp ht1A).2.1
              have hlt2 := (Finset.mem_filter.mp ht2A).2.1
              have m1 : t1.2.1 ∈ ({t2.2.1, t2.2.2} : Finset (Fin n)) := hEq ▸ by simp
              have m2 : t1.2.2 ∈ ({t2.2.1, t2.2.2} : Finset (Fin n)) := hEq ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2
              rcases m1 with e1 | e1 <;> rcases m2 with e2 | e2
              · exfalso; rw [e1, e2] at hlt1; exact lt_irrefl _ hlt1
              · exact Prod.ext (hu1.trans hu2.symm) (Prod.ext e1 e2)
              · exfalso; rw [e1, e2] at hlt1; omega
              · exfalso; rw [e1, e2] at hlt1; exact lt_irrefl _ hlt1
            · intro W2 hW2
              rcases Finset.mem_powersetCard.mp hW2 with ⟨hW2sub, hW2c⟩
              rcases Finset.card_eq_two.mp hW2c with ⟨a, b, hab, rfl⟩
              have ha := hW2sub (Finset.mem_insert_self a {b})
              have hb := hW2sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
              rcases lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with hlt | hgt
              · exact ⟨(u, a, b), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, ha, hb⟩, rfl⟩, rfl⟩
              · exact ⟨(u, b, a), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hb, ha⟩, rfl⟩, Finset.pair_comm _ _⟩
          rw [hcard, Finset.mul_sum]
          refine Finset.sum_le_sum fun u _ => ?_
          have h := Nat.descFactorial_eq_factorial_mul_choose (badNeighOf T part u).card 2
          simpa [Nat.factorial] using h.symm.trans_le (Nat.descFactorial_le_pow (badNeighOf T part u).card 2)
        have h2R : 2 * (AllP2.card : ℝ) ≤ ∑ u : Fin n, ((badNeighOf T part u).card : ℝ) ^ 2 := by exact_mod_cast hnat
        have hsum_d : ∑ u : Fin n, ((badNeighOf T part u).card : ℝ) = 2 * (Ebad.card : ℝ) := by
          exact_mod_cast sum_card_badNeighOf_eq T part
        have hsq_le : ∑ u : Fin n, ((badNeighOf T part u).card : ℝ) ^ 2 ≤ dmax * (n : ℝ) * (2 * (Ebad.card : ℝ)) := by
          calc ∑ u : Fin n, ((badNeighOf T part u).card : ℝ) ^ 2
              ≤ ∑ u : Fin n, (dmax * (n : ℝ)) * ((badNeighOf T part u).card : ℝ) :=
                Finset.sum_le_sum fun u _ => by
                  simpa only [sq] using mul_le_mul_of_nonneg_right (hdmax u) (Nat.cast_nonneg (badNeighOf T part u).card)
            _ = dmax * (n : ℝ) * ∑ u : Fin n, ((badNeighOf T part u).card : ℝ) := (Finset.mul_sum _ _ _).symm
            _ = dmax * (n : ℝ) * (2 * (Ebad.card : ℝ)) := by rw [hsum_d]
        linarith
      simp only [Finset.sum_const, nsmul_eq_mul] at hswap
      have hmul := mul_le_mul_of_nonneg_right hAllP2_le (mul_nonneg (show (0 : ℝ) ≤ (43 / 2 : ℝ) by norm_num) (sq_nonneg ((1 / 7 + DA) * (n : ℝ))))
      have hring : 6 * (dmax * (n : ℝ) * (Ebad.card : ℝ) * ((43 / 2 : ℝ) * ((1 / 7 + DA) * (n : ℝ)) ^ 2)) =
          (Ebad.card : ℝ) * (n : ℝ) ^ 3 * (129 * (1 / 7 + DA) ^ 2 * dmax) := by ring
      linarith
    have hsum_all : ∑ S ∈ K2, excess S ≤
        (∑ S ∈ K2, 2 * ((disjPairsIn S).card : ℝ)) + (∑ S ∈ K2, ((star3In S).card : ℝ)) +
        ∑ S ∈ K2, ∑ t ∈ ordPath2 S, p2W S t.1 t.2.1 t.2.2 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hpt_K2
    linarith
  -- Combine `hdiff_eq`, `hAll_split`, `hdecomp_main`, `hK1_sum`, `hK2_sum`, and `hmargin`!
  have hlt_R : (countT11 T : ℝ) < (countT11 T' : ℝ) := by
    have hstrict : (Ebad.card : ℝ) * (n : ℝ) ^ 3 * (3 * eaA + 2 * dmax ^ 2 + 129 * (1 / 7 + DA) ^ 2 * dmax) <
        (Ebad.card : ℝ) * (n : ℝ) ^ 3 * (2836 / 34300 - (121 / 100) * DA - 16 * DA ^ 2 - 100 * DA ^ 3) :=
      mul_lt_mul_of_pos_left hmargin (mul_pos hE_pos (pow_pos hn_pos 3))
    linarith
  exact_mod_cast hlt_R

end Paley7Inducibility.Bernstein

end
