module

public import Paley7Inducibility.Defs
public import Paley7Inducibility.LowerBound
public import Paley7Inducibility.FlagCert.FiniteAvg
public import Paley7Inducibility.Bernstein.Soundness
public import Paley7Inducibility.Bernstein.VertexDeg
public import Paley7Inducibility.Bernstein.SimFlip
public import Paley7Inducibility.Bernstein.Pass1Boxes1
public import Paley7Inducibility.Bernstein.Pass1Boxes2
public import Paley7Inducibility.Bernstein.ShellBoxes1
public import Paley7Inducibility.Bernstein.ShellBoxes2
public import Paley7Inducibility.Bernstein.ShellBoxes3
public import Paley7Inducibility.Bernstein.CubeBoxes
public import Mathlib.Tactic

@[expose] public section

/-!
# Quantitative Stability-to-Exact Cleaning (`extremal_is_clean_P7_blowup`)

Combines:
1. Order-7 flag-algebra stability (`exists_stable_T11_seed`):
   `8 * eb + 50 * ea + 140 * bal ≤ 1 / 30` on `n ≥ N0_flag = 10^15`.
2. Exact algebraic symmetries of `polyFull`, `polyReor`, and `bsSum` under
   `G = Aut(P₇) × {id, negFlip}` and `G₀ = {j ↦ ±a*j : a ∈ {1, 2, 4}}`.
3. Pass-1 elimination (5 non-`P₇` half-cube orbits + 6 high-deviation `P₇`-corner
   orbits `|S| ≥ 4`) contradicting minimum `T₁₁`-degree `800 * degT11 T v > 5 * n^4`.
4. Shell elimination on `V` (`|S| ∈ {1, 2, 3}` + `Shell [1/6, 1/4]`) contradicting
   extremality under single-vertex reorientation `reorientVert`.
5. Stage A contraction on `Cube [0, 1/6]^6` yielding a unique part `c : Fin n → Fin 7`
   for every vertex (`B_A = ∅`) with explicit quantitative bounds `(DA, eaA, d0)`.
6. Pure-kernel `(32 × 24)` integer grid verification (`cleaningGrid_ok`) driving
   `Shell [1/8, 1/4]` → `Cube [0, 1/8]^6` → `Shell [1/10, 1/8]` → `Cube [0, 1/10]^6`
   → Stage B simultaneous edge flip (`simFlip_countT11_strict_increase`), forcing
   `(badEdges T c).card = 0`, i.e., `T` is a clean `P₇` blow-up with all 7 parts `< n`.
-/

namespace Paley7Inducibility

open FlagCert Bernstein

/-! ## Section 1: Algebraic Symmetries of `polyFull`, `polyReor`, and `bsSum` -/

section PolySymmetries

private lemma list_map_sum_eq_fin_sum {α : Type*} (l : List α) (f : α → ℝ) :
    (l.map f).sum = ∑ i : Fin l.length, f (l.get i) := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
        List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [ih]
      rfl

private def bitFacBool (p : Fin 7 → ℝ) (fl : Bool) (j : Fin 7) (b : Bool) : ℝ :=
  bitFacR (fun k => if fl then 1 - p k else p k) j b

private lemma bitFacR_flip (p : Fin 7 → ℝ) (σ : Fin 7 → Fin 7) (fl : Bool) (j : Fin 7) (b : Bool) :
    bitFacR (fun k => if fl then 1 - p (σ k) else p (σ k)) j b =
      bitFacR p (σ j) (xor b fl) := by
  cases fl <;> cases b <;> simp [bitFacR]

private def vec4 (a b c d : Fin 7) : Fin 4 → Fin 7
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d

private def maskFac4Prod (p : Fin 7 → ℝ) (v : Fin 4 → Fin 7) (m : Nat) : ℝ :=
  ∏ k : Fin 4, bitFacR p (v k) (((m >>> k.val) &&& 1) != 0)

private lemma maskFac4R_eq_prod (p : Fin 7 → ℝ) (a b c d : Fin 7) (m : Nat) :
    maskFac4R p a b c d m = maskFac4Prod p (vec4 a b c d) m := by
  unfold maskFac4R maskFac4Prod vec4
  rw [Fin.prod_univ_four]
  simp only [Nat.shiftRight_zero, Fin.val_zero, Fin.val_one, Fin.val_two]
  rfl

private def permMask4 (invP : Fin 4 → Fin 4) (fl : Bool) (m : Nat) : Nat :=
  let bit (k : Fin 4) : Nat :=
    let b := (((m >>> (invP k).val) &&& 1) != 0)
    if xor b fl then 1 else 0
  bit 0 + 2 * bit 1 + 4 * bit 2 + 8 * bit 3

private lemma ite_one_zero_bne_zero (b : Bool) : ((if b then 1 else 0) != 0) = b := by
  cases b <;> rfl

private lemma ite_prop_one_zero_bne_zero (P : Prop) [Decidable P] :
    ((if P then 1 else 0) != 0) = decide P := by
  by_cases h : P <;> simp [h]

private lemma bit4_extract {a0 a1 a2 a3 : Nat} (h0 : a0 < 2) (h1 : a1 < 2) (h2 : a2 < 2) (h3 : a3 < 2) (k : Fin 4) :
    (((a0 + 2 * a1 + 4 * a2 + 8 * a3) >>> k.val) &&& 1) =
      match k with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  fin_cases k <;> dsimp only <;> omega

private lemma bit6_extract {a0 a1 a2 a3 a4 a5 : Nat}
    (h0 : a0 < 2) (h1 : a1 < 2) (h2 : a2 < 2) (h3 : a3 < 2) (h4 : a4 < 2) (h5 : a5 < 2) (k : Fin 6) :
    (((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) >>> k.val) &&& 1) =
      match k with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  fin_cases k <;> dsimp only <;> omega

private lemma bit7_extract {a0 a1 a2 a3 a4 a5 a6 : Nat}
    (h0 : a0 < 2) (h1 : a1 < 2) (h2 : a2 < 2) (h3 : a3 < 2) (h4 : a4 < 2) (h5 : a5 < 2) (h6 : a6 < 2) (k : Fin 7) :
    (((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5 + 64 * a6) >>> k.val) &&& 1) =
      match k with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  fin_cases k <;> dsimp only <;> omega

private lemma permMask4_testBit (invP : Fin 4 → Fin 4) (fl : Bool) (m : Nat) (k : Fin 4) :
    (((permMask4 invP fl m >>> k.val) &&& 1) != 0) =
      xor (((m >>> (invP k).val) &&& 1) != 0) fl := by
  unfold permMask4
  dsimp only
  have hb : ∀ i : Fin 4, (if xor (((m >>> (invP i).val) &&& 1) != 0) fl then 1 else 0) < 2 :=
    fun i => by split_ifs <;> omega
  rw [bit4_extract (hb 0) (hb 1) (hb 2) (hb 3) k]
  fin_cases k <;> exact ite_one_zero_bne_zero _

private def tripleEq3 (x0 x1 x2 y0 y1 y2 : Nat) : Bool :=
  (x0 == y0 && x1 == y1 && x2 == y2) ||
  (x0 == y0 && x1 == y2 && x2 == y1) ||
  (x0 == y1 && x1 == y0 && x2 == y2) ||
  (x0 == y1 && x1 == y2 && x2 == y0) ||
  (x0 == y2 && x1 == y0 && x2 == y1) ||
  (x0 == y2 && x1 == y1 && x2 == y0)

private lemma tripleEq3_sum {f : Nat → ℝ} {x0 x1 x2 y0 y1 y2 : Nat}
    (h : tripleEq3 x0 x1 x2 y0 y1 y2 = true) :
    f x0 + f x1 + f x2 = f y0 + f y1 + f y2 := by
  unfold tripleEq3 at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (((((⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) |
    ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) <;> ring

private def findPos4 (v : Fin 4 → Fin 7) (x : Fin 7) : Fin 4 :=
  if v 0 == x then 0
  else if v 1 == x then 1
  else if v 2 == x then 2
  else 3

private def d4EntryMatches (σ : Fin 7 → Fin 7) (fl : Bool)
    (s1 s2 : Fin 7 × Fin 7 × Fin 7 × Fin 7 × Nat × Nat × Nat) : Bool :=
  let (a, b, c, d, g0, g1, g2) := s1
  let (a', b', c', d', g0', g1', g2') := s2
  let v1 := vec4 a b c d
  let v2 := vec4 a' b' c' d'
  let fwd (k : Fin 4) : Fin 4 := findPos4 v2 (σ (v1 k))
  let inv (j : Fin 4) : Fin 4 := findPos4 (fun k => σ (v1 k)) (v2 j)
  (List.finRange 4).all (fun k => σ (v1 k) == v2 (fwd k) && inv (fwd k) == k) &&
  (List.finRange 4).all (fun j => fwd (inv j) == j) &&
  tripleEq3 (permMask4 inv fl g0) (permMask4 inv fl g1) (permMask4 inv fl g2) g0' g1' g2'

private lemma d4EntryMatches_sound {σ : Fin 7 → Fin 7} {fl : Bool}
    {s1 s2 : Fin 7 × Fin 7 × Fin 7 × Fin 7 × Nat × Nat × Nat}
    (hm : d4EntryMatches σ fl s1 s2 = true) (w p : Fin 7 → ℝ) :
    let (a, b, c, d, g0, g1, g2) := s1
    let (a', b', c', d', g0', g1', g2') := s2
    let p' : Fin 7 → ℝ := fun k => if fl then 1 - p (σ k) else p (σ k)
    24 * w (σ a) * w (σ b) * w (σ c) * w (σ d) *
      (maskFac4R p' a b c d g0 + maskFac4R p' a b c d g1 + maskFac4R p' a b c d g2) =
    24 * w a' * w b' * w c' * w d' *
      (maskFac4R p a' b' c' d' g0' + maskFac4R p a' b' c' d' g1' + maskFac4R p a' b' c' d' g2') := by
  rcases s1 with ⟨a, b, c, d, g0, g1, g2⟩
  rcases s2 with ⟨a', b', c', d', g0', g1', g2'⟩
  dsimp only
  unfold d4EntryMatches at hm
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at hm
  rcases hm with ⟨⟨h1, h2⟩, h3⟩
  let v1 := vec4 a b c d
  let v2 := vec4 a' b' c' d'
  let fwd : Fin 4 → Fin 4 := fun k => findPos4 v2 (σ (v1 k))
  let inv : Fin 4 → Fin 4 := fun j => findPos4 (fun k => σ (v1 k)) (v2 j)
  let e : Fin 4 ≃ Fin 4 :=
    { toFun := fwd, invFun := inv,
      left_inv := fun k => (h1 k).2,
      right_inv := fun j => h2 j }
  have hv : ∀ k : Fin 4, σ (v1 k) = v2 (e k) := fun k => (h1 k).1
  have hw_eq : w (σ a) * w (σ b) * w (σ c) * w (σ d) = w a' * w b' * w c' * w d' := by
    have hl : w (σ a) * w (σ b) * w (σ c) * w (σ d) = ∏ k : Fin 4, w (σ (v1 k)) := by
      rw [Fin.prod_univ_four]; simp [v1, vec4]
    have hr : w a' * w b' * w c' * w d' = ∏ j : Fin 4, w (v2 j) := by
      rw [Fin.prod_univ_four]; simp [v2, vec4]
    rw [hl, hr]
    exact Fintype.prod_equiv e _ _ (fun k => congrArg w (hv k))
  have hmask : ∀ m : Nat,
      maskFac4R (fun k => if fl then 1 - p (σ k) else p (σ k)) a b c d m =
      maskFac4R p a' b' c' d' (permMask4 inv fl m) := by
    intro m
    rw [maskFac4R_eq_prod, maskFac4R_eq_prod]
    unfold maskFac4Prod
    refine Fintype.prod_equiv e _ _ fun k => ?_
    rw [bitFacR_flip, hv k, permMask4_testBit]
    have hk : inv (e k) = k := e.left_inv k
    rw [hk]
  rw [hmask g0, hmask g1, hmask g2]
  have hsum := tripleEq3_sum (f := fun m => maskFac4R p a' b' c' d' m) h3
  rw [hsum]
  have h24 : 24 * w (σ a) * w (σ b) * w (σ c) * w (σ d) = 24 * w a' * w b' * w c' * w d' := by
    calc 24 * w (σ a) * w (σ b) * w (σ c) * w (σ d)
        = 24 * (w (σ a) * w (σ b) * w (σ c) * w (σ d)) := by ring
      _ = 24 * (w a' * w b' * w c' * w d') := by rw [hw_eq]
      _ = 24 * w a' * w b' * w c' * w d' := by ring
  rw [h24]

private def findD4Idx (σ : Fin 7 → Fin 7) (i : Fin d4Specs.length) : Fin d4Specs.length :=
  let (a, b, c, d, _, _, _) := d4Specs.get i
  let sa := σ a; let sb := σ b; let sc := σ c; let sd := σ d
  let has4 (s : Fin 7 × Fin 7 × Fin 7 × Fin 7 × Nat × Nat × Nat) : Bool :=
    let (a', b', c', d', _, _, _) := s
    let inS (x : Fin 7) : Bool := x == a' || x == b' || x == c' || x == d'
    inS sa && inS sb && inS sc && inS sd
  match (List.finRange d4Specs.length).find? (fun j => has4 (d4Specs.get j)) with
  | some j => j
  | none => i

private def t211EntryMatches (σ : Fin 7 → Fin 7) (fl : Bool)
    (s1 s2 : Fin 7 × Fin 7 × Fin 7 × Bool × Bool) : Bool :=
  let (r, a, b, ba, bb) := s1
  let (r', a', b', ba', bb') := s2
  (σ r == r') &&
  (((σ a == a' && σ b == b' && xor ba fl == ba' && xor bb fl == bb')) ||
   ((σ a == b' && σ b == a' && xor ba fl == bb' && xor bb fl == ba')))

private lemma t211EntryMatches_sound {σ : Fin 7 → Fin 7} {fl : Bool}
    {s1 s2 : Fin 7 × Fin 7 × Fin 7 × Bool × Bool}
    (hm : t211EntryMatches σ fl s1 s2 = true) (w p : Fin 7 → ℝ) (fac : Fin 7 → ℝ) :
    let (r, a, b, ba, bb) := s1
    let (r', a', b', ba', bb') := s2
    let p' : Fin 7 → ℝ := fun k => if fl then 1 - p (σ k) else p (σ k)
    24 * w (σ r) ^ 2 * w (σ a) * w (σ b) * (p' r * (1 - p' r)) *
      bitFacR p' a ba * bitFacR p' b bb * fac (σ r) =
    24 * w r' ^ 2 * w a' * w b' * (p r' * (1 - p r')) *
      bitFacR p a' ba' * bitFacR p b' bb' * fac r' := by
  rcases s1 with ⟨r, a, b, ba, bb⟩
  rcases s2 with ⟨r', a', b', ba', bb'⟩
  dsimp only
  unfold t211EntryMatches at hm
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hm
  rcases hm with ⟨hr, (⟨⟨⟨ha, hb⟩, hba⟩, hbb⟩ | ⟨⟨⟨ha, hb⟩, hba⟩, hbb⟩)⟩
  · have hpq : (if fl then 1 - p (σ r) else p (σ r)) * (1 - (if fl then 1 - p (σ r) else p (σ r))) =
        p r' * (1 - p r') := by rw [hr]; cases fl <;> simp <;> ring
    rw [bitFacR_flip, bitFacR_flip, ha, hb, hba, hbb, hpq, hr]
  · have hpq : (if fl then 1 - p (σ r) else p (σ r)) * (1 - (if fl then 1 - p (σ r) else p (σ r))) =
        p r' * (1 - p r') := by rw [hr]; cases fl <;> simp <;> ring
    rw [bitFacR_flip, bitFacR_flip, ha, hb, hba, hbb, hpq, hr]
    ring

private def findT211Idx (l : List (Fin 7 × Fin 7 × Fin 7 × Bool × Bool))
    (σ : Fin 7 → Fin 7) (fl : Bool) (i : Fin l.length) : Fin l.length :=
  match (List.finRange l.length).find? (fun j => t211EntryMatches σ fl (l.get i) (l.get j)) with
  | some j => j
  | none => i

private def checkPermSymm (σ : Fin 7 → Fin 7) (fl : Bool) : Bool :=
  let d4Perm := findD4Idx σ
  let tAPerm := findT211Idx t211ASpecs σ fl
  let tBPerm := findT211Idx t211BSpecs σ fl
  (List.finRange d4Specs.length).all (fun i =>
    d4EntryMatches σ fl (d4Specs.get i) (d4Specs.get (d4Perm i)) &&
    (List.finRange d4Specs.length).all (fun j => !(d4Perm i == d4Perm j) || (i == j))) &&
  (List.finRange t211ASpecs.length).all (fun i =>
    t211EntryMatches σ fl (t211ASpecs.get i) (t211ASpecs.get (tAPerm i)) &&
    (List.finRange t211ASpecs.length).all (fun j => !(tAPerm i == tAPerm j) || (i == j))) &&
  (List.finRange t211BSpecs.length).all (fun i =>
    t211EntryMatches σ fl (t211BSpecs.get i) (t211BSpecs.get (tBPerm i)) &&
    (List.finRange t211BSpecs.length).all (fun j => !(tBPerm i == tBPerm j) || (i == j))) &&
  (List.finRange 7).all (fun r => (List.finRange 7).all (fun r2 =>
    r == r2 || (P7.adj (σ r) (σ r2) == xor (P7.adj r r2) fl)))

private lemma polyFull_symm_of_check {σ : Equiv.Perm (Fin 7)} {fl : Bool}
    (hchk : checkPermSymm σ fl = true) (w p x : Fin 7 → ℝ) :
    polyFull (fun j => w (σ j)) (fun j => if fl then 1 - p (σ j) else p (σ j)) (fun j => x (σ j)) =
      polyFull w p x := by
  unfold checkPermSymm at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨hd4, htA⟩, htB⟩, hadj⟩
  let p' : Fin 7 → ℝ := fun j => if fl then 1 - p (σ j) else p (σ j)
  -- 1. d4Specs sum
  have h1 : (d4Specs.map fun (a, b, c, d, g0, g1, g2) =>
      24 * w (σ a) * w (σ b) * w (σ c) * w (σ d) *
        (maskFac4R p' a b c d g0 + maskFac4R p' a b c d g1 + maskFac4R p' a b c d g2)).sum =
      (d4Specs.map fun (a, b, c, d, g0, g1, g2) =>
      24 * w a * w b * w c * w d *
        (maskFac4R p a b c d g0 + maskFac4R p a b c d g1 + maskFac4R p a b c d g2)).sum := by
    rw [list_map_sum_eq_fin_sum, list_map_sum_eq_fin_sum]
    have hinj : Function.Injective (findD4Idx σ) := fun i j hij => by
      rcases (hd4 i).2 j with h1 | h2
      · rw [hij] at h1; simp at h1
      · exact h2
    refine Fintype.sum_bijective (findD4Idx σ) (Finite.injective_iff_bijective.mp hinj) _ _ fun i => ?_
    exact d4EntryMatches_sound (hd4 i).1 w p
  -- 2. Type 4-0 sum
  have h2 : (∑ r : Fin 7, 4 * w (σ r) ^ 4 * p' r * (1 - p' r)) =
      ∑ r : Fin 7, 4 * w r ^ 4 * p r * (1 - p r) := by
    refine Fintype.sum_equiv σ _ _ fun r => ?_
    dsimp only [p']; cases fl <;> simp <;> ring
  -- 3. Type 2-1-1 A sum
  have h3 : (t211ASpecs.map fun (r, a, b, ba, bb) =>
      24 * w (σ r) ^ 2 * w (σ a) * w (σ b) * (p' r * (1 - p' r)) *
        bitFacR p' a ba * bitFacR p' b bb * x (σ r)).sum =
      (t211ASpecs.map fun (r, a, b, ba, bb) =>
      24 * w r ^ 2 * w a * w b * (p r * (1 - p r)) *
        bitFacR p a ba * bitFacR p b bb * x r).sum := by
    rw [list_map_sum_eq_fin_sum, list_map_sum_eq_fin_sum]
    have hinj : Function.Injective (findT211Idx t211ASpecs σ fl) := fun i j hij => by
      rcases (htA i).2 j with h1 | h2
      · rw [hij] at h1; simp at h1
      · exact h2
    refine Fintype.sum_bijective (findT211Idx t211ASpecs σ fl) (Finite.injective_iff_bijective.mp hinj) _ _ fun i => ?_
    exact t211EntryMatches_sound (htA i).1 w p x
  -- 4. Type 2-1-1 B sum
  have h4 : (t211BSpecs.map fun (r, a, b, ba, bb) =>
      24 * w (σ r) ^ 2 * w (σ a) * w (σ b) * (p' r * (1 - p' r)) *
        bitFacR p' a ba * bitFacR p' b bb * (1 - x (σ r))).sum =
      (t211BSpecs.map fun (r, a, b, ba, bb) =>
      24 * w r ^ 2 * w a * w b * (p r * (1 - p r)) *
        bitFacR p a ba * bitFacR p b bb * (1 - x r)).sum := by
    rw [list_map_sum_eq_fin_sum, list_map_sum_eq_fin_sum]
    have hinj : Function.Injective (findT211Idx t211BSpecs σ fl) := fun i j hij => by
      rcases (htB i).2 j with h1 | h2
      · rw [hij] at h1; simp at h1
      · exact h2
    refine Fintype.sum_bijective (findT211Idx t211BSpecs σ fl) (Finite.injective_iff_bijective.mp hinj) _ _ fun i => ?_
    exact t211EntryMatches_sound (htB i).1 w p (fun k => 1 - x k)
  -- 5. Type 3-1 sum
  have h5 : (∑ r : Fin 7, ∑ r2 : Fin 7, if r2 = r then 0 else
      24 * w (σ r) ^ 3 * w (σ r2) *
        (if P7.adj r r2 then p' r ^ 2 * (1 - p' r) * (1 - p' r2) else p' r * (1 - p' r) ^ 2 * p' r2) *
        (x (σ r) * (1 - x (σ r)))) =
      ∑ r : Fin 7, ∑ r2 : Fin 7, if r2 = r then 0 else
      24 * w r ^ 3 * w r2 *
        (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) *
        (x r * (1 - x r)) := by
    refine Fintype.sum_equiv σ _ _ fun r => Fintype.sum_equiv σ _ _ fun r2 => ?_
    by_cases hrr : r2 = r
    · subst hrr; simp
    · have hne : σ r2 ≠ σ r := fun h => hrr (σ.injective h)
      simp only [hrr, hne, ↓reduceIte]
      have ha : P7.adj (σ r) (σ r2) = xor (P7.adj r r2) fl := by
        rcases hadj r r2 with heq | hres
        · exact absurd heq.symm hrr
        · exact hres
      rw [ha]; dsimp only [p']
      cases fl <;> cases h_adj : P7.adj r r2 <;>
        simp only [h_adj, Bool.false_xor, Bool.true_xor, Bool.xor_false, Bool.xor_true,
          Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;> ring
  unfold polyFull
  dsimp only [p'] at h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5]

private lemma polyReor_symm_of_check {σ : Equiv.Perm (Fin 7)} {fl : Bool}
    (h0 : σ 0 = 0) (hchk : checkPermSymm σ fl = true) (w p x : Fin 7 → ℝ) :
    polyReor (fun j => w (σ j)) (fun j => if fl then 1 - p (σ j) else p (σ j)) (fun j => x (σ j)) =
      polyReor w p x := by
  unfold checkPermSymm at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨hd4, htA⟩, htB⟩, hadj⟩
  let p' : Fin 7 → ℝ := fun j => if fl then 1 - p (σ j) else p (σ j)
  have h1 : (d4Specs.map fun (a, b, c, d, g0, g1, g2) =>
      let gsum := maskFac4R p' a b c d g0 + maskFac4R p' a b c d g1 + maskFac4R p' a b c d g2
      if a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 then
        24 * w (σ a) * w (σ b) * w (σ c) * w (σ d) * (gsum - 1)
      else
        24 * w (σ a) * w (σ b) * w (σ c) * w (σ d) * gsum).sum =
      (d4Specs.map fun (a, b, c, d, g0, g1, g2) =>
      let gsum := maskFac4R p a b c d g0 + maskFac4R p a b c d g1 + maskFac4R p a b c d g2
      if a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 then
        24 * w a * w b * w c * w d * (gsum - 1)
      else
        24 * w a * w b * w c * w d * gsum).sum := by
    rw [list_map_sum_eq_fin_sum, list_map_sum_eq_fin_sum]
    have hinj : Function.Injective (findD4Idx σ) := fun i j hij => by
      rcases (hd4 i).2 j with h1 | h2
      · rw [hij] at h1; simp at h1
      · exact h2
    refine Fintype.sum_bijective (findD4Idx σ) (Finite.injective_iff_bijective.mp hinj) _ _ fun i => ?_
    have hm := (hd4 i).1
    rcases hs1 : d4Specs.get i with ⟨a, b, c, d, g0, g1, g2⟩
    rcases hs2 : d4Specs.get (findD4Idx σ i) with ⟨a', b', c', d', g0', g1', g2'⟩
    rw [hs1, hs2] at hm
    have hbase := d4EntryMatches_sound hm w p
    dsimp only at hbase ⊢
    -- Show `(a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0) ↔ (a' ≠ 0 ∧ b' ≠ 0 ∧ c' ≠ 0 ∧ d' ≠ 0)` and weight products match
    unfold d4EntryMatches at hm
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at hm
    rcases hm with ⟨⟨hm1, hm2⟩, _⟩
    let v1 := vec4 a b c d
    let v2 := vec4 a' b' c' d'
    let fwd : Fin 4 → Fin 4 := fun k => findPos4 v2 (σ (v1 k))
    let inv : Fin 4 → Fin 4 := fun j => findPos4 (fun k => σ (v1 k)) (v2 j)
    let e : Fin 4 ≃ Fin 4 :=
      { toFun := fwd, invFun := inv, left_inv := fun k => (hm1 k).2, right_inv := fun j => hm2 j }
    have hv : ∀ k : Fin 4, σ (v1 k) = v2 (e k) := fun k => (hm1 k).1
    have hw_eq : w (σ a) * w (σ b) * w (σ c) * w (σ d) = w a' * w b' * w c' * w d' := by
      have hl : w (σ a) * w (σ b) * w (σ c) * w (σ d) = ∏ k : Fin 4, w (σ (v1 k)) := by
        rw [Fin.prod_univ_four]; simp [v1, vec4]
      have hr : w a' * w b' * w c' * w d' = ∏ j : Fin 4, w (v2 j) := by
        rw [Fin.prod_univ_four]; simp [v2, vec4]
      rw [hl, hr]; exact Fintype.prod_equiv e _ _ (fun k => congrArg w (hv k))
    have hno0 : (a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0) ↔ (a' ≠ 0 ∧ b' ≠ 0 ∧ c' ≠ 0 ∧ d' ≠ 0) := by
      have hl : (a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0) ↔ ∀ k : Fin 4, v1 k ≠ 0 := by
        constructor
        · intro ⟨ha, hb, hc, hd⟩ k; fin_cases k <;> assumption
        · intro hall; exact ⟨hall 0, hall 1, hall 2, hall 3⟩
      have hr : (a' ≠ 0 ∧ b' ≠ 0 ∧ c' ≠ 0 ∧ d' ≠ 0) ↔ ∀ j : Fin 4, v2 j ≠ 0 := by
        constructor
        · intro ⟨ha, hb, hc, hd⟩ j; fin_cases j <;> assumption
        · intro hall; exact ⟨hall 0, hall 1, hall 2, hall 3⟩
      rw [hl, hr]
      constructor
      · intro hall j h0j
        have h1 := hv (e.symm j)
        rw [e.apply_symm_apply, h0j, ← h0] at h1
        exact hall (e.symm j) (σ.injective h1)
      · intro hall k h0k
        have h1 := hv k
        rw [h0k, h0] at h1
        exact hall (e k) h1.symm
    by_cases hL : a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0
    · rw [if_pos hL, if_pos (hno0.mp hL)]
      have h24 : 24 * w (σ a) * w (σ b) * w (σ c) * w (σ d) = 24 * w a' * w b' * w c' * w d' := by
        calc 24 * w (σ a) * w (σ b) * w (σ c) * w (σ d)
            = 24 * (w (σ a) * w (σ b) * w (σ c) * w (σ d)) := by ring
          _ = 24 * (w a' * w b' * w c' * w d') := by rw [hw_eq]
          _ = 24 * w a' * w b' * w c' * w d' := by ring
      calc 24 * w (σ a) * w (σ b) * w (σ c) * w (σ d) *
            ((maskFac4R p' a b c d g0 + maskFac4R p' a b c d g1 + maskFac4R p' a b c d g2) - 1)
          = 24 * w (σ a) * w (σ b) * w (σ c) * w (σ d) *
              (maskFac4R p' a b c d g0 + maskFac4R p' a b c d g1 + maskFac4R p' a b c d g2) -
            24 * w (σ a) * w (σ b) * w (σ c) * w (σ d) := by ring
        _ = 24 * w a' * w b' * w c' * w d' *
              (maskFac4R p a' b' c' d' g0' + maskFac4R p a' b' c' d' g1' + maskFac4R p a' b' c' d' g2') -
            24 * w a' * w b' * w c' * w d' := by rw [hbase, h24]
        _ = 24 * w a' * w b' * w c' * w d' *
              ((maskFac4R p a' b' c' d' g0' + maskFac4R p a' b' c' d' g1' + maskFac4R p a' b' c' d' g2') - 1) := by ring
    · rw [if_neg hL, if_neg (fun hR => hL (hno0.mpr hR))]
      exact hbase
  have h2 : (∑ r : Fin 7, if r = 0 then 0 else 4 * w (σ r) ^ 4 * p' r * (1 - p' r)) =
      ∑ r : Fin 7, if r = 0 then 0 else 4 * w r ^ 4 * p r * (1 - p r) := by
    refine Fintype.sum_equiv σ _ _ fun r => ?_
    have hr0 : (r = 0) ↔ (σ r = 0) := ⟨fun h => h ▸ h0, fun h => σ.injective (h.trans h0.symm)⟩
    by_cases h : r = 0
    · simp [h, h0]
    · have h' : σ r ≠ 0 := fun hc => h (hr0.mpr hc)
      simp only [h, h', ↓reduceIte]; dsimp only [p']; cases fl <;> simp <;> ring
  have h3 : (t211ASpecs.map fun (r, a, b, ba, bb) =>
      24 * w (σ r) ^ 2 * w (σ a) * w (σ b) * (p' r * (1 - p' r)) *
        bitFacR p' a ba * bitFacR p' b bb * x (σ r)).sum =
      (t211ASpecs.map fun (r, a, b, ba, bb) =>
      24 * w r ^ 2 * w a * w b * (p r * (1 - p r)) *
        bitFacR p a ba * bitFacR p b bb * x r).sum := by
    rw [list_map_sum_eq_fin_sum, list_map_sum_eq_fin_sum]
    have hinj : Function.Injective (findT211Idx t211ASpecs σ fl) := fun i j hij => by
      rcases (htA i).2 j with h1 | h2
      · rw [hij] at h1; simp at h1
      · exact h2
    refine Fintype.sum_bijective (findT211Idx t211ASpecs σ fl) (Finite.injective_iff_bijective.mp hinj) _ _ fun i => ?_
    exact t211EntryMatches_sound (htA i).1 w p x
  have h4 : (t211BSpecs.map fun (r, a, b, ba, bb) =>
      24 * w (σ r) ^ 2 * w (σ a) * w (σ b) * (p' r * (1 - p' r)) *
        bitFacR p' a ba * bitFacR p' b bb * (1 - x (σ r))).sum =
      (t211BSpecs.map fun (r, a, b, ba, bb) =>
      24 * w r ^ 2 * w a * w b * (p r * (1 - p r)) *
        bitFacR p a ba * bitFacR p b bb * (1 - x r)).sum := by
    rw [list_map_sum_eq_fin_sum, list_map_sum_eq_fin_sum]
    have hinj : Function.Injective (findT211Idx t211BSpecs σ fl) := fun i j hij => by
      rcases (htB i).2 j with h1 | h2
      · rw [hij] at h1; simp at h1
      · exact h2
    refine Fintype.sum_bijective (findT211Idx t211BSpecs σ fl) (Finite.injective_iff_bijective.mp hinj) _ _ fun i => ?_
    exact t211EntryMatches_sound (htB i).1 w p (fun k => 1 - x k)
  have h5 : (∑ r : Fin 7, ∑ r2 : Fin 7, if r2 = r then 0 else
      24 * w (σ r) ^ 3 * w (σ r2) *
        (if P7.adj r r2 then p' r ^ 2 * (1 - p' r) * (1 - p' r2) else p' r * (1 - p' r) ^ 2 * p' r2) *
        (x (σ r) * (1 - x (σ r)))) =
      ∑ r : Fin 7, ∑ r2 : Fin 7, if r2 = r then 0 else
      24 * w r ^ 3 * w r2 *
        (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) *
        (x r * (1 - x r)) := by
    refine Fintype.sum_equiv σ _ _ fun r => Fintype.sum_equiv σ _ _ fun r2 => ?_
    by_cases hrr : r2 = r
    · subst hrr; simp
    · have hne : σ r2 ≠ σ r := fun h => hrr (σ.injective h)
      simp only [hrr, hne, ↓reduceIte]
      have ha : P7.adj (σ r) (σ r2) = xor (P7.adj r r2) fl := by
        rcases hadj r r2 with heq | hres
        · exact absurd heq.symm hrr
        · exact hres
      rw [ha]; dsimp only [p']
      cases fl <;> cases h_adj : P7.adj r r2 <;>
        simp only [h_adj, Bool.false_xor, Bool.true_xor, Bool.xor_false, Bool.xor_true,
          Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;> ring
  unfold polyReor
  dsimp only [p'] at h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5]

/-- The 42-element symmetry group `G = Aut(P₇) × {id, negFlip}` acting on `Fin 7` via
`permG a b fl j = invMul(a) * (if fl then -j else j) - b`. -/
def invMul7 : Fin 3 → Fin 7
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 4
  | ⟨2, _⟩ => 2

def mul7 : Fin 3 → Fin 7
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 4

def permG (a : Fin 3) (b : Fin 7) (fl : Bool) : Equiv.Perm (Fin 7) where
  toFun j := invMul7 a * (if fl then -j else j) - b
  invFun k := if fl then -(mul7 a * (k + b)) else mul7 a * (k + b)
  left_inv j := by fin_cases a <;> cases fl <;> fin_cases j <;> fin_cases b <;> decide
  right_inv k := by fin_cases a <;> cases fl <;> fin_cases k <;> fin_cases b <;> decide

set_option maxHeartbeats 1600000 in
private lemma checkPermSymm_permG :
    ∀ a : Fin 3, ∀ b : Fin 7, ∀ fl : Bool, checkPermSymm (permG a b fl) fl = true := by
  decide +kernel

lemma polyFull_permG (a : Fin 3) (b : Fin 7) (fl : Bool) (w p x : Fin 7 → ℝ) :
    polyFull (fun j => w (permG a b fl j))
      (fun j => if fl then 1 - p (permG a b fl j) else p (permG a b fl j))
      (fun j => x (permG a b fl j)) = polyFull w p x :=
  polyFull_symm_of_check (checkPermSymm_permG a b fl) w p x

lemma permG_zero_fix (a : Fin 3) (fl : Bool) : permG a 0 fl 0 = 0 := by
  fin_cases a <;> cases fl <;> decide

lemma polyReor_permG0 (a : Fin 3) (fl : Bool) (w p x : Fin 7 → ℝ) :
    polyReor (fun j => w (permG a 0 fl j))
      (fun j => if fl then 1 - p (permG a 0 fl j) else p (permG a 0 fl j))
      (fun j => x (permG a 0 fl j)) = polyReor w p x :=
  polyReor_symm_of_check (permG_zero_fix a fl) (checkPermSymm_permG a 0 fl) w p x

/-- Exact `P₇`-deviation coordinate `q_j` around part `0`: `1 - p_j` if `P7.adj 0 j`, else `p_j`. -/
def devQ (p : Fin 7 → ℝ) (j : Fin 7) : ℝ :=
  if P7.adj 0 j then 1 - p j else p j

private lemma p7_adj_permG0 (a : Fin 3) (fl : Bool) (j : Fin 7) (hj : j ≠ 0) :
    P7.adj 0 (permG a 0 fl j) = xor (P7.adj 0 j) fl := by
  revert a fl j hj; decide

lemma devQ_permG0 (a : Fin 3) (fl : Bool) (p : Fin 7 → ℝ) {j : Fin 7} (hj : j ≠ 0) :
    devQ (fun k => if fl then 1 - p (permG a 0 fl k) else p (permG a 0 fl k)) j =
      devQ p (permG a 0 fl j) := by
  unfold devQ
  rw [p7_adj_permG0 a fl j hj]
  cases fl <;> cases P7.adj 0 j <;>
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;> ring

lemma bsSum_permG0 (a : Fin 3) (fl : Bool) (p : Fin 7 → ℝ) :
    bsSum (fun j => if fl then 1 - p (permG a 0 fl j) else p (permG a 0 fl j)) = bsSum p := by
  have hbs : ∀ q : Fin 7 → ℝ, bsSum q = ∑ j : Fin 7, if j = 0 then 0 else devQ q j := fun q => by
    rw [Fin.sum_univ_seven]; unfold bsSum devQ
    have h1 : (1 : Fin 7) ≠ 0 := by decide
    have h2 : (2 : Fin 7) ≠ 0 := by decide
    have h3 : (3 : Fin 7) ≠ 0 := by decide
    have h4 : (4 : Fin 7) ≠ 0 := by decide
    have h5 : (5 : Fin 7) ≠ 0 := by decide
    have h6 : (6 : Fin 7) ≠ 0 := by decide
    simp only [p7_adj_table, h1, h2, h3, h4, h5, h6, ↓reduceIte, Bool.false_eq_true]
    ring
  rw [hbs, hbs]
  refine Fintype.sum_equiv (permG a 0 fl) _ _ fun j => ?_
  by_cases hj : j = 0
  · subst hj; simp [permG_zero_fix]
  · have hj' : permG a 0 fl j ≠ 0 := fun h => hj ((permG a 0 fl).injective (h.trans (permG_zero_fix a fl).symm))
    simp only [hj, hj', ↓reduceIte]
    exact devQ_permG0 a fl p hj

end PolySymmetries

/-! ## Section 2: Partition Relabeling by `shiftPerm` -/

section RelabelShift

def shiftPerm (d : Fin 7) : Equiv.Perm (Fin 7) := Equiv.addRight d

lemma p7_adj_shift (d i j : Fin 7) : P7.adj (i + d) (j + d) = P7.adj i j := by
  fin_cases d <;> fin_cases i <;> fin_cases j <;> decide

lemma shift_goodFiber {n : ℕ} {T : Tournament n} (P : PartitionStats T) (d j : Fin 7) :
    (relabelPartition P (shiftPerm d)).goodFiber (j + d) = P.goodFiber j := by
  ext v; simp only [PartitionStats.goodFiber, relabelPartition, shiftPerm, Finset.mem_filter,
    Finset.mem_univ, true_and, Option.map_eq_some_iff]
  constructor
  · rintro ⟨i, hi, hid⟩
    have : i = j := (Equiv.addRight d).injective hid
    rw [← this]; exact hi
  · intro hv; exact ⟨j, hv, rfl⟩

lemma shift_goodFiber' {n : ℕ} {T : Tournament n} (P : PartitionStats T) (d j : Fin 7) :
    (relabelPartition P (shiftPerm d)).goodFiber j = P.goodFiber (j - d) := by
  have h := shift_goodFiber P d (j - d)
  simpa using h

lemma shift_badSet {n : ℕ} {T : Tournament n} (P : PartitionStats T) (d : Fin 7) :
    (relabelPartition P (shiftPerm d)).badSet = P.badSet := by
  ext v; simp [PartitionStats.badSet, relabelPartition]

lemma shift_epsB {n : ℕ} {T : Tournament n} (P : PartitionStats T) (d : Fin 7) :
    (relabelPartition P (shiftPerm d)).epsB = P.epsB := by
  unfold PartitionStats.epsB; rw [shift_badSet]

lemma shift_epsE {n : ℕ} {T : Tournament n} (P : PartitionStats T) (d : Fin 7) :
    (relabelPartition P (shiftPerm d)).epsE = P.epsE := by
  classical
  have hbad_eq : (relabelPartition P (shiftPerm d)).badCrossOrdered = P.badCrossOrdered := by
    unfold PartitionStats.badCrossOrdered
    congr 1
    ext ⟨u, v⟩
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, relabelPartition, shiftPerm]
    cases hu : P.part u <;> cases hv : P.part v <;> simp only [Option.map_none, Option.map_some, Equiv.coe_addRight]
    rw [p7_adj_shift]
    exact ⟨fun ⟨hne, ha⟩ => ⟨fun h => hne (by rw [h]), ha⟩, fun ⟨hne, ha⟩ => ⟨fun h => hne (add_right_cancel h), ha⟩⟩
  unfold PartitionStats.epsE
  rw [hbad_eq]

lemma shift_bal {n : ℕ} {T : Tournament n} (P : PartitionStats T) (d : Fin 7) :
    (relabelPartition P (shiftPerm d)).bal = P.bal := by
  unfold PartitionStats.bal PartitionStats.w
  symm
  refine Fintype.sum_equiv (shiftPerm d) _ _ fun j => ?_
  change (((P.goodFiber j).card : ℚ) / (n : ℚ) - 1 / 7) ^ 2 =
    ((((relabelPartition P (shiftPerm d)).goodFiber (j + d)).card : ℚ) / (n : ℚ) - 1 / 7) ^ 2
  rw [shift_goodFiber]

lemma shift_wReal {n : ℕ} {T : Tournament n} (P : PartitionStats T) (d j : Fin 7) :
    wReal (relabelPartition P (shiftPerm d)) j = wReal P (j - d) := by
  unfold wReal; rw [shift_goodFiber']

lemma shift_outFrac {n : ℕ} (T : Tournament n) (P : PartitionStats T) (v : Fin n) (d j : Fin 7) :
    outFrac T (relabelPartition P (shiftPerm d)) v j = outFrac T P v (j - d) := by
  unfold outFrac partOut; rw [shift_goodFiber']

lemma shift_badNeighV {n : ℕ} (T : Tournament n) (P : PartitionStats T) (d i : Fin 7) (v : Fin n) :
    badNeighV T (relabelPartition P (shiftPerm d)) (i + d) v = badNeighV T P i v := by
  classical
  unfold badNeighV
  ext u
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_erase]
  simp only [Finset.mem_univ, and_true, relabelPartition, shiftPerm]
  refine and_congr_right fun _ => ?_
  cases hu : P.part u with
  | none => simp
  | some j =>
      simp only [Option.map_some, Equiv.coe_addRight, p7_adj_shift]
      exact ⟨fun ⟨hne, ha⟩ => ⟨fun h => hne (by rw [h]), ha⟩,
             fun ⟨hne, ha⟩ => ⟨fun h => hne (add_right_cancel h), ha⟩⟩

end RelabelShift

/-! ## Section 3: Pure-Kernel Orbit Cover Tables & Pass-1 / Shell-V Elimination -/

section Pass1AndShellV

private def checkBoxValid (b : BoxSpec) : Bool :=
  decide (0 < b.K) && (List.finRange 7).all (fun j => decide (0 ≤ b.A j ∧ b.A j ≤ b.B j ∧ b.B j ≤ b.K))

private lemma boxValid_of_check {b : BoxSpec} (h : checkBoxValid b = true) : b.valid := by
  unfold checkBoxValid at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at h
  exact h

private def actMask7 (a : Fin 3) (b : Fin 7) (fl : Bool) (mask : Nat) : Nat :=
  let bit (j : Fin 7) : Nat :=
    let src := permG a b fl j
    let b0 := ((mask >>> src.val) &&& 1) != 0
    if xor b0 fl then 1 else 0
  bit 0 + 2 * bit 1 + 4 * bit 2 + 8 * bit 3 + 16 * bit 4 + 32 * bit 5 + 64 * bit 6

private lemma actMask7_testBit (a : Fin 3) (b : Fin 7) (fl : Bool) (mask : Nat) (j : Fin 7) :
    (((actMask7 a b fl mask >>> j.val) &&& 1) != 0) =
      xor (((mask >>> (permG a b fl j).val) &&& 1) != 0) fl := by
  unfold actMask7
  dsimp only
  have hb : ∀ i : Fin 7, (if xor (((mask >>> (permG a b fl i).val) &&& 1) != 0) fl then 1 else 0) < 2 :=
    fun i => by split_ifs <;> omega
  rw [bit7_extract (hb 0) (hb 1) (hb 2) (hb 3) (hb 4) (hb 5) (hb 6) j]
  fin_cases j <;> exact ite_one_zero_bne_zero _

private def nonP7Masks : List Nat := [0, 1, 3, 7, 13]

set_option maxHeartbeats 800000 in
private lemma halfCube_orbit_cover :
    ∀ m : Fin 128,
      (∃ a : Fin 3, ∃ b : Fin 7, ∃ fl : Bool, actMask7 a b fl m.val ∈ nonP7Masks) ∨
      (∃ c : Fin 7, ∀ j : Fin 7, j ≠ c → (((m.val >>> j.val) &&& 1) != 0) = P7.adj c j) := by
  decide +kernel

private def actMask6 (a : Fin 3) (fl : Bool) (mask6 : Nat) : Nat :=
  let bit (j : Fin 6) : Nat :=
    let j7 : Fin 7 := ⟨j.val + 1, by omega⟩
    let src := permG a 0 fl j7
    if ((mask6 >>> (src.val - 1)) &&& 1) != 0 then 1 else 0
  bit 0 + 2 * bit 1 + 4 * bit 2 + 8 * bit 3 + 16 * bit 4 + 32 * bit 5

private lemma actMask6_testBit (a : Fin 3) (fl : Bool) (mask6 : Nat) (j : Fin 6) :
    (((actMask6 a fl mask6 >>> j.val) &&& 1) != 0) =
      (((mask6 >>> ((permG a 0 fl ⟨j.val + 1, by omega⟩).val - 1)) &&& 1) != 0) := by
  unfold actMask6
  dsimp only
  have hb : ∀ i : Fin 6, (if (((mask6 >>> ((permG a 0 fl ⟨i.val + 1, by omega⟩).val - 1)) &&& 1) != 0) then 1 else 0) < 2 :=
    fun i => by split_ifs <;> omega
  rw [bit6_extract (hb 0) (hb 1) (hb 2) (hb 3) (hb 4) (hb 5) j]
  fin_cases j <;> exact ite_one_zero_bne_zero _

private def subset6Reps : List Nat := [1, 3, 5, 33, 7, 11, 19, 35, 15, 23, 27, 51, 31, 63]

private lemma subset6_orbit_cover :
    ∀ m : Fin 64, m.val ≠ 0 →
      ∃ a : Fin 3, ∃ fl : Bool, actMask6 a fl m.val ∈ subset6Reps := by
  decide

private lemma g0_transitive_16 :
    ∀ j : Fin 7, j ≠ 0 → ∃ a : Fin 3, ∃ fl : Bool, permG a 0 fl 1 = j := by
  decide

lemma p7_disagree_three :
    ∀ i k : Fin 7, i ≠ k →
      ((Finset.univ : Finset (Fin 7)).filter fun r => r ≠ i ∧ r ≠ k ∧ P7.adj i r ≠ P7.adj k r).card = 3 := by
  decide

/-- Unified Pass-1 contradiction: any box verified with `f0Num / f0Den ≤ 1249 / 4` and `m1Max ≤ 219`
forces `polyFull w p x + 4 * eb + 6 * ea ≤ 3 / 20`, contradicting `5 * n^4 < 800 * degT11 T v`. -/
private lemma pass1_box_contra {n : ℕ} (hn : 0 < n) {T : Tournament n} {P : PartitionStats T} {v : Fin n}
    (hsimp : 8 * (P.epsB : ℝ) + 50 * (P.epsE : ℝ) + 140 * (P.bal : ℝ) ≤ 1 / 30)
    (hdeg : 5 * n ^ 4 < 800 * degT11 T v)
    {b : BoxSpec} (hv : b.valid) {f0Num f0Den m1Max : Int}
    (hden : 0 < f0Den) (hchk : checkPass1Box b f0Num f0Den m1Max = true)
    (hf0_le : (f0Num : ℝ) / (f0Den : ℝ) ≤ 1249 / 4)
    (hm1_le : (m1Max : ℝ) ≤ 219)
    (a : Fin 3) (sh : Fin 7) (fl : Bool)
    (hp : b.mem (fun j => if fl then 1 - outFrac T P v (permG a sh fl j) else outFrac T P v (permG a sh fl j))) :
    False := by
  let σ := permG a sh fl
  let w' : Fin 7 → ℝ := fun j => wReal P (σ j)
  let p' : Fin 7 → ℝ := fun j => if fl then 1 - outFrac T P v (σ j) else outFrac T P v (σ j)
  let x' : Fin 7 → ℝ := fun j => crossFrac T P v (σ j)
  have hw0 : ∀ j, 0 ≤ w' j := fun j => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hwsum_P : ∑ j : Fin 7, wReal P j = 1 - (P.epsB : ℝ) := by
    have hq := P.sum_w_add_epsB hn
    have hr : (∑ j : Fin 7, (P.w j : ℝ)) + (P.epsB : ℝ) = 1 := by exact_mod_cast hq
    have hweq : ∀ j, wReal P j = (P.w j : ℝ) := fun j => by
      unfold wReal PartitionStats.w; push_cast; rfl
    simp_rw [hweq]; linarith
  have hwsum' : ∑ j : Fin 7, w' j ≤ 1 := by
    have heq : ∑ j : Fin 7, w' j = ∑ j : Fin 7, wReal P j := Fintype.sum_equiv σ _ _ (fun _ => rfl)
    have heb0 : (0 : ℝ) ≤ (P.epsB : ℝ) := by
      unfold PartitionStats.epsB; positivity
    linarith
  have hbal' : ∑ j : Fin 7, (w' j - 1 / 7) ^ 2 = (P.bal : ℝ) := by
    have heq : ∑ j : Fin 7, (w' j - 1 / 7) ^ 2 = ∑ j : Fin 7, (wReal P j - 1 / 7) ^ 2 :=
      Fintype.sum_equiv σ _ _ (fun _ => rfl)
    rw [heq]
    unfold PartitionStats.bal PartitionStats.w wReal; push_cast; rfl
  have hsound := checkPass1Box_sound hv hden hchk hw0 hwsum' hbal' hp
    (fun j => (crossFrac_mem_Icc T P v (σ j)).1) (fun j => (crossFrac_mem_Icc T P v (σ j)).2)
  dsimp only at hsound
  rw [polyFull_permG a sh fl (wReal P) (outFrac T P v) (crossFrac T P v)] at hsound
  have hdeg_le := degT11_le_polyFull hn T P v
  have hdeg_gt : (3 / 20 : ℝ) < 24 * (degT11 T v : ℝ) / (n : ℝ) ^ 4 := by
    have hn4 : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
    rw [lt_div_iff₀ hn4]
    have hR : 5 * (n : ℝ) ^ 4 < 800 * (degT11 T v : ℝ) := by exact_mod_cast hdeg
    linarith
  let D : ℝ := Real.sqrt (P.bal : ℝ)
  have hbal0 : (0 : ℝ) ≤ (P.bal : ℝ) := by
    rw [← hbal']; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have heb0 : (0 : ℝ) ≤ (P.epsB : ℝ) := by unfold PartitionStats.epsB; positivity
  have hea0 : (0 : ℝ) ≤ (P.epsE : ℝ) := by unfold PartitionStats.epsE; positivity
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hD2 : D ^ 2 = (P.bal : ℝ) := Real.sq_sqrt hbal0
  have hD64 : D ≤ 1 / 64 := by
    have : D ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by rw [hD2]; linarith
    nlinarith only [this, hD0]
  have hfac : 1 + (21 / 2) * D + 49 * D ^ 2 + (343 / 4) * D ^ 3 ≤ 1 + (23 / 2) * D := by
    have hD2_le : D ^ 2 ≤ (1 / 64 : ℝ) * D := by nlinarith only [hD0, hD64]
    have hD3_le : D ^ 3 ≤ (1 / 4096 : ℝ) * D := by nlinarith only [hD0, hD64, hD2_le]
    linarith only [hD0, hD2_le, hD3_le]
  have hm1_term : ((m1Max : ℝ) / 343) * ((131 / 100 : ℝ) * D) *
      (1 + (21 / 2) * D + 49 * D ^ 2 + (343 / 4) * D ^ 3) ≤
      (219 / 343 : ℝ) * ((131 / 100 : ℝ) * D) * (1 + (23 / 2) * D) := by
    have h1 : (m1Max : ℝ) / 343 ≤ 219 / 343 := by linarith
    have h2 : 0 ≤ (131 / 100 : ℝ) * D := by linarith
    have h3 : 0 ≤ 1 + (21 / 2) * D + 49 * D ^ 2 + (343 / 4) * D ^ 3 := by positivity
    have h4 : ((m1Max : ℝ) / 343) * ((131 / 100 : ℝ) * D) ≤ (219 / 343 : ℝ) * ((131 / 100 : ℝ) * D) :=
      mul_le_mul_of_nonneg_right h1 h2
    calc _ ≤ ((219 / 343 : ℝ) * ((131 / 100 : ℝ) * D)) * (1 + (21 / 2) * D + 49 * D ^ 2 + (343 / 4) * D ^ 3) :=
            mul_le_mul_of_nonneg_right h4 h3
      _ ≤ _ := mul_le_mul_of_nonneg_left hfac (by positivity)
  have herr_le : 4 * (P.epsB : ℝ) + 6 * (P.epsE : ℝ) ≤ 1 / 60 - 70 * D ^ 2 := by
    rw [hD2]; linarith
  have hpoly_le : (1249 / 4 : ℝ) / 2401 +
      (219 / 343 : ℝ) * ((131 / 100 : ℝ) * D) * (1 + (23 / 2) * D) + (1 / 60 - 70 * D ^ 2) ≤ 3 / 20 := by
    nlinarith only [sq_nonneg (D - 7 / 1000)]
  linarith

/-- Helper: `b.mem p` for a half-cube box `K = 2` from its 7-bit mask. -/
private lemma halfCube_mem_of_mask {p : Fin 7 → ℝ} {mask : Nat} {b : BoxSpec}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1)
    (hK : b.K = 2)
    (hbits : ∀ j : Fin 7,
      let bit := ((mask >>> j.val) &&& 1) != 0
      b.A j = (if bit then 1 else 0) ∧ b.B j = (if bit then 2 else 1))
    (hmatch : ∀ j : Fin 7, (((mask >>> j.val) &&& 1) != 0) = true → 1 / 2 ≤ p j)
    (hmatch0 : ∀ j : Fin 7, (((mask >>> j.val) &&& 1) != 0) = false → p j ≤ 1 / 2) :
    b.mem p := by
  intro j
  have hb := hbits j
  dsimp only at hb
  rw [hK, hb.1, hb.2]
  cases h : (((mask >>> j.val) &&& 1) != 0)
  · simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_zero, Int.cast_one, Int.cast_ofNat, zero_div]
    exact ⟨hp0 j, by linarith [hmatch0 j h]⟩
  · simp only [↓reduceIte, Int.cast_one, Int.cast_ofNat]
    exact ⟨by linarith [hmatch j h], by linarith [hp1 j]⟩

/-- Every vertex `v` lies in some `P₇` corner `c : Fin 7` (i.e., `devQ` around `c` is `≤ 1/2`). -/
private lemma exists_p7_corner_V {n : ℕ} (hn : 0 < n) {T : Tournament n} {P : PartitionStats T} (v : Fin n)
    (hsimp : 8 * (P.epsB : ℝ) + 50 * (P.epsE : ℝ) + 140 * (P.bal : ℝ) ≤ 1 / 30)
    (hdeg : 5 * n ^ 4 < 800 * degT11 T v) :
    ∃ c : Fin 7, ∀ j : Fin 7, j ≠ c →
      (if P7.adj c j then 1 - outFrac T P v j else outFrac T P v j) ≤ 1 / 2 := by
  classical
  let bit (j : Fin 7) : Nat := if 1 / 2 ≤ outFrac T P v j then 1 else 0
  let mVal : Nat := bit 0 + 2 * bit 1 + 4 * bit 2 + 8 * bit 3 + 16 * bit 4 + 32 * bit 5 + 64 * bit 6
  have hmLt : mVal < 128 := by
    have hb : ∀ j : Fin 7, bit j ≤ 1 := fun j => by dsimp only [bit]; split_ifs <;> omega
    have := hb 0; have := hb 1; have := hb 2; have := hb 3; have := hb 4; have := hb 5; have := hb 6
    omega
  have hmBit : ∀ j : Fin 7, (((mVal >>> j.val) &&& 1) != 0) = decide (1 / 2 ≤ outFrac T P v j) := by
    intro j
    have hb : ∀ i : Fin 7, bit i < 2 := fun i => by dsimp only [bit]; split_ifs <;> omega
    dsimp only [mVal]
    rw [bit7_extract (hb 0) (hb 1) (hb 2) (hb 3) (hb 4) (hb 5) (hb 6) j]
    fin_cases j <;> exact ite_prop_one_zero_bne_zero _
  rcases halfCube_orbit_cover ⟨mVal, hmLt⟩ with ⟨a, sh, fl, hmem⟩ | ⟨c, hc⟩
  · exfalso
    let p' : Fin 7 → ℝ := fun j => if fl then 1 - outFrac T P v (permG a sh fl j) else outFrac T P v (permG a sh fl j)
    have hp0 : ∀ j, 0 ≤ p' j := fun j => by
      dsimp only [p']; have h := outFrac_mem_Icc T P v (permG a sh fl j); cases fl <;> simp <;> linarith
    have hp1 : ∀ j, p' j ≤ 1 := fun j => by
      dsimp only [p']; have h := outFrac_mem_Icc T P v (permG a sh fl j); cases fl <;> simp <;> linarith
    have hmatch1 : ∀ j : Fin 7, (((actMask7 a sh fl mVal >>> j.val) &&& 1) != 0) = true → 1 / 2 ≤ p' j := by
      intro j hj
      rw [actMask7_testBit, hmBit] at hj
      dsimp only [p']
      cases fl
      · simp only [Bool.xor_false, decide_eq_true_eq] at hj; simp only [Bool.false_eq_true, ↓reduceIte]; exact hj
      · simp only [Bool.xor_true, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at hj; simp only [↓reduceIte]; linarith
    have hmatch0 : ∀ j : Fin 7, (((actMask7 a sh fl mVal >>> j.val) &&& 1) != 0) = false → p' j ≤ 1 / 2 := by
      intro j hj
      rw [actMask7_testBit, hmBit] at hj
      dsimp only [p']
      cases fl
      · simp only [Bool.xor_false, decide_eq_false_iff_not, not_le] at hj; simp only [Bool.false_eq_true, ↓reduceIte]; linarith
      · simp only [Bool.xor_true, Bool.not_eq_false', decide_eq_true_eq] at hj; simp only [↓reduceIte]; linarith
    simp only [nonP7Masks, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h0 | h1 | h3 | h7 | h13
    · exact pass1_box_contra hn hsimp hdeg (boxValid_of_check (b := nonP7_0Box) (by decide)) (by decide) nonP7_0_ok
        (by norm_num) (by norm_num) a sh fl
        (halfCube_mem_of_mask (mask := 0) hp0 hp1 rfl (by intro j; fin_cases j <;> decide)
          (fun j hj => hmatch1 j (by rw [h0]; exact hj)) (fun j hj => hmatch0 j (by rw [h0]; exact hj)))
    · exact pass1_box_contra hn hsimp hdeg (boxValid_of_check (b := nonP7_1Box) (by decide)) (by decide) nonP7_1_ok
        (by norm_num) (by norm_num) a sh fl
        (halfCube_mem_of_mask (mask := 1) hp0 hp1 rfl (by intro j; fin_cases j <;> decide)
          (fun j hj => hmatch1 j (by rw [h1]; exact hj)) (fun j hj => hmatch0 j (by rw [h1]; exact hj)))
    · exact pass1_box_contra hn hsimp hdeg (boxValid_of_check (b := nonP7_3Box) (by decide)) (by decide) nonP7_3_ok
        (by norm_num) (by norm_num) a sh fl
        (halfCube_mem_of_mask (mask := 3) hp0 hp1 rfl (by intro j; fin_cases j <;> decide)
          (fun j hj => hmatch1 j (by rw [h3]; exact hj)) (fun j hj => hmatch0 j (by rw [h3]; exact hj)))
    · exact pass1_box_contra hn hsimp hdeg (boxValid_of_check (b := nonP7_7Box) (by decide)) (by decide) nonP7_7_ok
        (by norm_num) (by norm_num) a sh fl
        (halfCube_mem_of_mask (mask := 7) hp0 hp1 rfl (by intro j; fin_cases j <;> decide)
          (fun j hj => hmatch1 j (by rw [h7]; exact hj)) (fun j hj => hmatch0 j (by rw [h7]; exact hj)))
    · exact pass1_box_contra hn hsimp hdeg (boxValid_of_check (b := nonP7_13Box) (by decide)) (by decide) nonP7_13_ok
        (by norm_num) (by norm_num) a sh fl
        (halfCube_mem_of_mask (mask := 13) hp0 hp1 rfl (by intro j; fin_cases j <;> decide)
          (fun j hj => hmatch1 j (by rw [h13]; exact hj)) (fun j hj => hmatch0 j (by rw [h13]; exact hj)))
  · refine ⟨c, fun j hj => ?_⟩
    have hcj := hc j hj
    rw [hmBit j] at hcj
    cases hadj : P7.adj c j
    · rw [hadj] at hcj
      simp only [decide_eq_false_iff_not, not_le] at hcj
      simp only [Bool.false_eq_true, ↓reduceIte]; linarith
    · rw [hadj] at hcj
      simp only [decide_eq_true_eq] at hcj
      simp only [↓reduceIte]; linarith

/-- Helper: `b.mem p` for a `K = 4` `P₇`-corner box specified by a 6-bit mask of `{j ∈ 1..6 : q_j ≥ 1/4}`. -/
private lemma corner4_mem_of_mask {p : Fin 7 → ℝ} {mask6 : Nat} {b : BoxSpec}
    (hp0 : 0 ≤ p 0 ∧ p 0 ≤ 1)
    (hq0 : ∀ j : Fin 7, j ≠ 0 → 0 ≤ devQ p j ∧ devQ p j ≤ 1 / 2)
    (hK : b.K = 4)
    (h0 : b.A0 = 0 ∧ b.B0 = 4)
    (hbits : ∀ j : Fin 6,
      let j7 : Fin 7 := ⟨j.val + 1, by omega⟩
      let hi := ((mask6 >>> j.val) &&& 1) != 0
      b.A j7 = (if P7.adj 0 j7 then (if hi then 2 else 3) else (if hi then 1 else 0)) ∧
      b.B j7 = (if P7.adj 0 j7 then (if hi then 3 else 4) else (if hi then 2 else 1)))
    (hge : ∀ j : Fin 6, (((mask6 >>> j.val) &&& 1) != 0) = true → 1 / 4 ≤ devQ p ⟨j.val + 1, by omega⟩)
    (hle : ∀ j : Fin 6, (((mask6 >>> j.val) &&& 1) != 0) = false → devQ p ⟨j.val + 1, by omega⟩ ≤ 1 / 4) :
    b.mem p := by
  intro j
  by_cases hj0 : j = 0
  · subst hj0
    simp only [BoxSpec.A, BoxSpec.B, h0.1, h0.2, hK, Int.cast_zero, Int.cast_ofNat, zero_div,
      div_self (by norm_num : (4 : ℝ) ≠ 0)]
    exact hp0
  · let j6 : Fin 6 := ⟨j.val - 1, by omega⟩
    have hj_eq : (⟨j6.val + 1, by omega⟩ : Fin 7) = j := Fin.ext (by dsimp [j6]; omega)
    have hb := hbits j6
    dsimp only at hb
    rw [hj_eq] at hb
    rw [hK, hb.1, hb.2]
    have hq := hq0 j hj0
    unfold devQ at hq
    cases hbit : (((mask6 >>> j6.val) &&& 1) != 0)
    · have hle' := hle j6 hbit; rw [hj_eq] at hle'; unfold devQ at hle'
      cases hadj : P7.adj 0 j <;> simp only [hadj, hbit, Bool.false_eq_true, ↓reduceIte,
        Int.cast_zero, Int.cast_one, Int.cast_ofNat] at hq hle' ⊢ <;> constructor <;> linarith
    · have hge' := hge j6 hbit; rw [hj_eq] at hge'; unfold devQ at hge'
      cases hadj : P7.adj 0 j <;> simp only [hadj, hbit, Bool.false_eq_true, ↓reduceIte,
        Int.cast_zero, Int.cast_one, Int.cast_ofNat] at hq hge' ⊢ <;> constructor <;> linarith

/-- Unified Shell-V contradiction around corner `0`: any `checkShellVBox` box gives `≤ -1/2401`,
contradicting extremality (`countT11 (reorientVert T P 0 v) ≤ countT11 T`) for `n ≥ N0_flag`. -/
private lemma shellV_box_contra {n : ℕ} (hn : N0_flag ≤ n) {T : Tournament n} {P : PartitionStats T} {v : Fin n}
    (hmax : ∀ T' : Tournament n, countT11 T' ≤ countT11 T)
    (hsimp : 8 * (P.epsB : ℝ) + 50 * (P.epsE : ℝ) + 140 * (P.bal : ℝ) ≤ 1 / 30)
    {b : BoxSpec} (hv : b.valid) (hchk : checkShellVBox b = true)
    (a : Fin 3) (fl : Bool)
    (hp : b.mem (fun j => if fl then 1 - outFrac T P v (permG a 0 fl j) else outFrac T P v (permG a 0 fl j))) :
    False := by
  have hn0 : 0 < n := lt_of_lt_of_le (by unfold N0_flag; positivity) hn
  let σ := permG a 0 fl
  let w' : Fin 7 → ℝ := fun j => wReal P (σ j)
  let p' : Fin 7 → ℝ := fun j => if fl then 1 - outFrac T P v (σ j) else outFrac T P v (σ j)
  let x' : Fin 7 → ℝ := fun j => crossFrac T P v (σ j)
  have hwsum_P : ∑ j : Fin 7, wReal P j = 1 - (P.epsB : ℝ) := by
    have hq := P.sum_w_add_epsB hn0
    have hr : (∑ j : Fin 7, (P.w j : ℝ)) + (P.epsB : ℝ) = 1 := by exact_mod_cast hq
    have hweq : ∀ j, wReal P j = (P.w j : ℝ) := fun j => by unfold wReal PartitionStats.w; push_cast; rfl
    simp_rw [hweq]; linarith
  have hwsum' : ∑ j : Fin 7, w' j = 1 - (P.epsB : ℝ) :=
    (Fintype.sum_equiv σ _ _ (fun _ => rfl)).trans hwsum_P
  have hbal' : ∑ j : Fin 7, (w' j - 1 / 7) ^ 2 = (P.bal : ℝ) := by
    have heq : ∑ j : Fin 7, (w' j - 1 / 7) ^ 2 = ∑ j : Fin 7, (wReal P j - 1 / 7) ^ 2 :=
      Fintype.sum_equiv σ _ _ (fun _ => rfl)
    rw [heq]
    unfold PartitionStats.bal PartitionStats.w wReal; push_cast; rfl
  have heb0 : (0 : ℝ) ≤ (P.epsB : ℝ) := by unfold PartitionStats.epsB; positivity
  have hea0 : (0 : ℝ) ≤ (P.epsE : ℝ) := by unfold PartitionStats.epsE; positivity
  have hbal0 : (0 : ℝ) ≤ (P.bal : ℝ) := by
    rw [← hbal']; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsound := checkShellVBox_sound hv hchk heb0 hea0 hbal0 hsimp hwsum' hbal' hp
    (fun j => (crossFrac_mem_Icc T P v (σ j)).1) (fun j => (crossFrac_mem_Icc T P v (σ j)).2)
  rw [polyReor_permG0 a fl (wReal P) (outFrac T P v) (crossFrac T P v),
      bsSum_permG0 a fl (outFrac T P v)] at hsound
  let D : ℝ := Real.sqrt (P.bal : ℝ)
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hD2 : D ^ 2 = (P.bal : ℝ) := Real.sq_sqrt hbal0
  have hD60 : D ≤ 1 / 60 := by
    have : D ^ 2 ≤ (1 / 60 : ℝ) ^ 2 := by rw [hD2]; linarith
    nlinarith only [this, hD0]
  have hwD : ∀ j : Fin 7, wReal P j ≤ 1 / 7 + D := fun j => by
    have hsq : (wReal P j - 1 / 7) ^ 2 ≤ D ^ 2 := by
      rw [hD2]
      have hbalP : ∑ i : Fin 7, (wReal P i - 1 / 7) ^ 2 = (P.bal : ℝ) := by
        unfold PartitionStats.bal PartitionStats.w wReal; push_cast; rfl
      rw [← hbalP]
      exact Finset.single_le_sum (f := fun i : Fin 7 => (wReal P i - 1 / 7) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ j)
    nlinarith only [hsq, hD0]
  have hreor := reorient_diff_le_polyReor_V hn0 T P v hD0 hD60 hwD
  have hdiff_nn : (0 : ℝ) ≤ (degT11 T v : ℝ) - (degT11 (reorientVert T P 0 v) v : ℝ) := by
    have hle := hmax (reorientVert T P 0 v)
    have hsub := countT11_reorientVert_sub T P 0 v
    have hZ : (0 : ℤ) ≤ (degT11 T v : ℤ) - (degT11 (reorientVert T P 0 v) v : ℤ) := by omega
    exact_mod_cast hZ
  have hlhs_nn : (0 : ℝ) ≤ 24 * ((degT11 T v : ℝ) - (degT11 (reorientVert T P 0 v) v : ℝ)) / (n : ℝ) ^ 4 :=
    div_nonneg (by linarith) (by positivity)
  have hn_inv : 360 / (n : ℝ) < 1 / 2401 := by
    have hnR : (10 ^ 15 : ℝ) ≤ (n : ℝ) := by unfold N0_flag at hn; exact_mod_cast hn
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith

private lemma fin7_forall {P : Fin 7 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) :
    ∀ k : Fin 7, P k := fun k => by
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

/-- On `V`, every vertex in `P₇` corner `0` actually lies in `Cube [0, 1/6]^6` (`devQ ≤ 1/6`). -/
private lemma corner0_in_cube6_V {n : ℕ} (hn : N0_flag ≤ n) {T : Tournament n} {P : PartitionStats T} (v : Fin n)
    (hmax : ∀ T' : Tournament n, countT11 T' ≤ countT11 T)
    (hsimp : 8 * (P.epsB : ℝ) + 50 * (P.epsE : ℝ) + 140 * (P.bal : ℝ) ≤ 1 / 30)
    (hdeg : 5 * n ^ 4 < 800 * degT11 T v)
    (hcor0 : ∀ j : Fin 7, j ≠ 0 → devQ (outFrac T P v) j ≤ 1 / 2) :
    ∀ j : Fin 7, j ≠ 0 → devQ (outFrac T P v) j ≤ 1 / 6 := by
  classical
  have hn0 : 0 < n := lt_of_lt_of_le (by unfold N0_flag; positivity) hn
  have hq0 : ∀ j : Fin 7, j ≠ 0 → 0 ≤ devQ (outFrac T P v) j ∧ devQ (outFrac T P v) j ≤ 1 / 2 := fun j hj => by
    have h := outFrac_mem_Icc T P v j
    refine ⟨?_, hcor0 j hj⟩
    unfold devQ; split_ifs <;> linarith
  -- Step 1: Rule out any `j ≠ 0` with `devQ ≥ 1/4` (`Exact 1..6`)
  have hle14 : ∀ j : Fin 7, j ≠ 0 → devQ (outFrac T P v) j ≤ 1 / 4 := by
    by_contra hnot
    push_neg at hnot
    rcases hnot with ⟨jbad, hjbad0, hjbad_gt⟩
    let bit (j : Fin 6) : Nat := if 1 / 4 ≤ devQ (outFrac T P v) ⟨j.val + 1, by omega⟩ then 1 else 0
    let mVal : Nat := bit 0 + 2 * bit 1 + 4 * bit 2 + 8 * bit 3 + 16 * bit 4 + 32 * bit 5
    have hmLt : mVal < 64 := by
      have hb : ∀ j : Fin 6, bit j ≤ 1 := fun j => by dsimp only [bit]; split_ifs <;> omega
      have := hb 0; have := hb 1; have := hb 2; have := hb 3; have := hb 4; have := hb 5
      omega
    have hmBit : ∀ j : Fin 6,
        (((mVal >>> j.val) &&& 1) != 0) = decide (1 / 4 ≤ devQ (outFrac T P v) ⟨j.val + 1, by omega⟩) := by
      intro j
      have hb : ∀ i : Fin 6, bit i < 2 := fun i => by dsimp only [bit]; split_ifs <;> omega
      dsimp only [mVal]
      rw [bit6_extract (hb 0) (hb 1) (hb 2) (hb 3) (hb 4) (hb 5) j]
      fin_cases j <;> exact ite_prop_one_zero_bne_zero _
    have hmNe0 : mVal ≠ 0 := by
      intro h0
      let j6 : Fin 6 := ⟨jbad.val - 1, by omega⟩
      have hjb := hmBit j6
      have hj_eq : (⟨j6.val + 1, by omega⟩ : Fin 7) = jbad := Fin.ext (by dsimp [j6]; omega)
      rw [h0, hj_eq] at hjb
      simp only [Nat.zero_shiftRight, Nat.zero_and, bne_self_eq_false, false_eq_decide_iff, not_le] at hjb
      linarith
    rcases subset6_orbit_cover ⟨mVal, hmLt⟩ hmNe0 with ⟨a, fl, hmem⟩
    let p' : Fin 7 → ℝ := fun k => if fl then 1 - outFrac T P v (permG a 0 fl k) else outFrac T P v (permG a 0 fl k)
    have hp'0 : 0 ≤ p' 0 ∧ p' 0 ≤ 1 := by
      dsimp only [p']; have h := outFrac_mem_Icc T P v (permG a 0 fl 0); cases fl <;> simp <;> constructor <;> linarith
    have hq'0 : ∀ j : Fin 7, j ≠ 0 → 0 ≤ devQ p' j ∧ devQ p' j ≤ 1 / 2 := fun j hj => by
      rw [devQ_permG0 a fl (outFrac T P v) hj]
      have hne0 : permG a 0 fl j ≠ 0 := fun hc => hj ((permG a 0 fl).injective (hc.trans (permG_zero_fix a fl).symm))
      exact hq0 _ hne0
    have hge : ∀ j : Fin 6, (((actMask6 a fl mVal >>> j.val) &&& 1) != 0) = true →
        1 / 4 ≤ devQ p' ⟨j.val + 1, by omega⟩ := by
      intro j hj
      rw [actMask6_testBit] at hj
      have hjne : (⟨j.val + 1, by omega⟩ : Fin 7) ≠ 0 := fun h => by have := congrArg Fin.val h; simp at this
      have hsrc_ne : permG a 0 fl ⟨j.val + 1, by omega⟩ ≠ 0 :=
        fun h => hjne ((permG a 0 fl).injective (h.trans (permG_zero_fix a fl).symm))
      let s6 : Fin 6 := ⟨(permG a 0 fl ⟨j.val + 1, by omega⟩).val - 1, by omega⟩
      have hs_eq : (⟨s6.val + 1, by omega⟩ : Fin 7) = permG a 0 fl ⟨j.val + 1, by omega⟩ :=
        Fin.ext (by dsimp [s6]; have : (permG a 0 fl ⟨j.val + 1, by omega⟩).val ≠ 0 := Fin.val_ne_of_ne hsrc_ne; omega)
      have hb := hmBit s6
      dsimp only [s6] at hb
      rw [hb] at hj
      simp only [decide_eq_true_eq] at hj
      rw [devQ_permG0 a fl (outFrac T P v) hjne, ← hs_eq]
      exact hj
    have hle : ∀ j : Fin 6, (((actMask6 a fl mVal >>> j.val) &&& 1) != 0) = false →
        devQ p' ⟨j.val + 1, by omega⟩ ≤ 1 / 4 := by
      intro j hj
      rw [actMask6_testBit] at hj
      have hjne : (⟨j.val + 1, by omega⟩ : Fin 7) ≠ 0 := fun h => by have := congrArg Fin.val h; simp at this
      have hsrc_ne : permG a 0 fl ⟨j.val + 1, by omega⟩ ≠ 0 :=
        fun h => hjne ((permG a 0 fl).injective (h.trans (permG_zero_fix a fl).symm))
      let s6 : Fin 6 := ⟨(permG a 0 fl ⟨j.val + 1, by omega⟩).val - 1, by omega⟩
      have hs_eq : (⟨s6.val + 1, by omega⟩ : Fin 7) = permG a 0 fl ⟨j.val + 1, by omega⟩ :=
        Fin.ext (by dsimp [s6]; have : (permG a 0 fl ⟨j.val + 1, by omega⟩).val ≠ 0 := Fin.val_ne_of_ne hsrc_ne; omega)
      have hb := hmBit s6
      dsimp only [s6] at hb
      rw [hb] at hj
      simp only [decide_eq_false_iff_not, not_le] at hj
      rw [devQ_permG0 a fl (outFrac T P v) hjne, ← hs_eq]
      linarith
    simp only [subset6Reps, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h1 | h3 | h5 | h33 | h7 | h11 | h19 | h35 | h15 | h23 | h27 | h51 | h31 | h63
    · exact shellV_box_contra hn hmax hsimp (boxValid_of_check (b := exact1_1Box) (by decide)) exact1_1_ok a fl
        (corner4_mem_of_mask (mask6 := 1) hp'0 hq'0 rfl ⟨rfl, rfl⟩ (by intro j; fin_cases j <;> decide)
          (fun j hj => hge j (by rw [h1]; exact hj)) (fun j hj => hle j (by rw [h1]; exact hj)))
    · exact shellV_box_contra hn hmax hsimp (boxValid_of_check (b := exact2_12Box) (by decide)) exact2_12_ok a fl
        (corner4_mem_of_mask (mask6 := 3) hp'0 hq'0 rfl ⟨rfl, rfl⟩ (by intro j; fin_cases j <;> decide)
          (fun j hj => hge j (by rw [h3]; exact hj)) (fun j hj => hle j (by rw [h3]; exact hj)))
    · exact shellV_box_contra hn hmax hsimp (boxValid_of_check (b := exact2_13Box) (by decide)) exact2_13_ok a fl
        (corner4_mem_of_mask (mask6 := 5) hp'0 hq'0 rfl ⟨rfl, rfl⟩ (by intro j; fin_cases j <;> decide)
          (fun j hj => hge j (by rw [h5]; exact hj)) (fun j hj => hle j (by rw [h5]; exact hj)))
    · exact shellV_box_contra hn hmax hsimp (boxValid_of_check (b := exact2_16Box) (by decide)) exact2_16_ok a fl
        (corner4_mem_of_mask (mask6 := 33) hp'0 hq'0 rfl ⟨rfl, rfl⟩ (by intro j; fin_cases j <;> decide)
          (fun j hj => hge j (by rw [h33]; exact hj)) (fun j hj => hle j (by rw [h33]; exact hj)))
    · exact shellV_box_contra hn hmax hsimp (boxValid_of_check (b := exact3_123Box) (by decide)) exact3_123_ok a fl
        (corner4_mem_of_mask (mask6 := 7) hp'0 hq'0 rfl ⟨rfl, rfl⟩ (by intro j; fin_cases j <;> decide)
          (fun j hj => hge j (by rw [h7]; exact hj)) (fun j hj => hle j (by rw [h7]; exact hj)))
    · exact shellV_box_contra hn hmax hsimp (boxValid_of_check (b := exact3_124Box) (by decide)) exact3_124_ok a fl
        (corner4_mem_of_mask (mask6 := 11) hp'0 hq'0 rfl ⟨rfl, rfl⟩ (by intro j; fin_cases j <;> decide)
          (fun j hj => hge j (by rw [h11]; exact hj)) (fun j hj => hle j (by rw [h11]; exact hj)))
    · exact shellV_box_contra hn hmax hsimp (boxValid_of_check (b := exact3_125Box) (by decide)) exact3_125_ok a fl
        (corner4_mem_of_mask (mask6 := 19) hp'0 hq'0 rfl ⟨rfl, rfl⟩ (by intro j; fin_cases j <;> decide)
          (fun j hj => hge j (by rw [h19]; exact hj)) (fun j hj => hle j (by rw [h19]; exact hj)))
    · exact shellV_box_contra hn hmax hsimp (boxValid_of_check (b := exact3_126Box) (by decide)) exact3_126_ok a fl
        (corner4_mem_of_mask (mask6 := 35) hp'0 hq'0 rfl ⟨rfl, rfl⟩ (by intro j; fin_cases j <;> decide)
          (fun j hj => hge j (by rw [h35]; exact hj)) (fun j hj => hle j (by rw [h35]; exact hj)))
    · exact pass1_box_contra hn0 hsimp hdeg (boxValid_of_check (b := exact4_1234Box) (by decide)) (by decide) exact4_1234_ok
        (by norm_num) (by norm_num) a 0 fl
        (corner4_mem_of_mask (mask6 := 15) hp'0 hq'0 rfl ⟨rfl, rfl⟩ (by intro j; fin_cases j <;> decide)
          (fun j hj => hge j (by rw [h15]; exact hj)) (fun j hj => hle j (by rw [h15]; exact hj)))
    · exact pass1_box_contra hn0 hsimp hdeg (boxValid_of_check (b := exact4_1235Box) (by decide)) (by decide) exact4_1235_ok
        (by norm_num) (by norm_num) a 0 fl
        (corner4_mem_of_mask (mask6 := 23) hp'0 hq'0 rfl ⟨rfl, rfl⟩ (by intro j; fin_cases j <;> decide)
          (fun j hj => hge j (by rw [h23]; exact hj)) (fun j hj => hle j (by rw [h23]; exact hj)))
    · exact pass1_box_contra hn0 hsimp hdeg (boxValid_of_check (b := exact4_1245Box) (by decide)) (by decide) exact4_1245_ok
        (by norm_num) (by norm_num) a 0 fl
        (corner4_mem_of_mask (mask6 := 27) hp'0 hq'0 rfl ⟨rfl, rfl⟩ (by intro j; fin_cases j <;> decide)
          (fun j hj => hge j (by rw [h27]; exact hj)) (fun j hj => hle j (by rw [h27]; exact hj)))
    · exact pass1_box_contra hn0 hsimp hdeg (boxValid_of_check (b := exact4_1256Box) (by decide)) (by decide) exact4_1256_ok
        (by norm_num) (by norm_num) a 0 fl
        (corner4_mem_of_mask (mask6 := 51) hp'0 hq'0 rfl ⟨rfl, rfl⟩ (by intro j; fin_cases j <;> decide)
          (fun j hj => hge j (by rw [h51]; exact hj)) (fun j hj => hle j (by rw [h51]; exact hj)))
    · exact pass1_box_contra hn0 hsimp hdeg (boxValid_of_check (b := exact5Box) (by decide)) (by decide) exact5_ok
        (by norm_num) (by norm_num) a 0 fl
        (corner4_mem_of_mask (mask6 := 31) hp'0 hq'0 rfl ⟨rfl, rfl⟩ (by intro j; fin_cases j <;> decide)
          (fun j hj => hge j (by rw [h31]; exact hj)) (fun j hj => hle j (by rw [h31]; exact hj)))
    · exact pass1_box_contra hn0 hsimp hdeg (boxValid_of_check (b := exact6Box) (by decide)) (by decide) exact6_ok
        (by norm_num) (by norm_num) a 0 fl
        (corner4_mem_of_mask (mask6 := 63) hp'0 hq'0 rfl ⟨rfl, rfl⟩ (by intro j; fin_cases j <;> decide)
          (fun j hj => hge j (by rw [h63]; exact hj)) (fun j hj => hle j (by rw [h63]; exact hj)))
  -- Step 2: Rule out `devQ ∈ [1/6, 1/4]` using `shell16_14VBox`
  intro j hj
  by_contra hgt
  push_neg at hgt
  rcases g0_transitive_16 j hj with ⟨a, fl, ha1⟩
  let p' : Fin 7 → ℝ := fun k => if fl then 1 - outFrac T P v (permG a 0 fl k) else outFrac T P v (permG a 0 fl k)
  have hmem : shell16_14VBox.mem p' := by
    have hq_k : ∀ k : Fin 7, k ≠ 0 → 0 ≤ devQ p' k ∧ devQ p' k ≤ 1 / 4 := fun k hk0 => by
      rw [devQ_permG0 a fl (outFrac T P v) hk0]
      have hne0 : permG a 0 fl k ≠ 0 := fun h => hk0 ((permG a 0 fl).injective (h.trans (permG_zero_fix a fl).symm))
      exact ⟨(hq0 _ hne0).1, hle14 _ hne0⟩
    refine fin7_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [shell16_14VBox, BoxSpec.A, BoxSpec.B, Int.cast_zero, Int.cast_ofNat, zero_div,
        div_self (by norm_num : (12 : ℝ) ≠ 0)]
      dsimp only [p']; have h := outFrac_mem_Icc T P v (permG a 0 fl 0); cases fl <;> simp <;> constructor <;> linarith
    · have h1 := hq_k 1 (by decide); have h1_gt : 1 / 6 ≤ devQ p' 1 := by
        rw [devQ_permG0 a fl (outFrac T P v) (by decide), ha1]; linarith
      simp only [shell16_14VBox, BoxSpec.A, BoxSpec.B, Int.cast_ofNat]
      unfold devQ at h1 h1_gt; simp only [p7_adj_table, ↓reduceIte] at h1 h1_gt
      constructor <;> linarith
    · have h2 := hq_k 2 (by decide)
      simp only [shell16_14VBox, BoxSpec.A, BoxSpec.B, Int.cast_ofNat]
      unfold devQ at h2; simp only [p7_adj_table, ↓reduceIte] at h2
      constructor <;> linarith
    · have h3 := hq_k 3 (by decide)
      simp only [shell16_14VBox, BoxSpec.A, BoxSpec.B, Int.cast_zero, Int.cast_ofNat, zero_div]
      unfold devQ at h3; simp only [p7_adj_table, Bool.false_eq_true, ↓reduceIte] at h3
      constructor <;> linarith
    · have h4 := hq_k 4 (by decide)
      simp only [shell16_14VBox, BoxSpec.A, BoxSpec.B, Int.cast_ofNat]
      unfold devQ at h4; simp only [p7_adj_table, ↓reduceIte] at h4
      constructor <;> linarith
    · have h5 := hq_k 5 (by decide)
      simp only [shell16_14VBox, BoxSpec.A, BoxSpec.B, Int.cast_zero, Int.cast_ofNat, zero_div]
      unfold devQ at h5; simp only [p7_adj_table, Bool.false_eq_true, ↓reduceIte] at h5
      constructor <;> linarith
    · have h6 := hq_k 6 (by decide)
      simp only [shell16_14VBox, BoxSpec.A, BoxSpec.B, Int.cast_zero, Int.cast_ofNat, zero_div]
      unfold devQ at h6; simp only [p7_adj_table, Bool.false_eq_true, ↓reduceIte] at h6
      constructor <;> linarith
  exact shellV_box_contra hn hmax hsimp (boxValid_of_check (b := shell16_14VBox) (by decide)) shell16_14V_ok a fl hmem

end Pass1AndShellV

/-! ## Section 4: Pure-Kernel `(32 × 24)` Integer Cleaning Grid -/

section CleaningGrid

private def cdiv (a b : Int) : Int := (a + b - 1) / b

private lemma cdiv_ge_div {a b : Int} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (cdiv a b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  unfold cdiv
  have hmod := Int.emod_lt_of_pos (a + b - 1) hb
  have hdiv := Int.mul_ediv_add_emod (a + b - 1) b
  have hZ : a ≤ ((a + b - 1) / b) * b := by nlinarith
  exact_mod_cast hZ

private lemma cdiv_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ cdiv a b := by
  unfold cdiv; exact Int.ediv_nonneg (by omega) (le_of_lt hb)

private structure GridParams where
  D : Int
  eb : Int
  ea : Int
  denomV : Int
  bsV : Int
  wHiV : Int
  dV : Int
  wLoV : Int
  denomM : Int
  moved : Int
  eaA : Int
  d0 : Int
  DA : Int
  wHiA : Int
  wLoA : Int
  wHiA2 : Int
  e0 : Int
  denom8 : Int
  bs8_1 : Int
  d8_1 : Int
  e8_1 : Int
  bs8_2 : Int
  d8_2 : Int
  e8_2 : Int
  denom10 : Int
  bs10_1 : Int
  d10_1 : Int
  e10_1 : Int
  bs10_2 : Int
  d10_2 : Int

private def gridM : Int := 1000000
private def gridL : Int := 47185920 -- 45 * 1048576

private def cellRemNum (i j : Int) : Int :=
  1572864 - 65536 * j - 1575 * i * i

private def computeGridParams (i j : Int) : GridParams :=
  let M := gridM
  let L := gridL
  let rem := cellRemNum i j
  let D := cdiv ((i + 1) * M) 2048
  let eb := cdiv ((j + 1) * M) 5760
  let ea := cdiv (rem * M) (50 * L)
  let denomV := 57 * M - 2040 * D - 5120 * eb
  let bsV := cdiv (2401 * (8 * ea + 1) * M) denomV
  let wHiV := 142858 + D
  let dV := cdiv (wHiV * bsV) M
  let wLoV := 142857 - D
  let denomM := 3 * wLoV - dV - 1
  let moved := cdiv (ea * M) denomM
  let eaA := ea + cdiv (2 * eb * (dV + moved) + eb * eb) M
  let d0 := dV + eb + moved
  let DA := D + eb + cdiv (142 * moved) 100
  let wHiA := 142858 + DA
  let wLoA := 142857 - DA
  let wHiA2 := cdiv (wHiA * wHiA) M
  let e0 := cdiv ((192 * wHiA2 + 48 * d0) * eaA) M
  let denom8 := 66 * M - 2150 * DA
  let bs8_1 := cdiv (2401 * e0 * M) denom8
  let d8_1 := cdiv (wHiA * bs8_1) M
  let e8_1 := cdiv ((192 * wHiA2 + 48 * d8_1) * eaA) M
  let bs8_2 := cdiv (2401 * e8_1 * M) denom8
  let d8_2 := cdiv (wHiA * bs8_2) M
  let e8_2 := cdiv ((192 * wHiA2 + 48 * d8_2) * eaA) M
  let denom10 := 72 * M - 2200 * DA
  let bs10_1 := cdiv (2401 * e8_2 * M) denom10
  let d10_1 := cdiv (wHiA * bs10_1) M
  let e10_1 := cdiv ((192 * wHiA2 + 48 * d10_1) * eaA) M
  let bs10_2 := cdiv (2401 * e10_1 * M) denom10
  let d10_2 := cdiv (wHiA * bs10_2) M
  { D, eb, ea, denomV, bsV, wHiV, dV, wLoV, denomM, moved,
    eaA, d0, DA, wHiA, wLoA, wHiA2,
    e0, denom8, bs8_1, d8_1, e8_1, bs8_2, d8_2, e8_2,
    denom10, bs10_1, d10_1, e10_1, bs10_2, d10_2 }

private def checkCleaningCell (i j : Int) : Bool :=
  if cellRemNum i j < 0 then true
  else
    let g := computeGridParams i j
    let M := gridM
    let DA2 := cdiv (g.DA * g.DA) M
    let DA3 := cdiv (DA2 * g.DA) M
    let simLhs := 3 * g.eaA + cdiv (2 * g.d10_2 * g.d10_2) M + cdiv (129 * g.wHiA2 * g.d10_2) M
    let simRhs := 82682 - cdiv (121 * g.DA) 100 - 16 * DA2 - 100 * DA3
    decide (0 < g.denomV) &&
    decide (0 < g.denomM) &&
    decide (4 * g.dV + 3 * g.moved + 2 ≤ 6 * g.wLoV) &&
    decide (2 * g.dV < g.denomM) &&
    decide (60 * g.DA ≤ M) &&
    decide (0 < g.wLoA) &&
    decide (4 * (g.wHiV + 6 * (g.eb + g.moved)) ≤ 6 * g.wLoA) &&
    decide (2401 * g.e0 < 13 * M - 270 * g.DA) &&
    decide (0 < g.denom8) &&
    decide (24010 * g.e8_2 < 108 * M - 2550 * g.DA) &&
    decide (0 < g.denom10) &&
    decide (simLhs < simRhs) &&
    decide (0 ≤ g.D) && decide (0 ≤ g.eb) && decide (0 ≤ g.ea) &&
    decide (0 ≤ g.bsV) && decide (0 ≤ g.dV) && decide (0 ≤ g.moved) &&
    decide (0 ≤ g.eaA) && decide (0 ≤ g.d0) && decide (0 ≤ g.DA) &&
    decide (0 ≤ g.e0) && decide (0 ≤ g.d8_1) && decide (0 ≤ g.d8_2) &&
    decide (0 ≤ g.d10_1) && decide (0 ≤ g.d10_2)

private def checkCleaningGrid : Bool :=
  (List.finRange 32).all fun i =>
    (List.finRange 24).all fun j =>
      checkCleaningCell i.val j.val

private lemma cleaningGrid_ok : checkCleaningGrid = true := by decide +kernel

private lemma cleaningCell_ok (i : Fin 32) (j : Fin 24) :
    checkCleaningCell i.val j.val = true := by
  have h := cleaningGrid_ok
  unfold checkCleaningGrid at h
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at h
  exact h i j

/-- Helper: given `0 ≤ x ≤ u / N` (with `N : ℕ`, `N > 0`), find cell index `idx : Fin N`
such that `idx / N ≤ x / (1/K) ≤ (idx + 1) / N`. -/
private lemma exists_grid_idx {x : ℝ} (hx0 : 0 ≤ x) {U : ℝ} (hU : 0 < U) (hxU : x ≤ U)
    (N : ℕ) (hN : 0 < N) :
    ∃ idx : Fin N,
      (idx.val : ℝ) * U / (N : ℝ) ≤ x ∧ x ≤ ((idx.val + 1 : ℕ) : ℝ) * U / (N : ℝ) := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let k : ℕ := min (N - 1) ⌊x * (N : ℝ) / U⌋₊
  have hk_lt : k < N := by dsimp [k]; omega
  refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
  · have hle : (k : ℝ) ≤ x * (N : ℝ) / U := by
      have hk1 : k ≤ ⌊x * (N : ℝ) / U⌋₊ := Nat.min_le_right _ _
      exact le_trans (Nat.cast_le.mpr hk1) (Nat.floor_le (by positivity))
    rw [div_le_iff₀ hNR]
    have hmul := (le_div_iff₀ hU).mp hle
    nlinarith
  · rw [le_div_iff₀ hNR]
    by_cases htop : ⌊x * (N : ℝ) / U⌋₊ < N - 1
    · have hk_eq : k = ⌊x * (N : ℝ) / U⌋₊ := Nat.min_eq_right (le_of_lt htop)
      have hlt : x * (N : ℝ) / U < (k + 1 : ℕ) := by
        rw [hk_eq]; exact_mod_cast Nat.lt_floor_add_one (x * (N : ℝ) / U)
      have hmul := (div_lt_iff₀ hU).mp hlt
      push_cast at hmul ⊢; linarith
    · have hk_eq : k = N - 1 := Nat.min_eq_left (by omega)
      have h1 : (k + 1 : ℕ) = N := by omega
      rw [h1]; nlinarith

end CleaningGrid

/-! ## Section 5: Elementary L2 Triangle Inequality & Clean Partition Construction -/

section CleanPartitionHelpers
open scoped Classical

private lemma sum_sq_add_le {ι : Type*} [Fintype ι] (x y : ι → ℝ) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : ∑ i : ι, (x i) ^ 2 ≤ A ^ 2) (hy : ∑ i : ι, (y i) ^ 2 ≤ B ^ 2) :
    ∑ i : ι, (x i + y i) ^ 2 ≤ (A + B) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) x y
  have hxy2 : (∑ i : ι, x i * y i) ^ 2 ≤ (A * B) ^ 2 := by
    calc (∑ i : ι, x i * y i) ^ 2
        ≤ (∑ i : ι, x i ^ 2) * (∑ i : ι, y i ^ 2) := hcs
      _ ≤ A ^ 2 * B ^ 2 := mul_le_mul hx hy (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg A)
      _ = (A * B) ^ 2 := by ring
  have hxy : ∑ i : ι, x i * y i ≤ A * B := by
    nlinarith [sq_nonneg ((∑ i : ι, x i * y i) - A * B), mul_nonneg hA hB]
  have hexp : ∑ i : ι, (x i + y i) ^ 2 =
      (∑ i : ι, x i ^ 2) + 2 * (∑ i : ι, x i * y i) + (∑ i : ι, y i ^ 2) := by
    calc ∑ i : ι, (x i + y i) ^ 2
        = ∑ i : ι, (x i ^ 2 + 2 * (x i * y i) + y i ^ 2) := Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i : ι, x i ^ 2) + 2 * (∑ i : ι, x i * y i) + (∑ i : ι, y i ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp]; nlinarith

private lemma sum_sq_le_sq_sum {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i : ι, (f i) ^ 2 ≤ (∑ i : ι, f i) ^ 2 := by
  have h1 : ∀ i : ι, (f i) ^ 2 ≤ f i * (∑ j : ι, f j) := fun i => by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)) (hf i)
  calc ∑ i : ι, (f i) ^ 2
      ≤ ∑ i : ι, f i * (∑ j : ι, f j) := Finset.sum_le_sum fun i _ => h1 i
    _ = (∑ i : ι, f i) ^ 2 := by rw [← Finset.sum_mul, sq]

/-- Build a zero-bad-set `PartitionStats T` from a total partition `c : Fin n → Fin 7`. -/
def cleanPartition {n : ℕ} (T : Tournament n) (c : Fin n → Fin 7) : PartitionStats T where
  part v := some (c v)

lemma cleanPartition_badSet {n : ℕ} (T : Tournament n) (c : Fin n → Fin 7) :
    (cleanPartition T c).badSet = ∅ := by
  ext v; simp [PartitionStats.badSet, cleanPartition]

lemma cleanPartition_goodFiber {n : ℕ} (T : Tournament n) (c : Fin n → Fin 7) (k : Fin 7) :
    (cleanPartition T c).goodFiber k = partFiber c k := by
  ext v; simp [PartitionStats.goodFiber, partFiber, cleanPartition]

lemma cleanPartition_epsB {n : ℕ} (T : Tournament n) (c : Fin n → Fin 7) :
    (cleanPartition T c).epsB = 0 := by
  unfold PartitionStats.epsB; rw [cleanPartition_badSet]; simp

lemma cleanPartition_badCrossOrdered_eq {n : ℕ} (T : Tournament n) (c : Fin n → Fin 7) :
    (cleanPartition T c).badCrossOrdered = 2 * (badEdges T c).card := by
  unfold PartitionStats.badCrossOrdered
  have hsum : ∑ u : Fin n, (badNeighOf T c u).card =
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun uv =>
        c uv.1 ≠ c uv.2 ∧ T.adj uv.1 uv.2 ≠ P7.adj (c uv.1) (c uv.2)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      rcases Finset.mem_sigma.mp hp with ⟨_, hv⟩
      rcases Finset.mem_filter.mp hv with ⟨_, hne, hadj⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hadj⟩
    · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ heq'; cases heq'; rfl
    · intro ⟨u, v⟩ hp
      rcases Finset.mem_filter.mp hp with ⟨_, hne, hadj⟩
      exact ⟨⟨u, v⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ u,
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne, hadj⟩⟩, rfl⟩
  trans ((Finset.univ : Finset (Fin n × Fin n)).filter fun uv =>
      c uv.1 ≠ c uv.2 ∧ T.adj uv.1 uv.2 ≠ P7.adj (c uv.1) (c uv.2)).card
  · congr 1; ext ⟨u, v⟩
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [cleanPartition, Finset.mem_univ, true_and]
  · rw [← hsum, sum_card_badNeighOf_eq]

lemma cleanPartition_badNeighV_eq {n : ℕ} (T : Tournament n) (c : Fin n → Fin 7) (v : Fin n) :
    badNeighV T (cleanPartition T c) (c v) v = badNeighOf T c v := by
  unfold badNeighV badNeighOf
  ext u
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_erase]
  simp only [cleanPartition, Finset.mem_univ, and_true, true_and]
  constructor
  · rintro ⟨_, hne, hadj⟩; exact ⟨Ne.symm hne, hadj⟩
  · rintro ⟨hne, hadj⟩
    refine ⟨?_, Ne.symm hne, hadj⟩
    intro huv; subst huv; exact hne rfl

lemma cleanPartition_badDeg_eq {n : ℕ} (T : Tournament n) (c : Fin n → Fin 7) (z : Fin n) :
    ((Finset.univ : Finset (Fin n)).filter fun w =>
      match (cleanPartition T c).part z, (cleanPartition T c).part w with
      | some i, some j => i ≠ j ∧ T.adj z w ≠ P7.adj i j
      | _, _ => false) = badNeighOf T c z := by
  unfold badNeighOf
  ext w
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [cleanPartition, Finset.mem_univ, true_and]

lemma cleanPartition_devQ_eq {n : ℕ} (T : Tournament n) (c : Fin n → Fin 7) (v : Fin n) {j : Fin 7}
    (hj : j ≠ c v) (hpos : 0 < (partFiber c j).card) :
    (if P7.adj (c v) j then 1 - outFrac T (cleanPartition T c) v j
     else outFrac T (cleanPartition T c) v j) =
      (((badNeighOf T c v ∩ partFiber c j).card : ℝ) / ((partFiber c j).card : ℝ)) := by
  have hfib : (cleanPartition T c).goodFiber j = partFiber c j := cleanPartition_goodFiber T c j
  have hv_not : v ∉ partFiber c j := by
    simp only [partFiber, Finset.mem_filter, Finset.mem_univ, true_and]; exact Ne.symm hj
  have herase : ((cleanPartition T c).goodFiber j).erase v = partFiber c j := by
    rw [hfib]; exact Finset.erase_eq_of_notMem hv_not
  have hne0 : (partFiber c j).card ≠ 0 := Nat.ne_of_gt hpos
  have hcardR : ((partFiber c j).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne0
  unfold outFrac
  rw [hfib, if_neg hne0]
  cases hadj : P7.adj (c v) j
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hset : partOut T (cleanPartition T c) v j = badNeighOf T c v ∩ partFiber c j := by
      ext u
      simp only [partOut, herase, badNeighOf, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
        true_and, partFiber]
      constructor
      · rintro ⟨hu, hT⟩
        refine ⟨⟨?_, ?_⟩, hu⟩
        · rw [hu]; exact Ne.symm hj
        · rw [hu, hadj, hT]; decide
      · rintro ⟨⟨_, hT⟩, hu⟩
        rw [hu, hadj] at hT
        refine ⟨hu, ?_⟩
        cases h : T.adj v u
        · rw [h] at hT; exact absurd rfl hT
        · rfl
    rw [hset]
  · simp only [↓reduceIte]
    have hsplit : (partOut T (cleanPartition T c) v j).card +
        (badNeighOf T c v ∩ partFiber c j).card = (partFiber c j).card := by
      have hdisj : Disjoint (partOut T (cleanPartition T c) v j) (badNeighOf T c v ∩ partFiber c j) := by
        rw [Finset.disjoint_left]; intro u h1 h2
        have hT1 := (Finset.mem_filter.mp h1).2
        rcases Finset.mem_inter.mp h2 with ⟨h2a, h2b⟩
        have hu := (Finset.mem_filter.mp h2b).2
        have hT2 := (Finset.mem_filter.mp h2a).2.2
        rw [hu, hadj, hT1] at hT2; exact hT2 rfl
      have hunion : partOut T (cleanPartition T c) v j ∪ (badNeighOf T c v ∩ partFiber c j) =
          partFiber c j := by
        ext u
        simp only [partOut, herase, badNeighOf, Finset.mem_union, Finset.mem_inter,
          Finset.mem_filter, Finset.mem_univ, true_and, partFiber]
        constructor
        · rintro (⟨hu, _⟩ | ⟨_, hu⟩) <;> exact hu
        · intro hu
          cases hT : T.adj v u
          · right; refine ⟨⟨by rw [hu]; exact Ne.symm hj, ?_⟩, hu⟩
            rw [hu, hadj]; decide
          · left; exact ⟨hu, rfl⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hsplitR : ((partOut T (cleanPartition T c) v j).card : ℝ) +
        ((badNeighOf T c v ∩ partFiber c j).card : ℝ) = ((partFiber c j).card : ℝ) := by
      exact_mod_cast hsplit
    field_simp [hcardR]
    linarith

/-- Helper: on clean partition `A` (`B = ∅`), if `c v = 0`, all `devQ ≤ 1/4`, and `∀ z, badDeg z ≤ d * n`,
then `devQ ≤ 1/8` whenever `(192*(1/7+DA)^2 + 48*d)*eaA < (13 - 270*DA)/2401`. -/
private lemma cleanA_in_cube8 {n : ℕ} (hn : 0 < n) {T : Tournament n} {c : Fin n → Fin 7} (v : Fin n)
    (hmax : ∀ T' : Tournament n, countT11 T' ≤ countT11 T)
    {DA eaA d : ℝ} (hDA0 : 0 ≤ DA) (hDA60 : DA ≤ 1 / 60) (hd0 : 0 ≤ d)
    (hbal : ∑ k : Fin 7, (((partFiber c k).card : ℝ) / (n : ℝ) - 1 / 7) ^ 2 ≤ DA ^ 2)
    (heaA : ((cleanPartition T c).epsE : ℝ) ≤ eaA)
    (hbadDeg : ∀ z : Fin n, ((badNeighOf T c z).card : ℝ) ≤ d * (n : ℝ))
    (hle14 : ∀ j : Fin 7, j ≠ c v →
      (if P7.adj (c v) j then 1 - outFrac T (cleanPartition T c) v j
       else outFrac T (cleanPartition T c) v j) ≤ 1 / 4)
    (hmargin : (192 * (1 / 7 + DA) ^ 2 + 48 * d) * eaA < (13 - 270 * DA) / 2401) :
    ∀ j : Fin 7, j ≠ c v →
      (if P7.adj (c v) j then 1 - outFrac T (cleanPartition T c) v j
       else outFrac T (cleanPartition T c) v j) ≤ 1 / 8 := by
  let P0 := relabelPartition (cleanPartition T c) (shiftPerm (-(c v)))
  have hB0 : P0.badSet = ∅ := by rw [shift_badSet, cleanPartition_badSet]
  have hv0 : P0.part v = some 0 := by simp [P0, relabelPartition, cleanPartition, shiftPerm]
  have hwsum : ∑ k : Fin 7, wReal P0 k = 1 := by
    have hq := P0.sum_w_add_epsB hn
    have he0 : P0.epsB = 0 := by unfold PartitionStats.epsB; rw [hB0]; simp
    rw [he0, add_zero] at hq
    have hr : ∑ k : Fin 7, (P0.w k : ℝ) = 1 := by exact_mod_cast hq
    have hweq : ∀ k, wReal P0 k = (P0.w k : ℝ) := fun k => by unfold wReal PartitionStats.w; push_cast; rfl
    simp_rw [hweq]; exact hr
  have hbal0 : ∑ k : Fin 7, (wReal P0 k - 1 / 7) ^ 2 ≤ DA ^ 2 := by
    have heq : ∑ k : Fin 7, (wReal P0 k - 1 / 7) ^ 2 =
        ∑ k : Fin 7, (((partFiber c k).card : ℝ) / (n : ℝ) - 1 / 7) ^ 2 := by
      symm
      refine Fintype.sum_equiv (shiftPerm (-(c v))) _ _ fun k => ?_
      change (((partFiber c k).card : ℝ) / (n : ℝ) - 1 / 7) ^ 2 =
        (wReal P0 (k + -(c v)) - 1 / 7) ^ 2
      unfold wReal; rw [shift_goodFiber, cleanPartition_goodFiber]
    rw [heq]; exact hbal
  have hwD : ∀ k : Fin 7, wReal P0 k ≤ 1 / 7 + DA := fun k => by
    have hsq : (wReal P0 k - 1 / 7) ^ 2 ≤ DA ^ 2 :=
      le_trans (Finset.single_le_sum (f := fun i : Fin 7 => (wReal P0 i - 1 / 7) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ k)) hbal0
    nlinarith only [hsq, hDA0]
  have hdeg0 : ∀ z : Fin n,
      (((Finset.univ : Finset (Fin n)).filter fun w =>
        match P0.part z, P0.part w with
        | some i, some j => i ≠ j ∧ T.adj z w ≠ P7.adj i j
        | _, _ => false).card : ℝ) ≤ d * (n : ℝ) := fun z => by
    have heq : ((Finset.univ : Finset (Fin n)).filter fun w =>
        match P0.part z, P0.part w with
        | some i, some j => i ≠ j ∧ T.adj z w ≠ P7.adj i j
        | _, _ => false) = badNeighOf T c z := by
      ext w; simp only [P0, relabelPartition, cleanPartition, shiftPerm, badNeighOf,
        Option.map_some, Equiv.coe_addRight, Finset.mem_filter, Finset.mem_univ, true_and, p7_adj_shift]
      exact ⟨fun ⟨hne, ha⟩ => ⟨fun h => hne (by rw [h]), ha⟩, fun ⟨hne, ha⟩ => ⟨fun h => hne (add_right_cancel h), ha⟩⟩
    rw [heq]; exact hbadDeg z
  have hreor := reorient_diff_le_polyReor_A hn T P0 v hB0 hv0 hDA0 hd0 hwD hdeg0
  have hbn_le : ((badNeighV T P0 0 v).card : ℝ) / (n : ℝ) ≤ d := by
    have heq : badNeighV T P0 0 v = badNeighOf T c v := by
      have h1 := shift_badNeighV T (cleanPartition T c) (-(c v)) (c v) v
      simpa [P0, cleanPartition_badNeighV_eq] using h1
    rw [heq, div_le_iff₀ (Nat.cast_pos.mpr hn)]
    exact hbadDeg v
  have hdiff_nn : (0 : ℝ) ≤ 24 * ((degT11 T v : ℝ) - (degT11 (reorientVert T P0 0 v) v : ℝ)) / (n : ℝ) ^ 4 := by
    have hle := hmax (reorientVert T P0 0 v)
    have hsub := countT11_reorientVert_sub T P0 0 v
    have hZ : (0 : ℤ) ≤ (degT11 T v : ℤ) - (degT11 (reorientVert T P0 0 v) v : ℤ) := by omega
    have hR : (0 : ℝ) ≤ (degT11 T v : ℝ) - (degT11 (reorientVert T P0 0 v) v : ℝ) := by exact_mod_cast hZ
    exact div_nonneg (by linarith) (by positivity)
  have hepsE0 : (P0.epsE : ℝ) ≤ eaA := by rw [shift_epsE]; exact heaA
  have hepsE0_nn : (0 : ℝ) ≤ (P0.epsE : ℝ) := by unfold PartitionStats.epsE; positivity
  have hreor_poly : 0 ≤ polyReor (wReal P0) (outFrac T P0 v) (crossFrac T P0 v) +
      (192 * (1 / 7 + DA) ^ 2 + 48 * d) * eaA := by
    have h1 : 24 * (P0.epsE : ℝ) * (((badNeighV T P0 0 v).card : ℝ) / (n : ℝ)) ≤ 24 * (P0.epsE : ℝ) * d :=
      mul_le_mul_of_nonneg_left hbn_le (by linarith)
    have h2 : (192 * (1 / 7 + DA) ^ 2 + 48 * d) * (P0.epsE : ℝ) ≤ (192 * (1 / 7 + DA) ^ 2 + 48 * d) * eaA :=
      mul_le_mul_of_nonneg_left hepsE0 (by positivity)
    linarith
  have hdev_shift : ∀ k : Fin 7, k ≠ 0 →
      devQ (outFrac T P0 v) k =
        (if P7.adj (c v) (k + c v) then 1 - outFrac T (cleanPartition T c) v (k + c v)
         else outFrac T (cleanPartition T c) v (k + c v)) := fun k _ => by
    unfold devQ
    have h1 : outFrac T P0 v k = outFrac T (cleanPartition T c) v (k + c v) := by
      dsimp only [P0]; rw [shift_outFrac]; simp [sub_neg_eq_add]
    have h2 : P7.adj (c v) (k + c v) = P7.adj 0 k := by
      have := p7_adj_shift (c v) 0 k; simpa [add_comm] using this
    rw [h1, h2]
  intro j hj
  by_contra hgt
  push_neg at hgt
  let k0 : Fin 7 := j - c v
  have hk0 : k0 ≠ 0 := sub_ne_zero.mpr hj
  have hk0_eq : k0 + c v = j := sub_add_cancel j (c v)
  rcases g0_transitive_16 k0 hk0 with ⟨a, fl, ha1⟩
  let σ := permG a 0 fl
  let w' : Fin 7 → ℝ := fun r => wReal P0 (σ r)
  let p' : Fin 7 → ℝ := fun r => if fl then 1 - outFrac T P0 v (σ r) else outFrac T P0 v (σ r)
  let x' : Fin 7 → ℝ := fun r => crossFrac T P0 v (σ r)
  have hq0 : ∀ r : Fin 7, r ≠ 0 → 0 ≤ devQ p' r ∧ devQ p' r ≤ 1 / 4 := fun r hr => by
    rw [devQ_permG0 a fl (outFrac T P0 v) hr]
    have hne : σ r ≠ 0 := fun h => hr (σ.injective (h.trans (permG_zero_fix a fl).symm))
    rw [hdev_shift (σ r) hne]
    have hne2 : σ r + c v ≠ c v := by intro h; exact hne (by simpa using h)
    refine ⟨?_, hle14 _ hne2⟩
    have hI := outFrac_mem_Icc T (cleanPartition T c) v (σ r + c v)
    split_ifs <;> linarith
  have hmem : shell18_14ABox.mem p' := by
    refine fin7_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [shell18_14ABox, BoxSpec.A, BoxSpec.B, Int.cast_zero, Int.cast_ofNat, zero_div,
        div_self (by norm_num : (8 : ℝ) ≠ 0)]
      dsimp only [p']; have h := outFrac_mem_Icc T P0 v (σ 0); cases fl <;> simp <;> constructor <;> linarith
    · have h1 := hq0 1 (by decide)
      have h1_gt : 1 / 8 ≤ devQ p' 1 := by
        rw [devQ_permG0 a fl (outFrac T P0 v) (by decide), ha1, hdev_shift k0 hk0, hk0_eq]; linarith
      simp only [shell18_14ABox, BoxSpec.A, BoxSpec.B, Int.cast_ofNat]
      unfold devQ at h1 h1_gt; simp only [p7_adj_table, ↓reduceIte] at h1 h1_gt
      constructor <;> linarith
    · have h2 := hq0 2 (by decide)
      simp only [shell18_14ABox, BoxSpec.A, BoxSpec.B, Int.cast_ofNat]
      unfold devQ at h2; simp only [p7_adj_table, ↓reduceIte] at h2; constructor <;> linarith
    · have h3 := hq0 3 (by decide)
      simp only [shell18_14ABox, BoxSpec.A, BoxSpec.B, Int.cast_zero, Int.cast_ofNat, zero_div]
      unfold devQ at h3; simp only [p7_adj_table, Bool.false_eq_true, ↓reduceIte] at h3; constructor <;> linarith
    · have h4 := hq0 4 (by decide)
      simp only [shell18_14ABox, BoxSpec.A, BoxSpec.B, Int.cast_ofNat]
      unfold devQ at h4; simp only [p7_adj_table, ↓reduceIte] at h4; constructor <;> linarith
    · have h5 := hq0 5 (by decide)
      simp only [shell18_14ABox, BoxSpec.A, BoxSpec.B, Int.cast_zero, Int.cast_ofNat, zero_div]
      unfold devQ at h5; simp only [p7_adj_table, Bool.false_eq_true, ↓reduceIte] at h5; constructor <;> linarith
    · have h6 := hq0 6 (by decide)
      simp only [shell18_14ABox, BoxSpec.A, BoxSpec.B, Int.cast_zero, Int.cast_ofNat, zero_div]
      unfold devQ at h6; simp only [p7_adj_table, Bool.false_eq_true, ↓reduceIte] at h6; constructor <;> linarith
  have hwsum' : ∑ r : Fin 7, w' r = 1 := (Fintype.sum_equiv σ _ _ (fun _ => rfl)).trans hwsum
  have hbal' : ∑ r : Fin 7, (w' r - 1 / 7) ^ 2 ≤ DA ^ 2 := by
    have heq : ∑ r : Fin 7, (w' r - 1 / 7) ^ 2 = ∑ r : Fin 7, (wReal P0 r - 1 / 7) ^ 2 :=
      Fintype.sum_equiv σ _ _ (fun _ => rfl)
    rw [heq]; exact hbal0
  have hsound := checkShellABox_sound (boxValid_of_check (b := shell18_14ABox) (by decide)) shell18_14A_ok
    hDA0 hDA60 hwsum' hbal' hmem
    (fun r => (crossFrac_mem_Icc T P0 v (σ r)).1) (fun r => (crossFrac_mem_Icc T P0 v (σ r)).2)
  rw [polyReor_permG0 a fl (wReal P0) (outFrac T P0 v) (crossFrac T P0 v)] at hsound
  linarith

/-- Helper: on clean partition `A` (`B = ∅`), if all `devQ ≤ 1/8` and `∀ z, badDeg z ≤ d * n`,
then `devQ ≤ 1/10` whenever `(192*(1/7+DA)^2 + 48*d)*eaA < (108/10 - 255*DA)/2401`. -/
private lemma cleanA_in_cube10 {n : ℕ} (hn : 0 < n) {T : Tournament n} {c : Fin n → Fin 7} (v : Fin n)
    (hmax : ∀ T' : Tournament n, countT11 T' ≤ countT11 T)
    {DA eaA d : ℝ} (hDA0 : 0 ≤ DA) (hDA60 : DA ≤ 1 / 60) (hd0 : 0 ≤ d)
    (hbal : ∑ k : Fin 7, (((partFiber c k).card : ℝ) / (n : ℝ) - 1 / 7) ^ 2 ≤ DA ^ 2)
    (heaA : ((cleanPartition T c).epsE : ℝ) ≤ eaA)
    (hbadDeg : ∀ z : Fin n, ((badNeighOf T c z).card : ℝ) ≤ d * (n : ℝ))
    (hle18 : ∀ j : Fin 7, j ≠ c v →
      (if P7.adj (c v) j then 1 - outFrac T (cleanPartition T c) v j
       else outFrac T (cleanPartition T c) v j) ≤ 1 / 8)
    (hmargin : (192 * (1 / 7 + DA) ^ 2 + 48 * d) * eaA < (108 / 10 - 255 * DA) / 2401) :
    ∀ j : Fin 7, j ≠ c v →
      (if P7.adj (c v) j then 1 - outFrac T (cleanPartition T c) v j
       else outFrac T (cleanPartition T c) v j) ≤ 1 / 10 := by
  let P0 := relabelPartition (cleanPartition T c) (shiftPerm (-(c v)))
  have hB0 : P0.badSet = ∅ := by rw [shift_badSet, cleanPartition_badSet]
  have hv0 : P0.part v = some 0 := by simp [P0, relabelPartition, cleanPartition, shiftPerm]
  have hwsum : ∑ k : Fin 7, wReal P0 k = 1 := by
    have hq := P0.sum_w_add_epsB hn
    have he0 : P0.epsB = 0 := by unfold PartitionStats.epsB; rw [hB0]; simp
    rw [he0, add_zero] at hq
    have hr : ∑ k : Fin 7, (P0.w k : ℝ) = 1 := by exact_mod_cast hq
    have hweq : ∀ k, wReal P0 k = (P0.w k : ℝ) := fun k => by unfold wReal PartitionStats.w; push_cast; rfl
    simp_rw [hweq]; exact hr
  have hbal0 : ∑ k : Fin 7, (wReal P0 k - 1 / 7) ^ 2 ≤ DA ^ 2 := by
    have heq : ∑ k : Fin 7, (wReal P0 k - 1 / 7) ^ 2 =
        ∑ k : Fin 7, (((partFiber c k).card : ℝ) / (n : ℝ) - 1 / 7) ^ 2 := by
      symm
      refine Fintype.sum_equiv (shiftPerm (-(c v))) _ _ fun k => ?_
      change (((partFiber c k).card : ℝ) / (n : ℝ) - 1 / 7) ^ 2 =
        (wReal P0 (k + -(c v)) - 1 / 7) ^ 2
      unfold wReal; rw [shift_goodFiber, cleanPartition_goodFiber]
    rw [heq]; exact hbal
  have hwD : ∀ k : Fin 7, wReal P0 k ≤ 1 / 7 + DA := fun k => by
    have hsq : (wReal P0 k - 1 / 7) ^ 2 ≤ DA ^ 2 :=
      le_trans (Finset.single_le_sum (f := fun i : Fin 7 => (wReal P0 i - 1 / 7) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ k)) hbal0
    nlinarith only [hsq, hDA0]
  have hdeg0 : ∀ z : Fin n,
      (((Finset.univ : Finset (Fin n)).filter fun w =>
        match P0.part z, P0.part w with
        | some i, some j => i ≠ j ∧ T.adj z w ≠ P7.adj i j
        | _, _ => false).card : ℝ) ≤ d * (n : ℝ) := fun z => by
    have heq : ((Finset.univ : Finset (Fin n)).filter fun w =>
        match P0.part z, P0.part w with
        | some i, some j => i ≠ j ∧ T.adj z w ≠ P7.adj i j
        | _, _ => false) = badNeighOf T c z := by
      ext w; simp only [P0, relabelPartition, cleanPartition, shiftPerm, badNeighOf,
        Option.map_some, Equiv.coe_addRight, Finset.mem_filter, Finset.mem_univ, true_and, p7_adj_shift]
      exact ⟨fun ⟨hne, ha⟩ => ⟨fun h => hne (by rw [h]), ha⟩, fun ⟨hne, ha⟩ => ⟨fun h => hne (add_right_cancel h), ha⟩⟩
    rw [heq]; exact hbadDeg z
  have hreor := reorient_diff_le_polyReor_A hn T P0 v hB0 hv0 hDA0 hd0 hwD hdeg0
  have hbn_le : ((badNeighV T P0 0 v).card : ℝ) / (n : ℝ) ≤ d := by
    have heq : badNeighV T P0 0 v = badNeighOf T c v := by
      have h1 := shift_badNeighV T (cleanPartition T c) (-(c v)) (c v) v
      simpa [P0, cleanPartition_badNeighV_eq] using h1
    rw [heq, div_le_iff₀ (Nat.cast_pos.mpr hn)]
    exact hbadDeg v
  have hdiff_nn : (0 : ℝ) ≤ 24 * ((degT11 T v : ℝ) - (degT11 (reorientVert T P0 0 v) v : ℝ)) / (n : ℝ) ^ 4 := by
    have hle := hmax (reorientVert T P0 0 v)
    have hsub := countT11_reorientVert_sub T P0 0 v
    have hZ : (0 : ℤ) ≤ (degT11 T v : ℤ) - (degT11 (reorientVert T P0 0 v) v : ℤ) := by omega
    have hR : (0 : ℝ) ≤ (degT11 T v : ℝ) - (degT11 (reorientVert T P0 0 v) v : ℝ) := by exact_mod_cast hZ
    exact div_nonneg (by linarith) (by positivity)
  have hepsE0 : (P0.epsE : ℝ) ≤ eaA := by rw [shift_epsE]; exact heaA
  have hepsE0_nn : (0 : ℝ) ≤ (P0.epsE : ℝ) := by unfold PartitionStats.epsE; positivity
  have hreor_poly : 0 ≤ polyReor (wReal P0) (outFrac T P0 v) (crossFrac T P0 v) +
      (192 * (1 / 7 + DA) ^ 2 + 48 * d) * eaA := by
    have h1 : 24 * (P0.epsE : ℝ) * (((badNeighV T P0 0 v).card : ℝ) / (n : ℝ)) ≤ 24 * (P0.epsE : ℝ) * d :=
      mul_le_mul_of_nonneg_left hbn_le (by linarith)
    have h2 : (192 * (1 / 7 + DA) ^ 2 + 48 * d) * (P0.epsE : ℝ) ≤ (192 * (1 / 7 + DA) ^ 2 + 48 * d) * eaA :=
      mul_le_mul_of_nonneg_left hepsE0 (by positivity)
    linarith
  have hdev_shift : ∀ k : Fin 7, k ≠ 0 →
      devQ (outFrac T P0 v) k =
        (if P7.adj (c v) (k + c v) then 1 - outFrac T (cleanPartition T c) v (k + c v)
         else outFrac T (cleanPartition T c) v (k + c v)) := fun k _ => by
    unfold devQ
    have h1 : outFrac T P0 v k = outFrac T (cleanPartition T c) v (k + c v) := by
      dsimp only [P0]; rw [shift_outFrac]; simp [sub_neg_eq_add]
    have h2 : P7.adj (c v) (k + c v) = P7.adj 0 k := by
      have := p7_adj_shift (c v) 0 k; simpa [add_comm] using this
    rw [h1, h2]
  intro j hj
  by_contra hgt
  push_neg at hgt
  let k0 : Fin 7 := j - c v
  have hk0 : k0 ≠ 0 := sub_ne_zero.mpr hj
  have hk0_eq : k0 + c v = j := sub_add_cancel j (c v)
  rcases g0_transitive_16 k0 hk0 with ⟨a, fl, ha1⟩
  let σ := permG a 0 fl
  let w' : Fin 7 → ℝ := fun r => wReal P0 (σ r)
  let p' : Fin 7 → ℝ := fun r => if fl then 1 - outFrac T P0 v (σ r) else outFrac T P0 v (σ r)
  let x' : Fin 7 → ℝ := fun r => crossFrac T P0 v (σ r)
  have hq0 : ∀ r : Fin 7, r ≠ 0 → 0 ≤ devQ p' r ∧ devQ p' r ≤ 1 / 8 := fun r hr => by
    rw [devQ_permG0 a fl (outFrac T P0 v) hr]
    have hne : σ r ≠ 0 := fun h => hr (σ.injective (h.trans (permG_zero_fix a fl).symm))
    rw [hdev_shift (σ r) hne]
    have hne2 : σ r + c v ≠ c v := by intro h; exact hne (by simpa using h)
    refine ⟨?_, hle18 _ hne2⟩
    have hI := outFrac_mem_Icc T (cleanPartition T c) v (σ r + c v)
    split_ifs <;> linarith
  have hmem : shell110_18ABox.mem p' := by
    refine fin7_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [shell110_18ABox, BoxSpec.A, BoxSpec.B, Int.cast_zero, Int.cast_ofNat, zero_div,
        div_self (by norm_num : (40 : ℝ) ≠ 0)]
      dsimp only [p']; have h := outFrac_mem_Icc T P0 v (σ 0); cases fl <;> simp <;> constructor <;> linarith
    · have h1 := hq0 1 (by decide)
      have h1_gt : 1 / 10 ≤ devQ p' 1 := by
        rw [devQ_permG0 a fl (outFrac T P0 v) (by decide), ha1, hdev_shift k0 hk0, hk0_eq]; linarith
      simp only [shell110_18ABox, BoxSpec.A, BoxSpec.B, Int.cast_ofNat]
      unfold devQ at h1 h1_gt; simp only [p7_adj_table, ↓reduceIte] at h1 h1_gt
      constructor <;> linarith
    · have h2 := hq0 2 (by decide)
      simp only [shell110_18ABox, BoxSpec.A, BoxSpec.B, Int.cast_ofNat]
      unfold devQ at h2; simp only [p7_adj_table, ↓reduceIte] at h2; constructor <;> linarith
    · have h3 := hq0 3 (by decide)
      simp only [shell110_18ABox, BoxSpec.A, BoxSpec.B, Int.cast_zero, Int.cast_ofNat, zero_div]
      unfold devQ at h3; simp only [p7_adj_table, Bool.false_eq_true, ↓reduceIte] at h3; constructor <;> linarith
    · have h4 := hq0 4 (by decide)
      simp only [shell110_18ABox, BoxSpec.A, BoxSpec.B, Int.cast_ofNat]
      unfold devQ at h4; simp only [p7_adj_table, ↓reduceIte] at h4; constructor <;> linarith
    · have h5 := hq0 5 (by decide)
      simp only [shell110_18ABox, BoxSpec.A, BoxSpec.B, Int.cast_zero, Int.cast_ofNat, zero_div]
      unfold devQ at h5; simp only [p7_adj_table, Bool.false_eq_true, ↓reduceIte] at h5; constructor <;> linarith
    · have h6 := hq0 6 (by decide)
      simp only [shell110_18ABox, BoxSpec.A, BoxSpec.B, Int.cast_zero, Int.cast_ofNat, zero_div]
      unfold devQ at h6; simp only [p7_adj_table, Bool.false_eq_true, ↓reduceIte] at h6; constructor <;> linarith
  have hwsum' : ∑ r : Fin 7, w' r = 1 := (Fintype.sum_equiv σ _ _ (fun _ => rfl)).trans hwsum
  have hbal' : ∑ r : Fin 7, (w' r - 1 / 7) ^ 2 ≤ DA ^ 2 := by
    have heq : ∑ r : Fin 7, (w' r - 1 / 7) ^ 2 = ∑ r : Fin 7, (wReal P0 r - 1 / 7) ^ 2 :=
      Fintype.sum_equiv σ _ _ (fun _ => rfl)
    rw [heq]; exact hbal0
  have hsound := checkShellA10Box_sound (boxValid_of_check (b := shell110_18ABox) (by decide)) shell110_18A_ok
    hDA0 hDA60 hwsum' hbal' hmem
    (fun r => (crossFrac_mem_Icc T P0 v (σ r)).1) (fun r => (crossFrac_mem_Icc T P0 v (σ r)).2)
  rw [polyReor_permG0 a fl (wReal P0) (outFrac T P0 v) (crossFrac T P0 v)] at hsound
  linarith

/-- One contraction step on clean partition `A` (`B = ∅`) inside `Cube [0, 1/h]^6`. -/
private lemma cleanA_cube_contract {n : ℕ} (hn : 0 < n) {T : Tournament n} {c : Fin n → Fin 7}
    (hmax : ∀ T' : Tournament n, countT11 T' ≤ countT11 T)
    {b : BoxSpec} (hv : b.valid) {s0 sD sE : Int} (hchk : checkCubeBox b s0 sD sE = true)
    (hmem_all : ∀ v : Fin n, b.mem (outFrac T (relabelPartition (cleanPartition T c) (shiftPerm (-(c v)))) v))
    {DA eaA d : ℝ} (hDA0 : 0 ≤ DA) (hDA60 : DA ≤ 1 / 60) (hd0 : 0 ≤ d)
    (hden_pos : 0 < (s0 : ℝ) - (sD : ℝ) * DA)
    (hbal : ∑ k : Fin 7, (((partFiber c k).card : ℝ) / (n : ℝ) - 1 / 7) ^ 2 ≤ DA ^ 2)
    (heaA : ((cleanPartition T c).epsE : ℝ) ≤ eaA)
    (hbadDeg : ∀ z : Fin n, ((badNeighOf T c z).card : ℝ) ≤ d * (n : ℝ)) :
    ∀ v : Fin n,
      ((badNeighOf T c v).card : ℝ) ≤
        ((1 / 7 + DA) * (2401 * ((192 * (1 / 7 + DA) ^ 2 + 48 * d) * eaA) /
          ((s0 : ℝ) - (sD : ℝ) * DA))) * (n : ℝ) := by
  intro v
  let P0 := relabelPartition (cleanPartition T c) (shiftPerm (-(c v)))
  have hB0 : P0.badSet = ∅ := by rw [shift_badSet, cleanPartition_badSet]
  have hv0 : P0.part v = some 0 := by simp [P0, relabelPartition, cleanPartition, shiftPerm]
  have hwsum : ∑ k : Fin 7, wReal P0 k = 1 - 0 := by
    have hq := P0.sum_w_add_epsB hn
    have he0 : P0.epsB = 0 := by unfold PartitionStats.epsB; rw [hB0]; simp
    rw [he0, add_zero] at hq
    have hr : ∑ k : Fin 7, (P0.w k : ℝ) = 1 := by exact_mod_cast hq
    have hweq : ∀ k, wReal P0 k = (P0.w k : ℝ) := fun k => by unfold wReal PartitionStats.w; push_cast; rfl
    simp_rw [hweq]; linarith
  have hbal0 : ∑ k : Fin 7, (wReal P0 k - 1 / 7) ^ 2 ≤ DA ^ 2 := by
    have heq : ∑ k : Fin 7, (wReal P0 k - 1 / 7) ^ 2 =
        ∑ k : Fin 7, (((partFiber c k).card : ℝ) / (n : ℝ) - 1 / 7) ^ 2 := by
      symm
      refine Fintype.sum_equiv (shiftPerm (-(c v))) _ _ fun k => ?_
      change (((partFiber c k).card : ℝ) / (n : ℝ) - 1 / 7) ^ 2 =
        (wReal P0 (k + -(c v)) - 1 / 7) ^ 2
      unfold wReal; rw [shift_goodFiber, cleanPartition_goodFiber]
    rw [heq]; exact hbal
  have hwD : ∀ k : Fin 7, wReal P0 k ≤ 1 / 7 + DA := fun k => by
    have hsq : (wReal P0 k - 1 / 7) ^ 2 ≤ DA ^ 2 :=
      le_trans (Finset.single_le_sum (f := fun i : Fin 7 => (wReal P0 i - 1 / 7) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ k)) hbal0
    nlinarith only [hsq, hDA0]
  have hdeg0 : ∀ z : Fin n,
      (((Finset.univ : Finset (Fin n)).filter fun w =>
        match P0.part z, P0.part w with
        | some i, some j => i ≠ j ∧ T.adj z w ≠ P7.adj i j
        | _, _ => false).card : ℝ) ≤ d * (n : ℝ) := fun z => by
    have heq : ((Finset.univ : Finset (Fin n)).filter fun w =>
        match P0.part z, P0.part w with
        | some i, some j => i ≠ j ∧ T.adj z w ≠ P7.adj i j
        | _, _ => false) = badNeighOf T c z := by
      ext w; simp only [P0, relabelPartition, cleanPartition, shiftPerm, badNeighOf,
        Option.map_some, Equiv.coe_addRight, Finset.mem_filter, Finset.mem_univ, true_and, p7_adj_shift]
      exact ⟨fun ⟨hne, ha⟩ => ⟨fun h => hne (by rw [h]), ha⟩, fun ⟨hne, ha⟩ => ⟨fun h => hne (add_right_cancel h), ha⟩⟩
    rw [heq]; exact hbadDeg z
  have hreor := reorient_diff_le_polyReor_A hn T P0 v hB0 hv0 hDA0 hd0 hwD hdeg0
  have hbn_eq : badNeighV T P0 0 v = badNeighOf T c v := by
    have h1 := shift_badNeighV T (cleanPartition T c) (-(c v)) (c v) v
    simpa [P0, cleanPartition_badNeighV_eq] using h1
  have hbn_le : ((badNeighV T P0 0 v).card : ℝ) / (n : ℝ) ≤ d := by
    rw [hbn_eq, div_le_iff₀ (Nat.cast_pos.mpr hn)]; exact hbadDeg v
  have hdiff_nn : (0 : ℝ) ≤ 24 * ((degT11 T v : ℝ) - (degT11 (reorientVert T P0 0 v) v : ℝ)) / (n : ℝ) ^ 4 := by
    have hle := hmax (reorientVert T P0 0 v)
    have hsub := countT11_reorientVert_sub T P0 0 v
    have hZ : (0 : ℤ) ≤ (degT11 T v : ℤ) - (degT11 (reorientVert T P0 0 v) v : ℤ) := by omega
    have hR : (0 : ℝ) ≤ (degT11 T v : ℝ) - (degT11 (reorientVert T P0 0 v) v : ℝ) := by exact_mod_cast hZ
    exact div_nonneg (by linarith) (by positivity)
  have hepsE0 : (P0.epsE : ℝ) ≤ eaA := by rw [shift_epsE]; exact heaA
  have hepsE0_nn : (0 : ℝ) ≤ (P0.epsE : ℝ) := by unfold PartitionStats.epsE; positivity
  have hsound := checkCubeBox_sound hv hchk hDA0 hDA60 (le_refl 0) (by norm_num) hwsum hbal0
    (hmem_all v) (fun r => (crossFrac_mem_Icc T P0 v r).1) (fun r => (crossFrac_mem_Icc T P0 v r).2)
  simp only [mul_zero, sub_zero] at hsound
  have hbs_le : bsSum (outFrac T P0 v) ≤
      2401 * ((192 * (1 / 7 + DA) ^ 2 + 48 * d) * eaA) / ((s0 : ℝ) - (sD : ℝ) * DA) := by
    rw [le_div_iff₀ hden_pos]
    have h1 : 24 * (P0.epsE : ℝ) * (((badNeighV T P0 0 v).card : ℝ) / (n : ℝ)) ≤ 24 * (P0.epsE : ℝ) * d :=
      mul_le_mul_of_nonneg_left hbn_le (by linarith)
    have h2 : (192 * (1 / 7 + DA) ^ 2 + 48 * d) * (P0.epsE : ℝ) ≤ (192 * (1 / 7 + DA) ^ 2 + 48 * d) * eaA :=
      mul_le_mul_of_nonneg_left hepsE0 (by positivity)
    linarith
  have hcard := card_badNeighV_zero_le hn T P0 v hwD
  rw [hbn_eq] at hcard
  calc ((badNeighOf T c v).card : ℝ)
      ≤ (1 / 7 + DA) * bsSum (outFrac T P0 v) * (n : ℝ) := hcard.trans_eq (by ring)
    _ ≤ _ := by
        have h1 : (1 / 7 + DA) * bsSum (outFrac T P0 v) ≤
            (1 / 7 + DA) * (2401 * ((192 * (1 / 7 + DA) ^ 2 + 48 * d) * eaA) / ((s0 : ℝ) - (sD : ℝ) * DA)) :=
          mul_le_mul_of_nonneg_left hbs_le (by linarith)
        exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg n)

private lemma cube_mem_of_devQ {p : Fin 7 → ℝ} {h : ℕ} (hh : 0 < h)
    {b : BoxSpec} (hK : b.K = (h : Int))
    (h0 : b.A0 = 0 ∧ b.B0 = (h : Int))
    (h1 : b.A1 = (h : Int) - 1 ∧ b.B1 = (h : Int))
    (h2 : b.A2 = (h : Int) - 1 ∧ b.B2 = (h : Int))
    (h3 : b.A3 = 0 ∧ b.B3 = 1)
    (h4 : b.A4 = (h : Int) - 1 ∧ b.B4 = (h : Int))
    (h5 : b.A5 = 0 ∧ b.B5 = 1)
    (h6 : b.A6 = 0 ∧ b.B6 = 1)
    (hp0 : 0 ≤ p 0 ∧ p 0 ≤ 1)
    (hq : ∀ j : Fin 7, j ≠ 0 → 0 ≤ devQ p j ∧ devQ p j ≤ 1 / (h : ℝ)) :
    b.mem p := by
  have hhR : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have hhNe : (h : ℝ) ≠ 0 := ne_of_gt hhR
  refine fin7_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [BoxSpec.A, BoxSpec.B, h0.1, h0.2, hK, Int.cast_zero, Int.cast_natCast, zero_div,
      div_self hhNe]; exact hp0
  · have hq1 := hq 1 (by decide); unfold devQ at hq1; simp only [p7_adj_table, ↓reduceIte] at hq1
    simp only [BoxSpec.A, BoxSpec.B, h1.1, h1.2, hK, Int.cast_sub, Int.cast_natCast, Int.cast_one,
      div_self hhNe, sub_div]; constructor <;> linarith
  · have hq2 := hq 2 (by decide); unfold devQ at hq2; simp only [p7_adj_table, ↓reduceIte] at hq2
    simp only [BoxSpec.A, BoxSpec.B, h2.1, h2.2, hK, Int.cast_sub, Int.cast_natCast, Int.cast_one,
      div_self hhNe, sub_div]; constructor <;> linarith
  · have hq3 := hq 3 (by decide); unfold devQ at hq3; simp only [p7_adj_table, Bool.false_eq_true, ↓reduceIte] at hq3
    simp only [BoxSpec.A, BoxSpec.B, h3.1, h3.2, hK, Int.cast_zero, Int.cast_one, Int.cast_natCast,
      zero_div]; exact hq3
  · have hq4 := hq 4 (by decide); unfold devQ at hq4; simp only [p7_adj_table, ↓reduceIte] at hq4
    simp only [BoxSpec.A, BoxSpec.B, h4.1, h4.2, hK, Int.cast_sub, Int.cast_natCast, Int.cast_one,
      div_self hhNe, sub_div]; constructor <;> linarith
  · have hq5 := hq 5 (by decide); unfold devQ at hq5; simp only [p7_adj_table, Bool.false_eq_true, ↓reduceIte] at hq5
    simp only [BoxSpec.A, BoxSpec.B, h5.1, h5.2, hK, Int.cast_zero, Int.cast_one, Int.cast_natCast,
      zero_div]; exact hq5
  · have hq6 := hq 6 (by decide); unfold devQ at hq6; simp only [p7_adj_table, Bool.false_eq_true, ↓reduceIte] at hq6
    simp only [BoxSpec.A, BoxSpec.B, h6.1, h6.2, hK, Int.cast_zero, Int.cast_one, Int.cast_natCast,
      zero_div]; exact hq6

end CleanPartitionHelpers

open scoped Classical

/-! ## Section 6: Main Cleaning Theorem (`extremal_is_clean_P7_blowup`) -/

private lemma adj_ne_symm {n : ℕ} (T : Tournament n) {u w : Fin n} {i j : Fin 7}
    (huw : u ≠ w) (hij : i ≠ j) (h : T.adj u w ≠ P7.adj i j) :
    T.adj w u ≠ P7.adj j i := by
  rw [T.total w u (Ne.symm huw), P7.total j i (Ne.symm hij)]
  cases ha : T.adj u w <;> cases hb : P7.adj i j <;> simp_all

set_option maxHeartbeats 4000000 in
/-- **Main Stability-to-Exact Cleaning Theorem**:
Every extremal tournament `T` on `n ≥ N0_flag = 10^15` vertices whose `T₁₁`-count exceeds
`(n^5 + 7 * N0_flag * n^4) / 800` and whose every vertex satisfies `800 * degT11 T v > 5 * n^4`
is a clean blow-up of `P₇` with all 7 parts strictly smaller than `n`. -/
theorem extremal_is_clean_P7_blowup {n : ℕ} (hn : FlagCert.N0_flag ≤ n)
    (T : Tournament n)
    (hmax : ∀ T' : Tournament n, countT11 T' ≤ countT11 T)
    (hgt : n ^ 5 + 7 * FlagCert.N0_flag * n ^ 4 < 800 * countT11 T)
    (hdeg : ∀ v : Fin n, 5 * n ^ 4 < 800 * Bernstein.degT11 T v) :
    ∃ part : Fin n → Fin 7, IsCleanP7Blowup T part ∧ ∀ i : Fin 7, (partFiber part i).card < n := by
  classical
  have hn0 : 0 < n := lt_of_lt_of_le (by unfold N0_flag; positivity) hn
  have hnR : (10 ^ 15 : ℝ) ≤ (n : ℝ) := by unfold N0_flag at hn; exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  -- Step 1: Flag-algebra stability seed `P`
  have hdens : 3 * Nat.choose n 5 ≤ 20 * countT11 T := by
    have h120 : 120 * Nat.choose n 5 ≤ n ^ 5 := by
      have h := Nat.descFactorial_eq_factorial_mul_choose n 5
      have hle := Nat.descFactorial_le_pow n 5
      have hfac : Nat.factorial 5 = 120 := by decide
      rw [hfac] at h; omega
    omega
  rcases exists_stable_T11_seed hn T hdens with ⟨P, hsimpQ⟩
  have hsimp : 8 * (P.epsB : ℝ) + 50 * (P.epsE : ℝ) + 140 * (P.bal : ℝ) ≤ 1 / 30 := by
    have h : ((8 * P.epsB + 50 * P.epsE + 140 * P.bal : ℚ) : ℝ) ≤ ((1 / 30 : ℚ) : ℝ) :=
      Rat.cast_le.mpr hsimpQ
    push_cast at h; exact h
  let eb : ℝ := (P.epsB : ℝ)
  let ea : ℝ := (P.epsE : ℝ)
  let bal : ℝ := (P.bal : ℝ)
  let D : ℝ := Real.sqrt bal
  have heb0 : 0 ≤ eb := by dsimp [eb]; unfold PartitionStats.epsB; positivity
  have hea0 : 0 ≤ ea := by dsimp [ea]; unfold PartitionStats.epsE; positivity
  have hbalP : ∑ j : Fin 7, (wReal P j - 1 / 7) ^ 2 = bal := by
    dsimp [bal]; unfold PartitionStats.bal PartitionStats.w wReal; push_cast; rfl
  have hbal0 : 0 ≤ bal := by rw [← hbalP]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD0 : 0 ≤ D := Real.sqrt_nonneg bal
  have hD2 : D ^ 2 = bal := Real.sq_sqrt hbal0
  have hD64 : D ≤ 1 / 64 := by
    have : D ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by rw [hD2]; linarith
    nlinarith only [this, hD0]
  have heb240 : eb ≤ 1 / 240 := by linarith
  have hwD : ∀ j : Fin 7, wReal P j ≤ 1 / 7 + D := fun j => by
    have hsq : (wReal P j - 1 / 7) ^ 2 ≤ D ^ 2 := by
      rw [hD2, ← hbalP]; exact Finset.single_le_sum (f := fun i : Fin 7 => (wReal P i - 1 / 7) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
    nlinarith only [hsq, hD0]
  have hwLo : ∀ j : Fin 7, 1 / 7 - D ≤ wReal P j := fun j => by
    have hsq : (wReal P j - 1 / 7) ^ 2 ≤ D ^ 2 := by
      rw [hD2, ← hbalP]; exact Finset.single_le_sum (f := fun i : Fin 7 => (wReal P i - 1 / 7) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
    nlinarith only [hsq, hD0]
  -- Step 2: Locate `(D, eb)` in the `(32 × 24)` pure-Int cleaning grid!
  rcases exists_grid_idx hD0 (by norm_num : (0 : ℝ) < 1 / 64) hD64 32 (by decide) with ⟨iG, hiLo, hiHi⟩
  rcases exists_grid_idx heb0 (by norm_num : (0 : ℝ) < 1 / 240) heb240 24 (by decide) with ⟨jG, hjLo, hjHi⟩
  have hrem_nn : 0 ≤ cellRemNum iG.val jG.val := by
    have hD_lo : (iG.val : ℝ) / 2048 ≤ D := by linarith
    have heb_lo : (jG.val : ℝ) / 5760 ≤ eb := by linarith
    have hD2_lo : ((iG.val : ℝ) / 2048) ^ 2 ≤ bal := by
      rw [← hD2]; exact pow_le_pow_left₀ (by positivity) hD_lo 2
    have hineq : (0 : ℝ) ≤ 1 / 30 - 8 * ((jG.val : ℝ) / 5760) - 140 * ((iG.val : ℝ) / 2048) ^ 2 := by
      linarith
    have hmul : (0 : ℝ) ≤ (gridL : ℝ) * (1 / 30 - 8 * ((jG.val : ℝ) / 5760) - 140 * ((iG.val : ℝ) / 2048) ^ 2) :=
      mul_nonneg (by unfold gridL; positivity) hineq
    have hident : (gridL : ℝ) * (1 / 30 - 8 * ((jG.val : ℝ) / 5760) - 140 * ((iG.val : ℝ) / 2048) ^ 2) =
        (cellRemNum iG.val jG.val : ℝ) := by
      unfold gridL cellRemNum; push_cast; ring
    rw [hident] at hmul
    exact_mod_cast hmul
  have hcell := cleaningCell_ok iG jG
  unfold checkCleaningCell at hcell
  have hnot_lt : ¬ (cellRemNum iG.val jG.val < 0) := not_lt.mpr hrem_nn
  rw [if_neg hnot_lt] at hcell
  dsimp only at hcell
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell
  let g := computeGridParams iG.val jG.val
  let M : ℝ := (gridM : ℝ)
  have hM_pos : 0 < M := by dsimp [M, gridM]; norm_num
  have hcell_rec :
      (0 < g.denomV) ∧ (0 < g.denomM) ∧ (4 * g.dV + 3 * g.moved + 2 ≤ 6 * g.wLoV) ∧
      (2 * g.dV < g.denomM) ∧ (60 * g.DA ≤ gridM) ∧ (0 < g.wLoA) ∧
      (4 * (g.wHiV + 6 * (g.eb + g.moved)) ≤ 6 * g.wLoA) ∧
      (2401 * g.e0 < 13 * gridM - 270 * g.DA) ∧ (0 < g.denom8) ∧
      (24010 * g.e8_2 < 108 * gridM - 2550 * g.DA) ∧ (0 < g.denom10) ∧
      (3 * g.eaA + cdiv (2 * g.d10_2 * g.d10_2) gridM + cdiv (129 * g.wHiA2 * g.d10_2) gridM <
       82682 - cdiv (121 * g.DA) 100 - 16 * cdiv (g.DA * g.DA) gridM -
       100 * cdiv (cdiv (g.DA * g.DA) gridM * g.DA) gridM) ∧
      (0 ≤ g.D) ∧ (0 ≤ g.eb) ∧ (0 ≤ g.ea) ∧ (0 ≤ g.bsV) ∧ (0 ≤ g.dV) ∧ (0 ≤ g.moved) ∧
      (0 ≤ g.eaA) ∧ (0 ≤ g.d0) ∧ (0 ≤ g.DA) ∧ (0 ≤ g.e0) ∧ (0 ≤ g.d8_1) ∧ (0 ≤ g.d8_2) ∧
      (0 ≤ g.d10_1) ∧ (0 ≤ g.d10_2) := by
    rcases hcell with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩,h13⟩,h14⟩,h15⟩,h16⟩,h17⟩,h18⟩,h19⟩,h20⟩,h21⟩,h22⟩,h23⟩,h24⟩,h25⟩,h26⟩
    exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26⟩
  rcases hcell_rec with
    ⟨hdenV_pos, hdenM_pos, hdecM, huniqM, hDA60_I, hwLoA_pos, hq16_I, hs18_I, hden8_pos,
     hs110_I, hden10_pos, hsim_I, hDg_nn, hebg_nn, heag_nn, hbsVg_nn, hdVg_nn, hmovg_nn,
     heaAg_nn, hd0g_nn, hDAg_nn, he0g_nn, hd81_nn, hd82_nn, hd101_nn, hd102_nn⟩
  -- Real upper bounds from cell `(iG, jG)`
  have hD_le_g : D ≤ (g.D : ℝ) / M := by
    have h1 : ((iG.val + 1 : ℕ) : ℝ) * (1 / 64) / (32 : ℝ) = (((iG.val + 1 : Int) * gridM : Int) : ℝ) / (2048 : ℝ) / M := by
      dsimp [M, gridM]; push_cast; ring
    have h2 : (((iG.val + 1 : Int) * gridM : Int) : ℝ) / (2048 : ℝ) ≤ (g.D : ℝ) :=
      cdiv_ge_div (by decide)
    have hiHi' : D ≤ ((iG.val + 1 : ℕ) : ℝ) * (1 / 64) / (32 : ℝ) := by simpa only [Nat.cast_ofNat] using hiHi
    rw [h1] at hiHi'; exact le_trans hiHi' (div_le_div_of_nonneg_right h2 (le_of_lt hM_pos))
  have heb_le_g : eb ≤ (g.eb : ℝ) / M := by
    have h1 : ((jG.val + 1 : ℕ) : ℝ) * (1 / 240) / (24 : ℝ) = (((jG.val + 1 : Int) * gridM : Int) : ℝ) / (5760 : ℝ) / M := by
      dsimp [M, gridM]; push_cast; ring
    have h2 : (((jG.val + 1 : Int) * gridM : Int) : ℝ) / (5760 : ℝ) ≤ (g.eb : ℝ) :=
      cdiv_ge_div (by decide)
    have hjHi' : eb ≤ ((jG.val + 1 : ℕ) : ℝ) * (1 / 240) / (24 : ℝ) := by simpa only [Nat.cast_ofNat] using hjHi
    rw [h1] at hjHi'; exact le_trans hjHi' (div_le_div_of_nonneg_right h2 (le_of_lt hM_pos))
  have hea_le_g : ea ≤ (g.ea : ℝ) / M := by
    have hD_lo : (iG.val : ℝ) / 2048 ≤ D := by linarith
    have heb_lo : (jG.val : ℝ) / 5760 ≤ eb := by linarith
    have hD2_lo : ((iG.val : ℝ) / 2048) ^ 2 ≤ bal := by
      rw [← hD2]; exact pow_le_pow_left₀ (by positivity) hD_lo 2
    have hremR : (cellRemNum iG.val jG.val : ℝ) / (gridL : ℝ) =
        1 / 30 - 8 * ((jG.val : ℝ) / 5760) - 140 * ((iG.val : ℝ) / 2048) ^ 2 := by
      unfold cellRemNum gridL; push_cast; ring
    have hea_rem : ea ≤ ((cellRemNum iG.val jG.val * gridM : Int) : ℝ) / ((50 * gridL : Int) : ℝ) / M := by
      have h1 : 50 * ea ≤ (cellRemNum iG.val jG.val : ℝ) / (gridL : ℝ) := by rw [hremR]; linarith
      have h2 : ea ≤ (cellRemNum iG.val jG.val : ℝ) / (50 * (gridL : ℝ)) := by
        have hLpos : (0 : ℝ) < (gridL : ℝ) := by unfold gridL; positivity
        have h1' := (le_div_iff₀ hLpos).mp h1
        rw [le_div_iff₀ (by positivity)]; linarith only [h1']
      have h3 : (cellRemNum iG.val jG.val : ℝ) / (50 * (gridL : ℝ)) =
          ((cellRemNum iG.val jG.val * gridM : Int) : ℝ) / ((50 * gridL : Int) : ℝ) / M := by
        dsimp [M, gridM, gridL]; push_cast; ring
      rw [← h3]; exact h2
    have h2 : ((cellRemNum iG.val jG.val * gridM : Int) : ℝ) / ((50 * gridL : Int) : ℝ) ≤ (g.ea : ℝ) :=
      cdiv_ge_div (by unfold gridL; decide)
    exact le_trans hea_rem (div_le_div_of_nonneg_right h2 (le_of_lt hM_pos))
  -- Step 3: Every vertex `v` lies in a `P₇`-corner `c(v)` with `devQ ≤ 1/6` AND `|badNeighV| ≤ (g.dV / M) * n`
  have hex_corner : ∀ v : Fin n, ∃ c : Fin 7,
      (∀ j : Fin 7, j ≠ c → (if P7.adj c j then 1 - outFrac T P v j else outFrac T P v j) ≤ 1 / 6) ∧
      ((badNeighV T P c v).card : ℝ) ≤ ((g.dV : ℝ) / M) * (n : ℝ) := by
    intro v
    rcases exists_p7_corner_V hn0 v hsimp (hdeg v) with ⟨c, hc⟩
    let P0 := relabelPartition P (shiftPerm (-c))
    have hsimp0 : 8 * (P0.epsB : ℝ) + 50 * (P0.epsE : ℝ) + 140 * (P0.bal : ℝ) ≤ 1 / 30 := by
      dsimp only [P0]; rw [shift_epsB, shift_epsE, shift_bal]; exact hsimp
    have hdev_eq : ∀ j : Fin 7, j ≠ 0 →
        devQ (outFrac T P0 v) j = (if P7.adj c (j + c) then 1 - outFrac T P v (j + c) else outFrac T P v (j + c)) := by
      intro j _
      unfold devQ
      have h1 : outFrac T P0 v j = outFrac T P v (j + c) := by
        dsimp only [P0]; rw [shift_outFrac]; simp [sub_neg_eq_add]
      have h2 : P7.adj c (j + c) = P7.adj 0 j := by
        have := p7_adj_shift c 0 j; simpa [add_comm] using this
      rw [h1, h2]
    have hcor0 : ∀ j : Fin 7, j ≠ 0 → devQ (outFrac T P0 v) j ≤ 1 / 2 := fun j hj => by
      rw [hdev_eq j hj]; exact hc (j + c) (by intro h; exact hj (by simpa using h))
    have hcube6 := corner0_in_cube6_V hn v hmax hsimp0 (hdeg v) hcor0
    refine ⟨c, ?_, ?_⟩
    · intro j hj
      have h1 := hcube6 (j - c) (sub_ne_zero.mpr hj)
      rw [hdev_eq (j - c) (sub_ne_zero.mpr hj), sub_add_cancel] at h1
      exact h1
    · -- Apply `checkCubeBox_sound cube6_ok` + `reorient_diff_le_polyReor_V` on `P0`
      have hmem6 : cube6Box.mem (outFrac T P0 v) :=
        cube_mem_of_devQ (h := 6) (by decide) rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
          ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (outFrac_mem_Icc T P0 v 0)
          (fun j hj => ⟨by unfold devQ; have h := outFrac_mem_Icc T P0 v j; split_ifs <;> linarith, hcube6 j hj⟩)
      have hwsum0 : ∑ j : Fin 7, wReal P0 j = 1 - eb := by
        have hq := P0.sum_w_add_epsB hn0
        have hr : (∑ j : Fin 7, (P0.w j : ℝ)) + (P0.epsB : ℝ) = 1 := by exact_mod_cast hq
        have hweq : ∀ j, wReal P0 j = (P0.w j : ℝ) := fun j => by unfold wReal PartitionStats.w; push_cast; rfl
        simp_rw [hweq]; dsimp [P0] at hr; rw [shift_epsB] at hr; linarith
      have hbal0 : ∑ j : Fin 7, (wReal P0 j - 1 / 7) ^ 2 ≤ D ^ 2 := by
        have heq : ∑ j : Fin 7, (wReal P0 j - 1 / 7) ^ 2 = (P0.bal : ℝ) := by
          unfold PartitionStats.bal PartitionStats.w wReal; push_cast; rfl
        rw [heq]; dsimp [P0]; rw [shift_bal, hD2]
      have hwD0 : ∀ j : Fin 7, wReal P0 j ≤ 1 / 7 + D := fun j => by
        dsimp [P0]; rw [shift_wReal]; exact hwD _
      have hsound := checkCubeBox_sound (boxValid_of_check (b := cube6Box) (by decide)) cube6_ok hD0 (by linarith)
        heb0 heb240 hwsum0 hbal0 hmem6
        (fun j => (crossFrac_mem_Icc T P0 v j).1) (fun j => (crossFrac_mem_Icc T P0 v j).2)
      have hreor := reorient_diff_le_polyReor_V hn0 T P0 v hD0 (by linarith) hwD0
      have hdiff_nn : (0 : ℝ) ≤ 24 * ((degT11 T v : ℝ) - (degT11 (reorientVert T P0 0 v) v : ℝ)) / (n : ℝ) ^ 4 := by
        have hle := hmax (reorientVert T P0 0 v)
        have hsub := countT11_reorientVert_sub T P0 0 v
        have hZ : (0 : ℤ) ≤ (degT11 T v : ℤ) - (degT11 (reorientVert T P0 0 v) v : ℤ) := by omega
        have hR : (0 : ℝ) ≤ (degT11 T v : ℝ) - (degT11 (reorientVert T P0 0 v) v : ℝ) := by exact_mod_cast hZ
        exact div_nonneg (by linarith) (by positivity)
      have h12 : 12 * (1 / 7 + D) * 2401 ≤ 4600 := by linarith
      have hbs_nn : 0 ≤ bsSum (outFrac T P0 v) := by
        unfold bsSum
        have h1 := outFrac_mem_Icc T P0 v 1; have h2 := outFrac_mem_Icc T P0 v 2
        have h3 := outFrac_mem_Icc T P0 v 3; have h4 := outFrac_mem_Icc T P0 v 4
        have h5 := outFrac_mem_Icc T P0 v 5; have h6 := outFrac_mem_Icc T P0 v 6
        linarith
      have hepsB0 : (P0.epsB : ℝ) = eb := by dsimp [P0, eb]; rw [shift_epsB]
      have hepsE0 : (P0.epsE : ℝ) = ea := by dsimp [P0, ea]; rw [shift_epsE]
      rw [hepsB0, hepsE0] at hreor
      have hcoef : ((g.denomV : ℝ) / M) * bsSum (outFrac T P0 v) ≤
          2401 * (8 * ea + 360 / (n : ℝ)) := by
        have hden_le : (g.denomV : ℝ) / M ≤ 57 - 2040 * D - (520 + 12 * (1 / 7 + D) * 2401) * eb := by
          have hdef : (g.denomV : ℝ) / M = 57 - 2040 * ((g.D : ℝ) / M) - 5120 * ((g.eb : ℝ) / M) := by
            dsimp [g, computeGridParams, M, gridM]; push_cast; field_simp; ring
          rw [hdef]
          have h1 : (520 + 12 * (1 / 7 + D) * 2401) * eb ≤ 5120 * eb :=
            mul_le_mul_of_nonneg_right (by linarith only [h12]) heb0
          linarith only [h1, hD_le_g, heb_le_g]
        have hmul : ((g.denomV : ℝ) / M) * bsSum (outFrac T P0 v) ≤
            (57 - 2040 * D - (520 + 12 * (1 / 7 + D) * 2401) * eb) * bsSum (outFrac T P0 v) :=
          mul_le_mul_of_nonneg_right hden_le hbs_nn
        have hcomb : (57 - 2040 * D - (520 + 12 * (1 / 7 + D) * 2401) * eb) * bsSum (outFrac T P0 v) ≤
            2401 * (8 * ea + 360 / (n : ℝ)) := by
          push_cast at hsound; linarith
        exact le_trans hmul hcomb
      have h360 : 360 / (n : ℝ) ≤ 1 / M := by
        rw [div_le_div_iff₀ hn_pos hM_pos]; dsimp [M, gridM]; norm_num at hnR ⊢; linarith only [hnR]
      have hbs_le : bsSum (outFrac T P0 v) ≤ (g.bsV : ℝ) / M := by
        have hdenR : (0 : ℝ) < (g.denomV : ℝ) := by exact_mod_cast hdenV_pos
        have hdenM : 0 < (g.denomV : ℝ) / M := div_pos hdenR hM_pos
        have hnum_le : 2401 * (8 * ea + 360 / (n : ℝ)) ≤
            2401 * (8 * ((g.ea : ℝ) / M) + 1 / M) := by linarith
        have hstep1 : bsSum (outFrac T P0 v) ≤
            (2401 * (8 * ((g.ea : ℝ) / M) + 1 / M)) / ((g.denomV : ℝ) / M) := by
          rw [le_div_iff₀ hdenM]; linarith
        have hstep2 : (2401 * (8 * ((g.ea : ℝ) / M) + 1 / M)) / ((g.denomV : ℝ) / M) =
            ((2401 * (8 * g.ea + 1) * gridM : Int) : ℝ) / (g.denomV : ℝ) / M := by
          dsimp [M, gridM]; push_cast; field_simp [ne_of_gt hdenR]; try ring
        have hstep3 : ((2401 * (8 * g.ea + 1) * gridM : Int) : ℝ) / (g.denomV : ℝ) ≤ (g.bsV : ℝ) :=
          cdiv_ge_div hdenV_pos
        rw [hstep2] at hstep1
        exact le_trans hstep1 (div_le_div_of_nonneg_right hstep3 (le_of_lt hM_pos))
      have hcard := card_badNeighV_zero_le hn0 T P0 v hwD0
      have hbn_eq : badNeighV T P0 0 v = badNeighV T P c v := by
        have := shift_badNeighV T P (-c) c v; simpa [P0] using this
      rw [hbn_eq] at hcard
      have hwHi_ge : 1 / 7 + D ≤ (g.wHiV : ℝ) / M := by
        have h1 : (g.wHiV : ℝ) / M = 142858 / M + (g.D : ℝ) / M := by
          have hdef : g.wHiV = 142858 + g.D := rfl
          rw [hdef]; push_cast; ring
        have h17 : (1 / 7 : ℝ) ≤ 142858 / M := by dsimp [M, gridM]; norm_num
        linarith only [h1, h17, hD_le_g]
      have hdV_ge : ((g.wHiV : ℝ) / M) * ((g.bsV : ℝ) / M) ≤ (g.dV : ℝ) / M := by
        have h1 : ((g.wHiV : ℝ) / M) * ((g.bsV : ℝ) / M) = ((g.wHiV * g.bsV : Int) : ℝ) / (gridM : ℝ) / M := by
          dsimp [M, gridM]; push_cast; ring
        rw [h1]
        exact div_le_div_of_nonneg_right (cdiv_ge_div (by unfold gridM; decide)) (le_of_lt hM_pos)
      calc ((badNeighV T P c v).card : ℝ)
          ≤ (1 / 7 + D) * bsSum (outFrac T P0 v) * (n : ℝ) := hcard.trans_eq (by ring)
        _ ≤ ((g.wHiV : ℝ) / M) * ((g.bsV : ℝ) / M) * (n : ℝ) := by
            have hmul : (1 / 7 + D) * bsSum (outFrac T P0 v) ≤ ((g.wHiV : ℝ) / M) * ((g.bsV : ℝ) / M) :=
              mul_le_mul hwHi_ge hbs_le hbs_nn (by linarith only [hD0, hwHi_ge])
            exact mul_le_mul_of_nonneg_right hmul (le_of_lt hn_pos)
        _ ≤ ((g.dV : ℝ) / M) * (n : ℝ) := mul_le_mul_of_nonneg_right hdV_ge (le_of_lt hn_pos)
  choose c hc_dev hc_dV using hex_corner
  -- Step 4: Moved vertices `Mset = {u : ∃ i, P.part u = some i ∧ c u ≠ i}`
  let Mset : Finset (Fin n) := Finset.univ.filter fun u =>
    match P.part u with
    | some i => c u ≠ i
    | none => false
  -- Key counting lemma for each `u ∈ Mset` with `P.part u = some i`, `c u = k ≠ i`:
  -- at least `(3 * (1/7 - D) - g.dV/M - 3/n) * n` vertices `w ∈ V \ B` have `(u, w)` bad in `V`!
  have hmoved_bad_lb : ∀ u ∈ Mset,
      let i := (P.part u).getD 0
      (((Finset.univ : Finset (Fin n)).filter fun w =>
        match P.part w with
        | some j => i ≠ j ∧ T.adj u w ≠ P7.adj i j
        | none => false).card : ℝ) ≥
      ((g.denomM : ℝ) / M) * (n : ℝ) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨_, huM⟩
    cases hpu : P.part u with
    | none => rw [hpu] at huM; cases huM
    | some i =>
        rw [hpu] at huM
        dsimp only [Option.getD_some]
        let k := c u
        have hki : k ≠ i := huM
        let R : Finset (Fin 7) := Finset.univ.filter fun r => r ≠ i ∧ r ≠ k ∧ P7.adj i r ≠ P7.adj k r
        have hRcard : R.card = 3 := p7_disagree_three i k (Ne.symm hki)
        let Uset : Finset (Fin n) := R.biUnion fun r => (P.goodFiber r).erase u
        let GoodU : Finset (Fin n) := Uset \ badNeighV T P k u
        have hsub : GoodU ⊆ Finset.univ.filter fun w =>
            match P.part w with
            | some j => i ≠ j ∧ T.adj u w ≠ P7.adj i j
            | none => false := by
          intro w hw
          rcases Finset.mem_sdiff.mp hw with ⟨hwU, hwNot⟩
          rcases Finset.mem_biUnion.mp hwU with ⟨r, hrR, hwr⟩
          rcases Finset.mem_filter.mp hrR with ⟨_, hri, hrk, hdis⟩
          rcases Finset.mem_erase.mp hwr with ⟨hwu, hwfib⟩
          have hpw : P.part w = some r := (Finset.mem_filter.mp hwfib).2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ w, ?_⟩
          rw [hpw]
          refine ⟨Ne.symm hri, ?_⟩
          have hag : T.adj u w = P7.adj k r := by
            by_contra hne
            apply hwNot
            rw [badNeighV, Finset.mem_filter]
            refine ⟨Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩, ?_⟩
            rw [hpw]; exact ⟨hrk, hne⟩
          rw [hag]; exact Ne.symm hdis
        have hUcard : (Uset.card : ℝ) ≥ (3 * (1 / 7 - D)) * (n : ℝ) - 3 := by
          have hdisj : ∀ r1 ∈ R, ∀ r2 ∈ R, r1 ≠ r2 → Disjoint ((P.goodFiber r1).erase u) ((P.goodFiber r2).erase u) := by
            intro r1 _ r2 _ hne; rw [Finset.disjoint_left]; intro w h1 h2
            have p1 := (Finset.mem_filter.mp (Finset.mem_erase.mp h1).2).2
            have p2 := (Finset.mem_filter.mp (Finset.mem_erase.mp h2).2).2
            exact hne (Option.some.inj (p1.symm.trans p2))
          rw [Finset.card_biUnion hdisj]
          have hterm : ∀ r ∈ R, (((P.goodFiber r).erase u).card : ℝ) ≥ (1 / 7 - D) * (n : ℝ) - 1 := by
            intro r _
            have h1 : (P.goodFiber r).card ≤ ((P.goodFiber r).erase u).card + 1 := by
              by_cases hmem : u ∈ P.goodFiber r
              · rw [Finset.card_erase_of_mem hmem]; have := Finset.card_pos.mpr ⟨u, hmem⟩; omega
              · rw [Finset.erase_eq_of_notMem hmem]; omega
            have h1R : ((P.goodFiber r).card : ℝ) ≤ (((P.goodFiber r).erase u).card : ℝ) + 1 := by exact_mod_cast h1
            have hwL := hwLo r
            unfold wReal at hwL
            have h2 := (le_div_iff₀ hn_pos).mp hwL
            linarith
          have hsum := Finset.sum_le_sum hterm
          simp only [Finset.sum_const, hRcard, nsmul_eq_mul] at hsum
          push_cast at hsum ⊢
          linarith
        have hGcard : (GoodU.card : ℝ) ≥ (Uset.card : ℝ) - ((badNeighV T P k u).card : ℝ) := by
          have h1 : Uset.card ≤ GoodU.card + (badNeighV T P k u).card := by
            calc Uset.card ≤ (GoodU ∪ badNeighV T P k u).card :=
                  Finset.card_le_card (fun x hx => by
                    by_cases h : x ∈ badNeighV T P k u
                    · exact Finset.mem_union_right _ h
                    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩))
              _ ≤ GoodU.card + (badNeighV T P k u).card := Finset.card_union_le _ _
          have h1R : (Uset.card : ℝ) ≤ (GoodU.card : ℝ) + ((badNeighV T P k u).card : ℝ) := by exact_mod_cast h1
          linarith
        have hsubR : (GoodU.card : ℝ) ≤ _ := Nat.cast_le.mpr (Finset.card_le_card hsub)
        have hdVu := hc_dV u
        have h3n : 3 / (n : ℝ) ≤ 1 / M := by
          rw [div_le_div_iff₀ hn_pos hM_pos]; dsimp [M, gridM]; norm_num at hnR ⊢; linarith only [hnR]
        have hwLoV_le : (g.wLoV : ℝ) / M ≤ 1 / 7 - D := by
          have h1 : (g.wLoV : ℝ) / M = 142857 / M - (g.D : ℝ) / M := by
            have hdef : g.wLoV = 142857 - g.D := rfl
            rw [hdef]; push_cast; ring
          have h17 : (142857 : ℝ) / M ≤ 1 / 7 := by dsimp [M, gridM]; norm_num
          linarith only [h1, h17, hD_le_g]
        have hdenM_le : ((g.denomM : ℝ) / M) * (n : ℝ) ≤
            (3 * (1 / 7 - D) - (g.dV : ℝ) / M) * (n : ℝ) - 3 := by
          have h1 : (g.denomM : ℝ) / M = 3 * ((g.wLoV : ℝ) / M) - (g.dV : ℝ) / M - 1 / M := by
            dsimp [g, computeGridParams, M, gridM]; push_cast; ring
          rw [h1]
          have h3mul : (3 : ℝ) ≤ (1 / M) * (n : ℝ) := by
            have := (div_le_iff₀ hn_pos).mp h3n; linarith only [this]
          nlinarith only [hwLoV_le, h3mul, hn_pos]
        linarith
  have hmoved_le : (Mset.card : ℝ) / (n : ℝ) ≤ (g.moved : ℝ) / M := by
    have hsum_le : (∑ u ∈ Mset,
        ((Finset.univ : Finset (Fin n)).filter fun w =>
          match P.part u, P.part w with
          | some i, some j => i ≠ j ∧ T.adj u w ≠ P7.adj i j
          | _, _ => false).card) ≤ P.badCrossOrdered := by
      unfold PartitionStats.badCrossOrdered
      rw [← Finset.card_sigma]
      refine Finset.card_le_card_of_injOn (fun p => (p.1, p.2)) ?_ ?_
      · intro ⟨u, w⟩ hp
        rcases Finset.mem_coe.mp hp with hp'
        rcases Finset.mem_sigma.mp hp' with ⟨_, hw⟩
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)
      · intro ⟨u1, w1⟩ _ ⟨u2, w2⟩ _ h; cases h; rfl
    have hsum_lb : (Mset.card : ℝ) * (((g.denomM : ℝ) / M) * (n : ℝ)) ≤ (P.badCrossOrdered : ℝ) := by
      have h1 : (Mset.card : ℝ) * (((g.denomM : ℝ) / M) * (n : ℝ)) ≤
          ∑ u ∈ Mset, (((Finset.univ : Finset (Fin n)).filter fun w =>
            match P.part u, P.part w with
            | some i, some j => i ≠ j ∧ T.adj u w ≠ P7.adj i j
            | _, _ => false).card : ℝ) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun u hu => ?_
        have hlb := hmoved_bad_lb u hu
        rcases Finset.mem_filter.mp hu with ⟨_, huM⟩
        cases hpu : P.part u with
        | none => rw [hpu] at huM; cases huM
        | some i =>
            simp only [hpu, Option.getD_some] at hlb ⊢
            convert hlb using 3; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            cases P.part w <;> simp
      have h2 : (∑ u ∈ Mset, (((Finset.univ : Finset (Fin n)).filter fun w =>
            match P.part u, P.part w with
            | some i, some j => i ≠ j ∧ T.adj u w ≠ P7.adj i j
            | _, _ => false).card : ℝ)) ≤ (P.badCrossOrdered : ℝ) := by
        rw [← Nat.cast_sum]; exact_mod_cast hsum_le
      exact le_trans h1 h2
    have hdenR : (0 : ℝ) < (g.denomM : ℝ) := by exact_mod_cast hdenM_pos
    have hdenM_posR : 0 < (g.denomM : ℝ) / M := div_pos hdenR hM_pos
    have hea_eq : (P.badCrossOrdered : ℝ) = ea * (n : ℝ) ^ 2 := by
      dsimp [ea]; unfold PartitionStats.epsE; push_cast; field_simp [ne_of_gt hn_pos]
    rw [hea_eq] at hsum_lb
    have hmov1 : (Mset.card : ℝ) / (n : ℝ) ≤ ea / ((g.denomM : ℝ) / M) := by
      rw [le_div_iff₀ hdenM_posR, div_mul_eq_mul_div, div_le_iff₀ hn_pos]; nlinarith only [hsum_lb, hn_pos]
    have hmov2 : ea / ((g.denomM : ℝ) / M) ≤ ((g.ea * gridM : Int) : ℝ) / (g.denomM : ℝ) / M := by
      have h1 : ea / ((g.denomM : ℝ) / M) ≤ ((g.ea : ℝ) / M) / ((g.denomM : ℝ) / M) :=
        div_le_div_of_nonneg_right hea_le_g (le_of_lt hdenM_posR)
      have h2 : ((g.ea : ℝ) / M) / ((g.denomM : ℝ) / M) = ((g.ea * gridM : Int) : ℝ) / (g.denomM : ℝ) / M := by
        dsimp [M, gridM]; push_cast; field_simp [ne_of_gt hdenR]; try ring
      rw [← h2]; exact h1
    exact le_trans hmov1 (le_trans hmov2 (div_le_div_of_nonneg_right (cdiv_ge_div hdenM_pos) (le_of_lt hM_pos)))
  -- Step 5: Quantitative bounds `(eaA, d0, DA, q_j^A ≤ 1/4)` on the clean partition `A := cleanPartition T c`
  let A := cleanPartition T c
  -- 5a: Max bad degree `d0` on `A`
  have hd0_bound : ∀ u : Fin n, ((badNeighOf T c u).card : ℝ) ≤ ((g.d0 : ℝ) / M) * (n : ℝ) := by
    intro u
    have hsub : badNeighOf T c u ⊆ P.badSet ∪ Mset ∪ badNeighV T P (c u) u := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨_, hne, hadj⟩
      cases hpw : P.part w with
      | none => exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hpw⟩))
      | some j =>
          by_cases hcw : c w = j
          · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ w⟩, ?_⟩)
            · intro hwu; subst hwu; exact hne rfl
            · rw [hpw, ← hcw]; exact ⟨Ne.symm hne, hadj⟩
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ w, by rw [hpw]; exact hcw⟩))
    have hcard : (badNeighOf T c u).card ≤ P.badSet.card + Mset.card + (badNeighV T P (c u) u).card :=
      le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _)
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hcardR : ((badNeighOf T c u).card : ℝ) ≤
        (P.badSet.card : ℝ) + (Mset.card : ℝ) + ((badNeighV T P (c u) u).card : ℝ) := by exact_mod_cast hcard
    have hB_eq : (P.badSet.card : ℝ) = eb * (n : ℝ) := by
      dsimp [eb]; unfold PartitionStats.epsB; push_cast; field_simp [ne_of_gt hn_pos]
    have hM_le : (Mset.card : ℝ) ≤ ((g.moved : ℝ) / M) * (n : ℝ) := (div_le_iff₀ hn_pos).mp hmoved_le
    have hV_le := hc_dV u
    have hd0_eq : (g.d0 : ℝ) / M = (g.dV : ℝ) / M + (g.eb : ℝ) / M + (g.moved : ℝ) / M := by
      dsimp [g, computeGridParams]; push_cast; ring
    rw [hd0_eq]
    have hBn : eb * (n : ℝ) ≤ ((g.eb : ℝ) / M) * (n : ℝ) := mul_le_mul_of_nonneg_right heb_le_g (le_of_lt hn_pos)
    linarith only [hcardR, hB_eq, hBn, hM_le, hV_le]
  -- 5b: Bad crossing density `eaA` on `A`
  have heaA_bound : (A.epsE : ℝ) ≤ (g.eaA : ℝ) / M := by
    let BadA : Finset (Fin n × Fin n) := Finset.univ.filter fun uv =>
      c uv.1 ≠ c uv.2 ∧ T.adj uv.1 uv.2 ≠ P7.adj (c uv.1) (c uv.2)
    let BadV : Finset (Fin n × Fin n) := Finset.univ.filter fun uv =>
      match P.part uv.1, P.part uv.2 with
      | some i, some j => i ≠ j ∧ T.adj uv.1 uv.2 ≠ P7.adj i j
      | _, _ => false
    have hA_eq : A.badCrossOrdered = BadA.card := by
      unfold PartitionStats.badCrossOrdered; congr 1; ext ⟨u, w⟩; simp [A, cleanPartition, BadA]
    -- Split `BadA` into: `S_keep` (neither in `B ∪ M`), `S_B` (at least one in `B`), `S_M` (neither in `B`, at least one in `M`)
    let BM : Finset (Fin n) := P.badSet ∪ Mset
    let S_keep := BadA.filter fun uv => uv.1 ∉ BM ∧ uv.2 ∉ BM
    let S_B := BadA.filter fun uv => uv.1 ∈ P.badSet ∨ uv.2 ∈ P.badSet
    let S_M1 := BadA.filter fun uv => uv.1 ∈ Mset ∧ uv.2 ∉ BM
    let S_M2 := BadA.filter fun uv => uv.1 ∉ BM ∧ uv.2 ∈ Mset
    let S_MM := BadA.filter fun uv => uv.1 ∈ Mset ∧ uv.2 ∈ Mset
    have hBadA_sub : BadA ⊆ S_keep ∪ S_B ∪ S_M1 ∪ S_M2 ∪ S_MM := by
      intro ⟨u, w⟩ h
      by_cases hB : u ∈ P.badSet ∨ w ∈ P.badSet
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h, hB⟩))))
      · push_neg at hB
        by_cases huM : u ∈ Mset
        · by_cases hwM : w ∈ Mset
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h, huM, hwM⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨h, huM, by simp [BM, hB.2, hwM]⟩)))
        · by_cases hwM : w ∈ Mset
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨h, by simp [BM, hB.1, huM], hwM⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h, by simp [BM, hB.1, huM], by simp [BM, hB.2, hwM]⟩))))
    -- In `BadV`, `S_keep`, `V_M1` (`u ∈ Mset, w ∉ BM`), `V_M2` (`u ∉ BM, w ∈ Mset`) are PAIRWISE DISJOINT subsets of `BadV`!
    let V_M1 := BadV.filter fun uv => uv.1 ∈ Mset ∧ uv.2 ∉ BM
    let V_M2 := BadV.filter fun uv => uv.1 ∉ BM ∧ uv.2 ∈ Mset
    have hSkeep_sub_V : S_keep ⊆ BadV := by
      intro ⟨u, w⟩ h
      rcases Finset.mem_filter.mp h with ⟨hA, hu, hw⟩
      rcases Finset.mem_filter.mp hA with ⟨_, hne, hadj⟩
      have huB : u ∉ P.badSet := fun hm => hu (Finset.mem_union_left _ hm)
      have hwB : w ∉ P.badSet := fun hm => hw (Finset.mem_union_left _ hm)
      have huM : u ∉ Mset := fun hm => hu (Finset.mem_union_right _ hm)
      have hwM : w ∉ Mset := fun hm => hw (Finset.mem_union_right _ hm)
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      cases hpu : P.part u with
      | none => exact absurd (show u ∈ P.badSet from Finset.mem_filter.mpr ⟨Finset.mem_univ u, hpu⟩) huB
      | some i =>
          cases hpw : P.part w with
          | none => exact absurd (show w ∈ P.badSet from Finset.mem_filter.mpr ⟨Finset.mem_univ w, hpw⟩) hwB
          | some j =>
              have hci : c u = i := by
                by_contra hci; exact huM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hpu]; exact hci⟩)
              have hcj : c w = j := by
                by_contra hcj; exact hwM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hpw]; exact hcj⟩)
              rw [← hci, ← hcj]; exact ⟨hne, hadj⟩
    have hBadV_ge : S_keep.card + V_M1.card + V_M2.card ≤ BadV.card := by
      have hd1 : Disjoint S_keep V_M1 := by
        rw [Finset.disjoint_left]; intro uv h1 h2
        exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_union_right _ (Finset.mem_filter.mp h2).2.1)
      have hd2 : Disjoint (S_keep ∪ V_M1) V_M2 := by
        rw [Finset.disjoint_left]; intro uv h1 h2
        rcases Finset.mem_union.mp h1 with h1a | h1b
        · exact (Finset.mem_filter.mp h1a).2.2 (Finset.mem_union_right _ (Finset.mem_filter.mp h2).2.2)
        · exact (Finset.mem_filter.mp h1b).2.2 (Finset.mem_union_right _ (Finset.mem_filter.mp h2).2.2)
      calc S_keep.card + V_M1.card + V_M2.card
          = (S_keep ∪ V_M1 ∪ V_M2).card := by
            rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
        _ ≤ BadV.card := Finset.card_le_card (Finset.union_subset (Finset.union_subset hSkeep_sub_V
            (Finset.filter_subset _ _)) (Finset.filter_subset _ _))
    -- Upper bounds on `S_M1`, `S_M2`, `S_MM`, `S_B`, and lower bounds on `V_M1`, `V_M2`!
    have hSM1_le : (S_M1.card : ℝ) ≤ (Mset.card : ℝ) * (((g.dV : ℝ) / M) * (n : ℝ)) := by
      have h1 : S_M1.card ≤ ∑ u ∈ Mset, (badNeighV T P (c u) u).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_le_card_of_injOn (fun p => ⟨p.1, p.2⟩) ?_ ?_
        · intro ⟨u, w⟩ hp
          rcases Finset.mem_filter.mp (Finset.mem_coe.mp hp) with ⟨hA, huM, hwBM⟩
          rcases Finset.mem_filter.mp hA with ⟨_, hne, hadj⟩
          refine Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨huM, ?_⟩)
          rw [badNeighV, Finset.mem_filter]
          refine ⟨Finset.mem_erase.mpr ⟨fun (hwu : w = u) => hne (congrArg c hwu.symm), Finset.mem_univ w⟩, ?_⟩
          cases hpw : P.part w with
          | none => exact absurd (Finset.mem_union_left Mset (show w ∈ P.badSet from Finset.mem_filter.mpr ⟨Finset.mem_univ w, hpw⟩)) hwBM
          | some j =>
              have hcj : c w = j := by
                by_contra hc; exact hwBM (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hpw]; exact hc⟩))
              rw [← hcj]; exact ⟨Ne.symm hne, hadj⟩
        · intro ⟨u1, w1⟩ _ ⟨u2, w2⟩ _ h; cases h; rfl
      have h1R : (S_M1.card : ℝ) ≤ ∑ u ∈ Mset, ((badNeighV T P (c u) u).card : ℝ) := by
        rw [← Nat.cast_sum]; exact_mod_cast h1
      refine le_trans h1R ?_
      calc ∑ u ∈ Mset, ((badNeighV T P (c u) u).card : ℝ)
          ≤ ∑ _u ∈ Mset, ((g.dV : ℝ) / M) * (n : ℝ) := Finset.sum_le_sum fun u _ => hc_dV u
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hSM2_eq : S_M2.card = S_M1.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro ⟨u, w⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨hA, hu, hw⟩
        rcases Finset.mem_filter.mp hA with ⟨_, hne, hadj⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hne, ?_⟩, hw, hu⟩
        have huw : u ≠ w := fun h => hne (by rw [h])
        exact adj_ne_symm T huw hne hadj
      · intro ⟨u1, w1⟩ _ ⟨u2, w2⟩ _ h; cases h; rfl
      · intro ⟨w, u⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨hA, hw, hu⟩
        rcases Finset.mem_filter.mp hA with ⟨_, hne, hadj⟩
        refine ⟨(u, w), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hne, ?_⟩, hu, hw⟩, rfl⟩
        have hwu : w ≠ u := fun h => hne (by rw [h])
        exact adj_ne_symm T hwu hne hadj
    have hSMM_le : (S_MM.card : ℝ) ≤ (Mset.card : ℝ) * (Mset.card : ℝ) := by
      have h1 : S_MM.card ≤ (Mset ×ˢ Mset).card :=
        Finset.card_le_card fun ⟨u, w⟩ hp => Finset.mem_product.mpr (Finset.mem_filter.mp hp).2
      rw [Finset.card_product] at h1; exact_mod_cast h1
    have hVM1_ge : (V_M1.card : ℝ) ≥ (Mset.card : ℝ) * (((g.denomM : ℝ) / M) * (n : ℝ) - (Mset.card : ℝ)) := by
      have h1 : ∑ u ∈ Mset, ((Finset.univ : Finset (Fin n)).filter fun w =>
          w ∉ Mset ∧ match P.part u, P.part w with
          | some i, some j => i ≠ j ∧ T.adj u w ≠ P7.adj i j
          | _, _ => false).card ≤ V_M1.card := by
        rw [← Finset.card_sigma]
        refine Finset.card_le_card_of_injOn (fun p => (p.1, p.2)) ?_ ?_
        · intro ⟨u, w⟩ hp
          rcases Finset.mem_sigma.mp (Finset.mem_coe.mp hp) with ⟨huM, hw⟩
          rcases Finset.mem_filter.mp hw with ⟨_, hwM, hbad⟩
          have hwB : w ∉ P.badSet := fun h => by
            have hpw := (Finset.mem_filter.mp h).2
            cases hpu : P.part u <;> simp [hpu, hpw] at hbad
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩,
            huM, by simp [BM, hwB, hwM]⟩)
        · intro ⟨u1, w1⟩ _ ⟨u2, w2⟩ _ h; cases h; rfl
      have h1R : ∑ u ∈ Mset, (((Finset.univ : Finset (Fin n)).filter fun w =>
          w ∉ Mset ∧ match P.part u, P.part w with
          | some i, some j => i ≠ j ∧ T.adj u w ≠ P7.adj i j
          | _, _ => false).card : ℝ) ≤ (V_M1.card : ℝ) := by
        rw [← Nat.cast_sum]; exact_mod_cast h1
      refine le_trans ?_ h1R
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun u hu => ?_
      have hlb := hmoved_bad_lb u hu
      rcases Finset.mem_filter.mp hu with ⟨_, huM⟩
      cases hpu : P.part u with
      | none => rw [hpu] at huM; cases huM
      | some i =>
          simp only [hpu, Option.getD_some] at hlb ⊢
          let All_u := (Finset.univ : Finset (Fin n)).filter fun w =>
            match P.part w with | some j => i ≠ j ∧ T.adj u w ≠ P7.adj i j | none => false
          let Keep_u := (Finset.univ : Finset (Fin n)).filter fun w =>
            w ∉ Mset ∧ match P.part w with | some j => i ≠ j ∧ T.adj u w ≠ P7.adj i j | none => false
          have hcov : All_u.card ≤ Keep_u.card + Mset.card := by
            calc All_u.card ≤ (Keep_u ∪ Mset).card := Finset.card_le_card fun w hw => by
                  by_cases hm : w ∈ Mset
                  · exact Finset.mem_union_right _ hm
                  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, (Finset.mem_filter.mp hw).2⟩)
              _ ≤ Keep_u.card + Mset.card := Finset.card_union_le _ _
          have hcovR : (All_u.card : ℝ) ≤ (Keep_u.card : ℝ) + (Mset.card : ℝ) := by exact_mod_cast hcov
          have hA_eq' : All_u = (Finset.univ : Finset (Fin n)).filter (fun w =>
              match P.part w with | some j => i ≠ j ∧ T.adj u w ≠ P7.adj i j | none => false) := rfl
          have hK_eq : Keep_u = (Finset.univ : Finset (Fin n)).filter (fun w =>
              w ∉ Mset ∧ match some i, P.part w with
              | some i, some j => i ≠ j ∧ T.adj u w ≠ P7.adj i j
              | _, _ => false) := by
            ext w; simp only [Keep_u, Finset.mem_filter, Finset.mem_univ, true_and]
            cases P.part w <;> simp
          rw [← hA_eq'] at hlb
          rw [← hK_eq]
          linarith only [hlb, hcovR]
    have hVM2_eq : V_M2.card = V_M1.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro ⟨u, w⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨hV, hu, hw⟩
        rcases Finset.mem_filter.mp hV with ⟨_, hbad⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hw, hu⟩
        cases hpu : P.part u with
        | none => simp [hpu] at hbad
        | some i =>
          cases hpw : P.part w with
          | none => simp [hpu, hpw] at hbad
          | some j =>
            simp only [hpu, hpw] at hbad ⊢
            rcases hbad with ⟨hne, hadj⟩
            have huw : u ≠ w := fun h => hne (Option.some.inj (hpu.symm.trans (by rw [h]; exact hpw)))
            exact ⟨Ne.symm hne, adj_ne_symm T huw hne hadj⟩
      · intro ⟨u1, w1⟩ _ ⟨u2, w2⟩ _ h; cases h; rfl
      · intro ⟨w, u⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨hV, hw, hu⟩
        rcases Finset.mem_filter.mp hV with ⟨_, hbad⟩
        refine ⟨(u, w), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hu, hw⟩, rfl⟩
        cases hpw : P.part w with
        | none => simp [hpw] at hbad
        | some j =>
          cases hpu : P.part u with
          | none => simp [hpw, hpu] at hbad
          | some i =>
            simp only [hpw, hpu] at hbad ⊢
            rcases hbad with ⟨hne, hadj⟩
            have hwu : w ≠ u := fun h => hne (Option.some.inj (hpw.symm.trans (by rw [h]; exact hpu)))
            exact ⟨Ne.symm hne, adj_ne_symm T hwu hne hadj⟩
    -- Bound `S_B` (pairs touching `P.badSet`)
    have hSB_le : (S_B.card : ℝ) ≤
        (2 * eb * ((g.dV : ℝ) / M + (g.moved : ℝ) / M) + eb ^ 2) * (n : ℝ) ^ 2 := by
      let SB1 := BadA.filter fun uv => uv.1 ∈ P.badSet ∧ uv.2 ∉ P.badSet
      let SB2 := BadA.filter fun uv => uv.1 ∉ P.badSet ∧ uv.2 ∈ P.badSet
      let SBB := BadA.filter fun uv => uv.1 ∈ P.badSet ∧ uv.2 ∈ P.badSet
      have hsubB : S_B ⊆ SB1 ∪ SB2 ∪ SBB := by
        intro ⟨u, w⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨hA, h1 | h2⟩
        · by_cases hw : w ∈ P.badSet
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hA, h1, hw⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA, h1, hw⟩))
        · by_cases hu : u ∈ P.badSet
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hA, hu, h2⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hA, hu, h2⟩))
      have hSB1_le : (SB1.card : ℝ) ≤ (P.badSet.card : ℝ) * (((g.dV : ℝ) / M) * (n : ℝ) + (Mset.card : ℝ)) := by
        have h1 : SB1.card ≤ ∑ u ∈ P.badSet, (badNeighV T P (c u) u ∪ Mset).card := by
          rw [← Finset.card_sigma]
          refine Finset.card_le_card_of_injOn (fun p => ⟨p.1, p.2⟩) ?_ ?_
          · intro ⟨u, w⟩ hp
            rcases Finset.mem_filter.mp (Finset.mem_coe.mp hp) with ⟨hA, huB, hwB⟩
            rcases Finset.mem_filter.mp hA with ⟨_, hne, hadj⟩
            refine Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨huB, ?_⟩)
            by_cases hwM : w ∈ Mset
            · exact Finset.mem_union_right _ hwM
            · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun (hwu : w = u) => hne (congrArg c hwu.symm), Finset.mem_univ w⟩, ?_⟩)
              cases hpw : P.part w with
              | none => exact absurd (show w ∈ P.badSet from Finset.mem_filter.mpr ⟨Finset.mem_univ w, hpw⟩) hwB
              | some j =>
                  have hcj : c w = j := by by_contra hc; exact hwM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hpw]; exact hc⟩)
                  rw [← hcj]; exact ⟨Ne.symm hne, hadj⟩
          · intro ⟨u1, w1⟩ _ ⟨u2, w2⟩ _ h; cases h; rfl
        have h1R : (SB1.card : ℝ) ≤ ∑ u ∈ P.badSet, (((badNeighV T P (c u) u).card : ℝ) + (Mset.card : ℝ)) := by
          calc (SB1.card : ℝ) ≤ ∑ u ∈ P.badSet, ((badNeighV T P (c u) u ∪ Mset).card : ℝ) := by
                rw [← Nat.cast_sum]; exact_mod_cast h1
            _ ≤ _ := Finset.sum_le_sum fun u _ => by exact_mod_cast Finset.card_union_le _ _
        refine le_trans h1R ?_
        calc _ ≤ ∑ _u ∈ P.badSet, (((g.dV : ℝ) / M) * (n : ℝ) + (Mset.card : ℝ)) :=
              Finset.sum_le_sum fun u _ => by linarith [hc_dV u]
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      have hSB2_eq : SB2.card = SB1.card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro ⟨u, w⟩ hp
          rcases Finset.mem_filter.mp hp with ⟨hA, hu, hw⟩
          rcases Finset.mem_filter.mp hA with ⟨_, hne, hadj⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hne, ?_⟩, hw, hu⟩
          have huw : u ≠ w := fun h => hne (by rw [h])
          exact adj_ne_symm T huw hne hadj
        · intro ⟨u1, w1⟩ _ ⟨u2, w2⟩ _ h; cases h; rfl
        · intro ⟨w, u⟩ hp
          rcases Finset.mem_filter.mp hp with ⟨hA, hw, hu⟩
          rcases Finset.mem_filter.mp hA with ⟨_, hne, hadj⟩
          refine ⟨(u, w), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hne, ?_⟩, hu, hw⟩, rfl⟩
          have hwu : w ≠ u := fun h => hne (by rw [h])
          exact adj_ne_symm T hwu hne hadj
      have hSBB_le : (SBB.card : ℝ) ≤ (P.badSet.card : ℝ) * (P.badSet.card : ℝ) := by
        have h1 : SBB.card ≤ (P.badSet ×ˢ P.badSet).card :=
          Finset.card_le_card fun ⟨u, w⟩ hp => Finset.mem_product.mpr (Finset.mem_filter.mp hp).2
        rw [Finset.card_product] at h1; exact_mod_cast h1
      have hSB_sum : (S_B.card : ℝ) ≤ (SB1.card : ℝ) + (SB2.card : ℝ) + (SBB.card : ℝ) := by
        have h1 := le_trans (Finset.card_le_card hsubB) (le_trans (Finset.card_union_le _ _)
          (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        exact_mod_cast h1
      have hB_eq : (P.badSet.card : ℝ) = eb * (n : ℝ) := by
        dsimp [eb]; unfold PartitionStats.epsB; push_cast; field_simp [ne_of_gt hn_pos]
      have hM_le : (Mset.card : ℝ) ≤ ((g.moved : ℝ) / M) * (n : ℝ) := (div_le_iff₀ hn_pos).mp hmoved_le
      rw [hSB2_eq] at hSB_sum
      have hB_nn : (0 : ℝ) ≤ (P.badSet.card : ℝ) := Nat.cast_nonneg _
      have hSB1_le' : (SB1.card : ℝ) ≤ (eb * (n : ℝ)) * (((g.dV : ℝ) / M) * (n : ℝ) + ((g.moved : ℝ) / M) * (n : ℝ)) := by
        rw [← hB_eq]
        exact le_trans hSB1_le (mul_le_mul_of_nonneg_left (by linarith only [hM_le]) hB_nn)
      have hSBB_le' : (SBB.card : ℝ) ≤ (eb * (n : ℝ)) * (eb * (n : ℝ)) := by
        rw [← hB_eq]; exact hSBB_le
      nlinarith only [hSB_sum, hSB1_le', hSBB_le']
    -- Combine: `S_M1 + S_M2 + S_MM ≤ V_M1 + V_M2`!
    have hM_net : (S_M1.card : ℝ) + (S_M2.card : ℝ) + (S_MM.card : ℝ) ≤ (V_M1.card : ℝ) + (V_M2.card : ℝ) := by
      have hdecR : 2 * ((g.dV : ℝ) / M) + 3 * ((g.moved : ℝ) / M) ≤ 2 * ((g.denomM : ℝ) / M) := by
        have h1 : 4 * (g.dV : ℝ) + 3 * (g.moved : ℝ) + 2 ≤ 6 * (g.wLoV : ℝ) := by exact_mod_cast hdecM
        have h2 : (g.denomM : ℝ) = 3 * (g.wLoV : ℝ) - (g.dV : ℝ) - 1 := by
          have hdef : g.denomM = 3 * g.wLoV - g.dV - 1 := rfl
          rw [hdef]; push_cast; ring
        have h3 : 2 * (g.dV : ℝ) + 3 * (g.moved : ℝ) ≤ 2 * (g.denomM : ℝ) := by linarith only [h1, h2]
        have h3' := div_le_div_of_nonneg_right h3 (le_of_lt hM_pos)
        have hL : 2 * ((g.dV : ℝ) / M) + 3 * ((g.moved : ℝ) / M) = (2 * (g.dV : ℝ) + 3 * (g.moved : ℝ)) / M := by ring
        have hR : 2 * ((g.denomM : ℝ) / M) = 2 * (g.denomM : ℝ) / M := by ring
        rw [hL, hR]; exact h3'
      have hM_le : (Mset.card : ℝ) ≤ ((g.moved : ℝ) / M) * (n : ℝ) := (div_le_iff₀ hn_pos).mp hmoved_le
      rw [hSM2_eq, hVM2_eq]
      have hfactor : 2 * (((g.dV : ℝ) / M) * (n : ℝ)) + 3 * (Mset.card : ℝ) ≤ 2 * (((g.denomM : ℝ) / M) * (n : ℝ)) := by
        have hdecN := mul_le_mul_of_nonneg_right hdecR (le_of_lt hn_pos)
        linarith only [hdecN, hM_le]
      have hM_nn : (0 : ℝ) ≤ (Mset.card : ℝ) := Nat.cast_nonneg _
      have hmul := mul_le_mul_of_nonneg_left hfactor hM_nn
      linarith only [hmul, hSM1_le, hSMM_le, hVM1_ge]
    have hBadA_le : (BadA.card : ℝ) ≤ (BadV.card : ℝ) + (S_B.card : ℝ) := by
      have h1 : BadA.card ≤ S_keep.card + S_B.card + S_M1.card + S_M2.card + S_MM.card :=
        le_trans (Finset.card_le_card hBadA_sub) (by
          have u1 := Finset.card_union_le (S_keep ∪ S_B ∪ S_M1 ∪ S_M2) S_MM
          have u2 := Finset.card_union_le (S_keep ∪ S_B ∪ S_M1) S_M2
          have u3 := Finset.card_union_le (S_keep ∪ S_B) S_M1
          have u4 := Finset.card_union_le S_keep S_B
          omega)
      have h1R : (BadA.card : ℝ) ≤ (S_keep.card : ℝ) + (S_B.card : ℝ) + (S_M1.card : ℝ) + (S_M2.card : ℝ) + (S_MM.card : ℝ) := by
        exact_mod_cast h1
      have hV_geR : (S_keep.card : ℝ) + (V_M1.card : ℝ) + (V_M2.card : ℝ) ≤ (BadV.card : ℝ) := by exact_mod_cast hBadV_ge
      linarith
    have hBadV_eq : (BadV.card : ℝ) = ea * (n : ℝ) ^ 2 := by
      have hBV : P.badCrossOrdered = BadV.card := by
        unfold PartitionStats.badCrossOrdered; congr 1
      dsimp [ea]; unfold PartitionStats.epsE; rw [hBV]; push_cast
      field_simp [ne_of_gt hn_pos]
    have hA_eps : (A.epsE : ℝ) = (BadA.card : ℝ) / (n : ℝ) ^ 2 := by
      unfold PartitionStats.epsE; rw [hA_eq]; push_cast; rfl
    rw [hA_eps, div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)]
    have heaA_ge : ea + 2 * eb * ((g.dV : ℝ) / M + (g.moved : ℝ) / M) + eb ^ 2 ≤ (g.eaA : ℝ) / M := by
      have h1 : (g.eaA : ℝ) / M = (g.ea : ℝ) / M + (cdiv (2 * g.eb * (g.dV + g.moved) + g.eb * g.eb) gridM : ℝ) / M := by
        have hdef : g.eaA = g.ea + cdiv (2 * g.eb * (g.dV + g.moved) + g.eb * g.eb) gridM := rfl
        rw [hdef]; push_cast; ring
      have h2 : ((2 * g.eb * (g.dV + g.moved) + g.eb * g.eb : Int) : ℝ) / M ≤
          (cdiv (2 * g.eb * (g.dV + g.moved) + g.eb * g.eb) gridM : ℝ) := cdiv_ge_div (by unfold gridM; decide)
      have h3 : 2 * eb * ((g.dV : ℝ) / M + (g.moved : ℝ) / M) + eb ^ 2 ≤
          2 * ((g.eb : ℝ) / M) * ((g.dV : ℝ) / M + (g.moved : ℝ) / M) + ((g.eb : ℝ) / M) ^ 2 := by
        have hdV_nn : (0 : ℝ) ≤ (g.dV : ℝ) / M := div_nonneg (by exact_mod_cast hdVg_nn) (le_of_lt hM_pos)
        have hmv_nn : (0 : ℝ) ≤ (g.moved : ℝ) / M := div_nonneg (by exact_mod_cast hmovg_nn) (le_of_lt hM_pos)
        nlinarith only [heb0, heb_le_g, hdV_nn, hmv_nn]
      have h4 : 2 * ((g.eb : ℝ) / M) * ((g.dV : ℝ) / M + (g.moved : ℝ) / M) + ((g.eb : ℝ) / M) ^ 2 =
          (((2 * g.eb * (g.dV + g.moved) + g.eb * g.eb : Int) : ℝ) / M) / M := by
        dsimp [M]; push_cast; ring
      rw [h1]
      have h5 := div_le_div_of_nonneg_right h2 (le_of_lt hM_pos)
      linarith only [hea_le_g, h3, h4, h5]
    have hn2_nn : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_right heaA_ge hn2_nn
    linarith only [hBadA_le, hBadV_eq, hSB_le, hmul]
  -- 5c: Balance defect `DA` on `A` via `sum_sq_add_le`
  have hDA_bound : ∑ k : Fin 7, (((partFiber c k).card : ℝ) / (n : ℝ) - 1 / 7) ^ 2 ≤ ((g.DA : ℝ) / M) ^ 2 := by
    let bVec (k : Fin 7) : ℝ := ((P.badSet ∩ partFiber c k).card : ℝ) / (n : ℝ)
    let mIn (k : Fin 7) : ℝ := ((Mset ∩ partFiber c k).card : ℝ) / (n : ℝ)
    let mOut (k : Fin 7) : ℝ := ((Mset ∩ P.goodFiber k).card : ℝ) / (n : ℝ)
    have hdiff : ∀ k : Fin 7, ((partFiber c k).card : ℝ) / (n : ℝ) - 1 / 7 =
        (wReal P k - 1 / 7) + (bVec k + (mIn k - mOut k)) := by
      intro k
      -- `|A_k| + |M ∩ V_k| = |V_k| + |B ∩ A_k| + |M ∩ A_k|`!
      let Keep_k := P.goodFiber k \ Mset
      have hVk : (P.goodFiber k).card = Keep_k.card + (Mset ∩ P.goodFiber k).card := by
        have hd : Disjoint Keep_k (Mset ∩ P.goodFiber k) := by
          rw [Finset.disjoint_left]; intro u h1 h2
          exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
        have hu : Keep_k ∪ (Mset ∩ P.goodFiber k) = P.goodFiber k := by
          ext u; simp only [Keep_k, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
          by_cases hm : u ∈ Mset <;> simp [hm]
        rw [← Finset.card_union_of_disjoint hd, hu]
      have hAk : (partFiber c k).card = Keep_k.card + (P.badSet ∩ partFiber c k).card + (Mset ∩ partFiber c k).card := by
        have hd1 : Disjoint Keep_k (P.badSet ∩ partFiber c k) := by
          rw [Finset.disjoint_left]; intro u h1 h2
          have h1p := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2
          have h2p := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2
          rw [h1p] at h2p; cases h2p
        have hd2 : Disjoint (Keep_k ∪ (P.badSet ∩ partFiber c k)) (Mset ∩ partFiber c k) := by
          rw [Finset.disjoint_left]; intro u h1 h2
          rcases Finset.mem_union.mp h1 with h1a | h1b
          · exact (Finset.mem_sdiff.mp h1a).2 (Finset.mem_inter.mp h2).1
          · have h1p := (Finset.mem_filter.mp (Finset.mem_inter.mp h1b).1).2
            have h2M := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2
            rw [h1p] at h2M; cases h2M
        have hu : Keep_k ∪ (P.badSet ∩ partFiber c k) ∪ (Mset ∩ partFiber c k) = partFiber c k := by
          ext u
          simp only [Keep_k, partFiber, PartitionStats.goodFiber, PartitionStats.badSet, Mset,
            Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
          cases hpu : P.part u with
          | none => simp
          | some i =>
              by_cases hci : c u = i
              · simp [hci, eq_comm]
              · simp [hci]
        rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hu]
      have hcardR : ((partFiber c k).card : ℝ) + ((Mset ∩ P.goodFiber k).card : ℝ) =
          ((P.goodFiber k).card : ℝ) + ((P.badSet ∩ partFiber c k).card : ℝ) + ((Mset ∩ partFiber c k).card : ℝ) := by
        exact_mod_cast (show (partFiber c k).card + (Mset ∩ P.goodFiber k).card =
          (P.goodFiber k).card + (P.badSet ∩ partFiber c k).card + (Mset ∩ partFiber c k).card by omega)
      dsimp only [wReal, bVec, mIn, mOut]
      field_simp [ne_of_gt hn_pos]; linarith
    have hb_sum : ∑ k : Fin 7, bVec k = eb := by
      dsimp [bVec, eb]; rw [← Finset.sum_div]; unfold PartitionStats.epsB; push_cast; congr 1
      have hcard : ∑ k : Fin 7, (P.badSet ∩ partFiber c k).card = P.badSet.card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext u; simp [partFiber]
        · intro i _ j _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro u h1 h2
          exact hne ((Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2.symm.trans
            (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2)
      exact_mod_cast hcard
    have hmIn_sum : ∑ k : Fin 7, mIn k = (Mset.card : ℝ) / (n : ℝ) := by
      dsimp [mIn]; rw [← Finset.sum_div]; congr 1
      have hcard : ∑ k : Fin 7, (Mset ∩ partFiber c k).card = Mset.card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext u; simp [partFiber]
        · intro i _ j _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro u h1 h2
          exact hne ((Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2.symm.trans
            (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2)
      exact_mod_cast hcard
    have hmOut_sum : ∑ k : Fin 7, mOut k = (Mset.card : ℝ) / (n : ℝ) := by
      dsimp [mOut]; rw [← Finset.sum_div]; congr 1
      have hcard : ∑ k : Fin 7, (Mset ∩ P.goodFiber k).card = Mset.card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext u
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter, PartitionStats.goodFiber,
            Finset.mem_filter]
          constructor
          · rintro ⟨_, hM, _⟩; exact hM
          · intro hM
            have hM' := (Finset.mem_filter.mp hM).2
            cases hpu : P.part u with
            | none => rw [hpu] at hM'; cases hM'
            | some i => exact ⟨i, hM, rfl⟩
        · intro i _ j _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro u h1 h2
          exact hne (Option.some.inj ((Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2.symm.trans
            (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2))
      exact_mod_cast hcard
    have hb_sq : ∑ k : Fin 7, (bVec k) ^ 2 ≤ eb ^ 2 := by
      rw [← hb_sum]; exact sum_sq_le_sq_sum bVec (fun k => div_nonneg (Nat.cast_nonneg _) (le_of_lt hn_pos))
    have hm_sq : ∑ k : Fin 7, (mIn k - mOut k) ^ 2 ≤ ((142 / 100 : ℝ) * ((g.moved : ℝ) / M)) ^ 2 := by
      have h1 : ∑ k : Fin 7, (mIn k - mOut k) ^ 2 ≤ ∑ k : Fin 7, ((mIn k) ^ 2 + (mOut k) ^ 2) :=
        Finset.sum_le_sum fun k _ => by
          have hi : 0 ≤ mIn k := div_nonneg (Nat.cast_nonneg _) (le_of_lt hn_pos)
          have ho : 0 ≤ mOut k := div_nonneg (Nat.cast_nonneg _) (le_of_lt hn_pos)
          nlinarith only [hi, ho]
      rw [Finset.sum_add_distrib] at h1
      have h2 := sum_sq_le_sq_sum mIn (fun k => div_nonneg (Nat.cast_nonneg _) (le_of_lt hn_pos))
      have h3 := sum_sq_le_sq_sum mOut (fun k => div_nonneg (Nat.cast_nonneg _) (le_of_lt hn_pos))
      rw [hmIn_sum] at h2; rw [hmOut_sum] at h3
      have h4 : ((Mset.card : ℝ) / (n : ℝ)) ^ 2 ≤ ((g.moved : ℝ) / M) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (le_of_lt hn_pos)) hmoved_le 2
      nlinarith only [h1, h2, h3, h4, sq_nonneg ((g.moved : ℝ) / M)]
    have hbm_sq := sum_sq_add_le bVec (fun k => mIn k - mOut k) heb0
      (mul_nonneg (by norm_num) (div_nonneg (by exact_mod_cast hmovg_nn) (le_of_lt hM_pos))) hb_sq hm_sq
    have htot := sum_sq_add_le (fun k => wReal P k - 1 / 7) (fun k => bVec k + (mIn k - mOut k))
      hD0 (add_nonneg heb0 (mul_nonneg (by norm_num) (div_nonneg (by exact_mod_cast hmovg_nn) (le_of_lt hM_pos))))
      (by rw [hbalP, hD2]) hbm_sq
    simp_rw [hdiff]
    refine le_trans htot ?_
    have hDA_ge : D + (eb + (142 / 100 : ℝ) * ((g.moved : ℝ) / M)) ≤ (g.DA : ℝ) / M := by
      have h1 : (g.DA : ℝ) / M = (g.D : ℝ) / M + (g.eb : ℝ) / M + (cdiv (142 * g.moved) 100 : ℝ) / M := by
        dsimp [g, computeGridParams, M]; push_cast; ring
      have h2 : ((142 * g.moved : Int) : ℝ) / (100 : ℝ) ≤ (cdiv (142 * g.moved) 100 : ℝ) :=
        cdiv_ge_div (by decide)
      have h3 : (142 / 100 : ℝ) * ((g.moved : ℝ) / M) = (((142 * g.moved : Int) : ℝ) / (100 : ℝ)) / M := by
        push_cast; ring
      rw [h1, h3]
      have h4 := div_le_div_of_nonneg_right h2 (le_of_lt hM_pos)
      linarith
    exact pow_le_pow_left₀ (by have : (0 : ℝ) ≤ (g.moved : ℝ) / M := div_nonneg (by exact_mod_cast hmovg_nn) (le_of_lt hM_pos); linarith) hDA_ge 2
  let DA_R : ℝ := (g.DA : ℝ) / M
  have hDA_nn : 0 ≤ DA_R := div_nonneg (by exact_mod_cast hDAg_nn) (le_of_lt hM_pos)
  have hDA_60 : DA_R ≤ 1 / 60 := by
    dsimp [DA_R, M]; rw [div_le_div_iff₀ (by unfold gridM; positivity) (by norm_num)]
    have h1 : 60 * (g.DA : ℝ) ≤ (gridM : ℝ) := by exact_mod_cast hDA60_I
    linarith
  have hwA_lo : ∀ k : Fin 7, ((g.wLoA : ℝ) / M) * (n : ℝ) ≤ ((partFiber c k).card : ℝ) := fun k => by
    have hsq : (((partFiber c k).card : ℝ) / (n : ℝ) - 1 / 7) ^ 2 ≤ DA_R ^ 2 :=
      le_trans (Finset.single_le_sum (f := fun i : Fin 7 => (((partFiber c i).card : ℝ) / (n : ℝ) - 1 / 7) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ k)) hDA_bound
    have h1 : 1 / 7 - DA_R ≤ ((partFiber c k).card : ℝ) / (n : ℝ) := by
      nlinarith only [hsq, hDA_nn, sq_nonneg ((1 / 7 - ((partFiber c k).card : ℝ) / (n : ℝ)) - DA_R)]
    have h2 : (g.wLoA : ℝ) / M ≤ 1 / 7 - DA_R := by
      have hdef : g.wLoA = 142857 - g.DA := rfl
      have hsplit : (g.wLoA : ℝ) / M = 142857 / M - DA_R := by rw [hdef]; dsimp [DA_R]; push_cast; ring
      have h17 : (142857 : ℝ) / M ≤ 1 / 7 := by dsimp [M, gridM]; norm_num
      linarith only [hsplit, h17]
    exact (le_div_iff₀ hn_pos).mp (le_trans h2 h1)
  have hA_pos : ∀ k : Fin 7, 0 < (partFiber c k).card := fun k => by
    have h1 : (0 : ℝ) < ((partFiber c k).card : ℝ) := by
      have hlo := hwA_lo k
      have hwpos : (0 : ℝ) < (g.wLoA : ℝ) / M := div_pos (by exact_mod_cast hwLoA_pos) hM_pos
      have : (0 : ℝ) < ((g.wLoA : ℝ) / M) * (n : ℝ) := mul_pos hwpos hn_pos
      linarith
    exact_mod_cast h1
  -- 5d: `devQ` on `A` is `≤ 1/4` for every `v` and `j ≠ c v`!
  have hqA_14 : ∀ v : Fin n, ∀ j : Fin 7, j ≠ c v →
      (if P7.adj (c v) j then 1 - outFrac T A v j else outFrac T A v j) ≤ 1 / 4 := by
    intro v j hj
    rw [cleanPartition_devQ_eq T c v hj (hA_pos j)]
    have hsub : badNeighOf T c v ∩ partFiber c j ⊆
        (badNeighV T P (c v) v ∩ P.goodFiber j) ∪ P.badSet ∪ Mset := by
      intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hwB, hwA⟩
      have hcw : c w = j := (Finset.mem_filter.mp hwA).2
      rcases Finset.mem_filter.mp hwB with ⟨_, hne, hadj⟩
      cases hpw : P.part w with
      | none => exact Finset.mem_union_left _ (Finset.mem_union_right _ (show w ∈ P.badSet from Finset.mem_filter.mpr ⟨Finset.mem_univ w, hpw⟩))
      | some r =>
          by_cases hrj : r = j
          · subst hrj
            refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpw⟩⟩))
            rw [badNeighV, Finset.mem_filter]
            refine ⟨Finset.mem_erase.mpr ⟨fun h => hj (by rw [← hcw, h]), Finset.mem_univ w⟩, ?_⟩
            rw [hpw, ← hcw]; exact ⟨Ne.symm hne, hadj⟩
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hpw, hcw]; exact Ne.symm hrj⟩)
    -- `|(badNeighV T P (c v) v ∩ P.goodFiber j)| ≤ (1/6) * |P.goodFiber j|`!
    have hVpart_le : ((badNeighV T P (c v) v ∩ P.goodFiber j).card : ℝ) ≤
        (1 / 6 : ℝ) * ((P.goodFiber j).card : ℝ) := by
      have hqV := hc_dev v j hj
      by_cases hVj0 : (P.goodFiber j).card = 0
      · have h0 : (badNeighV T P (c v) v ∩ P.goodFiber j).card = 0 :=
          Nat.eq_zero_of_le_zero (by rw [← hVj0]; exact Finset.card_le_card Finset.inter_subset_right)
        simp [h0, hVj0]
      · have hVj_pos : (0 : ℝ) < ((P.goodFiber j).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hVj0)
        unfold outFrac at hqV; rw [if_neg hVj0] at hqV
        cases hadj : P7.adj (c v) j
        · simp only [hadj, Bool.false_eq_true, ↓reduceIte] at hqV
          have hsubO : badNeighV T P (c v) v ∩ P.goodFiber j ⊆ partOut T P v j := by
            intro w hw
            rcases Finset.mem_inter.mp hw with ⟨h1, h2⟩
            rcases Finset.mem_filter.mp h1 with ⟨hwne, hbad⟩
            have hpw := (Finset.mem_filter.mp h2).2
            rw [hpw] at hbad; dsimp only at hbad
            refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hwne).1, h2⟩, ?_⟩
            rw [hadj] at hbad
            cases hT : T.adj v w
            · rw [hT] at hbad; exact absurd rfl hbad.2
            · rfl
          have hle1 : ((badNeighV T P (c v) v ∩ P.goodFiber j).card : ℝ) ≤ ((partOut T P v j).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hsubO)
          have hle2 := (div_le_iff₀ hVj_pos).mp hqV
          linarith
        · simp only [hadj, ↓reduceIte] at hqV
          have hsubI : badNeighV T P (c v) v ∩ P.goodFiber j ⊆ partIn T P v j := by
            intro w hw
            rcases Finset.mem_inter.mp hw with ⟨h1, h2⟩
            rcases Finset.mem_filter.mp h1 with ⟨hwne, hbad⟩
            have hpw := (Finset.mem_filter.mp h2).2
            rw [hpw] at hbad; dsimp only at hbad
            have hne_wv : w ≠ v := (Finset.mem_erase.mp hwne).1
            refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne_wv, h2⟩, ?_⟩
            rw [hadj] at hbad
            rw [T.total w v hne_wv]
            cases hT : T.adj v w
            · rfl
            · rw [hT] at hbad; exact absurd rfl hbad.2
          have hcardI : (partOut T P v j).card + (partIn T P v j).card ≤ (P.goodFiber j).card := by
            rw [← Finset.card_union_of_disjoint (partOut_disjoint_partIn T P v j), partOut_union_partIn]
            exact Finset.card_erase_le
          have hcardIR : ((partOut T P v j).card : ℝ) + ((partIn T P v j).card : ℝ) ≤ ((P.goodFiber j).card : ℝ) := by
            exact_mod_cast hcardI
          have hle1 : ((badNeighV T P (c v) v ∩ P.goodFiber j).card : ℝ) ≤ ((partIn T P v j).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hsubI)
          have hle2 : ((P.goodFiber j).card : ℝ) - ((partOut T P v j).card : ℝ) ≤ (1 / 6 : ℝ) * ((P.goodFiber j).card : ℝ) := by
            have := (div_le_iff₀ hVj_pos).mp (show ((P.goodFiber j).card - (partOut T P v j).card : ℝ) / ((P.goodFiber j).card : ℝ) ≤ 1 / 6 by
              rw [sub_div, div_self (ne_of_gt hVj_pos)]; exact hqV)
            linarith
          linarith
    have hnum_le : ((badNeighOf T c v ∩ partFiber c j).card : ℝ) ≤
        ((1 / 6 : ℝ) * ((g.wHiV : ℝ) / M) + (g.eb : ℝ) / M + (g.moved : ℝ) / M) * (n : ℝ) := by
      have h1 : (badNeighOf T c v ∩ partFiber c j).card ≤
          (badNeighV T P (c v) v ∩ P.goodFiber j).card + P.badSet.card + Mset.card :=
        le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _)
          (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have h1R : ((badNeighOf T c v ∩ partFiber c j).card : ℝ) ≤
          ((badNeighV T P (c v) v ∩ P.goodFiber j).card : ℝ) + (P.badSet.card : ℝ) + (Mset.card : ℝ) := by exact_mod_cast h1
      have hVj_le : ((P.goodFiber j).card : ℝ) ≤ ((g.wHiV : ℝ) / M) * (n : ℝ) := by
        have hw1 := hwD j; unfold wReal at hw1
        have hw2 : 1 / 7 + D ≤ (g.wHiV : ℝ) / M := by
          have h1 : (g.wHiV : ℝ) / M = 142858 / M + (g.D : ℝ) / M := by
            have hdef : g.wHiV = 142858 + g.D := rfl
            rw [hdef]; push_cast; ring
          have h17 : (1 / 7 : ℝ) ≤ 142858 / M := by dsimp [M, gridM]; norm_num
          linarith only [h1, h17, hD_le_g]
        exact (div_le_iff₀ hn_pos).mp (le_trans hw1 hw2)
      have hB_le : (P.badSet.card : ℝ) ≤ ((g.eb : ℝ) / M) * (n : ℝ) := by
        have : (P.badSet.card : ℝ) = eb * (n : ℝ) := by
          dsimp [eb]; unfold PartitionStats.epsB; push_cast; field_simp [ne_of_gt hn_pos]
        rw [this]; exact mul_le_mul_of_nonneg_right heb_le_g (le_of_lt hn_pos)
      have hM_le : (Mset.card : ℝ) ≤ ((g.moved : ℝ) / M) * (n : ℝ) := (div_le_iff₀ hn_pos).mp hmoved_le
      linarith
    rw [div_le_iff₀ (Nat.cast_pos.mpr (hA_pos j))]
    have hden_ge := hwA_lo j
    have hq_ineq : (1 / 6 : ℝ) * ((g.wHiV : ℝ) / M) + (g.eb : ℝ) / M + (g.moved : ℝ) / M ≤
        (1 / 4 : ℝ) * ((g.wLoA : ℝ) / M) := by
      have hI : (4 * (g.wHiV + 6 * (g.eb + g.moved)) : ℝ) ≤ (6 * g.wLoA : ℝ) := by exact_mod_cast hq16_I
      have hI' : (4 * ((g.wHiV : ℝ) / M + 6 * ((g.eb : ℝ) / M + (g.moved : ℝ) / M))) ≤ 6 * ((g.wLoA : ℝ) / M) := by
        have hdiv := div_le_div_of_nonneg_right hI (le_of_lt hM_pos)
        have hL : 4 * ((g.wHiV : ℝ) / M + 6 * ((g.eb : ℝ) / M + (g.moved : ℝ) / M)) =
            4 * ((g.wHiV : ℝ) + 6 * ((g.eb : ℝ) + (g.moved : ℝ))) / M := by ring
        have hR : 6 * ((g.wLoA : ℝ) / M) = 6 * (g.wLoA : ℝ) / M := by ring
        rw [hL, hR]; exact hdiv
      linarith only [hI']
    have hmul := mul_le_mul_of_nonneg_right hq_ineq (le_of_lt hn_pos)
    linarith only [hnum_le, hden_ge, hmul]
  -- Step 6: Shell `[1/8, 1/4]` → `Cube [0, 1/8]^6` (2 steps) → Shell `[1/10, 1/8]` → `Cube [0, 1/10]^6` (2 steps)
  let eaA_R : ℝ := (g.eaA : ℝ) / M
  have hwHiA_ge : 1 / 7 + DA_R ≤ (g.wHiA : ℝ) / M := by
    have hdef : g.wHiA = 142858 + g.DA := rfl
    have hsplit : (g.wHiA : ℝ) / M = 142858 / M + DA_R := by rw [hdef]; dsimp [DA_R]; push_cast; ring
    have h17 : (1 / 7 : ℝ) ≤ 142858 / M := by dsimp [M, gridM]; norm_num
    linarith only [hsplit, h17]
  have hwHiA2_ge : (1 / 7 + DA_R) ^ 2 ≤ (g.wHiA2 : ℝ) / M := by
    have h1 : (1 / 7 + DA_R) ^ 2 ≤ ((g.wHiA : ℝ) / M) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hwHiA_ge 2
    have h2 : ((g.wHiA : ℝ) / M) ^ 2 = (((g.wHiA * g.wHiA : Int) : ℝ) / (gridM : ℝ)) / M := by
      dsimp [M, gridM]; push_cast; ring
    have h3 : ((g.wHiA * g.wHiA : Int) : ℝ) / (gridM : ℝ) ≤ (g.wHiA2 : ℝ) :=
      cdiv_ge_div (by unfold gridM; decide)
    exact le_trans h1 (by rw [h2]; exact div_le_div_of_nonneg_right h3 (le_of_lt hM_pos))
  have herr_step : ∀ (dI : Int) (hdI : 0 ≤ dI),
      (192 * (1 / 7 + DA_R) ^ 2 + 48 * ((dI : ℝ) / M)) * eaA_R ≤
        (cdiv ((192 * g.wHiA2 + 48 * dI) * g.eaA) gridM : ℝ) / M := by
    intro dI _
    have heaA_nn : 0 ≤ eaA_R := div_nonneg (by exact_mod_cast heaAg_nn) (le_of_lt hM_pos)
    have h1 : (192 * (1 / 7 + DA_R) ^ 2 + 48 * ((dI : ℝ) / M)) * eaA_R ≤
        (192 * ((g.wHiA2 : ℝ) / M) + 48 * ((dI : ℝ) / M)) * eaA_R :=
      mul_le_mul_of_nonneg_right (by linarith) heaA_nn
    have h2 : (192 * ((g.wHiA2 : ℝ) / M) + 48 * ((dI : ℝ) / M)) * eaA_R =
        ((((192 * g.wHiA2 + 48 * dI) * g.eaA : Int) : ℝ) / (gridM : ℝ)) / M := by
      dsimp [eaA_R, M, gridM]; push_cast; ring
    exact le_trans h1 (by rw [h2]; exact div_le_div_of_nonneg_right (cdiv_ge_div (by unfold gridM; decide)) (le_of_lt hM_pos))
  -- 6a: Shell `[1/8, 1/4]`
  have hqA_18 : ∀ v : Fin n, ∀ j : Fin 7, j ≠ c v →
      (if P7.adj (c v) j then 1 - outFrac T A v j else outFrac T A v j) ≤ 1 / 8 := by
    intro v
    have he0_le : (192 * (1 / 7 + DA_R) ^ 2 + 48 * ((g.d0 : ℝ) / M)) * eaA_R ≤ (g.e0 : ℝ) / M :=
      herr_step g.d0 hd0g_nn
    have hm18 : (192 * (1 / 7 + DA_R) ^ 2 + 48 * ((g.d0 : ℝ) / M)) * eaA_R < (13 - 270 * DA_R) / 2401 := by
      have hI : (2401 * g.e0 : ℝ) < (13 * gridM - 270 * g.DA : ℝ) := by exact_mod_cast hs18_I
      have hI' : (2401 * ((g.e0 : ℝ) / M)) < 13 - 270 * DA_R := by
        have := div_lt_div_of_pos_right hI hM_pos
        dsimp [DA_R, M, gridM] at this ⊢; linarith
      linarith
    exact cleanA_in_cube8 hn0 v hmax hDA_nn hDA_60
      (div_nonneg (by exact_mod_cast hd0g_nn) (le_of_lt hM_pos))
      hDA_bound heaA_bound hd0_bound (hqA_14 v) hm18
  -- Helper for 1 step of `Cube [0, 1/8]^6` or `Cube [0, 1/10]^6`
  have hcube8_mem : ∀ v : Fin n, cube8Box.mem (outFrac T (relabelPartition A (shiftPerm (-(c v)))) v) := by
    intro v
    refine cube_mem_of_devQ (h := 8) (by decide) rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (outFrac_mem_Icc T _ v 0) fun j hj => ?_
    have hdev : devQ (outFrac T (relabelPartition A (shiftPerm (-(c v)))) v) j =
        (if P7.adj (c v) (j + c v) then 1 - outFrac T A v (j + c v) else outFrac T A v (j + c v)) := by
      unfold devQ; rw [shift_outFrac]; simp only [sub_neg_eq_add]
      have h2 : P7.adj (c v) (j + c v) = P7.adj 0 j := by
        have := p7_adj_shift (c v) 0 j; simpa [add_comm] using this
      rw [h2]
    rw [hdev]
    have hne : j + c v ≠ c v := by intro h; exact hj (by simpa using h)
    refine ⟨?_, hqA_18 v _ hne⟩
    have hI := outFrac_mem_Icc T A v (j + c v); split_ifs <;> linarith
  have hstep_div : ∀ (s0 sD eI : Int) (hden : 0 < s0 * gridM - sD * g.DA) (heI : 0 ≤ eI),
      let den := s0 * gridM - sD * g.DA
      let bs := cdiv (2401 * eI * gridM) den
      let d := cdiv (g.wHiA * bs) gridM
      (1 / 7 + DA_R) * (2401 * ((eI : ℝ) / M) / ((s0 : ℝ) - (sD : ℝ) * DA_R)) ≤ (d : ℝ) / M := by
    intro s0 sD eI hden heI
    dsimp only
    have hdenR : (0 : ℝ) < ((s0 * gridM - sD * g.DA : Int) : ℝ) := by exact_mod_cast hden
    have hden_eq : (s0 : ℝ) - (sD : ℝ) * DA_R = ((s0 * gridM - sD * g.DA : Int) : ℝ) / M := by
      have hM0 : (gridM : ℝ) ≠ 0 := by unfold gridM; norm_num
      dsimp [DA_R, M]; push_cast; field_simp [hM0]
    have hbs_le : 2401 * ((eI : ℝ) / M) / ((s0 : ℝ) - (sD : ℝ) * DA_R) ≤
        (cdiv (2401 * eI * gridM) (s0 * gridM - sD * g.DA) : ℝ) / M := by
      rw [hden_eq]
      have heq : 2401 * ((eI : ℝ) / M) / (((s0 * gridM - sD * g.DA : Int) : ℝ) / M) =
          (((2401 * eI * gridM : Int) : ℝ) / ((s0 * gridM - sD * g.DA : Int) : ℝ)) / M := by
        dsimp [M]; push_cast; field_simp [ne_of_gt hM_pos, ne_of_gt hdenR]
      rw [heq]
      exact div_le_div_of_nonneg_right (cdiv_ge_div hden) (le_of_lt hM_pos)
    have hbs_nn : 0 ≤ 2401 * ((eI : ℝ) / M) / ((s0 : ℝ) - (sD : ℝ) * DA_R) := by
      have heIR : (0 : ℝ) ≤ (eI : ℝ) := by exact_mod_cast heI
      rw [hden_eq]
      exact div_nonneg (mul_nonneg (by norm_num) (div_nonneg heIR (le_of_lt hM_pos)))
        (div_nonneg (le_of_lt hdenR) (le_of_lt hM_pos))
    have h1 : (1 / 7 + DA_R) * (2401 * ((eI : ℝ) / M) / ((s0 : ℝ) - (sD : ℝ) * DA_R)) ≤
        ((g.wHiA : ℝ) / M) * ((cdiv (2401 * eI * gridM) (s0 * gridM - sD * g.DA) : ℝ) / M) :=
      mul_le_mul hwHiA_ge hbs_le hbs_nn (by linarith)
    have h2 : ((g.wHiA : ℝ) / M) * ((cdiv (2401 * eI * gridM) (s0 * gridM - sD * g.DA) : ℝ) / M) =
        (((g.wHiA * cdiv (2401 * eI * gridM) (s0 * gridM - sD * g.DA) : Int) : ℝ) / (gridM : ℝ)) / M := by
      dsimp [M]; push_cast; ring
    exact le_trans h1 (by rw [h2]; exact div_le_div_of_nonneg_right (cdiv_ge_div (by unfold gridM; decide)) (le_of_lt hM_pos))
  -- 6b: Cube `[0, 1/8]^6` step 1 & step 2
  have hwHiA2_nn : 0 ≤ g.wHiA2 := by
    have hdef : g.wHiA2 = cdiv (g.wHiA * g.wHiA) gridM := rfl
    rw [hdef]; exact cdiv_nonneg (mul_self_nonneg _) (by unfold gridM; decide)
  have hden8R : 0 < ((66 : Int) : ℝ) - ((2150 : Int) : ℝ) * DA_R := by
    have h1 : (0 : ℝ) < (g.denom8 : ℝ) := by exact_mod_cast hden8_pos
    have h2 := div_pos h1 hM_pos
    have hdef : g.denom8 = 66 * gridM - 2150 * g.DA := rfl
    have h3 : (g.denom8 : ℝ) / M = ((66 : Int) : ℝ) - ((2150 : Int) : ℝ) * DA_R := by
      have hM0 : (gridM : ℝ) ≠ 0 := by unfold gridM; norm_num
      rw [hdef]; dsimp [DA_R, M]; push_cast; field_simp [hM0]
    rw [← h3]; exact h2
  have hd8_1_bound : ∀ v : Fin n, ((badNeighOf T c v).card : ℝ) ≤ ((g.d8_1 : ℝ) / M) * (n : ℝ) := by
    intro v
    have h1 := cleanA_cube_contract hn0 hmax (boxValid_of_check (b := cube8Box) (by decide)) cube8_ok hcube8_mem
      hDA_nn hDA_60 (div_nonneg (by exact_mod_cast hd0g_nn) (le_of_lt hM_pos)) hden8R hDA_bound heaA_bound hd0_bound v
    have he0 : (192 * (1 / 7 + DA_R) ^ 2 + 48 * ((g.d0 : ℝ) / M)) * eaA_R ≤ (g.e0 : ℝ) / M :=
      herr_step g.d0 hd0g_nn
    have h2 : (1 / 7 + DA_R) * (2401 * ((192 * (1 / 7 + DA_R) ^ 2 + 48 * ((g.d0 : ℝ) / M)) * eaA_R) /
        (((66 : Int) : ℝ) - ((2150 : Int) : ℝ) * DA_R)) ≤ (g.d8_1 : ℝ) / M := by
      have hm1 : (1 / 7 + DA_R) * (2401 * ((192 * (1 / 7 + DA_R) ^ 2 + 48 * ((g.d0 : ℝ) / M)) * eaA_R) /
          (((66 : Int) : ℝ) - ((2150 : Int) : ℝ) * DA_R)) ≤
          (1 / 7 + DA_R) * (2401 * ((g.e0 : ℝ) / M) / (((66 : Int) : ℝ) - ((2150 : Int) : ℝ) * DA_R)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith only [hDA_nn])
        exact div_le_div_of_nonneg_right (by linarith only [he0]) (le_of_lt hden8R)
      exact le_trans hm1 (hstep_div 66 2150 g.e0 hden8_pos he0g_nn)
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (le_of_lt hn_pos))
  have hd8_2_bound : ∀ v : Fin n, ((badNeighOf T c v).card : ℝ) ≤ ((g.d8_2 : ℝ) / M) * (n : ℝ) := by
    intro v
    have h1 := cleanA_cube_contract hn0 hmax (boxValid_of_check (b := cube8Box) (by decide)) cube8_ok hcube8_mem
      hDA_nn hDA_60 (div_nonneg (by exact_mod_cast hd81_nn) (le_of_lt hM_pos)) hden8R hDA_bound heaA_bound hd8_1_bound v
    have he1 : (192 * (1 / 7 + DA_R) ^ 2 + 48 * ((g.d8_1 : ℝ) / M)) * eaA_R ≤ (g.e8_1 : ℝ) / M :=
      herr_step g.d8_1 hd81_nn
    have he81_nn : 0 ≤ g.e8_1 := by
      have hdef : g.e8_1 = cdiv ((192 * g.wHiA2 + 48 * g.d8_1) * g.eaA) gridM := rfl
      rw [hdef]; exact cdiv_nonneg (mul_nonneg (by linarith only [hwHiA2_nn, hd81_nn]) heaAg_nn) (by unfold gridM; decide)
    have h2 : (1 / 7 + DA_R) * (2401 * ((192 * (1 / 7 + DA_R) ^ 2 + 48 * ((g.d8_1 : ℝ) / M)) * eaA_R) /
        (((66 : Int) : ℝ) - ((2150 : Int) : ℝ) * DA_R)) ≤ (g.d8_2 : ℝ) / M := by
      have hm1 : (1 / 7 + DA_R) * (2401 * ((192 * (1 / 7 + DA_R) ^ 2 + 48 * ((g.d8_1 : ℝ) / M)) * eaA_R) /
          (((66 : Int) : ℝ) - ((2150 : Int) : ℝ) * DA_R)) ≤
          (1 / 7 + DA_R) * (2401 * ((g.e8_1 : ℝ) / M) / (((66 : Int) : ℝ) - ((2150 : Int) : ℝ) * DA_R)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith only [hDA_nn])
        exact div_le_div_of_nonneg_right (by linarith only [he1]) (le_of_lt hden8R)
      exact le_trans hm1 (hstep_div 66 2150 g.e8_1 hden8_pos he81_nn)
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (le_of_lt hn_pos))
  -- 6c: Shell `[1/10, 1/8]`
  have hqA_110 : ∀ v : Fin n, ∀ j : Fin 7, j ≠ c v →
      (if P7.adj (c v) j then 1 - outFrac T A v j else outFrac T A v j) ≤ 1 / 10 := by
    intro v
    have he82_le : (192 * (1 / 7 + DA_R) ^ 2 + 48 * ((g.d8_2 : ℝ) / M)) * eaA_R ≤ (g.e8_2 : ℝ) / M :=
      herr_step g.d8_2 hd82_nn
    have hm110 : (192 * (1 / 7 + DA_R) ^ 2 + 48 * ((g.d8_2 : ℝ) / M)) * eaA_R < (108 / 10 - 255 * DA_R) / 2401 := by
      have hI : (24010 * g.e8_2 : ℝ) < (108 * gridM - 2550 * g.DA : ℝ) := by exact_mod_cast hs110_I
      have hI' : 24010 * ((g.e8_2 : ℝ) / M) < 108 - 2550 * DA_R := by
        have := div_lt_div_of_pos_right hI hM_pos
        dsimp [DA_R, M, gridM] at this ⊢; linarith
      linarith
    exact cleanA_in_cube10 hn0 v hmax hDA_nn hDA_60
      (div_nonneg (by exact_mod_cast hd82_nn) (le_of_lt hM_pos))
      hDA_bound heaA_bound hd8_2_bound (hqA_18 v) hm110
  -- 6d: Cube `[0, 1/10]^6` step 1 & step 2
  have hcube10_mem : ∀ v : Fin n, cube10Box.mem (outFrac T (relabelPartition A (shiftPerm (-(c v)))) v) := by
    intro v
    refine cube_mem_of_devQ (h := 10) (by decide) rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (outFrac_mem_Icc T _ v 0) fun j hj => ?_
    have hdev : devQ (outFrac T (relabelPartition A (shiftPerm (-(c v)))) v) j =
        (if P7.adj (c v) (j + c v) then 1 - outFrac T A v (j + c v) else outFrac T A v (j + c v)) := by
      unfold devQ; rw [shift_outFrac]; simp only [sub_neg_eq_add]
      have h2 : P7.adj (c v) (j + c v) = P7.adj 0 j := by
        have := p7_adj_shift (c v) 0 j; simpa [add_comm] using this
      rw [h2]
    rw [hdev]
    have hne : j + c v ≠ c v := by intro h; exact hj (by simpa using h)
    refine ⟨?_, hqA_110 v _ hne⟩
    have hI := outFrac_mem_Icc T A v (j + c v); split_ifs <;> linarith
  have hden10R : 0 < ((72 : Int) : ℝ) - ((2200 : Int) : ℝ) * DA_R := by
    have h1 : (0 : ℝ) < (g.denom10 : ℝ) := by exact_mod_cast hden10_pos
    have h2 := div_pos h1 hM_pos
    have hdef : g.denom10 = 72 * gridM - 2200 * g.DA := rfl
    have h3 : (g.denom10 : ℝ) / M = ((72 : Int) : ℝ) - ((2200 : Int) : ℝ) * DA_R := by
      have hM0 : (gridM : ℝ) ≠ 0 := by unfold gridM; norm_num
      rw [hdef]; dsimp [DA_R, M]; push_cast; field_simp [hM0]
    rw [← h3]; exact h2
  have hd10_1_bound : ∀ v : Fin n, ((badNeighOf T c v).card : ℝ) ≤ ((g.d10_1 : ℝ) / M) * (n : ℝ) := by
    intro v
    have h1 := cleanA_cube_contract hn0 hmax (boxValid_of_check (b := cube10Box) (by decide)) cube10_ok hcube10_mem
      hDA_nn hDA_60 (div_nonneg (by exact_mod_cast hd82_nn) (le_of_lt hM_pos)) hden10R hDA_bound heaA_bound hd8_2_bound v
    have he82 : (192 * (1 / 7 + DA_R) ^ 2 + 48 * ((g.d8_2 : ℝ) / M)) * eaA_R ≤ (g.e8_2 : ℝ) / M :=
      herr_step g.d8_2 hd82_nn
    have he82_nn : 0 ≤ g.e8_2 := by
      have hdef : g.e8_2 = cdiv ((192 * g.wHiA2 + 48 * g.d8_2) * g.eaA) gridM := rfl
      rw [hdef]; exact cdiv_nonneg (mul_nonneg (by linarith only [hwHiA2_nn, hd82_nn]) heaAg_nn) (by unfold gridM; decide)
    have h2 : (1 / 7 + DA_R) * (2401 * ((192 * (1 / 7 + DA_R) ^ 2 + 48 * ((g.d8_2 : ℝ) / M)) * eaA_R) /
        (((72 : Int) : ℝ) - ((2200 : Int) : ℝ) * DA_R)) ≤ (g.d10_1 : ℝ) / M := by
      have hm1 : (1 / 7 + DA_R) * (2401 * ((192 * (1 / 7 + DA_R) ^ 2 + 48 * ((g.d8_2 : ℝ) / M)) * eaA_R) /
          (((72 : Int) : ℝ) - ((2200 : Int) : ℝ) * DA_R)) ≤
          (1 / 7 + DA_R) * (2401 * ((g.e8_2 : ℝ) / M) / (((72 : Int) : ℝ) - ((2200 : Int) : ℝ) * DA_R)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith only [hDA_nn])
        exact div_le_div_of_nonneg_right (by linarith only [he82]) (le_of_lt hden10R)
      exact le_trans hm1 (hstep_div 72 2200 g.e8_2 hden10_pos he82_nn)
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (le_of_lt hn_pos))
  have hd10_2_bound : ∀ v : Fin n, ((badNeighOf T c v).card : ℝ) ≤ ((g.d10_2 : ℝ) / M) * (n : ℝ) := by
    intro v
    have h1 := cleanA_cube_contract hn0 hmax (boxValid_of_check (b := cube10Box) (by decide)) cube10_ok hcube10_mem
      hDA_nn hDA_60 (div_nonneg (by exact_mod_cast hd101_nn) (le_of_lt hM_pos)) hden10R hDA_bound heaA_bound hd10_1_bound v
    have he101 : (192 * (1 / 7 + DA_R) ^ 2 + 48 * ((g.d10_1 : ℝ) / M)) * eaA_R ≤ (g.e10_1 : ℝ) / M :=
      herr_step g.d10_1 hd101_nn
    have he101_nn : 0 ≤ g.e10_1 := by
      have hdef : g.e10_1 = cdiv ((192 * g.wHiA2 + 48 * g.d10_1) * g.eaA) gridM := rfl
      rw [hdef]; exact cdiv_nonneg (mul_nonneg (by linarith only [hwHiA2_nn, hd101_nn]) heaAg_nn) (by unfold gridM; decide)
    have h2 : (1 / 7 + DA_R) * (2401 * ((192 * (1 / 7 + DA_R) ^ 2 + 48 * ((g.d10_1 : ℝ) / M)) * eaA_R) /
        (((72 : Int) : ℝ) - ((2200 : Int) : ℝ) * DA_R)) ≤ (g.d10_2 : ℝ) / M := by
      have hm1 : (1 / 7 + DA_R) * (2401 * ((192 * (1 / 7 + DA_R) ^ 2 + 48 * ((g.d10_1 : ℝ) / M)) * eaA_R) /
          (((72 : Int) : ℝ) - ((2200 : Int) : ℝ) * DA_R)) ≤
          (1 / 7 + DA_R) * (2401 * ((g.e10_1 : ℝ) / M) / (((72 : Int) : ℝ) - ((2200 : Int) : ℝ) * DA_R)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith only [hDA_nn])
        exact div_le_div_of_nonneg_right (by linarith only [he101]) (le_of_lt hden10R)
      exact le_trans hm1 (hstep_div 72 2200 g.e10_1 hden10_pos he101_nn)
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (le_of_lt hn_pos))
  -- Step 7: Stage B Simultaneous Flip forces `(badEdges T c).card = 0`!
  have hbad0 : (badEdges T c).card = 0 := by
    by_contra hne0
    have hpos : 0 < (badEdges T c).card := Nat.pos_of_ne_zero hne0
    let dmax_R : ℝ := (g.d10_2 : ℝ) / M
    have hdmax_nn : 0 ≤ dmax_R := div_nonneg (by exact_mod_cast hd102_nn) (le_of_lt hM_pos)
    have heaA_edges : 2 * ((badEdges T c).card : ℝ) / (n : ℝ) ^ 2 ≤ eaA_R := by
      have h1 : (A.epsE : ℝ) = 2 * ((badEdges T c).card : ℝ) / (n : ℝ) ^ 2 := by
        unfold PartitionStats.epsE; rw [cleanPartition_badCrossOrdered_eq]; push_cast; rfl
      rw [← h1]; exact heaA_bound
    have hsim_margin : 3 * eaA_R + 2 * dmax_R ^ 2 + 129 * (1 / 7 + DA_R) ^ 2 * dmax_R <
        2836 / 34300 - (121 / 100) * DA_R - 16 * DA_R ^ 2 - 100 * DA_R ^ 3 := by
      have hI : (3 * g.eaA + cdiv (2 * g.d10_2 * g.d10_2) gridM + cdiv (129 * g.wHiA2 * g.d10_2) gridM : ℝ) <
          (82682 - cdiv (121 * g.DA) 100 - 16 * cdiv (g.DA * g.DA) gridM -
           100 * cdiv (cdiv (g.DA * g.DA) gridM * g.DA) gridM : ℝ) := by exact_mod_cast hsim_I
      have hI' := div_lt_div_of_pos_right hI hM_pos
      have ht1 : 2 * dmax_R ^ 2 ≤ (cdiv (2 * g.d10_2 * g.d10_2) gridM : ℝ) / M := by
        have heq : 2 * dmax_R ^ 2 = (((2 * g.d10_2 * g.d10_2 : Int) : ℝ) / (gridM : ℝ)) / M := by
          dsimp [dmax_R, M, gridM]; push_cast; ring
        rw [heq]; exact div_le_div_of_nonneg_right (cdiv_ge_div (by unfold gridM; decide)) (le_of_lt hM_pos)
      have ht2 : 129 * (1 / 7 + DA_R) ^ 2 * dmax_R ≤ (cdiv (129 * g.wHiA2 * g.d10_2) gridM : ℝ) / M := by
        have h1 : 129 * (1 / 7 + DA_R) ^ 2 * dmax_R ≤ 129 * ((g.wHiA2 : ℝ) / M) * dmax_R :=
          mul_le_mul_of_nonneg_right (by linarith) hdmax_nn
        have heq : 129 * ((g.wHiA2 : ℝ) / M) * dmax_R = (((129 * g.wHiA2 * g.d10_2 : Int) : ℝ) / (gridM : ℝ)) / M := by
          dsimp [dmax_R, M, gridM]; push_cast; ring
        exact le_trans h1 (by rw [heq]; exact div_le_div_of_nonneg_right (cdiv_ge_div (by unfold gridM; decide)) (le_of_lt hM_pos))
      have ht3 : (121 / 100 : ℝ) * DA_R ≤ (cdiv (121 * g.DA) 100 : ℝ) / M := by
        have heq : (121 / 100 : ℝ) * DA_R = (((121 * g.DA : Int) : ℝ) / (100 : ℝ)) / M := by
          dsimp [DA_R, M]; push_cast; ring
        rw [heq]; exact div_le_div_of_nonneg_right (cdiv_ge_div (by decide)) (le_of_lt hM_pos)
      have ht4 : DA_R ^ 2 ≤ (cdiv (g.DA * g.DA) gridM : ℝ) / M := by
        have heq : DA_R ^ 2 = (((g.DA * g.DA : Int) : ℝ) / (gridM : ℝ)) / M := by
          dsimp [DA_R, M, gridM]; push_cast; ring
        rw [heq]; exact div_le_div_of_nonneg_right (cdiv_ge_div (by unfold gridM; decide)) (le_of_lt hM_pos)
      have ht5 : DA_R ^ 3 ≤ (cdiv (cdiv (g.DA * g.DA) gridM * g.DA) gridM : ℝ) / M := by
        have h1 : DA_R ^ 3 ≤ ((cdiv (g.DA * g.DA) gridM : ℝ) / M) * DA_R := by
          rw [pow_succ]; exact mul_le_mul_of_nonneg_right ht4 hDA_nn
        have heq : ((cdiv (g.DA * g.DA) gridM : ℝ) / M) * DA_R =
            (((cdiv (g.DA * g.DA) gridM * g.DA : Int) : ℝ) / (gridM : ℝ)) / M := by
          dsimp [DA_R, M, gridM]; push_cast; ring
        exact le_trans h1 (by rw [heq]; exact div_le_div_of_nonneg_right (cdiv_ge_div (by unfold gridM; decide)) (le_of_lt hM_pos))
      have hc0 : (82682 : ℝ) / M < 2836 / 34300 := by dsimp [M, gridM]; norm_num
      have hL : 3 * eaA_R + (cdiv (2 * g.d10_2 * g.d10_2) gridM : ℝ) / M +
          (cdiv (129 * g.wHiA2 * g.d10_2) gridM : ℝ) / M =
          (3 * (g.eaA : ℝ) + (cdiv (2 * g.d10_2 * g.d10_2) gridM : ℝ) +
          (cdiv (129 * g.wHiA2 * g.d10_2) gridM : ℝ)) / M := by
        dsimp [eaA_R]; ring
      have hR : (82682 : ℝ) / M - (cdiv (121 * g.DA) 100 : ℝ) / M -
          16 * ((cdiv (g.DA * g.DA) gridM : ℝ) / M) -
          100 * ((cdiv (cdiv (g.DA * g.DA) gridM * g.DA) gridM : ℝ) / M) =
          ((82682 : ℝ) - (cdiv (121 * g.DA) 100 : ℝ) - 16 * (cdiv (g.DA * g.DA) gridM : ℝ) -
          100 * (cdiv (cdiv (g.DA * g.DA) gridM * g.DA) gridM : ℝ)) / M := by
        ring
      rw [← hL, ← hR] at hI'
      linarith only [hI', ht1, ht2, ht3, ht4, ht5, hc0]
    have hlt := simFlip_countT11_strict_increase hn0 T c hpos hDA_nn hdmax_nn
      hDA_bound heaA_edges hd10_2_bound hsim_margin
    have hle := hmax (cleanBlowupOf T c)
    omega
  -- Step 8: Conclude `IsCleanP7Blowup T c` and `∀ i, (partFiber c i).card < n`
  refine ⟨c, ?_, ?_⟩
  · intro u v huv
    by_contra hne
    have hmem : (if u.val < v.val then (u, v) else (v, u)) ∈ badEdges T c := by
      unfold badEdges; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      have hu_ne_v : u ≠ v := fun h => huv (by rw [h])
      split_ifs with hlt
      · exact ⟨hlt, huv, hne⟩
      · have hgt' : v.val < u.val := by have : u.val ≠ v.val := Fin.val_ne_of_ne hu_ne_v; omega
        exact ⟨hgt', Ne.symm huv, adj_ne_symm T hu_ne_v huv hne⟩
    have hpos : 0 < (badEdges T c).card := Finset.card_pos.mpr ⟨_, hmem⟩
    omega
  · intro i
    have hsq : (((partFiber c i).card : ℝ) / (n : ℝ) - 1 / 7) ^ 2 ≤ DA_R ^ 2 :=
      le_trans (Finset.single_le_sum (f := fun k : Fin 7 => (((partFiber c k).card : ℝ) / (n : ℝ) - 1 / 7) ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)) hDA_bound
    have hhi : ((partFiber c i).card : ℝ) / (n : ℝ) ≤ 1 / 7 + DA_R := by
      nlinarith only [hsq, hDA_nn, sq_nonneg ((((partFiber c i).card : ℝ) / (n : ℝ) - 1 / 7) - DA_R)]
    have hlt1 : ((partFiber c i).card : ℝ) < (n : ℝ) := by
      have hle' : ((partFiber c i).card : ℝ) ≤ (1 / 7 + 1 / 60) * (n : ℝ) := by
        have hhi' := (div_le_iff₀ hn_pos).mp hhi
        have h1 : (1 / 7 + DA_R) * (n : ℝ) ≤ (1 / 7 + 1 / 60) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hDA_60]) (le_of_lt hn_pos)
        linarith only [hhi', h1]
      linarith only [hle', hn_pos]
    exact_mod_cast hlt1

end Paley7Inducibility


end
