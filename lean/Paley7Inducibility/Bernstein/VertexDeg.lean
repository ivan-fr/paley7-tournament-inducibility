module

public import Paley7Inducibility.Defs
public import Paley7Inducibility.FlagCert.FiniteAvg
public import Paley7Inducibility.Bernstein.Soundness
public import Paley7Inducibility.Bernstein.CombTables
public import Mathlib.Tactic

@[expose] public section

/-!
# Finite-Tournament 5-Type Vertex-Degree & Single-Vertex Reorientation Bounds

Connects any finite tournament `T : Tournament n` and 7-partition `P : PartitionStats T`
to the exact degree-2 Bernstein polynomials `polyFull` and `polyReor`:
1. `countT11_delete`: exact vertex-deletion identity `countT11 T = countT11 (T.delete v) + degT11 T v`.
2. `countT11_reorientVert_sub`: single-vertex reorientation changes `countT11` solely by
   `degT11 T v - degT11 (reorientVert T P i v) v`.
3. `degT11_le_polyFull`: exact finite-`n` Pass-1 upper bound (ZERO `O(1/n)` error!).
4. `reorient_diff_le_polyReor_V`: exact finite-`n` reorientation bound on `V` (with trivial `8 * ea`).
5. `reorient_diff_le_polyReor_A`: exact finite-`n` reorientation bound on a clean partition `A`
   (using the pure-kernel `32/49` weighted bad-arc table `badArcWeight_sum_le_32`).
-/

namespace Paley7Inducibility.Bernstein

open Paley7Inducibility.FlagCert

def nodupBool {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.any (· == x)) && nodupBool xs

private lemma nodup_of_nodupBool {α : Type} [BEq α] [LawfulBEq α] :
    ∀ l : List α, nodupBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at h
    exact List.nodup_cons.mpr ⟨fun hx => h.1 x hx rfl, nodup_of_nodupBool xs h.2⟩

private lemma t211ASpecs_nodup : t211ASpecs.Nodup := nodup_of_nodupBool _ (by decide)
private lemma t211BSpecs_nodup : t211BSpecs.Nodup := nodup_of_nodupBool _ (by decide)
private lemma d4No0_nodup : (d4Specs.filter fun s => s.1 != 0).Nodup := nodup_of_nodupBool _ (by decide)
private lemma d4No0_length : (d4Specs.filter fun s => s.1 != 0).length = 15 := by decide

private lemma d4Specs_meta : ∀ (a b_ c d : Fin 7) (g0 g1 g2 : Nat),
    (a, b_, c, d, g0, g1, g2) ∈ d4Specs →
    a < b_ ∧ b_ < c ∧ c < d ∧ g0 < 16 ∧ g1 < 16 ∧ g2 < 16 ∧ g0 ≠ g1 ∧ g0 ≠ g2 ∧ g1 ≠ g2 := by
  have hall : d4Specs.all (fun s =>
      let (a, b_, c, d, g0, g1, g2) := s
      decide (a < b_ ∧ b_ < c ∧ c < d ∧ g0 < 16 ∧ g1 < 16 ∧ g2 < 16 ∧ g0 ≠ g1 ∧ g0 ≠ g2 ∧ g1 ≠ g2)) = true := by
    decide
  intro a b_ c d g0 g1 g2 hs
  exact of_decide_eq_true (List.all_eq_true.mp hall (a, b_, c, d, g0, g1, g2) hs)

private lemma d4Specs_tab0 : ∀ (a b_ c d : Fin 7) (g0 g1 g2 : Nat),
    (a, b_, c, d, g0, g1, g2) ∈ d4Specs →
    a ≠ 0 → b_ ≠ 0 → c ≠ 0 → d ≠ 0 →
    let m := (if P7.adj 0 a then 1 else 0) + (if P7.adj 0 b_ then 2 else 0) +
             (if P7.adj 0 c then 4 else 0) + (if P7.adj 0 d then 8 else 0)
    (m == g0 || m == g1 || m == g2) = true := by
  have hall : d4Specs.all (fun s =>
      let (a, b_, c, d, g0, g1, g2) := s
      if a != 0 && b_ != 0 && c != 0 && d != 0 then
        let m := (if P7.adj 0 a then 1 else 0) + (if P7.adj 0 b_ then 2 else 0) +
                 (if P7.adj 0 c then 4 else 0) + (if P7.adj 0 d then 8 else 0)
        m == g0 || m == g1 || m == g2
      else true) = true := by
    decide
  intro a b_ c d g0 g1 g2 hs ha hb hc hd
  have h1 := List.all_eq_true.mp hall (a, b_, c, d, g0, g1, g2) hs
  have hcond : (a != 0 && b_ != 0 && c != 0 && d != 0) = true := by
    simp [ha, hb, hc, hd]
  simpa [hcond] using h1

private lemma d4Specs_tuple_uniq : ∀ s1 ∈ d4Specs, ∀ s2 ∈ d4Specs,
    s1.1 = s2.1 → s1.2.1 = s2.2.1 → s1.2.2.1 = s2.2.2.1 → s1.2.2.2.1 = s2.2.2.2.1 → s1 = s2 := by
  have hall : d4Specs.all (fun s1 => d4Specs.all (fun s2 =>
      !(s1.1 == s2.1 && s1.2.1 == s2.2.1 && s1.2.2.1 == s2.2.2.1 && s1.2.2.2.1 == s2.2.2.2.1) || (s1 == s2))) = true := by
    decide
  intro s1 hs1 s2 hs2 h1 h2 h3 h4
  have h := List.all_eq_true.mp (List.all_eq_true.mp hall s1 hs1) s2 hs2
  simp [h1, h2, h3, h4] at h
  exact h

private lemma d4No0_sorted : ∀ s ∈ d4Specs.filter (fun s => s.1 != 0),
    s.1 < s.2.1 ∧ s.2.1 < s.2.2.1 ∧ s.2.2.1 < s.2.2.2.1 := by
  intro ⟨a, b_, c, d, g0, g1, g2⟩ hs
  have hm := d4Specs_meta a b_ c d g0 g1 g2 (List.mem_filter.mp hs).1
  exact ⟨hm.1, hm.2.1, hm.2.2.1⟩

private lemma d4No0_finset_uniq : ∀ x ∈ d4Specs.filter (fun s => s.1 != 0),
    ∀ y ∈ d4Specs.filter (fun s => s.1 != 0),
    ({x.1, x.2.1, x.2.2.1, x.2.2.2.1} : Finset (Fin 7)) = {y.1, y.2.1, y.2.2.1, y.2.2.2.1} → x = y := by
  intro x hx y hy hset
  have hxs := d4No0_sorted x hx
  have hys := d4No0_sorted y hy
  have hx1 : x.1 ∈ ({y.1, y.2.1, y.2.2.1, y.2.2.2.1} : Finset (Fin 7)) := by rw [← hset]; simp
  have hx2 : x.2.1 ∈ ({y.1, y.2.1, y.2.2.1, y.2.2.2.1} : Finset (Fin 7)) := by rw [← hset]; simp
  have hx3 : x.2.2.1 ∈ ({y.1, y.2.1, y.2.2.1, y.2.2.2.1} : Finset (Fin 7)) := by rw [← hset]; simp
  have hx4 : x.2.2.2.1 ∈ ({y.1, y.2.1, y.2.2.1, y.2.2.2.1} : Finset (Fin 7)) := by rw [← hset]; simp
  have hy1 : y.1 ∈ ({x.1, x.2.1, x.2.2.1, x.2.2.2.1} : Finset (Fin 7)) := by rw [hset]; simp
  have hy2 : y.2.1 ∈ ({x.1, x.2.1, x.2.2.1, x.2.2.2.1} : Finset (Fin 7)) := by rw [hset]; simp
  have hy3 : y.2.2.1 ∈ ({x.1, x.2.1, x.2.2.1, x.2.2.2.1} : Finset (Fin 7)) := by rw [hset]; simp
  have hy4 : y.2.2.2.1 ∈ ({x.1, x.2.1, x.2.2.1, x.2.2.2.1} : Finset (Fin 7)) := by rw [hset]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2 hx3 hx4 hy1 hy2 hy3 hy4
  have e1 : x.1 = y.1 := Fin.ext (by
    have := hxs.1; have := hxs.2.1; have := hxs.2.2
    have := hys.1; have := hys.2.1; have := hys.2.2
    rcases hx1 with h | h | h | h <;> rcases hy1 with h' | h' | h' | h' <;>
      simp [Fin.ext_iff] at h h' <;> omega)
  have e2 : x.2.1 = y.2.1 := Fin.ext (by
    have := hxs.1; have := hxs.2.1; have := hxs.2.2
    have := hys.1; have := hys.2.1; have := hys.2.2
    have he1 := congrArg Fin.val e1
    rcases hx2 with h | h | h | h <;> rcases hy2 with h' | h' | h' | h' <;>
      simp [Fin.ext_iff] at h h' <;> omega)
  have e3 : x.2.2.1 = y.2.2.1 := Fin.ext (by
    have := hxs.1; have := hxs.2.1; have := hxs.2.2
    have := hys.1; have := hys.2.1; have := hys.2.2
    have he1 := congrArg Fin.val e1; have he2 := congrArg Fin.val e2
    rcases hx3 with h | h | h | h <;> rcases hy3 with h' | h' | h' | h' <;>
      simp [Fin.ext_iff] at h h' <;> omega)
  have e4 : x.2.2.2.1 = y.2.2.2.1 := Fin.ext (by
    have := hxs.1; have := hxs.2.1; have := hxs.2.2
    have := hys.1; have := hys.2.1; have := hys.2.2
    have he1 := congrArg Fin.val e1; have he2 := congrArg Fin.val e2; have he3 := congrArg Fin.val e3
    rcases hx4 with h | h | h | h <;> rcases hy4 with h' | h' | h' | h' <;>
      simp [Fin.ext_iff] at h h' <;> omega)
  exact d4Specs_tuple_uniq x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1 e1 e2 e3 e4

open scoped Classical

lemma _root_.Paley7Inducibility.Tournament.total_cases {n : ℕ} (T : Tournament n)
    (i j : Fin n) (h : i ≠ j) :
    (T.adj i j = true ∧ T.adj j i = false) ∨ (T.adj i j = false ∧ T.adj j i = true) := by
  have htot := T.total i j h
  cases hij : T.adj i j <;> cases hji : T.adj j i <;> simp [hij, hji] at htot ⊢

private lemma flip_ne_adj {n : ℕ} (T : Tournament n) {u w : Fin n} (huw : u ≠ w)
    {i j : Fin 7} (hij : i ≠ j) (h : T.adj u w ≠ P7.adj i j) :
    T.adj w u ≠ P7.adj j i := by
  rcases T.total_cases u w huw with ⟨t1, t2⟩ | ⟨t1, t2⟩ <;>
    rcases P7.total_cases i j hij with ⟨p1, p2⟩ | ⟨p1, p2⟩
  · exact absurd (t1.trans p1.symm) h
  · rw [t2, p2]; decide
  · rw [t2, p2]; decide
  · exact absurd (t1.trans p1.symm) h

lemma card_filter_add_not {α : Type*} {s : Finset α} (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx; by_cases hp : p x; exact Or.inl ⟨hx, hp⟩; exact Or.inr ⟨hx, hp⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma mask4_bit_eq (b0 b1 b2 b3 : Bool) (k : Fin 4) :
    ((((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0)) >>> k.val &&& 1) != 0) =
    match k with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> fin_cases k <;> decide

private lemma mask4_ext (x y : Fin 16)
    (h0 : ((x.val &&& 1) != 0) = ((y.val &&& 1) != 0))
    (h1 : (((x.val >>> 1) &&& 1) != 0) = (((y.val >>> 1) &&& 1) != 0))
    (h2 : (((x.val >>> 2) &&& 1) != 0) = (((y.val >>> 2) &&& 1) != 0))
    (h3 : (((x.val >>> 3) &&& 1) != 0) = (((y.val >>> 3) &&& 1) != 0)) : x = y := by
  revert h0 h1 h2 h3; revert x y; decide

private lemma mask4_reconstruct (x : Fin 16) :
    (if ((x.val &&& 1) != 0) then 1 else 0) + (if (((x.val >>> 1) &&& 1) != 0) then 2 else 0) +
    (if (((x.val >>> 2) &&& 1) != 0) then 4 else 0) + (if (((x.val >>> 3) &&& 1) != 0) then 8 else 0) = x.val := by
  revert x; decide

/-- Number of `T₁₁` copies in `T` containing vertex `v`. -/
noncomputable def degT11 {n : ℕ} (T : Tournament n) (v : Fin n) : ℕ :=
  (((Finset.univ : Finset (Fin n)).erase v).powersetCard 4).filter
    (fun S => T.Induces T11 (insert v S)) |>.card

/-- Deleting vertex `v` from `T : Tournament (m + 1)` yields a tournament on `Fin m`. -/
def deleteVert {m : ℕ} (T : Tournament (m + 1)) (v : Fin (m + 1)) : Tournament m :=
  T.induced v.succAbove (Fin.succAbove_right_injective)

/-- Exact vertex-deletion identity: `countT11 T = countT11 (deleteVert T v) + degT11 T v`. -/
theorem countT11_eq_delete_add_deg {m : ℕ} (T : Tournament (m + 1)) (v : Fin (m + 1)) :
    countT11 T = countT11 (deleteVert T v) + degT11 T v := by
  let All := ((Finset.univ : Finset (Fin (m + 1))).powersetCard 5).filter (fun S => T.Induces T11 S)
  let HasV := All.filter (fun S => v ∈ S)
  let NoV := All.filter (fun S => v ∉ S)
  have hsplit : All.card = NoV.card + HasV.card := by
    have h := card_filter_add_not (s := All) (p := fun S => v ∈ S)
    dsimp only [HasV, NoV]; omega
  have hHasV : HasV.card = degT11 T v := by
    unfold degT11
    refine Finset.card_bij (fun S _ => S.erase v) ?_ ?_ ?_
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSA, hvS⟩
      rcases Finset.mem_filter.mp hSA with ⟨hS5, hSind⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.erase_subset_erase v (Finset.subset_univ S), ?_⟩, ?_⟩
      · rw [Finset.card_erase_of_mem hvS, (Finset.mem_powersetCard.mp hS5).2]
      · rw [Finset.insert_erase hvS]; exact hSind
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 := (Finset.mem_filter.mp hS₁).2
      have h2 := (Finset.mem_filter.mp hS₂).2
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hS4, hSind⟩
      rcases Finset.mem_powersetCard.mp hS4 with ⟨hSsub, hScard⟩
      have hvNot : v ∉ S := fun hv => (Finset.mem_erase.mp (hSsub hv)).1 rfl
      refine ⟨insert v S, ?_, Finset.erase_insert hvNot⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hSind⟩,
              Finset.mem_insert_self v S⟩
      rw [Finset.card_insert_of_notMem hvNot, hScard]
  have hNoV : NoV.card = countT11 (deleteVert T v) := by
    unfold countT11 Tournament.countCopy deleteVert
    let f : Fin m → Fin (m + 1) := v.succAbove
    have hf_inj : Function.Injective f := Fin.succAbove_right_injective
    refine Finset.card_bij (fun S _ => S.preimage f (hf_inj.injOn)) ?_ ?_ ?_
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSA, hvNot⟩
      rcases Finset.mem_filter.mp hSA with ⟨hS5, hSind⟩
      have himg : (S.preimage f (hf_inj.injOn)).image f = S := by
        ext x; simp only [Finset.mem_image, Finset.mem_preimage]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hx
          have hxv : x ≠ v := fun h => hvNot (h ▸ hx)
          rcases Fin.exists_succAbove_eq hxv with ⟨i, rfl⟩
          exact ⟨i, hx, rfl⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · have hc := Finset.card_image_of_injective (S.preimage f (hf_inj.injOn)) hf_inj
        rw [himg, (Finset.mem_powersetCard.mp hS5).2] at hc; exact hc.symm
      · rcases hSind with ⟨g, ⟨hg_inj, hg_adj⟩, hg_img⟩
        have hgne : ∀ k : Fin 5, g k ≠ v := fun k hk =>
          hvNot (hk ▸ hg_img ▸ Finset.mem_image_of_mem g (Finset.mem_univ k))
        have hex : ∀ k : Fin 5, ∃ i : Fin m, f i = g k := fun k => Fin.exists_succAbove_eq (hgne k)
        choose g' hg' using hex
        refine ⟨g', ⟨fun a b hab => hg_inj (by rw [← hg' a, ← hg' b, hab]), fun a b => ?_⟩, ?_⟩
        · change T11.adj a b = T.adj (f (g' a)) (f (g' b))
          rw [hg' a, hg' b, hg_adj a b]
        · ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_preimage]
          rw [← hg_img]; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨k, rfl⟩; exact ⟨k, (hg' k).symm⟩
          · rintro ⟨k, hk⟩; exact ⟨k, hf_inj (by rw [hg' k, hk])⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      have hv1 := (Finset.mem_filter.mp hS₁).2
      have hv2 := (Finset.mem_filter.mp hS₂).2
      ext x
      by_cases hxv : x = v
      · subst hxv; exact ⟨fun h => absurd h hv1, fun h => absurd h hv2⟩
      · rcases Fin.exists_succAbove_eq hxv with ⟨i, rfl⟩
        have hmem := Finset.ext_iff.mp heq i
        simpa only [Finset.mem_preimage] using hmem
    · intro S' hS'
      rcases Finset.mem_filter.mp hS' with ⟨hS'5, hS'ind⟩
      refine ⟨S'.image f, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩, ?_⟩
        · rw [Finset.card_image_of_injective _ hf_inj, (Finset.mem_powersetCard.mp hS'5).2]
        · rcases hS'ind with ⟨g', ⟨hg'_inj, hg'_adj⟩, hg'_img⟩
          refine ⟨f ∘ g', ⟨hf_inj.comp hg'_inj, fun a b => hg'_adj a b⟩, ?_⟩
          rw [Finset.image_comp, hg'_img]
        · intro hv; rcases Finset.mem_image.mp hv with ⟨i, _, hi⟩
          exact Fin.succAbove_ne v i hi
      · ext i; simp [hf_inj.eq_iff]
  show All.card = _
  rw [hsplit, hNoV, hHasV]

/-- Single-vertex reorientation `reorientVert T P i v`: flips ONLY the crossing arcs between
`v` and `u ∈ V_j` (`j ≠ i`), leaving all arcs to `V_i`, `B`, and all non-`v` pairs untouched! -/
def reorientVert {n : ℕ} (T : Tournament n) (P : PartitionStats T) (i : Fin 7) (v : Fin n) : Tournament n where
  adj a b :=
    if a = b then false
    else if a = v then
      match P.part b with
      | some j => if j ≠ i then P7.adj i j else T.adj a b
      | none => T.adj a b
    else if b = v then
      match P.part a with
      | some j => if j ≠ i then P7.adj j i else T.adj a b
      | none => T.adj a b
    else T.adj a b
  irrefl a := by simp
  total a b hab := by
    have hba : b ≠ a := Ne.symm hab
    simp only [hab, hba, ↓reduceIte]
    by_cases ha : a = v
    · subst ha
      simp only [↓reduceIte, hba]
      cases P.part b with
      | none => exact T.total a b hab
      | some j =>
          dsimp only
          split_ifs with hj
          · exact P7.total i j (Ne.symm hj)
          · exact T.total a b hab
    · by_cases hb : b = v
      · subst hb
        simp only [ha, ↓reduceIte]
        cases P.part a with
        | none => exact T.total a b hab
        | some j =>
            dsimp only
            split_ifs with hj
            · exact P7.total j i hj
            · exact T.total a b hab
      · simp only [ha, hb, ↓reduceIte]; exact T.total a b hab

/-- Single-vertex reorientation changes `countT11` solely by `degT11 T v - degT11 T' v`. -/
theorem countT11_reorientVert_sub {n : ℕ} (T : Tournament n) (P : PartitionStats T) (i : Fin 7) (v : Fin n) :
    (countT11 T : ℤ) - (countT11 (reorientVert T P i v) : ℤ) =
      (degT11 T v : ℤ) - (degT11 (reorientVert T P i v) v : ℤ) := by
  cases n with
  | zero => exact Fin.elim0 v
  | succ m =>
      have h1 := countT11_eq_delete_add_deg T v
      have h2 := countT11_eq_delete_add_deg (reorientVert T P i v) v
      have hdel : deleteVert (reorientVert T P i v) v = deleteVert T v := by
        unfold deleteVert Tournament.induced
        congr 1; funext a b
        have ha : v.succAbove a ≠ v := Fin.succAbove_ne v a
        have hb : v.succAbove b ≠ v := Fin.succAbove_ne v b
        by_cases hab : a = b
        · subst hab; simp [reorientVert, T.irrefl]
        · simp [reorientVert, Fin.succAbove_right_injective.ne hab, ha, hb]
      rw [hdel] at h2
      omega

/-- Permuting the 7 part labels of `P` via an automorphism `σ` of `P₇` (or anti-automorphism + converse). -/
def relabelPartition {n : ℕ} {T : Tournament n} (P : PartitionStats T) (σ : Equiv.Perm (Fin 7)) :
    PartitionStats T where
  part v := (P.part v).map σ

def conversePartition {n : ℕ} {T : Tournament n} (P : PartitionStats T) :
    PartitionStats T.converse where
  part v := (P.part v).map (fun j => -j)

/-- Good part out-neighbors and in-neighbors of vertex `v` inside `V_r \ {v}`. -/
def partOut {n : ℕ} (T : Tournament n) (P : PartitionStats T) (v : Fin n) (r : Fin 7) : Finset (Fin n) :=
  ((P.goodFiber r).erase v).filter (fun u => T.adj v u = true)

def partIn {n : ℕ} (T : Tournament n) (P : PartitionStats T) (v : Fin n) (r : Fin 7) : Finset (Fin n) :=
  ((P.goodFiber r).erase v).filter (fun u => T.adj u v = true)

lemma partOut_disjoint_partIn {n : ℕ} (T : Tournament n) (P : PartitionStats T) (v : Fin n) (r : Fin 7) :
    Disjoint (partOut T P v r) (partIn T P v r) := by
  rw [Finset.disjoint_left]; intro u h1 h2
  have hu1 := (Finset.mem_filter.mp h1).2
  have hu2 := (Finset.mem_filter.mp h2).2
  have hne : v ≠ u := Ne.symm (Finset.mem_erase.mp (Finset.mem_filter.mp h1).1).1
  rcases T.total_cases v u hne with ⟨_, hf⟩ | ⟨hf, _⟩
  · rw [hu2] at hf; cases hf
  · rw [hu1] at hf; cases hf

lemma partOut_union_partIn {n : ℕ} (T : Tournament n) (P : PartitionStats T) (v : Fin n) (r : Fin 7) :
    partOut T P v r ∪ partIn T P v r = (P.goodFiber r).erase v := by
  ext u; simp only [partOut, partIn, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro hu
    have hne : v ≠ u := Ne.symm (Finset.mem_erase.mp hu).1
    rcases T.total_cases v u hne with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl ⟨hu, h1⟩
    · exact Or.inr ⟨hu, h2⟩

/-- Real weight `w_r = |V_r| / n`, out-fraction `p_r = |partOut| / |V_r|`, and cross-arc fraction `x_r ∈ [0, 1]`. -/
noncomputable def wReal {n : ℕ} {T : Tournament n} (P : PartitionStats T) (r : Fin 7) : ℝ :=
  ((P.goodFiber r).card : ℝ) / (n : ℝ)

noncomputable def outFrac {n : ℕ} (T : Tournament n) (P : PartitionStats T) (v : Fin n) (r : Fin 7) : ℝ :=
  if (P.goodFiber r).card = 0 then 0
  else ((partOut T P v r).card : ℝ) / ((P.goodFiber r).card : ℝ)

noncomputable def crossFrac {n : ℕ} (T : Tournament n) (P : PartitionStats T) (v : Fin n) (r : Fin 7) : ℝ :=
  let m := (partOut T P v r).card
  let k := (partIn T P v r).card
  if m * k = 0 then 0
  else (((partOut T P v r ×ˢ partIn T P v r).filter fun pq => T.adj pq.1 pq.2 = true).card : ℝ) / ((m * k : ℕ) : ℝ)

lemma outFrac_mem_Icc {n : ℕ} (T : Tournament n) (P : PartitionStats T) (v : Fin n) (r : Fin 7) :
    0 ≤ outFrac T P v r ∧ outFrac T P v r ≤ 1 := by
  unfold outFrac; split_ifs with h0
  · exact ⟨le_refl 0, by norm_num⟩
  · have hpos : (0 : ℝ) < ((P.goodFiber r).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    have hle : (partOut T P v r).card ≤ (P.goodFiber r).card :=
      le_trans (Finset.card_filter_le _ _) (Finset.card_erase_le)
    exact ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hpos), (div_le_one hpos).mpr (by exact_mod_cast hle)⟩

lemma crossFrac_mem_Icc {n : ℕ} (T : Tournament n) (P : PartitionStats T) (v : Fin n) (r : Fin 7) :
    0 ≤ crossFrac T P v r ∧ crossFrac T P v r ≤ 1 := by
  unfold crossFrac; dsimp only; split_ifs with h0
  · exact ⟨le_refl 0, by norm_num⟩
  · have hpos : (0 : ℝ) < (((partOut T P v r).card * (partIn T P v r).card : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero h0
    have hle : ((partOut T P v r ×ˢ partIn T P v r).filter fun pq => T.adj pq.1 pq.2 = true).card ≤
        (partOut T P v r).card * (partIn T P v r).card := by
      calc _ ≤ (partOut T P v r ×ˢ partIn T P v r).card := Finset.card_filter_le _ _
        _ = _ := Finset.card_product _ _
    exact ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hpos), (div_le_one hpos).mpr (by exact_mod_cast hle)⟩

lemma card_partOut_eq {n : ℕ} (hn : 0 < n) (T : Tournament n) (P : PartitionStats T) (v : Fin n) (r : Fin 7) :
    ((partOut T P v r).card : ℝ) = (n : ℝ) * wReal P r * outFrac T P v r := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  unfold wReal outFrac; split_ifs with h0
  · have : (partOut T P v r).card = 0 := Nat.eq_zero_of_le_zero (by
      have := le_trans (Finset.card_filter_le ((P.goodFiber r).erase v) (fun u => T.adj v u = true)) Finset.card_erase_le
      unfold partOut; omega)
    simp [this, h0]
  · have hr0 : ((P.goodFiber r).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
    field_simp [hn0, hr0]

lemma card_partIn_le {n : ℕ} (hn : 0 < n) (T : Tournament n) (P : PartitionStats T) (v : Fin n) (r : Fin 7) :
    ((partIn T P v r).card : ℝ) ≤ (n : ℝ) * wReal P r * (1 - outFrac T P v r) := by
  have hsum : (partOut T P v r).card + (partIn T P v r).card ≤ (P.goodFiber r).card := by
    rw [← Finset.card_union_of_disjoint (partOut_disjoint_partIn T P v r), partOut_union_partIn]
    exact Finset.card_erase_le
  have h1 := card_partOut_eq hn T P v r
  have h2 : ((P.goodFiber r).card : ℝ) = (n : ℝ) * wReal P r := by
    unfold wReal; have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn); field_simp [hn0]
  have hsumR : ((partOut T P v r).card : ℝ) + ((partIn T P v r).card : ℝ) ≤ ((P.goodFiber r).card : ℝ) := by
    exact_mod_cast hsum
  linarith

lemma card_partIn_eq_of_not_mem {n : ℕ} (hn : 0 < n) (T : Tournament n) (P : PartitionStats T)
    (v : Fin n) (r : Fin 7) (hv : v ∉ P.goodFiber r) :
    ((partIn T P v r).card : ℝ) = (n : ℝ) * wReal P r * (1 - outFrac T P v r) := by
  have hsum : (partOut T P v r).card + (partIn T P v r).card = (P.goodFiber r).card := by
    rw [← Finset.card_union_of_disjoint (partOut_disjoint_partIn T P v r), partOut_union_partIn,
        Finset.erase_eq_of_notMem hv]
  have h1 := card_partOut_eq hn T P v r
  have h2 : ((P.goodFiber r).card : ℝ) = (n : ℝ) * wReal P r := by
    unfold wReal; have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn); field_simp [hn0]
  have hsumR : ((partOut T P v r).card : ℝ) + ((partIn T P v r).card : ℝ) = ((P.goodFiber r).card : ℝ) := by
    exact_mod_cast hsum
  linarith

/-- Exact discrete Jensen lemma for directed 3-cycles across `(E⁺, E⁻)`:
for any finite sets `A, B` and relation `R : A → B → Bool` with density `x = |{(a,b) : R a b}| / (|A|*|B|)`:
  `∑ b ∈ B, |{a ∈ A : R a b}| * |{a ∈ A : !R a b}| ≤ |A|^2 * |B| * x * (1 - x)`. -/
lemma discrete_jensen_c3 {α β : Type} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (R : α → β → Bool) :
    let d1 (b : β) : ℝ := ((A.filter fun a => R a b = true).card : ℝ)
    let d0 (b : β) : ℝ := ((A.filter fun a => R a b = false).card : ℝ)
    let E : ℝ := (((A ×ˢ B).filter fun p => R p.1 p.2 = true).card : ℝ)
    let x : ℝ := if A.card * B.card = 0 then 0 else E / ((A.card * B.card : ℕ) : ℝ)
    (∑ b ∈ B, d1 b * d0 b) ≤ (A.card : ℝ) ^ 2 * (B.card : ℝ) * x * (1 - x) := by
  intro d1 d0 E x
  by_cases h0 : A.card * B.card = 0
  · rcases Nat.mul_eq_zero.mp h0 with hA | hB
    · have hAe : A = ∅ := Finset.card_eq_zero.mp hA
      simp [d1, d0, hAe, hA]
    · have hBe : B = ∅ := Finset.card_eq_zero.mp hB
      simp [d1, d0, hBe, hB]
  · have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (left_ne_zero_of_mul h0)
    have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (right_ne_zero_of_mul h0)
    have hsum_d : ∀ b ∈ B, d1 b + d0 b = (A.card : ℝ) := by
      intro b _
      have hc := card_filter_add_not (s := A) (p := fun a => R a b = true)
      have hneg : A.filter (fun a => ¬ R a b = true) = A.filter (fun a => R a b = false) := by
        ext a; simp
      rw [hneg] at hc; dsimp only [d1, d0]; exact_mod_cast hc
    have hsum_d1 : (∑ b ∈ B, d1 b) = E := by
      have hcard : (∑ b ∈ B, (A.filter fun a => R a b = true).card) =
          ((A ×ˢ B).filter fun p => R p.1 p.2 = true).card := by
        simp only [Finset.card_filter, Finset.sum_product_right]
      dsimp only [d1, E]; exact_mod_cast hcard
    have hE_eq : E = (A.card : ℝ) * (B.card : ℝ) * x := by
      dsimp only [x]; rw [if_neg h0]; push_cast; field_simp [ne_of_gt hApos, ne_of_gt hBpos]
    have hsq : 0 ≤ ∑ b ∈ B, (d1 b - (A.card : ℝ) * x) ^ 2 := Finset.sum_nonneg fun b _ => sq_nonneg _
    have hexp : ∑ b ∈ B, d1 b * d0 b =
        (A.card : ℝ) * (∑ b ∈ B, d1 b) - ∑ b ∈ B, d1 b ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b hb => by
        have hd : d0 b = (A.card : ℝ) - d1 b := by linarith [hsum_d b hb]
        rw [hd]; ring
    have hexp2 : ∑ b ∈ B, (d1 b - (A.card : ℝ) * x) ^ 2 =
        (∑ b ∈ B, d1 b ^ 2) - 2 * ((A.card : ℝ) * x) * (∑ b ∈ B, d1 b) +
        (B.card : ℝ) * ((A.card : ℝ) * x) ^ 2 := by
      have h1 : ∀ b ∈ B, (d1 b - (A.card : ℝ) * x) ^ 2 =
          d1 b ^ 2 - 2 * ((A.card : ℝ) * x) * d1 b + ((A.card : ℝ) * x) ^ 2 := fun b _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul]
    rw [hsum_d1, hE_eq] at hexp hexp2
    nlinarith

/-- Elementary Type `4-0` integer inequality:
`C(m, 3)*k + C(m, 2)*C(k, 2) + m*C(k, 3) ≤ (1/6) * m * k * (m + k)^2` for all `m, k : ℕ`! -/
lemma type40_choose_le (m k : ℕ) :
    (Nat.choose m 3 * k + Nat.choose m 2 * Nat.choose k 2 + m * Nat.choose k 3 : ℝ) ≤
      (1 / 6 : ℝ) * (m : ℝ) * (k : ℝ) * ((m : ℝ) + (k : ℝ)) ^ 2 := by
  have hc2 : ∀ a : ℕ, (Nat.choose a 2 : ℝ) ≤ (a : ℝ) ^ 2 / 2 := by
    intro a
    have h := Nat.choose_two_right a
    have hle : a * (a - 1) ≤ a * a := Nat.mul_le_mul_left a (Nat.sub_le a 1)
    have h2 : 2 * Nat.choose a 2 ≤ a * a := by
      have : 2 * (a * (a - 1) / 2) ≤ a * (a - 1) := Nat.mul_div_le _ 2
      rw [h]; omega
    have h2R : 2 * (Nat.choose a 2 : ℝ) ≤ (a : ℝ) * (a : ℝ) := by exact_mod_cast h2
    nlinarith
  have hc3 : ∀ a : ℕ, (Nat.choose a 3 : ℝ) ≤ (a : ℝ) ^ 3 / 6 := by
    intro a
    have h := Nat.descFactorial_eq_factorial_mul_choose a 3
    have hle : a.descFactorial 3 ≤ a ^ 3 := Nat.descFactorial_le_pow a 3
    have h6 : 6 * Nat.choose a 3 ≤ a ^ 3 := by simpa [Nat.factorial] using h.symm.trans_le hle
    have h6R : 6 * (Nat.choose a 3 : ℝ) ≤ (a : ℝ) ^ 3 := by exact_mod_cast h6
    linarith
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith [hc3 m, hc3 k, hc2 m, hc2 k, mul_le_mul (hc2 m) (hc2 k) (Nat.cast_nonneg _) (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2 / 2)]

/-! ### Exact 5-Type Partition Bound for Good 4-Subsets Around Vertex `v` -/

/-- Set of 4-subsets `S ⊆ (V \ B) \ {v}` with NO bad crossing arcs inside `S`. -/
def good4Set {n : ℕ} (T : Tournament n) (P : PartitionStats T) (v : Fin n) : Finset (Finset (Fin n)) :=
  (((Finset.univ : Finset (Fin n)).erase v).powersetCard 4).filter fun S =>
    (∀ u ∈ S, (P.part u).isSome) ∧
    (∀ u ∈ S, ∀ w ∈ S, ∀ i j : Fin 7, P.part u = some i → P.part w = some j → i ≠ j → T.adj u w = P7.adj i j)

/-- Set of bad crossing neighbors of `v` relative to target part `i` (only inside `V \ (V_i ∪ B)`). -/
noncomputable def badNeighV {n : ℕ} (T : Tournament n) (P : PartitionStats T) (i : Fin 7) (v : Fin n) : Finset (Fin n) :=
  ((Finset.univ : Finset (Fin n)).erase v).filter fun u =>
    match P.part u with
    | some j => j ≠ i ∧ T.adj v u ≠ P7.adj i j
    | none => false

lemma card_badNeighV_zero_le {n : ℕ} (hn : 0 < n) (T : Tournament n) (P : PartitionStats T) (v : Fin n)
    {D : ℝ} (hwD : ∀ j : Fin 7, wReal P j ≤ 1 / 7 + D) :
    ((badNeighV T P 0 v).card : ℝ) ≤ (n : ℝ) * (1 / 7 + D) * bsSum (outFrac T P v) := by
  -- `badNeighV T P 0 v = partIn(1) ⊔ partIn(2) ⊔ partOut(3) ⊔ partIn(4) ⊔ partOut(5) ⊔ partOut(6)`!
  have hsub : badNeighV T P 0 v ⊆
      partIn T P v 1 ∪ partIn T P v 2 ∪ partOut T P v 3 ∪ partIn T P v 4 ∪ partOut T P v 5 ∪ partOut T P v 6 := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huE, hmatch⟩
    cases hp : P.part u with
    | none => rw [hp] at hmatch; simp at hmatch
    | some j =>
        rw [hp] at hmatch
        rcases hmatch with ⟨hj0, hne⟩
        have hmem_fib : u ∈ (P.goodFiber j).erase v :=
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp huE).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
        have hne_vu : v ≠ u := Ne.symm (Finset.mem_erase.mp huE).1
        fin_cases j
        · exact absurd rfl hj0
        · change T.adj v u ≠ P7.adj 0 1 at hne
          have h1 : P7.adj 0 1 = true := by decide
          rw [h1] at hne
          have hvu : T.adj v u = false := Bool.eq_false_iff.mpr hne
          have huv : T.adj u v = true := by
            rcases T.total_cases v u hne_vu with ⟨ht, _⟩ | ⟨_, ht⟩
            · rw [hvu] at ht; cases ht
            · exact ht
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem_fib, huv⟩)))))
        · change T.adj v u ≠ P7.adj 0 2 at hne
          have h1 : P7.adj 0 2 = true := by decide
          rw [h1] at hne
          have huv : T.adj u v = true := by
            rcases T.total_cases v u hne_vu with ⟨ht, _⟩ | ⟨_, ht⟩
            · exact absurd ht hne
            · exact ht
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem_fib, huv⟩)))))
        · change T.adj v u ≠ P7.adj 0 3 at hne
          have h1 : P7.adj 0 3 = false := by decide
          rw [h1] at hne
          have hvu : T.adj v u = true := Bool.eq_true_of_not_eq_false hne
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem_fib, hvu⟩))))
        · change T.adj v u ≠ P7.adj 0 4 at hne
          have h1 : P7.adj 0 4 = true := by decide
          rw [h1] at hne
          have huv : T.adj u v = true := by
            rcases T.total_cases v u hne_vu with ⟨ht, _⟩ | ⟨_, ht⟩
            · exact absurd ht hne
            · exact ht
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem_fib, huv⟩)))
        · change T.adj v u ≠ P7.adj 0 5 at hne
          have h1 : P7.adj 0 5 = false := by decide
          rw [h1] at hne
          have hvu : T.adj v u = true := Bool.eq_true_of_not_eq_false hne
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem_fib, hvu⟩))
        · change T.adj v u ≠ P7.adj 0 6 at hne
          have h1 : P7.adj 0 6 = false := by decide
          rw [h1] at hne
          have hvu : T.adj v u = true := Bool.eq_true_of_not_eq_false hne
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem_fib, hvu⟩)
  have hcard : (badNeighV T P 0 v).card ≤
      (partIn T P v 1).card + (partIn T P v 2).card + (partOut T P v 3).card +
      (partIn T P v 4).card + (partOut T P v 5).card + (partOut T P v 6).card := by
    calc (badNeighV T P 0 v).card
        ≤ (partIn T P v 1 ∪ partIn T P v 2 ∪ partOut T P v 3 ∪ partIn T P v 4 ∪ partOut T P v 5 ∪ partOut T P v 6).card :=
          Finset.card_le_card hsub
      _ ≤ _ := by
          have u1 := Finset.card_union_le (partIn T P v 1 ∪ partIn T P v 2 ∪ partOut T P v 3 ∪ partIn T P v 4 ∪ partOut T P v 5) (partOut T P v 6)
          have u2 := Finset.card_union_le (partIn T P v 1 ∪ partIn T P v 2 ∪ partOut T P v 3 ∪ partIn T P v 4) (partOut T P v 5)
          have u3 := Finset.card_union_le (partIn T P v 1 ∪ partIn T P v 2 ∪ partOut T P v 3) (partIn T P v 4)
          have u4 := Finset.card_union_le (partIn T P v 1 ∪ partIn T P v 2) (partOut T P v 3)
          have u5 := Finset.card_union_le (partIn T P v 1) (partIn T P v 2)
          omega
  have hcardR : ((badNeighV T P 0 v).card : ℝ) ≤
      ((partIn T P v 1).card : ℝ) + ((partIn T P v 2).card : ℝ) + ((partOut T P v 3).card : ℝ) +
      ((partIn T P v 4).card : ℝ) + ((partOut T P v 5).card : ℝ) + ((partOut T P v 6).card : ℝ) := by
    exact_mod_cast hcard
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hp1 := outFrac_mem_Icc T P v 1; have hp2 := outFrac_mem_Icc T P v 2; have hp3 := outFrac_mem_Icc T P v 3
  have hp4 := outFrac_mem_Icc T P v 4; have hp5 := outFrac_mem_Icc T P v 5; have hp6 := outFrac_mem_Icc T P v 6
  have hi1 := card_partIn_le hn T P v 1; have hi2 := card_partIn_le hn T P v 2; have ho3 := card_partOut_eq hn T P v 3
  have hi4 := card_partIn_le hn T P v 4; have ho5 := card_partOut_eq hn T P v 5; have ho6 := card_partOut_eq hn T P v 6
  unfold bsSum
  have hm1 : (n : ℝ) * wReal P 1 * (1 - outFrac T P v 1) ≤ (n : ℝ) * (1 / 7 + D) * (1 - outFrac T P v 1) := by
    have : 0 ≤ 1 - outFrac T P v 1 := by linarith [hp1.2]
    gcongr; exact hwD 1
  have hm2 : (n : ℝ) * wReal P 2 * (1 - outFrac T P v 2) ≤ (n : ℝ) * (1 / 7 + D) * (1 - outFrac T P v 2) := by
    have : 0 ≤ 1 - outFrac T P v 2 := by linarith [hp2.2]
    gcongr; exact hwD 2
  have hm3 : (n : ℝ) * wReal P 3 * outFrac T P v 3 ≤ (n : ℝ) * (1 / 7 + D) * outFrac T P v 3 := by
    have := hp3.1; gcongr; exact hwD 3
  have hm4 : (n : ℝ) * wReal P 4 * (1 - outFrac T P v 4) ≤ (n : ℝ) * (1 / 7 + D) * (1 - outFrac T P v 4) := by
    have : 0 ≤ 1 - outFrac T P v 4 := by linarith [hp4.2]
    gcongr; exact hwD 4
  have hm5 : (n : ℝ) * wReal P 5 * outFrac T P v 5 ≤ (n : ℝ) * (1 / 7 + D) * outFrac T P v 5 := by
    have := hp5.1; gcongr; exact hwD 5
  have hm6 : (n : ℝ) * wReal P 6 * outFrac T P v 6 ≤ (n : ℝ) * (1 / 7 + D) * outFrac T P v 6 := by
    have := hp6.1; gcongr; exact hwD 6
  linarith

/-- Key helper: if a 5-vertex subset `insert v S` induces `T₁₁`, and `f : Fin 5 ↪ Fin n` enumerates
`insert v S`, then `isT11Fn (T.induced f f.injective).adj = true`. -/
lemma induces_T11_iff_isT11Fn {n : ℕ} (T : Tournament n) (S : Finset (Fin n)) (f : Fin 5 → Fin n)
    (hf : Function.Injective f) (himg : Finset.univ.image f = S) :
    T.Induces T11 S ↔ isT11Fn (T.induced f hf).adj = true := by
  rw [isT11Fn_iff]
  unfold Tournament.Induces Tournament.IsIso Tournament.IsEmb
  constructor
  · rintro ⟨g, ⟨hg_inj, hg_adj⟩, hg_img⟩
    have hmem : ∀ a : Fin 5, g a ∈ Finset.univ.image f := fun a => by
      rw [himg, ← hg_img]; exact Finset.mem_image_of_mem g (Finset.mem_univ a)
    have hex : ∀ a : Fin 5, ∃ i : Fin 5, f i = g a := fun a => by
      rcases Finset.mem_image.mp (hmem a) with ⟨i, _, hi⟩; exact ⟨i, hi⟩
    choose φ hφ using hex
    have hφ_inj : Function.Injective φ := fun a b hab => hg_inj (by rw [← hφ a, ← hφ b, hab])
    refine ⟨Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hφ_inj), fun a b => ?_⟩
    change T11.adj a b = T.adj (f (φ a)) (f (φ b))
    rw [hφ a, hφ b, hg_adj a b]
  · rintro ⟨φ, hφ⟩
    refine ⟨f ∘ φ, ⟨hf.comp φ.injective, fun a b => hφ a b⟩, ?_⟩
    have hφ_img : Finset.univ.image φ = Finset.univ := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨φ.symm x, φ.apply_symm_apply x⟩
    rw [Finset.image_comp, hφ_img, himg]

set_option maxHeartbeats 1600000 in
/-- Exact 5-type upper bound on `good4Set` `T₁₁`-copies (separated into `1-1-1-1`, `4-0`, `2-1-1`, `3-1`;
with `2-2` identically `0`!). -/
lemma card_good4_T11_decomp {n : ℕ} (hn : 0 < n) (T : Tournament n) (P : PartitionStats T) (v : Fin n)
    (omitR0 : Bool) :
    let GoodT11 := (good4Set T P v).filter fun S =>
      T.Induces T11 (insert v S) ∧
      (if omitR0 then ¬ (∀ u ∈ S, P.part u = some 0) else true)
    let w := wReal P; let p := outFrac T P v; let x := crossFrac T P v
    -- Count of `good4Set` `T₁₁` copies that are NOT `1-1-1-1`:
    let Non1111 := GoodT11.filter fun S => ¬ (∀ u ∈ S, ∀ u' ∈ S, P.part u = P.part u' → u = u')
    24 * (Non1111.card : ℝ) ≤ (n : ℝ) ^ 4 * (
      (∑ r : Fin 7, if omitR0 ∧ r = 0 then 0 else 4 * w r ^ 4 * p r * (1 - p r)) +
      (t211ASpecs.map fun (r, a, b_, ba, bb) =>
        24 * w r ^ 2 * w a * w b_ * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * x r).sum +
      (t211BSpecs.map fun (r, a, b_, ba, bb) =>
        24 * w r ^ 2 * w a * w b_ * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * (1 - x r)).sum +
      (∑ r : Fin 7, ∑ r2 : Fin 7, if r2 = r then 0 else
        24 * w r ^ 3 * w r2 *
          (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) *
          (x r * (1 - x r)))) := by
  intro GoodT11 w p x Non1111
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hwr_eq : ∀ r : Fin 7, ((P.goodFiber r).card : ℝ) = (n : ℝ) * w r := fun r => by
    unfold w wReal; field_simp [ne_of_gt hn_pos]
  -- Partition `Non1111` into `G40` (max fiber size 4), `G31` (max fiber size 3), `G211` (one fiber of size 2, two of size 1).
  -- (Fiber shape `2-2` has ZERO elements by `T11_type22_impossible`!)
  let fib (S : Finset (Fin n)) (r : Fin 7) : Finset (Fin n) := S.filter (fun u => P.part u = some r)
  let G40 (r : Fin 7) := Non1111.filter (fun S => (fib S r).card = 4)
  let G31 (r r2 : Fin 7) := Non1111.filter (fun S => (fib S r).card = 3 ∧ (fib S r2).card = 1)
  let G211 (r a b_ : Fin 7) := Non1111.filter (fun S => (fib S r).card = 2 ∧ (fib S a).card = 1 ∧ (fib S b_).card = 1)
  -- Step 1: Every `S ∈ Non1111` belongs to one of `G40 r`, `G31 r r2` (`r ≠ r2`), or `G211 r a b_` (`r ≠ a, r ≠ b_, a < b_`)!
  have hcover : Non1111 ⊆
      (Finset.univ.biUnion G40) ∪
      (Finset.univ.biUnion fun r : Fin 7 => (Finset.univ.erase r).biUnion fun r2 => G31 r r2) ∪
      (Finset.univ.biUnion fun r : Fin 7 =>
        (Finset.univ.erase r).biUnion fun a =>
          ((Finset.univ.erase r).filter fun b_ => a < b_).biUnion fun b_ => G211 r a b_) := by
    intro S hS
    have hSgood := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
    have hSind := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2.1
    have hNot1111 := (Finset.mem_filter.mp hS).2
    rcases Finset.mem_filter.mp hSgood with ⟨hS4, hSsome, hSclean⟩
    rcases Finset.mem_powersetCard.mp hS4 with ⟨hSsub, hScard⟩
    have hvNot : v ∉ S := fun hv => (Finset.mem_erase.mp (hSsub hv)).1 rfl
    have hsum_fib : ∑ r : Fin 7, (fib S r).card = 4 := by
      have hdisj : ∀ r1 r2 : Fin 7, r1 ≠ r2 → Disjoint (fib S r1) (fib S r2) := by
        intro r1 r2 hne; rw [Finset.disjoint_left]; intro u h1 h2
        exact hne (Option.some.inj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
      rw [← Finset.card_biUnion (fun r1 _ r2 _ h => hdisj r1 r2 h)]
      have hunion : Finset.univ.biUnion (fib S) = S := by
        ext u; simp only [fib, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨_, hu, _⟩; exact hu
        · intro hu; cases h : P.part u with
          | none => have := hSsome u hu; rw [h] at this; simp at this
          | some r => exact ⟨r, hu, rfl⟩
      rw [hunion, hScard]
    -- Since `hNot1111`, some `r` has `(fib S r).card ≥ 2`!
    have hex2 : ∃ r : Fin 7, 2 ≤ (fib S r).card := by
      by_contra hall; push_neg at hall
      apply hNot1111; intro u hu u' hu' heq
      cases hp : P.part u with
      | none => have := hSsome u hu; rw [hp] at this; simp at this
      | some r =>
          have h1 : u ∈ fib S r := Finset.mem_filter.mpr ⟨hu, hp⟩
          have h2 : u' ∈ fib S r := Finset.mem_filter.mpr ⟨hu', heq.symm.trans hp⟩
          have hle1 : (fib S r).card ≤ 1 := by have := hall r; omega
          exact Finset.card_le_one.mp hle1 u h1 u' h2
    rcases hex2 with ⟨r, hr2⟩
    have hr_le4 : (fib S r).card ≤ 4 := by
      calc (fib S r).card ≤ S.card := Finset.card_filter_le _ _
        _ = 4 := hScard
    have hrem : ∑ s ∈ Finset.univ.erase r, (fib S s).card = 4 - (fib S r).card := by
      have := Finset.add_sum_erase Finset.univ (fun s => (fib S s).card) (Finset.mem_univ r)
      omega
    -- Case split on `(fib S r).card ∈ {2, 3, 4}`!
    by_cases hr4 : (fib S r).card = 4
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hS, hr4⟩⟩))
    · by_cases hr3 : (fib S r).card = 3
      · have hrem1 : ∑ s ∈ Finset.univ.erase r, (fib S s).card = 1 := by omega
        have hex1 : ∃ r2 ∈ Finset.univ.erase r, (fib S r2).card = 1 := by
          by_contra hall; push_neg at hall
          have h0 : ∀ s ∈ Finset.univ.erase r, (fib S s).card = 0 := by
            intro s hs
            have hle : (fib S s).card ≤ 1 := by
              have := Finset.single_le_sum (fun j _ => Nat.zero_le (fib S j).card) hs; omega
            have hne := hall s hs; omega
          rw [Finset.sum_eq_zero h0] at hrem1; omega
        rcases hex1 with ⟨r2, hr2m, hr2c⟩
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨r2, hr2m, Finset.mem_filter.mpr ⟨hS, hr3, hr2c⟩⟩⟩))
      · have hr2eq : (fib S r).card = 2 := by omega
        have hrem2 : ∑ s ∈ Finset.univ.erase r, (fib S s).card = 2 := by omega
        -- Cannot have another `s ≠ r` with `(fib S s).card = 2` (Type `2-2` is IMPOSSIBLE by `T11_type22_impossible`!!)!
        have hno22 : ∀ s ∈ Finset.univ.erase r, (fib S s).card ≤ 1 := by
          intro s hs
          by_contra hgt; push_neg at hgt
          have hs2 : (fib S s).card = 2 := by
            have := Finset.single_le_sum (fun j _ => Nat.zero_le (fib S j).card) hs; omega
          rcases Finset.card_eq_two.mp hr2eq with ⟨u0, u1, hu01, hfr⟩
          rcases Finset.card_eq_two.mp hs2 with ⟨w0, w1, hw01, hfs⟩
          have hsr : s ≠ r := (Finset.mem_erase.mp hs).1
          have hu0S : u0 ∈ S := (Finset.mem_filter.mp (show u0 ∈ S.filter _ from hfr.symm ▸ Finset.mem_insert_self _ _)).1
          have hu1S : u1 ∈ S := (Finset.mem_filter.mp (show u1 ∈ S.filter _ from hfr.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
          have hw0S : w0 ∈ S := (Finset.mem_filter.mp (show w0 ∈ S.filter _ from hfs.symm ▸ Finset.mem_insert_self _ _)).1
          have hw1S : w1 ∈ S := (Finset.mem_filter.mp (show w1 ∈ S.filter _ from hfs.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
          have hpu0 : P.part u0 = some r := (Finset.mem_filter.mp (show u0 ∈ S.filter _ from hfr.symm ▸ Finset.mem_insert_self _ _)).2
          have hpu1 : P.part u1 = some r := (Finset.mem_filter.mp (show u1 ∈ S.filter _ from hfr.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
          have hpw0 : P.part w0 = some s := (Finset.mem_filter.mp (show w0 ∈ S.filter _ from hfs.symm ▸ Finset.mem_insert_self _ _)).2
          have hpw1 : P.part w1 = some s := (Finset.mem_filter.mp (show w1 ∈ S.filter _ from hfs.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
          have hne_uw : ∀ u ∈ ({u0, u1} : Finset (Fin n)), ∀ w ∈ ({w0, w1} : Finset (Fin n)), u ≠ w := by
            intro u hu w hw heq; subst heq
            have h1 : P.part u = some r := by simp at hu; rcases hu with rfl | rfl <;> assumption
            have h2 : P.part u = some s := by simp at hw; rcases hw with rfl | rfl <;> assumption
            exact hsr (Option.some.inj (h2.symm.trans h1))
          have hne_v : u0 ≠ v ∧ u1 ≠ v ∧ w0 ≠ v ∧ w1 ≠ v :=
            ⟨fun h => hvNot (h ▸ hu0S), fun h => hvNot (h ▸ hu1S), fun h => hvNot (h ▸ hw0S), fun h => hvNot (h ▸ hw1S)⟩
          let f5 : Fin 5 → Fin n | 0 => u0 | 1 => u1 | 2 => w0 | 3 => w1 | 4 => v
          have hf5_inj : Function.Injective f5 := by
            intro a b hab
            fin_cases a <;> fin_cases b <;> simp [f5] at hab ⊢ <;>
              first | rfl | exact absurd hab hu01 | exact absurd hab.symm hu01 |
                      exact absurd hab hw01 | exact absurd hab.symm hw01 |
                      exact absurd hab (hne_uw u0 (by simp) w0 (by simp)) | exact absurd hab.symm (hne_uw u0 (by simp) w0 (by simp)) |
                      exact absurd hab (hne_uw u0 (by simp) w1 (by simp)) | exact absurd hab.symm (hne_uw u0 (by simp) w1 (by simp)) |
                      exact absurd hab (hne_uw u1 (by simp) w0 (by simp)) | exact absurd hab.symm (hne_uw u1 (by simp) w0 (by simp)) |
                      exact absurd hab (hne_uw u1 (by simp) w1 (by simp)) | exact absurd hab.symm (hne_uw u1 (by simp) w1 (by simp)) |
                      exact absurd hab hne_v.1 | exact absurd hab.symm hne_v.1 |
                      exact absurd hab hne_v.2.1 | exact absurd hab.symm hne_v.2.1 |
                      exact absurd hab hne_v.2.2.1 | exact absurd hab.symm hne_v.2.2.1 |
                      exact absurd hab hne_v.2.2.2 | exact absurd hab.symm hne_v.2.2.2
          have hf5_img : Finset.univ.image f5 = insert v S := by
            have hsub4 : ({u0, u1, w0, w1} : Finset (Fin n)) ⊆ S := by
              intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption
            have hcard4 : ({u0, u1, w0, w1} : Finset (Fin n)).card = 4 := by
              simp [hu01, hw01, hne_uw u0 (by simp) w0 (by simp), hne_uw u0 (by simp) w1 (by simp),
                    hne_uw u1 (by simp) w0 (by simp), hne_uw u1 (by simp) w1 (by simp)]
            have hS_eq : ({u0, u1, w0, w1} : Finset (Fin n)) = S := Finset.eq_of_subset_of_card_le hsub4 (by omega)
            rw [← hS_eq]; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨k, rfl⟩; fin_cases k <;> simp [f5]
            · rintro (rfl | rfl | rfl | rfl | rfl)
              · exact ⟨4, rfl⟩
              · exact ⟨0, rfl⟩
              · exact ⟨1, rfl⟩
              · exact ⟨2, rfl⟩
              · exact ⟨3, rfl⟩
          have ht11 := (induces_T11_iff_isT11Fn T (insert v S) f5 hf5_inj hf5_img).mp hSind
          have himp := T11_type22_impossible (P7.adj r s) (T.adj u0 u1) (T.adj w0 w1)
            (T.adj v u0) (T.adj v u1) (T.adj v w0) (T.adj v w1)
          dsimp only at himp
          have hfalse : isT11Fn (T.induced f5 hf5_inj).adj = false := by
            convert himp using 2
            have hnot : ∀ a b : Fin n, a ≠ b → T.adj b a = !(T.adj a b) := fun a b hab => by
              rcases T.total_cases a b hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
            have hpnot : P7.adj s r = !(P7.adj r s) := by
              rcases P7.total_cases r s (Ne.symm hsr) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
            funext a b
            fin_cases a <;> fin_cases b <;> simp only [Tournament.induced, f5, T.irrefl, beq_self_eq_true, ↓reduceIte,
              Fin.reduceBEq, Bool.false_eq_true]
            all_goals first
              | rfl
              | exact hnot _ _ hu01
              | exact hnot _ _ hw01
              | exact hnot _ _ (Ne.symm hne_v.1)
              | exact hnot _ _ (Ne.symm hne_v.2.1)
              | exact hnot _ _ (Ne.symm hne_v.2.2.1)
              | exact hnot _ _ (Ne.symm hne_v.2.2.2)
              | exact hSclean u0 hu0S w0 hw0S r s hpu0 hpw0 (Ne.symm hsr)
              | exact hSclean u0 hu0S w1 hw1S r s hpu0 hpw1 (Ne.symm hsr)
              | exact hSclean u1 hu1S w0 hw0S r s hpu1 hpw0 (Ne.symm hsr)
              | exact hSclean u1 hu1S w1 hw1S r s hpu1 hpw1 (Ne.symm hsr)
              | exact (hSclean w0 hw0S u0 hu0S s r hpw0 hpu0 hsr).trans hpnot
              | exact (hSclean w0 hw0S u1 hu1S s r hpw0 hpu1 hsr).trans hpnot
              | exact (hSclean w1 hw1S u0 hu0S s r hpw1 hpu0 hsr).trans hpnot
              | exact (hSclean w1 hw1S u1 hu1S s r hpw1 hpu1 hsr).trans hpnot
          rw [hfalse] at ht11
          cases ht11
        -- Therefore there exist two distinct `a < b_` in `univ.erase r` with `(fib S a).card = 1` and `(fib S b_).card = 1`!
        let Ones := (Finset.univ.erase r).filter fun s => (fib S s).card = 1
        have hOnes_card : Ones.card = 2 := by
          have hsum_o : ∑ s ∈ Finset.univ.erase r, (fib S s).card = Ones.card := by
            have h1 : ∀ s ∈ Finset.univ.erase r, (fib S s).card = if s ∈ Ones then 1 else 0 := by
              intro s hs; have hle := hno22 s hs
              simp only [Ones, Finset.mem_filter, hs, true_and]; split_ifs with h <;> omega
            rw [Finset.sum_congr rfl h1, Finset.sum_boole]
            simp only [Nat.cast_id]; congr 1; ext s; simp [Ones]
          omega
        rcases Finset.card_eq_two.mp hOnes_card with ⟨x1, x2, hx12, hOx⟩
        have hx1m := Finset.mem_filter.mp (hOx.symm ▸ Finset.mem_insert_self _ _)
        have hx2m := Finset.mem_filter.mp (hOx.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, ?_⟩)
        by_cases hlt : x1 < x2
        · exact Finset.mem_biUnion.mpr ⟨x1, hx1m.1, Finset.mem_biUnion.mpr
            ⟨x2, Finset.mem_filter.mpr ⟨hx2m.1, hlt⟩, Finset.mem_filter.mpr ⟨hS, hr2eq, hx1m.2, hx2m.2⟩⟩⟩
        · have hgt : x2 < x1 := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hx12)
          exact Finset.mem_biUnion.mpr ⟨x2, hx2m.1, Finset.mem_biUnion.mpr
            ⟨x1, Finset.mem_filter.mpr ⟨hx1m.1, hgt⟩, Finset.mem_filter.mpr ⟨hS, hr2eq, hx2m.2, hx1m.2⟩⟩⟩
  -- Step 2: Bound each of the three families `G40`, `G31`, `G211`!
  -- 2a. `G40 r`: `24 * |G40 r| ≤ 4 * |V_r|^4 * p_r * (1 - p_r)` (and `0` if `omitR0 ∧ r = 0`)!
  have hG40_le : ∀ r : Fin 7,
      24 * ((G40 r).card : ℝ) ≤ (n : ℝ) ^ 4 * (if omitR0 ∧ r = 0 then 0 else 4 * w r ^ 4 * p r * (1 - p r)) := by
    intro r
    by_cases homit : omitR0 = true ∧ r = 0
    · rw [if_pos homit, mul_zero]
      have hemp : G40 r = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro S hS
        have h4 := (Finset.mem_filter.mp hS).2
        have hGoodT11 := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
        have hnot0 := (Finset.mem_filter.mp hGoodT11).2.2
        simp only [homit.1, ↓reduceIte] at hnot0
        have hScard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hGoodT11).1).1).2
        have hfeq : fib S 0 = S := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [← homit.2, h4, hScard])
        exact hnot0 fun u hu => (Finset.mem_filter.mp (show u ∈ S.filter _ from hfeq.symm ▸ hu)).2
      simp [hemp]
    · rw [if_neg homit]
      -- Every `S ∈ G40 r` is a 4-subset of `partOut r ∪ partIn r` that meets BOTH `partOut r` and `partIn r` (by `T11_not_source_or_sink`)!
      let Ep := partOut T P v r; let Em := partIn T P v r
      have hsub : G40 r ⊆
          (((Ep.powersetCard 3) ×ˢ (Em.powersetCard 1)).image (fun pq => pq.1 ∪ pq.2)) ∪
          (((Ep.powersetCard 2) ×ˢ (Em.powersetCard 2)).image (fun pq => pq.1 ∪ pq.2)) ∪
          (((Ep.powersetCard 1) ×ˢ (Em.powersetCard 3)).image (fun pq => pq.1 ∪ pq.2)) := by
        intro S hS
        have h4 := (Finset.mem_filter.mp hS).2
        have hGoodT11 := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
        have hSind := (Finset.mem_filter.mp hGoodT11).2.1
        have hS4 := (Finset.mem_filter.mp (Finset.mem_filter.mp hGoodT11).1).1
        rcases Finset.mem_powersetCard.mp hS4 with ⟨hSsub, hScard⟩
        have hfeq : fib S r = S := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
        have hSin_fib : S ⊆ (P.goodFiber r).erase v := fun u hu =>
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hSsub hu)).1,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (show u ∈ S.filter _ from hfeq.symm ▸ hu)).2⟩⟩
        have hdisj : Disjoint (S ∩ Ep) (S ∩ Em) :=
          Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (partOut_disjoint_partIn T P v r)
        have hunion : (S ∩ Ep) ∪ (S ∩ Em) = S := by
          rw [← Finset.inter_union_distrib_left, partOut_union_partIn]
          exact Finset.inter_eq_left.mpr hSin_fib
        have hsumc : (S ∩ Ep).card + (S ∩ Em).card = 4 := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion, hScard]
        -- By `T11_not_source_or_sink`, BOTH `S ∩ Ep` and `S ∩ Em` are nonempty!
        have hpos : 0 < (S ∩ Ep).card ∧ 0 < (S ∩ Em).card := by
          rcases hSind with ⟨f, ⟨hf_inj, hf_adj⟩, hf_img⟩
          have hv_mem : v ∈ Finset.univ.image f := hf_img.symm ▸ Finset.mem_insert_self v S
          rcases Finset.mem_image.mp hv_mem with ⟨kv, _, hkv⟩
          have hT11 : ∀ a : Fin 5, (∃ b : Fin 5, b ≠ a ∧ T11.adj a b = true) ∧ (∃ b : Fin 5, b ≠ a ∧ T11.adj b a = true) := by decide
          rcases hT11 kv with ⟨⟨b1, hb1ne, hb1⟩, ⟨b2, hb2ne, hb2⟩⟩
          have hb1S : f b1 ∈ S := by
            have hm : f b1 ∈ insert v S := hf_img ▸ Finset.mem_image_of_mem f (Finset.mem_univ b1)
            rcases Finset.mem_insert.mp hm with h | h
            · exact absurd (hf_inj (h.trans hkv.symm)) hb1ne
            · exact h
          have hb2S : f b2 ∈ S := by
            have hm : f b2 ∈ insert v S := hf_img ▸ Finset.mem_image_of_mem f (Finset.mem_univ b2)
            rcases Finset.mem_insert.mp hm with h | h
            · exact absurd (hf_inj (h.trans hkv.symm)) hb2ne
            · exact h
          have hadj1 : T.adj v (f b1) = true := by rw [← hkv, ← hf_adj kv b1, hb1]
          have hadj2 : T.adj (f b2) v = true := by rw [← hkv, ← hf_adj b2 kv, hb2]
          exact ⟨Finset.card_pos.mpr ⟨f b1, Finset.mem_inter.mpr ⟨hb1S, Finset.mem_filter.mpr ⟨hSin_fib hb1S, hadj1⟩⟩⟩,
                 Finset.card_pos.mpr ⟨f b2, Finset.mem_inter.mpr ⟨hb2S, Finset.mem_filter.mpr ⟨hSin_fib hb2S, hadj2⟩⟩⟩⟩
        have hcases : ((S ∩ Ep).card = 3 ∧ (S ∩ Em).card = 1) ∨
                      ((S ∩ Ep).card = 2 ∧ (S ∩ Em).card = 2) ∨
                      ((S ∩ Ep).card = 1 ∧ (S ∩ Em).card = 3) := by omega
        rcases hcases with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨(S ∩ Ep, S ∩ Em), Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, c1⟩,
              Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, c2⟩⟩, hunion⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨(S ∩ Ep, S ∩ Em), Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, c1⟩,
              Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, c2⟩⟩, hunion⟩))
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨(S ∩ Ep, S ∩ Em), Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, c1⟩,
              Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, c2⟩⟩, hunion⟩)
      have hcard : (G40 r).card ≤ Nat.choose Ep.card 3 * Em.card + Nat.choose Ep.card 2 * Nat.choose Em.card 2 +
          Ep.card * Nat.choose Em.card 3 := by
        calc (G40 r).card
            ≤ _ := Finset.card_le_card hsub
          _ ≤ (((Ep.powersetCard 3) ×ˢ (Em.powersetCard 1)).image (fun pq => pq.1 ∪ pq.2)).card +
              (((Ep.powersetCard 2) ×ˢ (Em.powersetCard 2)).image (fun pq => pq.1 ∪ pq.2)).card +
              (((Ep.powersetCard 1) ×ˢ (Em.powersetCard 3)).image (fun pq => pq.1 ∪ pq.2)).card := by
                have u1 := Finset.card_union_le (((Ep.powersetCard 3) ×ˢ (Em.powersetCard 1)).image (fun pq => pq.1 ∪ pq.2) ∪
                  ((Ep.powersetCard 2) ×ˢ (Em.powersetCard 2)).image (fun pq => pq.1 ∪ pq.2))
                  (((Ep.powersetCard 1) ×ˢ (Em.powersetCard 3)).image (fun pq => pq.1 ∪ pq.2))
                have u2 := Finset.card_union_le (((Ep.powersetCard 3) ×ˢ (Em.powersetCard 1)).image (fun pq => pq.1 ∪ pq.2))
                  (((Ep.powersetCard 2) ×ˢ (Em.powersetCard 2)).image (fun pq => pq.1 ∪ pq.2))
                omega
          _ ≤ ((Ep.powersetCard 3) ×ˢ (Em.powersetCard 1)).card +
              ((Ep.powersetCard 2) ×ˢ (Em.powersetCard 2)).card +
              ((Ep.powersetCard 1) ×ˢ (Em.powersetCard 3)).card := by
                have i1 := Finset.card_image_le (s := (Ep.powersetCard 3) ×ˢ (Em.powersetCard 1)) (f := fun pq => pq.1 ∪ pq.2)
                have i2 := Finset.card_image_le (s := (Ep.powersetCard 2) ×ˢ (Em.powersetCard 2)) (f := fun pq => pq.1 ∪ pq.2)
                have i3 := Finset.card_image_le (s := (Ep.powersetCard 1) ×ˢ (Em.powersetCard 3)) (f := fun pq => pq.1 ∪ pq.2)
                omega
          _ = _ := by simp [Finset.card_product, Finset.card_powersetCard, Nat.choose_one_right]
      have hcardR : ((G40 r).card : ℝ) ≤ (1 / 6 : ℝ) * (Ep.card : ℝ) * (Em.card : ℝ) * ((Ep.card : ℝ) + (Em.card : ℝ)) ^ 2 :=
        le_trans (by exact_mod_cast hcard) (type40_choose_le Ep.card Em.card)
      have hEp := card_partOut_eq hn T P v r
      have hEm := card_partIn_le hn T P v r
      have hsum_le : (Ep.card : ℝ) + (Em.card : ℝ) ≤ (n : ℝ) * w r := by linarith
      have hsum_sq : ((Ep.card : ℝ) + (Em.card : ℝ)) ^ 2 ≤ ((n : ℝ) * w r) ^ 2 :=
        pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hsum_le 2
      have hmul : (Ep.card : ℝ) * (Em.card : ℝ) ≤ ((n : ℝ) * w r * p r) * ((n : ℝ) * w r * (1 - p r)) :=
        mul_le_mul (le_of_eq hEp) hEm (Nat.cast_nonneg _)
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) (outFrac_mem_Icc T P v r).1)
      have hmul2 : (Ep.card : ℝ) * (Em.card : ℝ) * ((Ep.card : ℝ) + (Em.card : ℝ)) ^ 2 ≤
          ((n : ℝ) * w r * p r) * ((n : ℝ) * w r * (1 - p r)) * ((n : ℝ) * w r) ^ 2 :=
        mul_le_mul hmul hsum_sq (sq_nonneg _) (by
          have hp := outFrac_mem_Icc T P v r; have hw : 0 ≤ w r := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hw) hp.1)
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hw) (by linarith [hp.2])))
      linarith [show ((n : ℝ) * w r * p r) * ((n : ℝ) * w r * (1 - p r)) * ((n : ℝ) * w r) ^ 2 =
        (n : ℝ) ^ 4 * (w r ^ 4 * p r * (1 - p r)) by ring]
  -- 2b. `G31 r r2` (`r2 ≠ r`): bounded by `T11_type31_structure` + `discrete_jensen_c3`!
  have hG31_le : ∀ r r2 : Fin 7, r2 ≠ r →
      24 * ((G31 r r2).card : ℝ) ≤ (n : ℝ) ^ 4 *
        (24 * w r ^ 3 * w r2 *
          (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) *
          (x r * (1 - x r))) := by
    intro r r2 hne
    let Ep := partOut T P v r; let Em := partIn T P v r
    -- Helper: map any `S ∈ G31 r r2` injectively to `(u1, u2, u3, z)` matching `T11_type31_structure`!
    by_cases hadj : P7.adj r r2 = true
    · -- `dir = true` (`u_i → z`): `z ∈ partIn r2`, `u3 ∈ Em`, `u1 ∈ N^-(u3) ∩ Ep`, `u2 ∈ N^+(u3) ∩ Ep`!
      simp only [hadj, ↓reduceIte]
      let Triples := Em.biUnion fun u3 =>
        (((Ep.filter fun u => T.adj u u3 = true) ×ˢ (Ep.filter fun u => T.adj u3 u = true)) ×ˢ
          partIn T P v r2).image fun p4 => ({p4.1.1, p4.1.2, u3, p4.2} : Finset (Fin n))
      have hsub : G31 r r2 ⊆ Triples := by
        intro S hS
        rcases Finset.mem_filter.mp hS with ⟨hSN, h3, h1⟩
        have hGoodT11 := (Finset.mem_filter.mp hSN).1
        have hSind := (Finset.mem_filter.mp hGoodT11).2.1
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp hGoodT11).1 with ⟨hS4, _, hSclean⟩
        rcases Finset.mem_powersetCard.mp hS4 with ⟨hSsub, hScard⟩
        have hvNot : v ∉ S := fun hv => (Finset.mem_erase.mp (hSsub hv)).1 rfl
        rcases Finset.card_eq_three.mp h3 with ⟨a0, a1, a2, ha01, ha02, ha12, hfr⟩
        rcases Finset.card_eq_one.mp h1 with ⟨z, hfz⟩
        have hm0 := Finset.mem_filter.mp (hfr.symm ▸ Finset.mem_insert_self _ _)
        have hm1 := Finset.mem_filter.mp (hfr.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        have hm2 := Finset.mem_filter.mp (hfr.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        have hmz := Finset.mem_filter.mp (hfz.symm ▸ Finset.mem_singleton_self _)
        have hne_z : a0 ≠ z ∧ a1 ≠ z ∧ a2 ≠ z :=
          ⟨fun h => hne (Option.some.inj (hmz.2.symm.trans (h ▸ hm0.2))),
           fun h => hne (Option.some.inj (hmz.2.symm.trans (h ▸ hm1.2))),
           fun h => hne (Option.some.inj (hmz.2.symm.trans (h ▸ hm2.2)))⟩
        have hne_v : a0 ≠ v ∧ a1 ≠ v ∧ a2 ≠ v ∧ z ≠ v :=
          ⟨fun h => hvNot (h ▸ hm0.1), fun h => hvNot (h ▸ hm1.1), fun h => hvNot (h ▸ hm2.1), fun h => hvNot (h ▸ hmz.1)⟩
        let f5 : Fin 5 → Fin n | 0 => a0 | 1 => a1 | 2 => a2 | 3 => z | 4 => v
        have hf5_inj : Function.Injective f5 := by
          intro a b hab; fin_cases a <;> fin_cases b <;> simp [f5] at hab ⊢ <;>
            first | rfl | exact absurd hab ha01 | exact absurd hab.symm ha01 |
                    exact absurd hab ha02 | exact absurd hab.symm ha02 |
                    exact absurd hab ha12 | exact absurd hab.symm ha12 |
                    exact absurd hab hne_z.1 | exact absurd hab.symm hne_z.1 |
                    exact absurd hab hne_z.2.1 | exact absurd hab.symm hne_z.2.1 |
                    exact absurd hab hne_z.2.2 | exact absurd hab.symm hne_z.2.2 |
                    exact absurd hab hne_v.1 | exact absurd hab.symm hne_v.1 |
                    exact absurd hab hne_v.2.1 | exact absurd hab.symm hne_v.2.1 |
                    exact absurd hab hne_v.2.2.1 | exact absurd hab.symm hne_v.2.2.1 |
                    exact absurd hab hne_v.2.2.2 | exact absurd hab.symm hne_v.2.2.2
        have hS_eq : ({a0, a1, a2, z} : Finset (Fin n)) = S := by
          apply Finset.eq_of_subset_of_card_le
          · intro u hu; simp at hu
            rcases hu with rfl | rfl | rfl | rfl
            · exact hm0.1
            · exact hm1.1
            · exact hm2.1
            · exact hmz.1
          · rw [hScard]; simp [ha01, ha02, ha12, hne_z.1, hne_z.2.1, hne_z.2.2]
        have hf5_img : Finset.univ.image f5 = insert v S := by
          rw [← hS_eq]; ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨k, rfl⟩; fin_cases k <;> simp [f5]
          · rintro (rfl | rfl | rfl | rfl | rfl)
            · exact ⟨4, rfl⟩
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
            · exact ⟨3, rfl⟩
        have ht11 := (induces_T11_iff_isT11Fn T (insert v S) f5 hf5_inj hf5_img).mp hSind
        have hnot : ∀ a b : Fin n, a ≠ b → T.adj b a = !(T.adj a b) := fun a b hab => by
          rcases T.total_cases a b hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
        have hadj_eq : (T.induced f5 hf5_inj).adj =
            fun a b =>
              if a == b then false
              else match a, b with
              | 0, 1 => T.adj a0 a1 | 1, 0 => !(T.adj a0 a1)
              | 0, 2 => T.adj a0 a2 | 2, 0 => !(T.adj a0 a2)
              | 1, 2 => T.adj a1 a2 | 2, 1 => !(T.adj a1 a2)
              | 0, 3 | 1, 3 | 2, 3 => true
              | 3, 0 | 3, 1 | 3, 2 => false
              | 4, 0 => T.adj v a0 | 0, 4 => !(T.adj v a0)
              | 4, 1 => T.adj v a1 | 1, 4 => !(T.adj v a1)
              | 4, 2 => T.adj v a2 | 2, 4 => !(T.adj v a2)
              | 4, 3 => T.adj v z | 3, 4 => !(T.adj v z)
              | _, _ => false := by
          have hpnot : P7.adj r2 r = false := by
            rcases P7.total_cases r r2 (Ne.symm hne) with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact h2
            · rw [hadj] at h1; cases h1
          funext a b
          fin_cases a <;> fin_cases b <;> simp only [Tournament.induced, f5, T.irrefl, beq_self_eq_true, ↓reduceIte,
            Fin.reduceBEq, Bool.false_eq_true]
          all_goals first
            | rfl | exact hnot _ _ ha01 | exact hnot _ _ ha02 | exact hnot _ _ ha12
            | exact hnot _ _ (Ne.symm hne_v.1) | exact hnot _ _ (Ne.symm hne_v.2.1)
            | exact hnot _ _ (Ne.symm hne_v.2.2.1) | exact hnot _ _ (Ne.symm hne_v.2.2.2)
            | exact (hSclean a0 hm0.1 z hmz.1 r r2 hm0.2 hmz.2 (Ne.symm hne)).trans hadj
            | exact (hSclean a1 hm1.1 z hmz.1 r r2 hm1.2 hmz.2 (Ne.symm hne)).trans hadj
            | exact (hSclean a2 hm2.1 z hmz.1 r r2 hm2.2 hmz.2 (Ne.symm hne)).trans hadj
            | exact (hSclean z hmz.1 a0 hm0.1 r2 r hmz.2 hm0.2 hne).trans hpnot
            | exact (hSclean z hmz.1 a1 hm1.1 r2 r hmz.2 hm1.2 hne).trans hpnot
            | exact (hSclean z hmz.1 a2 hm2.1 r2 r hmz.2 hm2.2 hne).trans hpnot
        rw [hadj_eq] at ht11
        rcases T11_type31_structure true (T.adj a0 a1) (T.adj a0 a2) (T.adj a1 a2)
          (T.adj v a0) (T.adj v a1) (T.adj v a2) (T.adj v z) ht11 with ⟨hc3, hvz, hcnt⟩
        have hz_in : z ∈ partIn T P v r2 := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne_v.2.2.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmz.2⟩⟩, ?_⟩
          rw [hnot v z (Ne.symm hne_v.2.2.2), hvz]; rfl
        have hmk : ∀ u, u ∈ S → P.part u = some r → (T.adj v u = true → u ∈ Ep) ∧ (T.adj v u = false → u ∈ Em) := by
          intro u huS hpu
          have hne_u : u ≠ v := fun h => hvNot (h ▸ huS)
          have hmem : u ∈ (P.goodFiber r).erase v := Finset.mem_erase.mpr ⟨hne_u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpu⟩⟩
          exact ⟨fun ht => Finset.mem_filter.mpr ⟨hmem, ht⟩,
                 fun hf => Finset.mem_filter.mpr ⟨hmem, by rw [hnot v u (Ne.symm hne_u), hf]; rfl⟩⟩
        -- Exactly 1 of `{a0, a1, a2}` is in `Em` and the other 2 are in `Ep`, forming a directed 3-cycle!
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc3
        cases h0 : T.adj v a0 <;> cases h1' : T.adj v a1 <;> cases h2' : T.adj v a2 <;>
          simp only [h0, h1', h2', Bool.false_eq_true, ↓reduceIte] at hcnt <;> try omega
        · -- `a0 ∈ Em`, `a1, a2 ∈ Ep`
          refine Finset.mem_biUnion.mpr ⟨a0, (hmk a0 hm0.1 hm0.2).2 h0, Finset.mem_image.mpr ?_⟩
          cases he01 : T.adj a0 a1
          · have ha10 : T.adj a1 a0 = true := by rw [hnot a0 a1 ha01, he01]; rfl
            have ha02' : T.adj a0 a2 = true := by
              cases h' : T.adj a0 a2
              · exact absurd (he01.trans h'.symm) hc3.2
              · rfl
            refine ⟨((a1, a2), z), Finset.mem_product.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨(hmk a1 hm1.1 hm1.2).1 h1', ha10⟩,
               Finset.mem_filter.mpr ⟨(hmk a2 hm2.1 hm2.2).1 h2', ha02'⟩⟩, hz_in⟩, ?_⟩
            rw [← hS_eq]; ext u; simp [or_comm, or_left_comm, or_assoc]
          · have ha20 : T.adj a2 a0 = true := by
              have : T.adj a0 a2 = false := by
                cases h' : T.adj a0 a2
                · rfl
                · exact absurd (he01.trans h'.symm) hc3.2
              rw [hnot a0 a2 ha02, this]; rfl
            refine ⟨((a2, a1), z), Finset.mem_product.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨(hmk a2 hm2.1 hm2.2).1 h2', ha20⟩,
               Finset.mem_filter.mpr ⟨(hmk a1 hm1.1 hm1.2).1 h1', he01⟩⟩, hz_in⟩, ?_⟩
            rw [← hS_eq]; ext u; simp [or_comm, or_left_comm, or_assoc]
        · -- `a1 ∈ Em`, `a0, a2 ∈ Ep`
          refine Finset.mem_biUnion.mpr ⟨a1, (hmk a1 hm1.1 hm1.2).2 h1', Finset.mem_image.mpr ?_⟩
          cases he01 : T.adj a0 a1
          · have ha10 : T.adj a1 a0 = true := by rw [hnot a0 a1 ha01, he01]; rfl
            have ha21 : T.adj a2 a1 = true := by
              have : T.adj a1 a2 = false := by rw [← hc3.1, he01]
              rw [hnot a1 a2 ha12, this]; rfl
            refine ⟨((a2, a0), z), Finset.mem_product.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨(hmk a2 hm2.1 hm2.2).1 h2', ha21⟩,
               Finset.mem_filter.mpr ⟨(hmk a0 hm0.1 hm0.2).1 h0, ha10⟩⟩, hz_in⟩, ?_⟩
            rw [← hS_eq]; ext u; simp [or_comm, or_left_comm, or_assoc]
          · have ha12' : T.adj a1 a2 = true := by rw [← hc3.1, he01]
            refine ⟨((a0, a2), z), Finset.mem_product.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨(hmk a0 hm0.1 hm0.2).1 h0, he01⟩,
               Finset.mem_filter.mpr ⟨(hmk a2 hm2.1 hm2.2).1 h2', ha12'⟩⟩, hz_in⟩, ?_⟩
            rw [← hS_eq]; ext u; simp [or_comm, or_left_comm, or_assoc]
        · -- `a2 ∈ Em`, `a0, a1 ∈ Ep`
          refine Finset.mem_biUnion.mpr ⟨a2, (hmk a2 hm2.1 hm2.2).2 h2', Finset.mem_image.mpr ?_⟩
          cases he02 : T.adj a0 a2
          · have ha20 : T.adj a2 a0 = true := by rw [hnot a0 a2 ha02, he02]; rfl
            have ha12' : T.adj a1 a2 = true := by
              have : T.adj a0 a1 = true := by
                cases h' : T.adj a0 a1
                · exact absurd (h'.trans he02.symm) hc3.2
                · rfl
              rw [← hc3.1, this]
            refine ⟨((a1, a0), z), Finset.mem_product.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨(hmk a1 hm1.1 hm1.2).1 h1', ha12'⟩,
               Finset.mem_filter.mpr ⟨(hmk a0 hm0.1 hm0.2).1 h0, ha20⟩⟩, hz_in⟩, ?_⟩
            rw [← hS_eq]; ext u; simp [or_comm, or_left_comm, or_assoc]
          · have ha21 : T.adj a2 a1 = true := by
              have h01f : T.adj a0 a1 = false := by
                cases h' : T.adj a0 a1
                · rfl
                · exact absurd (h'.trans he02.symm) hc3.2
              have h12f : T.adj a1 a2 = false := by rw [← hc3.1, h01f]
              rw [hnot a1 a2 ha12, h12f]; rfl
            refine ⟨((a0, a1), z), Finset.mem_product.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨(hmk a0 hm0.1 hm0.2).1 h0, he02⟩,
               Finset.mem_filter.mpr ⟨(hmk a1 hm1.1 hm1.2).1 h1', ha21⟩⟩, hz_in⟩, hS_eq⟩
      have hcard : (G31 r r2).card ≤
          (partIn T P v r2).card * ∑ u3 ∈ Em, (Ep.filter fun u => T.adj u u3 = true).card * (Ep.filter fun u => T.adj u3 u = true).card := by
        calc (G31 r r2).card ≤ Triples.card := Finset.card_le_card hsub
          _ ≤ ∑ u3 ∈ Em, ((((Ep.filter fun u => T.adj u u3 = true) ×ˢ (Ep.filter fun u => T.adj u3 u = true)) ×ˢ
                partIn T P v r2).image _).card := Finset.card_biUnion_le
          _ ≤ ∑ u3 ∈ Em, (((Ep.filter fun u => T.adj u u3 = true) ×ˢ (Ep.filter fun u => T.adj u3 u = true)) ×ˢ
                partIn T P v r2).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
          _ = ∑ u3 ∈ Em, (Ep.filter fun u => T.adj u u3 = true).card * (Ep.filter fun u => T.adj u3 u = true).card * (partIn T P v r2).card := by
                refine Finset.sum_congr rfl fun _ _ => by simp [Finset.card_product]
          _ = _ := by rw [← Finset.sum_mul, mul_comm]
      have hcardR : ((G31 r r2).card : ℝ) ≤
          ((partIn T P v r2).card : ℝ) * ∑ u3 ∈ Em, ((Ep.filter fun u => T.adj u u3 = true).card : ℝ) * ((Ep.filter fun u => T.adj u u3 = false).card : ℝ) := by
        have h1 : ((G31 r r2).card : ℝ) ≤ ((partIn T P v r2).card : ℝ) *
            ∑ u3 ∈ Em, ((Ep.filter fun u => T.adj u u3 = true).card : ℝ) * ((Ep.filter fun u => T.adj u3 u = true).card : ℝ) := by
          exact_mod_cast hcard
        refine le_trans h1 (le_of_eq ?_); congr 1
        refine Finset.sum_congr rfl fun u3 hu3 => ?_; congr 3
        ext u; simp only [Finset.mem_filter]
        refine and_congr_right fun hu => ?_
        have hne_u : u ≠ u3 := fun h => (Finset.disjoint_left.mp (partOut_disjoint_partIn T P v r) hu (h ▸ hu3))
        rcases T.total_cases u u3 hne_u with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
      have hjens := discrete_jensen_c3 Ep Em (fun u u3 => T.adj u u3)
      have hEp := card_partOut_eq hn T P v r
      have hEm := card_partIn_le hn T P v r
      have hz := card_partIn_le hn T P v r2
      have hpr := outFrac_mem_Icc T P v r; have hpr2 := outFrac_mem_Icc T P v r2
      have hxr := crossFrac_mem_Icc T P v r
      have hwr_nn : 0 ≤ w r := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hwr2_nn : 0 ≤ w r2 := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hxnn : 0 ≤ x r * (1 - x r) := mul_nonneg hxr.1 (by linarith [hxr.2])
      have h1 : ((G31 r r2).card : ℝ) ≤ ((partIn T P v r2).card : ℝ) * ((Ep.card : ℝ) ^ 2 * (Em.card : ℝ) * x r * (1 - x r)) :=
        le_trans hcardR (mul_le_mul_of_nonneg_left hjens (Nat.cast_nonneg _))
      have h2 : (Ep.card : ℝ) ^ 2 * (Em.card : ℝ) ≤ ((n : ℝ) * w r * p r) ^ 2 * ((n : ℝ) * w r * (1 - p r)) := by
        rw [hEp]; exact mul_le_mul_of_nonneg_left hEm (sq_nonneg _)
      have h3 : ((partIn T P v r2).card : ℝ) * ((Ep.card : ℝ) ^ 2 * (Em.card : ℝ)) ≤
          ((n : ℝ) * w r2 * (1 - p r2)) * (((n : ℝ) * w r * p r) ^ 2 * ((n : ℝ) * w r * (1 - p r))) :=
        mul_le_mul hz h2 (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hwr2_nn) (by linarith [hpr2.2]))
      have h4 := mul_le_mul_of_nonneg_right h3 hxnn
      linarith [show ((n : ℝ) * w r2 * (1 - p r2)) * (((n : ℝ) * w r * p r) ^ 2 * ((n : ℝ) * w r * (1 - p r))) * (x r * (1 - x r)) =
        (n : ℝ) ^ 4 * (w r ^ 3 * w r2 * (p r ^ 2 * (1 - p r) * (1 - p r2)) * (x r * (1 - x r))) by ring]
    · -- `dir = false` (`z → u_i`): symmetric (`z ∈ partOut r2`, `u1 ∈ Ep`, `u2 ∈ N^-(u1) ∩ Em`, `u3 ∈ N^+(u1) ∩ Em`)!
      have hadjf : P7.adj r r2 = false := Bool.eq_false_iff.mpr hadj
      simp only [hadjf, Bool.false_eq_true, ↓reduceIte]
      let Triples := Ep.biUnion fun u1 =>
        (((Em.filter fun u => T.adj u1 u = true) ×ˢ (Em.filter fun u => T.adj u u1 = true)) ×ˢ
          partOut T P v r2).image fun p4 => ({u1, p4.1.1, p4.1.2, p4.2} : Finset (Fin n))
      have hsub : G31 r r2 ⊆ Triples := by
        intro S hS
        rcases Finset.mem_filter.mp hS with ⟨hSN, h3, h1⟩
        have hGoodT11 := (Finset.mem_filter.mp hSN).1
        have hSind := (Finset.mem_filter.mp hGoodT11).2.1
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp hGoodT11).1 with ⟨hS4, _, hSclean⟩
        rcases Finset.mem_powersetCard.mp hS4 with ⟨hSsub, hScard⟩
        have hvNot : v ∉ S := fun hv => (Finset.mem_erase.mp (hSsub hv)).1 rfl
        rcases Finset.card_eq_three.mp h3 with ⟨a0, a1, a2, ha01, ha02, ha12, hfr⟩
        rcases Finset.card_eq_one.mp h1 with ⟨z, hfz⟩
        have hm0 := Finset.mem_filter.mp (hfr.symm ▸ Finset.mem_insert_self _ _)
        have hm1 := Finset.mem_filter.mp (hfr.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        have hm2 := Finset.mem_filter.mp (hfr.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        have hmz := Finset.mem_filter.mp (hfz.symm ▸ Finset.mem_singleton_self _)
        have hne_z : a0 ≠ z ∧ a1 ≠ z ∧ a2 ≠ z :=
          ⟨fun h => hne (Option.some.inj (hmz.2.symm.trans (h ▸ hm0.2))),
           fun h => hne (Option.some.inj (hmz.2.symm.trans (h ▸ hm1.2))),
           fun h => hne (Option.some.inj (hmz.2.symm.trans (h ▸ hm2.2)))⟩
        have hne_v : a0 ≠ v ∧ a1 ≠ v ∧ a2 ≠ v ∧ z ≠ v :=
          ⟨fun h => hvNot (h ▸ hm0.1), fun h => hvNot (h ▸ hm1.1), fun h => hvNot (h ▸ hm2.1), fun h => hvNot (h ▸ hmz.1)⟩
        let f5 : Fin 5 → Fin n | 0 => a0 | 1 => a1 | 2 => a2 | 3 => z | 4 => v
        have hf5_inj : Function.Injective f5 := by
          intro a b hab; fin_cases a <;> fin_cases b <;> simp [f5] at hab ⊢ <;>
            first | rfl | exact absurd hab ha01 | exact absurd hab.symm ha01 |
                    exact absurd hab ha02 | exact absurd hab.symm ha02 |
                    exact absurd hab ha12 | exact absurd hab.symm ha12 |
                    exact absurd hab hne_z.1 | exact absurd hab.symm hne_z.1 |
                    exact absurd hab hne_z.2.1 | exact absurd hab.symm hne_z.2.1 |
                    exact absurd hab hne_z.2.2 | exact absurd hab.symm hne_z.2.2 |
                    exact absurd hab hne_v.1 | exact absurd hab.symm hne_v.1 |
                    exact absurd hab hne_v.2.1 | exact absurd hab.symm hne_v.2.1 |
                    exact absurd hab hne_v.2.2.1 | exact absurd hab.symm hne_v.2.2.1 |
                    exact absurd hab hne_v.2.2.2 | exact absurd hab.symm hne_v.2.2.2
        have hS_eq : ({a0, a1, a2, z} : Finset (Fin n)) = S := by
          apply Finset.eq_of_subset_of_card_le
          · intro u hu; simp at hu
            rcases hu with rfl | rfl | rfl | rfl
            · exact hm0.1
            · exact hm1.1
            · exact hm2.1
            · exact hmz.1
          · rw [hScard]; simp [ha01, ha02, ha12, hne_z.1, hne_z.2.1, hne_z.2.2]
        have hf5_img : Finset.univ.image f5 = insert v S := by
          rw [← hS_eq]; ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨k, rfl⟩; fin_cases k <;> simp [f5]
          · rintro (rfl | rfl | rfl | rfl | rfl)
            · exact ⟨4, rfl⟩
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
            · exact ⟨3, rfl⟩
        have ht11 := (induces_T11_iff_isT11Fn T (insert v S) f5 hf5_inj hf5_img).mp hSind
        have hnot : ∀ a b : Fin n, a ≠ b → T.adj b a = !(T.adj a b) := fun a b hab => by
          rcases T.total_cases a b hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
        have hadj_eq : (T.induced f5 hf5_inj).adj =
            fun a b =>
              if a == b then false
              else match a, b with
              | 0, 1 => T.adj a0 a1 | 1, 0 => !(T.adj a0 a1)
              | 0, 2 => T.adj a0 a2 | 2, 0 => !(T.adj a0 a2)
              | 1, 2 => T.adj a1 a2 | 2, 1 => !(T.adj a1 a2)
              | 0, 3 | 1, 3 | 2, 3 => false
              | 3, 0 | 3, 1 | 3, 2 => true
              | 4, 0 => T.adj v a0 | 0, 4 => !(T.adj v a0)
              | 4, 1 => T.adj v a1 | 1, 4 => !(T.adj v a1)
              | 4, 2 => T.adj v a2 | 2, 4 => !(T.adj v a2)
              | 4, 3 => T.adj v z | 3, 4 => !(T.adj v z)
              | _, _ => false := by
          have hpnot : P7.adj r2 r = true := by
            rcases P7.total_cases r r2 (Ne.symm hne) with ⟨h1, _⟩ | ⟨_, h2⟩
            · rw [hadjf] at h1; cases h1
            · exact h2
          funext a b
          fin_cases a <;> fin_cases b <;> simp only [Tournament.induced, f5, T.irrefl, beq_self_eq_true, ↓reduceIte,
            Fin.reduceBEq, Bool.false_eq_true]
          all_goals first
            | rfl | exact hnot _ _ ha01 | exact hnot _ _ ha02 | exact hnot _ _ ha12
            | exact hnot _ _ (Ne.symm hne_v.1) | exact hnot _ _ (Ne.symm hne_v.2.1)
            | exact hnot _ _ (Ne.symm hne_v.2.2.1) | exact hnot _ _ (Ne.symm hne_v.2.2.2)
            | exact (hSclean a0 hm0.1 z hmz.1 r r2 hm0.2 hmz.2 (Ne.symm hne)).trans hadjf
            | exact (hSclean a1 hm1.1 z hmz.1 r r2 hm1.2 hmz.2 (Ne.symm hne)).trans hadjf
            | exact (hSclean a2 hm2.1 z hmz.1 r r2 hm2.2 hmz.2 (Ne.symm hne)).trans hadjf
            | exact (hSclean z hmz.1 a0 hm0.1 r2 r hmz.2 hm0.2 hne).trans hpnot
            | exact (hSclean z hmz.1 a1 hm1.1 r2 r hmz.2 hm1.2 hne).trans hpnot
            | exact (hSclean z hmz.1 a2 hm2.1 r2 r hmz.2 hm2.2 hne).trans hpnot
        rw [hadj_eq] at ht11
        rcases T11_type31_structure false (T.adj a0 a1) (T.adj a0 a2) (T.adj a1 a2)
          (T.adj v a0) (T.adj v a1) (T.adj v a2) (T.adj v z) ht11 with ⟨hc3, hvz, hcnt⟩
        have hz_out : z ∈ partOut T P v r2 :=
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne_v.2.2.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmz.2⟩⟩, hvz⟩
        have hmk : ∀ u, u ∈ S → P.part u = some r → (T.adj v u = true → u ∈ Ep) ∧ (T.adj v u = false → u ∈ Em) := by
          intro u huS hpu
          have hne_u : u ≠ v := fun h => hvNot (h ▸ huS)
          have hmem : u ∈ (P.goodFiber r).erase v := Finset.mem_erase.mpr ⟨hne_u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpu⟩⟩
          exact ⟨fun ht => Finset.mem_filter.mpr ⟨hmem, ht⟩,
                 fun hf => Finset.mem_filter.mpr ⟨hmem, by rw [hnot v u (Ne.symm hne_u), hf]; rfl⟩⟩
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc3
        cases h0 : T.adj v a0 <;> cases h1' : T.adj v a1 <;> cases h2' : T.adj v a2 <;>
          simp only [h0, h1', h2', Bool.false_eq_true, ↓reduceIte] at hcnt <;> try omega
        · -- `a2 ∈ Ep`, `a0, a1 ∈ Em`
          refine Finset.mem_biUnion.mpr ⟨a2, (hmk a2 hm2.1 hm2.2).1 h2', Finset.mem_image.mpr ?_⟩
          cases he02 : T.adj a0 a2
          · have ha20 : T.adj a2 a0 = true := by rw [hnot a0 a2 ha02, he02]; rfl
            have ha12' : T.adj a1 a2 = true := by
              have : T.adj a0 a1 = true := by
                cases h' : T.adj a0 a1
                · exact absurd (h'.trans he02.symm) hc3.2
                · rfl
              rw [← hc3.1, this]
            refine ⟨((a0, a1), z), Finset.mem_product.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨(hmk a0 hm0.1 hm0.2).2 h0, ha20⟩,
               Finset.mem_filter.mpr ⟨(hmk a1 hm1.1 hm1.2).2 h1', ha12'⟩⟩, hz_out⟩, ?_⟩
            rw [← hS_eq]; ext u; simp [or_comm, or_left_comm, or_assoc]
          · have ha21 : T.adj a2 a1 = true := by
              have h01f : T.adj a0 a1 = false := by
                cases h' : T.adj a0 a1
                · rfl
                · exact absurd (h'.trans he02.symm) hc3.2
              have h12f : T.adj a1 a2 = false := by rw [← hc3.1, h01f]
              rw [hnot a1 a2 ha12, h12f]; rfl
            refine ⟨((a1, a0), z), Finset.mem_product.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨(hmk a1 hm1.1 hm1.2).2 h1', ha21⟩,
               Finset.mem_filter.mpr ⟨(hmk a0 hm0.1 hm0.2).2 h0, he02⟩⟩, hz_out⟩, ?_⟩
            rw [← hS_eq]; ext u; simp [or_comm, or_left_comm, or_assoc]
        · -- `a1 ∈ Ep`, `a0, a2 ∈ Em`
          refine Finset.mem_biUnion.mpr ⟨a1, (hmk a1 hm1.1 hm1.2).1 h1', Finset.mem_image.mpr ?_⟩
          cases he01 : T.adj a0 a1
          · have ha10 : T.adj a1 a0 = true := by rw [hnot a0 a1 ha01, he01]; rfl
            have ha21 : T.adj a2 a1 = true := by
              have : T.adj a1 a2 = false := by rw [← hc3.1, he01]
              rw [hnot a1 a2 ha12, this]; rfl
            refine ⟨((a0, a2), z), Finset.mem_product.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨(hmk a0 hm0.1 hm0.2).2 h0, ha10⟩,
               Finset.mem_filter.mpr ⟨(hmk a2 hm2.1 hm2.2).2 h2', ha21⟩⟩, hz_out⟩, ?_⟩
            rw [← hS_eq]; ext u; simp [or_comm, or_left_comm, or_assoc]
          · have ha12' : T.adj a1 a2 = true := by rw [← hc3.1, he01]
            refine ⟨((a2, a0), z), Finset.mem_product.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨(hmk a2 hm2.1 hm2.2).2 h2', ha12'⟩,
               Finset.mem_filter.mpr ⟨(hmk a0 hm0.1 hm0.2).2 h0, he01⟩⟩, hz_out⟩, ?_⟩
            rw [← hS_eq]; ext u; simp [or_comm, or_left_comm, or_assoc]
        · -- `a0 ∈ Ep`, `a1, a2 ∈ Em`
          refine Finset.mem_biUnion.mpr ⟨a0, (hmk a0 hm0.1 hm0.2).1 h0, Finset.mem_image.mpr ?_⟩
          cases he01 : T.adj a0 a1
          · have ha10 : T.adj a1 a0 = true := by rw [hnot a0 a1 ha01, he01]; rfl
            have ha02' : T.adj a0 a2 = true := by
              cases h' : T.adj a0 a2
              · exact absurd (he01.trans h'.symm) hc3.2
              · rfl
            refine ⟨((a2, a1), z), Finset.mem_product.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨(hmk a2 hm2.1 hm2.2).2 h2', ha02'⟩,
               Finset.mem_filter.mpr ⟨(hmk a1 hm1.1 hm1.2).2 h1', ha10⟩⟩, hz_out⟩, ?_⟩
            rw [← hS_eq]; ext u; simp [or_comm, or_left_comm, or_assoc]
          · have ha20 : T.adj a2 a0 = true := by
              have : T.adj a0 a2 = false := by
                cases h' : T.adj a0 a2
                · rfl
                · exact absurd (he01.trans h'.symm) hc3.2
              rw [hnot a0 a2 ha02, this]; rfl
            refine ⟨((a1, a2), z), Finset.mem_product.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨(hmk a1 hm1.1 hm1.2).2 h1', he01⟩,
               Finset.mem_filter.mpr ⟨(hmk a2 hm2.1 hm2.2).2 h2', ha20⟩⟩, hz_out⟩, hS_eq⟩
      have hcard : (G31 r r2).card ≤
          (partOut T P v r2).card * ∑ u1 ∈ Ep, (Em.filter fun u => T.adj u1 u = true).card * (Em.filter fun u => T.adj u u1 = true).card := by
        calc (G31 r r2).card ≤ Triples.card := Finset.card_le_card hsub
          _ ≤ ∑ u1 ∈ Ep, ((((Em.filter fun u => T.adj u1 u = true) ×ˢ (Em.filter fun u => T.adj u u1 = true)) ×ˢ
                partOut T P v r2).image _).card := Finset.card_biUnion_le
          _ ≤ ∑ u1 ∈ Ep, (((Em.filter fun u => T.adj u1 u = true) ×ˢ (Em.filter fun u => T.adj u u1 = true)) ×ˢ
                partOut T P v r2).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
          _ = ∑ u1 ∈ Ep, (Em.filter fun u => T.adj u1 u = true).card * (Em.filter fun u => T.adj u u1 = true).card * (partOut T P v r2).card := by
                refine Finset.sum_congr rfl fun _ _ => by simp [Finset.card_product]
          _ = _ := by rw [← Finset.sum_mul, mul_comm]
      have hcardR : ((G31 r r2).card : ℝ) ≤
          ((partOut T P v r2).card : ℝ) * ∑ u1 ∈ Ep, ((Em.filter fun u => T.adj u1 u = true).card : ℝ) * ((Em.filter fun u => T.adj u1 u = false).card : ℝ) := by
        have h1 : ((G31 r r2).card : ℝ) ≤ ((partOut T P v r2).card : ℝ) *
            ∑ u1 ∈ Ep, ((Em.filter fun u => T.adj u1 u = true).card : ℝ) * ((Em.filter fun u => T.adj u u1 = true).card : ℝ) := by
          exact_mod_cast hcard
        refine le_trans h1 (le_of_eq ?_); congr 1
        refine Finset.sum_congr rfl fun u1 hu1 => ?_; congr 3
        ext u; simp only [Finset.mem_filter]
        refine and_congr_right fun hu => ?_
        have hne_u : u1 ≠ u := fun h => (Finset.disjoint_left.mp (partOut_disjoint_partIn T P v r) hu1 (h ▸ hu))
        rcases T.total_cases u1 u hne_u with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
      have hjens := discrete_jensen_c3 Em Ep (fun u u1 => T.adj u1 u)
      -- Note: density of `R u u1 = T.adj u1 u` on `Em × Ep` equals `x r = density of T.adj u1 u` on `Ep × Em`!
      have hdens_eq : (((Em ×ˢ Ep).filter fun p => T.adj p.2 p.1 = true).card : ℝ) =
          (((Ep ×ˢ Em).filter fun p => T.adj p.1 p.2 = true).card : ℝ) := by
        congr 1
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
        · intro p1 _ p2 _ h; rcases Prod.mk.inj h with ⟨h2, h1⟩; exact Prod.ext h1 h2
        · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
      have hdens_x : (if Em.card * Ep.card = 0 then (0 : ℝ) else
          (((Em ×ˢ Ep).filter fun p => T.adj p.2 p.1 = true).card : ℝ) / ((Em.card * Ep.card : ℕ) : ℝ)) = x r := by
        unfold x crossFrac; rw [mul_comm Em.card Ep.card, hdens_eq]
      dsimp only at hjens
      rw [hdens_x] at hjens
      have hEp := card_partOut_eq hn T P v r
      have hEm := card_partIn_le hn T P v r
      have hz := card_partOut_eq hn T P v r2
      have hpr := outFrac_mem_Icc T P v r; have hpr2 := outFrac_mem_Icc T P v r2
      have hxr := crossFrac_mem_Icc T P v r
      have hwr_nn : 0 ≤ w r := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hwr2_nn : 0 ≤ w r2 := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hxnn : 0 ≤ x r * (1 - x r) := mul_nonneg hxr.1 (by linarith [hxr.2])
      have h1 : ((G31 r r2).card : ℝ) ≤ ((partOut T P v r2).card : ℝ) * ((Em.card : ℝ) ^ 2 * (Ep.card : ℝ) * x r * (1 - x r)) :=
        le_trans hcardR (mul_le_mul_of_nonneg_left hjens (Nat.cast_nonneg _))
      have hEm2 : (Em.card : ℝ) ^ 2 ≤ ((n : ℝ) * w r * (1 - p r)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hEm 2
      have h2 : (Em.card : ℝ) ^ 2 * (Ep.card : ℝ) ≤ ((n : ℝ) * w r * (1 - p r)) ^ 2 * ((n : ℝ) * w r * p r) := by
        rw [hEp]; exact mul_le_mul_of_nonneg_right hEm2 (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hwr_nn) hpr.1)
      have h3 : ((partOut T P v r2).card : ℝ) * ((Em.card : ℝ) ^ 2 * (Ep.card : ℝ)) ≤
          ((n : ℝ) * w r2 * p r2) * (((n : ℝ) * w r * (1 - p r)) ^ 2 * ((n : ℝ) * w r * p r)) := by
        rw [hz]; exact mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hwr2_nn) hpr2.1)
      have h4 := mul_le_mul_of_nonneg_right h3 hxnn
      linarith [show ((n : ℝ) * w r2 * p r2) * (((n : ℝ) * w r * (1 - p r)) ^ 2 * ((n : ℝ) * w r * p r)) * (x r * (1 - x r)) =
        (n : ℝ) ^ 4 * (w r ^ 3 * w r2 * (p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r))) by ring]
  -- 2c. `G211 r a b_` (`r ≠ a, r ≠ b_, a < b_`): exact match with `T11_type211_iff_specs`!
  have hG211_le : ∀ r a b_ : Fin 7, r ≠ a → r ≠ b_ → a < b_ →
      24 * ((G211 r a b_).card : ℝ) ≤ (n : ℝ) ^ 4 * (
        (t211ASpecs.map fun (r', a', b', ba, bb) =>
          if r' = r ∧ a' = a ∧ b' = b_ then
            24 * w r ^ 2 * w a * w b_ * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * x r
          else 0).sum +
        (t211BSpecs.map fun (r', a', b', ba, bb) =>
          if r' = r ∧ a' = a ∧ b' = b_ then
            24 * w r ^ 2 * w a * w b_ * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * (1 - x r)
          else 0).sum) := by
    intro r a b_ hra hrb hab
    let Ep := partOut T P v r; let Em := partIn T P v r
    let PairsA := (Ep ×ˢ Em).filter fun pq => T.adj pq.1 pq.2 = true
    let PairsB := (Ep ×ˢ Em).filter fun pq => T.adj pq.2 pq.1 = true
    let fibBit (j : Fin 7) (bit : Bool) : Finset (Fin n) := if bit then partOut T P v j else partIn T P v j
    let Cover (ba bb isA : Bool) : Finset (Finset (Fin n)) :=
      (((if isA then PairsA else PairsB) ×ˢ (fibBit a ba ×ˢ fibBit b_ bb)).image fun q =>
        ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)))
    -- Every `S ∈ G211 r a b_` has `{u0, u1} ⊆ V_r` split across `Ep × Em` (by `T11_prime`!) and matches `T11_type211_iff_specs`!
    have hsub : G211 r a b_ ⊆
        (Finset.univ.biUnion fun ba : Bool => Finset.univ.biUnion fun bb : Bool =>
          (if (r, a, b_, ba, bb) ∈ t211ASpecs then Cover ba bb true else ∅) ∪
          (if (r, a, b_, ba, bb) ∈ t211BSpecs then Cover ba bb false else ∅)) := by
      intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSN, h2, h1a, h1b⟩
      have hGoodT11 := (Finset.mem_filter.mp hSN).1
      have hSind := (Finset.mem_filter.mp hGoodT11).2.1
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp hGoodT11).1 with ⟨hS4, _, hSclean⟩
      rcases Finset.mem_powersetCard.mp hS4 with ⟨hSsub, hScard⟩
      have hvNot : v ∉ S := fun hv => (Finset.mem_erase.mp (hSsub hv)).1 rfl
      rcases Finset.card_eq_two.mp h2 with ⟨x0, x1, hx01, hfr⟩
      rcases Finset.card_eq_one.mp h1a with ⟨ua, hfa⟩
      rcases Finset.card_eq_one.mp h1b with ⟨ub, hfb⟩
      have hmx0 := Finset.mem_filter.mp (hfr.symm ▸ Finset.mem_insert_self _ _)
      have hmx1 := Finset.mem_filter.mp (hfr.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hma := Finset.mem_filter.mp (hfa.symm ▸ Finset.mem_singleton_self _)
      have hmb := Finset.mem_filter.mp (hfb.symm ▸ Finset.mem_singleton_self _)
      -- Order `{x0, x1}` as `(u0, u1)` with `T.adj u0 u1 = true`!
      have hex_ord : ∃ u0 u1 : Fin n, u0 ≠ u1 ∧ ({u0, u1} : Finset (Fin n)) = {x0, x1} ∧ T.adj u0 u1 = true := by
        rcases T.total_cases x0 x1 hx01 with ⟨ht, _⟩ | ⟨_, ht⟩
        · exact ⟨x0, x1, hx01, rfl, ht⟩
        · exact ⟨x1, x0, Ne.symm hx01, Finset.pair_comm x1 x0, ht⟩
      rcases hex_ord with ⟨u0, u1, hu01, hpair, hu01_adj⟩
      have hmu0 : u0 ∈ S ∧ P.part u0 = some r := by
        have : u0 ∈ ({x0, x1} : Finset (Fin n)) := hpair ▸ Finset.mem_insert_self _ _
        simp at this; rcases this with rfl | rfl <;> assumption
      have hmu1 : u1 ∈ S ∧ P.part u1 = some r := by
        have : u1 ∈ ({x0, x1} : Finset (Fin n)) := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp at this; rcases this with rfl | rfl <;> assumption
      have hne_ab : a ≠ b_ := ne_of_lt hab
      have hne_u : u0 ≠ ua ∧ u0 ≠ ub ∧ u1 ≠ ua ∧ u1 ≠ ub ∧ ua ≠ ub :=
        ⟨fun h => hra (Option.some.inj (hmu0.2.symm.trans (h ▸ hma.2))),
         fun h => hrb (Option.some.inj (hmu0.2.symm.trans (h ▸ hmb.2))),
         fun h => hra (Option.some.inj (hmu1.2.symm.trans (h ▸ hma.2))),
         fun h => hrb (Option.some.inj (hmu1.2.symm.trans (h ▸ hmb.2))),
         fun h => hne_ab (Option.some.inj (hma.2.symm.trans (h ▸ hmb.2)))⟩
      have hne_v : u0 ≠ v ∧ u1 ≠ v ∧ ua ≠ v ∧ ub ≠ v :=
        ⟨fun h => hvNot (h ▸ hmu0.1), fun h => hvNot (h ▸ hmu1.1), fun h => hvNot (h ▸ hma.1), fun h => hvNot (h ▸ hmb.1)⟩
      -- By `T11_prime`, `u0` and `u1` cannot have identical arcs to `v` (else `{u0, u1}` is a non-trivial module!)
      have hdiff_v : T.adj v u0 ≠ T.adj v u1 := by
        intro heq
        rcases hSind with ⟨f, ⟨hf_inj, hf_adj⟩, hf_img⟩
        have hmem_u0 : u0 ∈ Finset.univ.image f := hf_img.symm ▸ Finset.mem_insert_of_mem hmu0.1
        have hmem_u1 : u1 ∈ Finset.univ.image f := hf_img.symm ▸ Finset.mem_insert_of_mem hmu1.1
        rcases Finset.mem_image.mp hmem_u0 with ⟨k0, _, hk0⟩
        rcases Finset.mem_image.mp hmem_u1 with ⟨k1, _, hk1⟩
        have hk01 : k0 ≠ k1 := fun h => hu01 (hk0.symm.trans (h ▸ hk1))
        let M : Finset (Fin 5) := {k0, k1}
        have hMcard : M.card = 2 := Finset.card_pair hk01
        have hmod : IsModule T11 M := by
          intro z hz x hx y hy
          have hx' : f x = u0 ∨ f x = u1 := by simp [M] at hx; rcases hx with rfl | rfl <;> simp [hk0, hk1]
          have hy' : f y = u0 ∨ f y = u1 := by simp [M] at hy; rcases hy with rfl | rfl <;> simp [hk0, hk1]
          have hz_ne : f z ≠ u0 ∧ f z ≠ u1 :=
            ⟨fun h => hz (by simp [M]; left; exact hf_inj (h.trans hk0.symm)),
             fun h => hz (by simp [M]; right; exact hf_inj (h.trans hk1.symm))⟩
          have hz_in : f z ∈ insert v S := hf_img ▸ Finset.mem_image_of_mem f (Finset.mem_univ z)
          have hS_eq : ({u0, u1, ua, ub} : Finset (Fin n)) = S := by
            apply Finset.eq_of_subset_of_card_le
            · intro w hw; simp at hw
              rcases hw with rfl | rfl | rfl | rfl
              · exact hmu0.1
              · exact hmu1.1
              · exact hma.1
              · exact hmb.1
            · rw [hScard]; simp [hu01, hne_u.1, hne_u.2.1, hne_u.2.2.1, hne_u.2.2.2.1, hne_u.2.2.2.2]
          rw [hf_adj z x, hf_adj z y]
          have hfz_cases : f z = v ∨ f z = ua ∨ f z = ub := by
            rw [← hS_eq] at hz_in; simp at hz_in
            rcases hz_in with h | h | h | h | h
            · exact Or.inl h
            · exact absurd h hz_ne.1
            · exact absurd h hz_ne.2
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
          rcases hx' with hx0 | hx1 <;> rcases hy' with hy0 | hy1
          · rw [hx0, hy0]
          · rw [hx0, hy1]
            rcases hfz_cases with hvz | haz | hbz
            · rw [hvz, heq]
            · rw [haz, hSclean ua hma.1 u0 hmu0.1 a r hma.2 hmu0.2 (Ne.symm hra), hSclean ua hma.1 u1 hmu1.1 a r hma.2 hmu1.2 (Ne.symm hra)]
            · rw [hbz, hSclean ub hmb.1 u0 hmu0.1 b_ r hmb.2 hmu0.2 (Ne.symm hrb), hSclean ub hmb.1 u1 hmu1.1 b_ r hmb.2 hmu1.2 (Ne.symm hrb)]
          · rw [hx1, hy0]
            rcases hfz_cases with hvz | haz | hbz
            · rw [hvz, heq]
            · rw [haz, hSclean ua hma.1 u0 hmu0.1 a r hma.2 hmu0.2 (Ne.symm hra), hSclean ua hma.1 u1 hmu1.1 a r hma.2 hmu1.2 (Ne.symm hra)]
            · rw [hbz, hSclean ub hmb.1 u0 hmu0.1 b_ r hmb.2 hmu0.2 (Ne.symm hrb), hSclean ub hmb.1 u1 hmu1.1 b_ r hmb.2 hmu1.2 (Ne.symm hrb)]
          · rw [hx1, hy1]
        have htriv := T11_prime M hmod
        omega
      -- Now match `T11_type211_iff_specs` on `(u0, u1, ua, ub, v)`!
      let f5 : Fin 5 → Fin n | 0 => u0 | 1 => u1 | 2 => ua | 3 => ub | 4 => v
      have hf5_inj : Function.Injective f5 := by
        intro x y hxy; fin_cases x <;> fin_cases y <;> simp [f5] at hxy ⊢ <;>
          first | rfl | exact absurd hxy hu01 | exact absurd hxy.symm hu01 |
                  exact absurd hxy hne_u.1 | exact absurd hxy.symm hne_u.1 |
                  exact absurd hxy hne_u.2.1 | exact absurd hxy.symm hne_u.2.1 |
                  exact absurd hxy hne_u.2.2.1 | exact absurd hxy.symm hne_u.2.2.1 |
                  exact absurd hxy hne_u.2.2.2.1 | exact absurd hxy.symm hne_u.2.2.2.1 |
                  exact absurd hxy hne_u.2.2.2.2 | exact absurd hxy.symm hne_u.2.2.2.2 |
                  exact absurd hxy hne_v.1 | exact absurd hxy.symm hne_v.1 |
                  exact absurd hxy hne_v.2.1 | exact absurd hxy.symm hne_v.2.1 |
                  exact absurd hxy hne_v.2.2.1 | exact absurd hxy.symm hne_v.2.2.1 |
                  exact absurd hxy hne_v.2.2.2 | exact absurd hxy.symm hne_v.2.2.2
      have hS_eq : ({u0, u1, ua, ub} : Finset (Fin n)) = S := by
        apply Finset.eq_of_subset_of_card_le
        · intro w hw; simp at hw
          rcases hw with rfl | rfl | rfl | rfl
          · exact hmu0.1
          · exact hmu1.1
          · exact hma.1
          · exact hmb.1
        · rw [hScard]; simp [hu01, hne_u.1, hne_u.2.1, hne_u.2.2.1, hne_u.2.2.2.1, hne_u.2.2.2.2]
      have hf5_img : Finset.univ.image f5 = insert v S := by
        rw [← hS_eq]; ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨k, rfl⟩; fin_cases k <;> simp [f5]
        · rintro (rfl | rfl | rfl | rfl | rfl)
          · exact ⟨4, rfl⟩
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
      have ht11 := (induces_T11_iff_isT11Fn T (insert v S) f5 hf5_inj hf5_img).mp hSind
      have hnot : ∀ p1 p2 : Fin n, p1 ≠ p2 → T.adj p2 p1 = !(T.adj p1 p2) := fun p1 p2 h => by
        rcases T.total_cases p1 p2 h with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> simp [a1, a2]
      let ba := T.adj v ua; let bb := T.adj v ub; let isA := T.adj v u0
      have hvu1 : T.adj v u1 = !isA := by
        dsimp only [isA]; cases h0 : T.adj v u0 <;> cases h1 : T.adj v u1 <;> simp [h0, h1] at hdiff_v ⊢
      have hadj_eq : (T.induced f5 hf5_inj).adj =
          fun x y =>
            if x == y then false
            else match x, y with
            | 0, 1 => true | 1, 0 => false
            | 0, 2 | 1, 2 => P7.adj r a | 2, 0 | 2, 1 => P7.adj a r
            | 0, 3 | 1, 3 => P7.adj r b_ | 3, 0 | 3, 1 => P7.adj b_ r
            | 2, 3 => P7.adj a b_ | 3, 2 => P7.adj b_ a
            | 4, 0 => isA | 0, 4 => !isA
            | 4, 1 => !isA | 1, 4 => isA
            | 4, 2 => ba | 2, 4 => !ba
            | 4, 3 => bb | 3, 4 => !bb
            | _, _ => false := by
        funext x y
        fin_cases x <;> fin_cases y <;> simp only [Tournament.induced, f5, T.irrefl, beq_self_eq_true, ↓reduceIte,
          Fin.reduceBEq, Bool.false_eq_true]
        all_goals first
          | rfl | exact hu01_adj | exact (hnot u0 u1 hu01).trans (by simp [hu01_adj])
          | exact hvu1 | exact (hnot v u0 (Ne.symm hne_v.1)) | exact (hnot v u1 (Ne.symm hne_v.2.1)).trans (by simp [hvu1])
          | exact (hnot v ua (Ne.symm hne_v.2.2.1)) | exact (hnot v ub (Ne.symm hne_v.2.2.2))
          | exact hSclean u0 hmu0.1 ua hma.1 r a hmu0.2 hma.2 hra
          | exact hSclean u1 hmu1.1 ua hma.1 r a hmu1.2 hma.2 hra
          | exact hSclean ua hma.1 u0 hmu0.1 a r hma.2 hmu0.2 (Ne.symm hra)
          | exact hSclean ua hma.1 u1 hmu1.1 a r hma.2 hmu1.2 (Ne.symm hra)
          | exact hSclean u0 hmu0.1 ub hmb.1 r b_ hmu0.2 hmb.2 hrb
          | exact hSclean u1 hmu1.1 ub hmb.1 r b_ hmu1.2 hmb.2 hrb
          | exact hSclean ub hmb.1 u0 hmu0.1 b_ r hmb.2 hmu0.2 (Ne.symm hrb)
          | exact hSclean ub hmb.1 u1 hmu1.1 b_ r hmb.2 hmu1.2 (Ne.symm hrb)
          | exact hSclean ua hma.1 ub hmb.1 a b_ hma.2 hmb.2 hne_ab
          | exact hSclean ub hmb.1 ua hma.1 b_ a hmb.2 hma.2 (Ne.symm hne_ab)
      rw [hadj_eq] at ht11
      have hspec := (T11_type211_iff_specs r a b_ ba bb isA hra hrb hab).mp ht11
      have hmem_a : ua ∈ fibBit a ba := by
        have hmem : ua ∈ (P.goodFiber a).erase v := Finset.mem_erase.mpr ⟨hne_v.2.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hma.2⟩⟩
        unfold fibBit; cases hba : ba
        · exact Finset.mem_filter.mpr ⟨hmem, by rw [hnot v ua (Ne.symm hne_v.2.2.1)]; simp [ba] at hba; simp [hba]⟩
        · exact Finset.mem_filter.mpr ⟨hmem, hba⟩
      have hmem_b : ub ∈ fibBit b_ bb := by
        have hmem : ub ∈ (P.goodFiber b_).erase v := Finset.mem_erase.mpr ⟨hne_v.2.2.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmb.2⟩⟩
        unfold fibBit; cases hbb : bb
        · exact Finset.mem_filter.mpr ⟨hmem, by rw [hnot v ub (Ne.symm hne_v.2.2.2)]; simp [bb] at hbb; simp [hbb]⟩
        · exact Finset.mem_filter.mpr ⟨hmem, hbb⟩
      refine Finset.mem_biUnion.mpr ⟨ba, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨bb, Finset.mem_univ _, ?_⟩⟩
      cases hisA : isA
      · simp only [hisA, Bool.false_eq_true, ↓reduceIte] at hspec
        refine Finset.mem_union_right _ ?_
        simp only [hspec, ↓reduceIte]
        have hu1_p : u1 ∈ Ep := Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hne_v.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmu1.2⟩⟩, by rw [hvu1, hisA]; rfl⟩
        have hu0_m : u0 ∈ Em := Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hne_v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmu0.2⟩⟩,
           by rw [hnot v u0 (Ne.symm hne_v.1)]; simp [isA] at hisA; simp [hisA]⟩
        refine Finset.mem_image.mpr ⟨((u1, u0), (ua, ub)), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu1_p, hu0_m⟩, hu01_adj⟩,
           Finset.mem_product.mpr ⟨hmem_a, hmem_b⟩⟩, ?_⟩
        rw [← hS_eq]; ext u; simp [or_comm, or_left_comm, or_assoc]
      · simp only [hisA, ↓reduceIte] at hspec
        refine Finset.mem_union_left _ ?_
        simp only [hspec, ↓reduceIte]
        have hu0_p : u0 ∈ Ep := Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hne_v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmu0.2⟩⟩, hisA⟩
        have hu1_m : u1 ∈ Em := Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hne_v.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmu1.2⟩⟩,
           by rw [hnot v u1 (Ne.symm hne_v.2.1), hvu1, hisA]; rfl⟩
        refine Finset.mem_image.mpr ⟨((u0, u1), (ua, ub)), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu0_p, hu1_m⟩, hu01_adj⟩,
           Finset.mem_product.mpr ⟨hmem_a, hmem_b⟩⟩, ?_⟩
        rw [← hS_eq]
    -- Count cardinalities of `Cover ba bb true` and `Cover ba bb false`!
    have hPA : (PairsA.card : ℝ) ≤ (n : ℝ) ^ 2 * w r ^ 2 * (p r * (1 - p r)) * x r := by
      have hEp := card_partOut_eq hn T P v r; have hEm := card_partIn_le hn T P v r
      have hx_eq : (PairsA.card : ℝ) = (Ep.card : ℝ) * (Em.card : ℝ) * x r := by
        unfold x crossFrac PairsA; dsimp only; split_ifs with h0
        · rcases Nat.mul_eq_zero.mp h0 with h1 | h2
          · have : Ep = ∅ := Finset.card_eq_zero.mp h1; simp [this, h1]
          · have : Em = ∅ := Finset.card_eq_zero.mp h2; simp [this, h2]
        · have hpos : (Ep.card : ℝ) * (Em.card : ℝ) ≠ 0 := by exact_mod_cast h0
          rw [Nat.cast_mul, mul_div_cancel₀ _ hpos]
      rw [hx_eq]
      have hxr := crossFrac_mem_Icc T P v r
      have h1 : (Ep.card : ℝ) * (Em.card : ℝ) ≤ ((n : ℝ) * w r * p r) * ((n : ℝ) * w r * (1 - p r)) := by
        rw [hEp]; exact mul_le_mul_of_nonneg_left hEm
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) (outFrac_mem_Icc T P v r).1)
      have h2 := mul_le_mul_of_nonneg_right h1 hxr.1
      linarith [show ((n : ℝ) * w r * p r) * ((n : ℝ) * w r * (1 - p r)) * x r =
        (n : ℝ) ^ 2 * w r ^ 2 * (p r * (1 - p r)) * x r by ring]
    have hPB : (PairsB.card : ℝ) ≤ (n : ℝ) ^ 2 * w r ^ 2 * (p r * (1 - p r)) * (1 - x r) := by
      have hEp := card_partOut_eq hn T P v r; have hEm := card_partIn_le hn T P v r
      have hsum : PairsA.card + PairsB.card = Ep.card * Em.card := by
        have hdisj : Disjoint PairsA PairsB := by
          rw [Finset.disjoint_left]; intro pq h1 h2
          have hpq := (Finset.mem_filter.mp h1).1
          have hne : pq.1 ≠ pq.2 := fun h => Finset.disjoint_left.mp (partOut_disjoint_partIn T P v r)
            (Finset.mem_product.mp hpq).1 (h ▸ (Finset.mem_product.mp hpq).2)
          rcases T.total_cases pq.1 pq.2 hne with ⟨_, hf⟩ | ⟨hf, _⟩
          · rw [(Finset.mem_filter.mp h2).2] at hf; cases hf
          · rw [(Finset.mem_filter.mp h1).2] at hf; cases hf
        rw [← Finset.card_union_of_disjoint hdisj, ← Finset.card_product]
        congr 1; ext pq; simp only [PairsA, PairsB, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          have hne : pq.1 ≠ pq.2 := fun heq => Finset.disjoint_left.mp (partOut_disjoint_partIn T P v r)
            (Finset.mem_product.mp h).1 (heq ▸ (Finset.mem_product.mp h).2)
          rcases T.total_cases pq.1 pq.2 hne with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact Or.inl ⟨h, h1⟩
          · exact Or.inr ⟨h, h2⟩
      have hx_eq : (PairsB.card : ℝ) = (Ep.card : ℝ) * (Em.card : ℝ) * (1 - x r) := by
        have hsumR : (PairsA.card : ℝ) + (PairsB.card : ℝ) = (Ep.card : ℝ) * (Em.card : ℝ) := by exact_mod_cast hsum
        unfold x crossFrac; dsimp only; split_ifs with h0
        · rcases Nat.mul_eq_zero.mp h0 with h1 | h2
          · have : Ep = ∅ := Finset.card_eq_zero.mp h1; simp [PairsB, this, h1]
          · have : Em = ∅ := Finset.card_eq_zero.mp h2; simp [PairsB, this, h2]
        · have hpos : (Ep.card : ℝ) * (Em.card : ℝ) ≠ 0 := by exact_mod_cast h0
          rw [Nat.cast_mul, mul_sub, mul_one, mul_div_cancel₀ _ hpos]; linarith
      rw [hx_eq]
      have hxr := crossFrac_mem_Icc T P v r
      have h1 : (Ep.card : ℝ) * (Em.card : ℝ) ≤ ((n : ℝ) * w r * p r) * ((n : ℝ) * w r * (1 - p r)) := by
        rw [hEp]; exact mul_le_mul_of_nonneg_left hEm
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) (outFrac_mem_Icc T P v r).1)
      have h2 := mul_le_mul_of_nonneg_right h1 (by linarith [hxr.2] : 0 ≤ 1 - x r)
      linarith [show ((n : ℝ) * w r * p r) * ((n : ℝ) * w r * (1 - p r)) * (1 - x r) =
        (n : ℝ) ^ 2 * w r ^ 2 * (p r * (1 - p r)) * (1 - x r) by ring]
    have hfibB : ∀ j bit, ((fibBit j bit).card : ℝ) ≤ (n : ℝ) * w j * bitFacR p j bit := by
      intro j bit; unfold fibBit bitFacR; cases bit
      · exact card_partIn_le hn T P v j
      · exact le_of_eq (card_partOut_eq hn T P v j)
    have hcov_card : ((G211 r a b_).card : ℝ) ≤
        ∑ ba : Bool, ∑ bb : Bool,
          ((if (r, a, b_, ba, bb) ∈ t211ASpecs then (n : ℝ) ^ 4 * (w r ^ 2 * w a * w b_ * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * x r) else 0) +
           (if (r, a, b_, ba, bb) ∈ t211BSpecs then (n : ℝ) ^ 4 * (w r ^ 2 * w a * w b_ * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * (1 - x r)) else 0)) := by
      have hc1 : (G211 r a b_).card ≤ ∑ ba : Bool, ∑ bb : Bool,
          ((if (r, a, b_, ba, bb) ∈ t211ASpecs then (Cover ba bb true).card else 0) +
           (if (r, a, b_, ba, bb) ∈ t211BSpecs then (Cover ba bb false).card else 0)) := by
        calc (G211 r a b_).card
            ≤ _ := Finset.card_le_card hsub
          _ ≤ ∑ ba : Bool, (Finset.univ.biUnion fun bb : Bool =>
                (if (r, a, b_, ba, bb) ∈ t211ASpecs then Cover ba bb true else ∅) ∪
                (if (r, a, b_, ba, bb) ∈ t211BSpecs then Cover ba bb false else ∅)).card := Finset.card_biUnion_le
          _ ≤ ∑ ba : Bool, ∑ bb : Bool,
                ((if (r, a, b_, ba, bb) ∈ t211ASpecs then Cover ba bb true else ∅) ∪
                 (if (r, a, b_, ba, bb) ∈ t211BSpecs then Cover ba bb false else ∅)).card :=
                Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
          _ ≤ _ := Finset.sum_le_sum fun ba _ => Finset.sum_le_sum fun bb _ => by
                have u := Finset.card_union_le (if (r, a, b_, ba, bb) ∈ t211ASpecs then Cover ba bb true else ∅)
                  (if (r, a, b_, ba, bb) ∈ t211BSpecs then Cover ba bb false else ∅)
                split_ifs at u ⊢ <;> simp at u ⊢ <;> omega
      have hc1R : ((G211 r a b_).card : ℝ) ≤ ∑ ba : Bool, ∑ bb : Bool,
          ((if (r, a, b_, ba, bb) ∈ t211ASpecs then ((Cover ba bb true).card : ℝ) else 0) +
           (if (r, a, b_, ba, bb) ∈ t211BSpecs then ((Cover ba bb false).card : ℝ) else 0)) := by
        exact_mod_cast hc1
      refine le_trans hc1R (Finset.sum_le_sum fun ba _ => Finset.sum_le_sum fun bb _ => add_le_add ?_ ?_)
      · split_ifs
        · have hle : (Cover ba bb true).card ≤ PairsA.card * (fibBit a ba).card * (fibBit b_ bb).card := by
            calc (Cover ba bb true).card ≤ (PairsA ×ˢ (fibBit a ba ×ˢ fibBit b_ bb)).card := Finset.card_image_le
              _ = _ := by simp [Finset.card_product, mul_assoc]
          have hleR : ((Cover ba bb true).card : ℝ) ≤ (PairsA.card : ℝ) * ((fibBit a ba).card : ℝ) * ((fibBit b_ bb).card : ℝ) := by
            exact_mod_cast hle
          have hba := hfibB a ba; have hbb := hfibB b_ bb
          have hnn1 : 0 ≤ (n : ℝ) ^ 2 * w r ^ 2 * (p r * (1 - p r)) * x r := by
            have hpr := outFrac_mem_Icc T P v r; have hxr := crossFrac_mem_Icc T P v r
            exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg hpr.1 (by linarith [hpr.2]))) hxr.1
          have hnn2 : 0 ≤ (n : ℝ) * w a * bitFacR p a ba := by
            have hpa := outFrac_mem_Icc T P v a
            have hwa : 0 ≤ w a := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hwa) (by unfold bitFacR; split_ifs; exact hpa.1; linarith [hpa.2])
          have h1 := mul_le_mul hPA hba (Nat.cast_nonneg _) hnn1
          have h2 := mul_le_mul h1 hbb (Nat.cast_nonneg _) (mul_nonneg hnn1 hnn2)
          linarith [show ((n : ℝ) ^ 2 * w r ^ 2 * (p r * (1 - p r)) * x r) * ((n : ℝ) * w a * bitFacR p a ba) * ((n : ℝ) * w b_ * bitFacR p b_ bb) =
            (n : ℝ) ^ 4 * (w r ^ 2 * w a * w b_ * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * x r) by ring]
        · exact le_refl 0
      · split_ifs
        · have hle : (Cover ba bb false).card ≤ PairsB.card * (fibBit a ba).card * (fibBit b_ bb).card := by
            calc (Cover ba bb false).card ≤ (PairsB ×ˢ (fibBit a ba ×ˢ fibBit b_ bb)).card := Finset.card_image_le
              _ = _ := by simp [Finset.card_product, mul_assoc]
          have hleR : ((Cover ba bb false).card : ℝ) ≤ (PairsB.card : ℝ) * ((fibBit a ba).card : ℝ) * ((fibBit b_ bb).card : ℝ) := by
            exact_mod_cast hle
          have hba := hfibB a ba; have hbb := hfibB b_ bb
          have hnn1 : 0 ≤ (n : ℝ) ^ 2 * w r ^ 2 * (p r * (1 - p r)) * (1 - x r) := by
            have hpr := outFrac_mem_Icc T P v r; have hxr := crossFrac_mem_Icc T P v r
            exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg hpr.1 (by linarith [hpr.2]))) (by linarith [hxr.2])
          have hnn2 : 0 ≤ (n : ℝ) * w a * bitFacR p a ba := by
            have hpa := outFrac_mem_Icc T P v a
            have hwa : 0 ≤ w a := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hwa) (by unfold bitFacR; split_ifs; exact hpa.1; linarith [hpa.2])
          have h1 := mul_le_mul hPB hba (Nat.cast_nonneg _) hnn1
          have h2 := mul_le_mul h1 hbb (Nat.cast_nonneg _) (mul_nonneg hnn1 hnn2)
          linarith [show ((n : ℝ) ^ 2 * w r ^ 2 * (p r * (1 - p r)) * (1 - x r)) * ((n : ℝ) * w a * bitFacR p a ba) * ((n : ℝ) * w b_ * bitFacR p b_ bb) =
            (n : ℝ) ^ 4 * (w r ^ 2 * w a * w b_ * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * (1 - x r)) by ring]
        · exact le_refl 0
    -- Match the `(ba, bb)` sum against the `t211ASpecs` / `t211BSpecs` `List.sum` (each `(r, a, b_, ba, bb)` appears at most once, nodup by `decide`!)
    have hnodupA : t211ASpecs.Nodup := t211ASpecs_nodup
    have hnodupB : t211BSpecs.Nodup := t211BSpecs_nodup
    have hmatch_list : ∀ (L : List (Fin 7 × Fin 7 × Fin 7 × Bool × Bool)), L.Nodup →
        ∀ (F : Bool → Bool → ℝ),
        (∑ ba : Bool, ∑ bb : Bool, if (r, a, b_, ba, bb) ∈ L then F ba bb else 0) =
        (L.map fun (r', a', b', ba, bb) => if r' = r ∧ a' = a ∧ b' = b_ then F ba bb else 0).sum := by
      intro L hnd F
      induction L with
      | nil => simp
      | cons s tl ih =>
          rcases s with ⟨r', a', b', ba', bb'⟩
          rcases List.nodup_cons.mp hnd with ⟨hnotmem, hnd_tl⟩
          simp only [List.map_cons, List.sum_cons, ← ih hnd_tl]
          have hpt : ∀ ba bb : Bool,
              (if (r, a, b_, ba, bb) ∈ (r', a', b', ba', bb') :: tl then F ba bb else 0) =
              (if r' = r ∧ a' = a ∧ b' = b_ ∧ ba' = ba ∧ bb' = bb then F ba bb else 0) +
              (if (r, a, b_, ba, bb) ∈ tl then F ba bb else 0) := by
            intro ba bb
            by_cases heq : (r, a, b_, ba, bb) = (r', a', b', ba', bb')
            · have h5 : r' = r ∧ a' = a ∧ b' = b_ ∧ ba' = ba ∧ bb' = bb := by
                rcases Prod.mk.inj heq with ⟨h1, hrest⟩
                rcases Prod.mk.inj hrest with ⟨h2, hrest⟩
                rcases Prod.mk.inj hrest with ⟨h3, hrest⟩
                rcases Prod.mk.inj hrest with ⟨h4, h5⟩
                exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm⟩
              simp [List.mem_cons, heq, h5, hnotmem]
            · have hne : ¬ (r' = r ∧ a' = a ∧ b' = b_ ∧ ba' = ba ∧ bb' = bb) := by
                rintro ⟨rfl, rfl, rfl, rfl, rfl⟩; exact heq rfl
              simp [List.mem_cons, heq, hne]
          simp_rw [hpt, Finset.sum_add_distrib]
          congr 1
          by_cases h3 : r' = r ∧ a' = a ∧ b' = b_
          · rcases h3 with ⟨rfl, rfl, rfl⟩
            simp only [true_and, ↓reduceIte]
            have : (∑ ba : Bool, ∑ bb : Bool, if ba' = ba ∧ bb' = bb then F ba bb else 0) = F ba' bb' := by
              cases ba' <;> cases bb' <;> simp
            exact this
          · have : ∀ ba bb : Bool, ¬ (r' = r ∧ a' = a ∧ b' = b_ ∧ ba' = ba ∧ bb' = bb) := by
              intro ba bb h; exact h3 ⟨h.1, h.2.1, h.2.2.1⟩
            simp [h3, this]
    simp_rw [Finset.sum_add_distrib] at hcov_card
    have hA_eq := hmatch_list t211ASpecs hnodupA
      (fun ba bb => 24 * (n : ℝ) ^ 4 * (w r ^ 2 * w a * w b_ * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * x r))
    have hB_eq := hmatch_list t211BSpecs hnodupB
      (fun ba bb => 24 * (n : ℝ) ^ 4 * (w r ^ 2 * w a * w b_ * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * (1 - x r)))
    have hscale : ∀ (L : List (Fin 7 × Fin 7 × Fin 7 × Bool × Bool)) (g : (Fin 7 × Fin 7 × Fin 7 × Bool × Bool) → ℝ),
        (L.map fun s => (n : ℝ) ^ 4 * g s).sum = (n : ℝ) ^ 4 * (L.map g).sum := by
      intro L g; induction L with
      | nil => simp
      | cons s tl ih => simp [List.map_cons, List.sum_cons, ih, mul_add]
    have h24 : 24 * ((G211 r a b_).card : ℝ) ≤
        (∑ ba : Bool, ∑ bb : Bool, if (r, a, b_, ba, bb) ∈ t211ASpecs then
          24 * (n : ℝ) ^ 4 * (w r ^ 2 * w a * w b_ * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * x r) else 0) +
        (∑ ba : Bool, ∑ bb : Bool, if (r, a, b_, ba, bb) ∈ t211BSpecs then
          24 * (n : ℝ) ^ 4 * (w r ^ 2 * w a * w b_ * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * (1 - x r)) else 0) := by
      have hmul := mul_le_mul_of_nonneg_left hcov_card (by norm_num : (0 : ℝ) ≤ 24)
      refine le_trans hmul (le_of_eq ?_)
      simp only [mul_add, Finset.mul_sum]; congr 1 <;>
        (refine Finset.sum_congr rfl fun ba _ => Finset.sum_congr rfl fun bb _ => by split_ifs <;> ring)
    rw [hA_eq, hB_eq] at h24
    have hrew_gen : ∀ (L : List (Fin 7 × Fin 7 × Fin 7 × Bool × Bool)) (F1 F2 : Bool → Bool → ℝ),
        (∀ ba bb, 24 * (n : ℝ) ^ 4 * F1 ba bb = (n : ℝ) ^ 4 * F2 ba bb) →
        (L.map fun (r', a', b', ba, bb) =>
          if r' = r ∧ a' = a ∧ b' = b_ then 24 * (n : ℝ) ^ 4 * F1 ba bb else 0).sum =
        (n : ℝ) ^ 4 * (L.map fun (r', a', b', ba, bb) =>
          if r' = r ∧ a' = a ∧ b' = b_ then F2 ba bb else 0).sum := by
      intro L F1 F2 hF; induction L with
      | nil => simp
      | cons s tl ih =>
          rcases s with ⟨r', a', b', ba, bb⟩
          simp only [List.map_cons, List.sum_cons, ih, mul_add]
          split_ifs
          · rw [hF ba bb]
          · ring
    have hrewA := hrew_gen t211ASpecs
      (fun ba bb => w r ^ 2 * w a * w b_ * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * x r)
      (fun ba bb => 24 * w r ^ 2 * w a * w b_ * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * x r)
      (fun ba bb => by ring)
    have hrewB := hrew_gen t211BSpecs
      (fun ba bb => w r ^ 2 * w a * w b_ * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * (1 - x r))
      (fun ba bb => 24 * w r ^ 2 * w a * w b_ * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * (1 - x r))
      (fun ba bb => by ring)
    dsimp only at hrewA hrewB
    rw [hrewA, hrewB, ← mul_add] at h24; exact h24
  -- Step 3: Sum `hG40_le`, `hG31_le`, `hG211_le` using `hcover`!
  have hcard_cov : (Non1111.card : ℝ) ≤
      (∑ r : Fin 7, ((G40 r).card : ℝ)) +
      (∑ r : Fin 7, ∑ r2 ∈ Finset.univ.erase r, ((G31 r r2).card : ℝ)) +
      (∑ r : Fin 7, ∑ a ∈ Finset.univ.erase r, ∑ b_ ∈ (Finset.univ.erase r).filter (fun b_ => a < b_), ((G211 r a b_).card : ℝ)) := by
    have hnat : Non1111.card ≤
        (∑ r : Fin 7, (G40 r).card) +
        (∑ r : Fin 7, ∑ r2 ∈ Finset.univ.erase r, (G31 r r2).card) +
        (∑ r : Fin 7, ∑ a ∈ Finset.univ.erase r, ∑ b_ ∈ (Finset.univ.erase r).filter (fun b_ => a < b_), (G211 r a b_).card) := by
      calc Non1111.card ≤ _ := Finset.card_le_card hcover
        _ ≤ (Finset.univ.biUnion G40).card +
            (Finset.univ.biUnion fun r : Fin 7 => (Finset.univ.erase r).biUnion fun r2 => G31 r r2).card +
            (Finset.univ.biUnion fun r : Fin 7 => (Finset.univ.erase r).biUnion fun a =>
              ((Finset.univ.erase r).filter fun b_ => a < b_).biUnion fun b_ => G211 r a b_).card := by
              have u1 := Finset.card_union_le ((Finset.univ.biUnion G40) ∪
                (Finset.univ.biUnion fun r : Fin 7 => (Finset.univ.erase r).biUnion fun r2 => G31 r r2))
                (Finset.univ.biUnion fun r : Fin 7 => (Finset.univ.erase r).biUnion fun a =>
                  ((Finset.univ.erase r).filter fun b_ => a < b_).biUnion fun b_ => G211 r a b_)
              have u2 := Finset.card_union_le (Finset.univ.biUnion G40)
                (Finset.univ.biUnion fun r : Fin 7 => (Finset.univ.erase r).biUnion fun r2 => G31 r r2)
              omega
        _ ≤ _ := by
              have b1 := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin 7))) (t := G40)
              have b2 : (Finset.univ.biUnion fun r : Fin 7 => (Finset.univ.erase r).biUnion fun r2 => G31 r r2).card ≤
                  ∑ r : Fin 7, ∑ r2 ∈ Finset.univ.erase r, (G31 r r2).card :=
                le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
              have b3 : (Finset.univ.biUnion fun r : Fin 7 => (Finset.univ.erase r).biUnion fun a =>
                  ((Finset.univ.erase r).filter fun b_ => a < b_).biUnion fun b_ => G211 r a b_).card ≤
                  ∑ r : Fin 7, ∑ a ∈ Finset.univ.erase r, ∑ b_ ∈ (Finset.univ.erase r).filter (fun b_ => a < b_), (G211 r a b_).card :=
                le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ =>
                  le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
              omega
    exact_mod_cast hnat
  -- Collapse the triple sum of `t211ASpecs`/`t211BSpecs` indicators back to `List.sum`!
  have ht211_ordA : ∀ s ∈ t211ASpecs, let (r, a, b_, _, _) := s; r ≠ a ∧ r ≠ b_ ∧ a < b_ := by decide +kernel
  have ht211_ordB : ∀ s ∈ t211BSpecs, let (r, a, b_, _, _) := s; r ≠ a ∧ r ≠ b_ ∧ a < b_ := by decide +kernel
  have hcollapse : ∀ (L : List (Fin 7 × Fin 7 × Fin 7 × Bool × Bool)),
      (∀ s ∈ L, let (r, a, b_, _, _) := s; r ≠ a ∧ r ≠ b_ ∧ a < b_) →
      ∀ (G : Fin 7 × Fin 7 × Fin 7 × Bool × Bool → ℝ),
      (∑ r : Fin 7, ∑ a ∈ Finset.univ.erase r, ∑ b_ ∈ (Finset.univ.erase r).filter (fun b_ => a < b_),
        (L.map fun s => if s.1 = r ∧ s.2.1 = a ∧ s.2.2.1 = b_ then G s else 0).sum) = (L.map G).sum := by
    intro L hord G; induction L with
    | nil => simp
    | cons s tl ih =>
        rcases s with ⟨r0, a0, b0, ba0, bb0⟩
        have ho := hord _ (List.mem_cons_self)
        have htl := ih (fun s' hs' => hord s' (List.mem_cons_of_mem _ hs'))
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, htl]
        congr 1
        have h1 : (∑ r : Fin 7, ∑ a ∈ Finset.univ.erase r, ∑ b_ ∈ (Finset.univ.erase r).filter (fun b_ => a < b_),
            if r0 = r ∧ a0 = a ∧ b0 = b_ then G (r0, a0, b0, ba0, bb0) else 0) =
            ∑ a ∈ Finset.univ.erase r0, ∑ b_ ∈ (Finset.univ.erase r0).filter (fun b_ => a < b_),
              if a0 = a ∧ b0 = b_ then G (r0, a0, b0, ba0, bb0) else 0 := by
          have hr : ∀ r : Fin 7, (∑ a ∈ Finset.univ.erase r, ∑ b_ ∈ (Finset.univ.erase r).filter (fun b_ => a < b_),
              if r0 = r ∧ a0 = a ∧ b0 = b_ then G (r0, a0, b0, ba0, bb0) else 0) =
              if r0 = r then ∑ a ∈ Finset.univ.erase r, ∑ b_ ∈ (Finset.univ.erase r).filter (fun b_ => a < b_),
                if a0 = a ∧ b0 = b_ then G (r0, a0, b0, ba0, bb0) else 0 else 0 := fun r => by
            split_ifs with h <;> simp [h]
          simp only [hr, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [h1]
        have ha : ∀ a ∈ Finset.univ.erase r0, (∑ b_ ∈ (Finset.univ.erase r0).filter (fun b_ => a < b_),
            if a0 = a ∧ b0 = b_ then G (r0, a0, b0, ba0, bb0) else 0) =
            if a0 = a then ∑ b_ ∈ (Finset.univ.erase r0).filter (fun b_ => a < b_),
              if b0 = b_ then G (r0, a0, b0, ba0, bb0) else 0 else 0 := fun a _ => by
          split_ifs with h <;> simp [h]
        rw [Finset.sum_congr rfl ha, Finset.sum_ite_eq]
        have ha0m : a0 ∈ Finset.univ.erase r0 := Finset.mem_erase.mpr ⟨Ne.symm ho.1, Finset.mem_univ _⟩
        have hb0m : b0 ∈ (Finset.univ.erase r0).filter (fun b_ => a0 < b_) :=
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨Ne.symm ho.2.1, Finset.mem_univ _⟩, ho.2.2⟩
        simp [ha0m, hb0m]
  have hsum40 : 24 * ∑ r : Fin 7, ((G40 r).card : ℝ) ≤
      (n : ℝ) ^ 4 * ∑ r : Fin 7, if omitR0 ∧ r = 0 then 0 else 4 * w r ^ 4 * p r * (1 - p r) := by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_le_sum fun r _ => hG40_le r
  have hsum31 : 24 * ∑ r : Fin 7, ∑ r2 ∈ Finset.univ.erase r, ((G31 r r2).card : ℝ) ≤
      (n : ℝ) ^ 4 * ∑ r : Fin 7, ∑ r2 : Fin 7, if r2 = r then 0 else
        24 * w r ^ 3 * w r2 *
          (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    have hrew : (∑ r2 : Fin 7, (n : ℝ) ^ 4 * (if r2 = r then 0 else
        24 * w r ^ 3 * w r2 *
          (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r)))) =
        ∑ r2 ∈ Finset.univ.erase r, (n : ℝ) ^ 4 *
          (24 * w r ^ 3 * w r2 *
            (if P7.adj r r2 then p r ^ 2 * (1 - p r) * (1 - p r2) else p r * (1 - p r) ^ 2 * p r2) * (x r * (1 - x r))) := by
      rw [← Finset.sum_subset (Finset.erase_subset r Finset.univ)]
      · refine Finset.sum_congr rfl fun r2 hr2 => by simp [(Finset.mem_erase.mp hr2).1]
      · intro r2 _ hr2; simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_not] at hr2; simp [hr2]
    rw [hrew]; exact Finset.sum_le_sum fun r2 hr2 => hG31_le r r2 (Finset.mem_erase.mp hr2).1
  have hsum211 : 24 * (∑ r : Fin 7, ∑ a ∈ Finset.univ.erase r, ∑ b_ ∈ (Finset.univ.erase r).filter (fun b_ => a < b_), ((G211 r a b_).card : ℝ)) ≤
      (n : ℝ) ^ 4 * (
        (t211ASpecs.map fun (r, a, b_, ba, bb) =>
          24 * w r ^ 2 * w a * w b_ * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * x r).sum +
        (t211BSpecs.map fun (r, a, b_, ba, bb) =>
          24 * w r ^ 2 * w a * w b_ * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * (1 - x r)).sum) := by
    have h1 : 24 * (∑ r : Fin 7, ∑ a ∈ Finset.univ.erase r, ∑ b_ ∈ (Finset.univ.erase r).filter (fun b_ => a < b_), ((G211 r a b_).card : ℝ)) ≤
        ∑ r : Fin 7, ∑ a ∈ Finset.univ.erase r, ∑ b_ ∈ (Finset.univ.erase r).filter (fun b_ => a < b_),
          ((n : ℝ) ^ 4 * (t211ASpecs.map fun (r', a', b', ba, bb) =>
              if r' = r ∧ a' = a ∧ b' = b_ then
                24 * w r' ^ 2 * w a' * w b' * (p r' * (1 - p r')) * bitFacR p a' ba * bitFacR p b' bb * x r'
              else 0).sum +
           (n : ℝ) ^ 4 * (t211BSpecs.map fun (r', a', b', ba, bb) =>
              if r' = r ∧ a' = a ∧ b' = b_ then
                24 * w r' ^ 2 * w a' * w b' * (p r' * (1 - p r')) * bitFacR p a' ba * bitFacR p b' bb * (1 - x r')
              else 0).sum) := by
      have hcongr_L : ∀ (L : List (Fin 7 × Fin 7 × Fin 7 × Bool × Bool)) (r a b_ : Fin 7)
          (F : Fin 7 → Fin 7 → Fin 7 → Bool → Bool → ℝ),
          (L.map fun (r', a', b', ba, bb) => if r' = r ∧ a' = a ∧ b' = b_ then F r a b_ ba bb else 0).sum =
          (L.map fun (r', a', b', ba, bb) => if r' = r ∧ a' = a ∧ b' = b_ then F r' a' b' ba bb else 0).sum := by
        intro L r a b_ F; congr 1; apply List.map_congr_left; rintro ⟨r', a', b', ba, bb⟩ _; dsimp only
        split_ifs with h
        · rcases h with ⟨rfl, rfl, rfl⟩; rfl
        · rfl
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a ha => ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b_ hb => ?_
      refine le_trans (hG211_le r a b_ (Ne.symm (Finset.mem_erase.mp ha).1)
        (Ne.symm (Finset.mem_erase.mp (Finset.mem_filter.mp hb).1).1) (Finset.mem_filter.mp hb).2) (le_of_eq ?_)
      rw [mul_add, hcongr_L t211ASpecs r a b_ (fun r a b_ ba bb => 24 * w r ^ 2 * w a * w b_ * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * x r),
          hcongr_L t211BSpecs r a b_ (fun r a b_ ba bb => 24 * w r ^ 2 * w a * w b_ * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * (1 - x r))]
    refine le_trans h1 ?_
    simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    rw [hcollapse t211ASpecs ht211_ordA (fun (r, a, b_, ba, bb) => 24 * w r ^ 2 * w a * w b_ * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * x r),
        hcollapse t211BSpecs ht211_ordB (fun (r, a, b_, ba, bb) => 24 * w r ^ 2 * w a * w b_ * (p r * (1 - p r)) * bitFacR p a ba * bitFacR p b_ bb * (1 - x r))]
    exact le_of_eq (by ring)
  linarith

/-- Exact `1-1-1-1` evaluation on `All1111(a, b, c, d)` (all 4-subsets with 1 vertex in each of
`V_a \ {v}, V_b \ {v}, V_c \ {v}, V_d \ {v}`): counts the exact number of masks in `{g0, g1, g2}`. -/
def isGoodMask4 {n : ℕ} (T : Tournament n) (v u0 u1 u2 u3 : Fin n) (g0 g1 g2 : Nat) : Bool :=
  let m : Nat :=
    (if T.adj v u0 then 1 else 0) + (if T.adj v u1 then 2 else 0) +
    (if T.adj v u2 then 4 else 0) + (if T.adj v u3 then 8 else 0)
  m == g0 || m == g1 || m == g2

set_option maxHeartbeats 1600000 in
lemma card_1111_goodMask_le {n : ℕ} (hn : 0 < n) (T : Tournament n) (P : PartitionStats T) (v : Fin n)
    {a b_ c d : Fin 7} (hab : a < b_) (hbc : b_ < c) (hcd : c < d) (g0 g1 g2 : Nat)
    (hg0 : g0 < 16) (hg1 : g1 < 16) (hg2 : g2 < 16) (h01 : g0 ≠ g1) (h02 : g0 ≠ g2) (h12 : g1 ≠ g2) :
    let Qa := (P.goodFiber a).erase v; let Qb := (P.goodFiber b_).erase v
    let Qc := (P.goodFiber c).erase v; let Qd := (P.goodFiber d).erase v
    let Gset := ((Qa ×ˢ Qb) ×ˢ (Qc ×ˢ Qd)).filter fun q => isGoodMask4 T v q.1.1 q.1.2 q.2.1 q.2.2 g0 g1 g2 = true
    let w := wReal P; let p := outFrac T P v
    (Gset.card : ℝ) ≤ (n : ℝ) ^ 4 * (w a * w b_ * w c * w d *
      (maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2)) ∧
    (a ≠ 0 ∧ b_ ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 →
      (v ∉ P.goodFiber a ∧ v ∉ P.goodFiber b_ ∧ v ∉ P.goodFiber c ∧ v ∉ P.goodFiber d) →
      (Gset.card : ℝ) - (((Qa ×ˢ Qb) ×ˢ (Qc ×ˢ Qd)).card : ℝ) = (n : ℝ) ^ 4 * (w a * w b_ * w c * w d *
        (maskFac4R p a b_ c d g0 + maskFac4R p a b_ c d g1 + maskFac4R p a b_ c d g2 - 1))) := by
  intro Qa Qb Qc Qd Gset w p
  let fibBit (j : Fin 7) (bit : Bool) : Finset (Fin n) := if bit then partOut T P v j else partIn T P v j
  let Mbox (m : Nat) : Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
    (fibBit a ((m &&& 1) != 0) ×ˢ fibBit b_ (((m >>> 1) &&& 1) != 0)) ×ˢ
    (fibBit c (((m >>> 2) &&& 1) != 0) ×ˢ fibBit d (((m >>> 3) &&& 1) != 0))
  have hMbox_disj : ∀ m1 m2 : Nat, m1 < 16 → m2 < 16 → m1 ≠ m2 → Disjoint (Mbox m1) (Mbox m2) := by
    intro m1 m2 hm1 hm2 hne
    rw [Finset.disjoint_left]; intro q h1 h2
    have hbit_eq : ∀ (j : Fin 7) (u : Fin n) (b1 b2 : Bool), u ∈ fibBit j b1 → u ∈ fibBit j b2 → b1 = b2 := by
      intro j u b1 b2 hu1 hu2; cases b1 <;> cases b2 <;> try rfl
      · exact False.elim (Finset.disjoint_left.mp (partOut_disjoint_partIn T P v j) hu2 hu1)
      · exact False.elim (Finset.disjoint_left.mp (partOut_disjoint_partIn T P v j) hu1 hu2)
    simp only [Mbox, Finset.mem_product] at h1 h2
    have hb0 := hbit_eq a q.1.1 _ _ h1.1.1 h2.1.1
    have hb1 := hbit_eq b_ q.1.2 _ _ h1.1.2 h2.1.2
    have hb2 := hbit_eq c q.2.1 _ _ h1.2.1 h2.2.1
    have hb3 := hbit_eq d q.2.2 _ _ h1.2.2 h2.2.2
    have heq : m1 = m2 := congrArg Fin.val (mask4_ext ⟨m1, hm1⟩ ⟨m2, hm2⟩ hb0 hb1 hb2 hb3)
    exact hne heq
  have hGset_eq : Gset = Mbox g0 ∪ Mbox g1 ∪ Mbox g2 := by
    have hmem_box : ∀ (q : (Fin n × Fin n) × (Fin n × Fin n)) (m : Nat), m < 16 →
        (q ∈ Mbox m ↔ q ∈ (Qa ×ˢ Qb) ×ˢ (Qc ×ˢ Qd) ∧
          ((if T.adj v q.1.1 then 1 else 0) + (if T.adj v q.1.2 then 2 else 0) +
           (if T.adj v q.2.1 then 4 else 0) + (if T.adj v q.2.2 then 8 else 0)) = m) := by
      intro q m hm
      have hfib_iff : ∀ (j : Fin 7) (u : Fin n) (bit : Bool),
          u ∈ fibBit j bit ↔ u ∈ (P.goodFiber j).erase v ∧ T.adj v u = bit := by
        intro j u bit; cases bit
        · simp only [fibBit, Bool.false_eq_true, ↓reduceIte, partIn, Finset.mem_filter]
          refine and_congr_right fun hu => ?_
          have hne : v ≠ u := Ne.symm (Finset.mem_erase.mp hu).1
          rcases T.total_cases v u hne with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
        · simp only [fibBit, ↓reduceIte, partOut, Finset.mem_filter]
      simp only [Mbox, Qa, Qb, Qc, Qd, Finset.mem_product, hfib_iff]
      constructor
      · rintro ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, ⟨⟨hc1, hc2⟩, ⟨hd1, hd2⟩⟩⟩
        refine ⟨⟨⟨ha1, hb1⟩, ⟨hc1, hd1⟩⟩, ?_⟩
        rw [ha2, hb2, hc2, hd2]
        exact mask4_reconstruct ⟨m, hm⟩
      · rintro ⟨⟨⟨ha1, hb1⟩, ⟨hc1, hd1⟩⟩, hsum⟩
        have hbits : ∀ (b0 b1 b2 b3 : Bool) (x : Nat),
            (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0) = x →
            b0 = ((x &&& 1) != 0) ∧ b1 = (((x >>> 1) &&& 1) != 0) ∧ b2 = (((x >>> 2) &&& 1) != 0) ∧ b3 = (((x >>> 3) &&& 1) != 0) := by
          intro b0 b1 b2 b3 x hx; subst hx; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
        rcases hbits (T.adj v q.1.1) (T.adj v q.1.2) (T.adj v q.2.1) (T.adj v q.2.2) m hsum with ⟨e0, e1, e2, e3⟩
        exact ⟨⟨⟨ha1, e0⟩, ⟨hb1, e1⟩⟩, ⟨⟨hc1, e2⟩, ⟨hd1, e3⟩⟩⟩
    ext q; simp only [Gset, isGoodMask4, Finset.mem_filter, Finset.mem_union, Bool.or_eq_true, beq_iff_eq]
    rw [hmem_box q g0 hg0, hmem_box q g1 hg1, hmem_box q g2 hg2]
    tauto
  have hGcard : Gset.card = (Mbox g0).card + (Mbox g1).card + (Mbox g2).card := by
    rw [hGset_eq, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hMbox_disj g0 g2 hg0 hg2 h02, hMbox_disj g1 g2 hg1 hg2 h12⟩),
        Finset.card_union_of_disjoint (hMbox_disj g0 g1 hg0 hg1 h01)]
  have hfib_le : ∀ j bit, ((fibBit j bit).card : ℝ) ≤ (n : ℝ) * w j * bitFacR p j bit := fun j bit => by
    unfold fibBit bitFacR; cases bit
    · exact card_partIn_le hn T P v j
    · exact le_of_eq (card_partOut_eq hn T P v j)
  have hbox_le : ∀ m, ((Mbox m).card : ℝ) ≤ (n : ℝ) ^ 4 * (w a * w b_ * w c * w d * maskFac4R p a b_ c d m) := by
    intro m
    have hc : ((Mbox m).card : ℝ) = ((fibBit a ((m &&& 1) != 0)).card : ℝ) * ((fibBit b_ (((m >>> 1) &&& 1) != 0)).card : ℝ) *
        ((fibBit c (((m >>> 2) &&& 1) != 0)).card : ℝ) * ((fibBit d (((m >>> 3) &&& 1) != 0)).card : ℝ) := by
      simp only [Mbox, Finset.card_product, Nat.cast_mul]; ring
    rw [hc]
    have hbf_nn : ∀ j bit, 0 ≤ (n : ℝ) * w j * bitFacR p j bit := fun j bit => by
      have hpj := outFrac_mem_Icc T P v j
      have hwj : 0 ≤ w j := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hwj) (by unfold bitFacR; split_ifs; exact hpj.1; linarith [hpj.2])
    let b0 := (m &&& 1) != 0
    let b1 := ((m >>> 1) &&& 1) != 0
    let b2 := ((m >>> 2) &&& 1) != 0
    let b3 := ((m >>> 3) &&& 1) != 0
    have h1 := mul_le_mul (hfib_le a b0) (hfib_le b_ b1) (Nat.cast_nonneg _) (hbf_nn a b0)
    have h2 := mul_le_mul h1 (hfib_le c b2) (Nat.cast_nonneg _) (mul_nonneg (hbf_nn a b0) (hbf_nn b_ b1))
    have h3 := mul_le_mul h2 (hfib_le d b3) (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (hbf_nn a b0) (hbf_nn b_ b1)) (hbf_nn c b2))
    unfold maskFac4R; linarith [show ((n : ℝ) * w a * bitFacR p a ((m &&& 1) != 0)) * ((n : ℝ) * w b_ * bitFacR p b_ (((m >>> 1) &&& 1) != 0)) *
      ((n : ℝ) * w c * bitFacR p c (((m >>> 2) &&& 1) != 0)) * ((n : ℝ) * w d * bitFacR p d (((m >>> 3) &&& 1) != 0)) =
      (n : ℝ) ^ 4 * (w a * w b_ * w c * w d * (bitFacR p a ((m &&& 1) != 0) * bitFacR p b_ (((m >>> 1) &&& 1) != 0) *
        bitFacR p c (((m >>> 2) &&& 1) != 0) * bitFacR p d (((m >>> 3) &&& 1) != 0))) by ring]
  constructor
  · have hcast : (Gset.card : ℝ) = ((Mbox g0).card : ℝ) + ((Mbox g1).card : ℝ) + ((Mbox g2).card : ℝ) := by exact_mod_cast hGcard
    rw [hcast]; linarith [hbox_le g0, hbox_le g1, hbox_le g2]
  · intro _ hnotmem
    have hfib_eq : ∀ j bit, v ∉ P.goodFiber j → ((fibBit j bit).card : ℝ) = (n : ℝ) * w j * bitFacR p j bit := by
      intro j bit hvj; unfold fibBit bitFacR; cases bit
      · exact card_partIn_eq_of_not_mem hn T P v j hvj
      · exact card_partOut_eq hn T P v j
    have hbox_eq : ∀ m, ((Mbox m).card : ℝ) = (n : ℝ) ^ 4 * (w a * w b_ * w c * w d * maskFac4R p a b_ c d m) := by
      intro m
      have hc : ((Mbox m).card : ℝ) = ((fibBit a ((m &&& 1) != 0)).card : ℝ) * ((fibBit b_ (((m >>> 1) &&& 1) != 0)).card : ℝ) *
          ((fibBit c (((m >>> 2) &&& 1) != 0)).card : ℝ) * ((fibBit d (((m >>> 3) &&& 1) != 0)).card : ℝ) := by
        simp only [Mbox, Finset.card_product, Nat.cast_mul]; ring
      rw [hc, hfib_eq a _ hnotmem.1, hfib_eq b_ _ hnotmem.2.1, hfib_eq c _ hnotmem.2.2.1, hfib_eq d _ hnotmem.2.2.2]
      unfold maskFac4R; ring
    have hall_eq : (((Qa ×ˢ Qb) ×ˢ (Qc ×ˢ Qd)).card : ℝ) = (n : ℝ) ^ 4 * (w a * w b_ * w c * w d) := by
      have hQ : ∀ j, v ∉ P.goodFiber j → (((P.goodFiber j).erase v).card : ℝ) = (n : ℝ) * w j := by
        intro j hvj; rw [Finset.erase_eq_of_notMem hvj]; unfold w wReal
        exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))).symm
      dsimp only [Qa, Qb, Qc, Qd]
      rw [Finset.card_product, Finset.card_product, Finset.card_product]
      push_cast
      rw [hQ a hnotmem.1, hQ b_ hnotmem.2.1, hQ c hnotmem.2.2.1, hQ d hnotmem.2.2.2]
      ring
    have hcast : (Gset.card : ℝ) = ((Mbox g0).card : ℝ) + ((Mbox g1).card : ℝ) + ((Mbox g2).card : ℝ) := by exact_mod_cast hGcard
    rw [hcast, hbox_eq g0, hbox_eq g1, hbox_eq g2, hall_eq]; ring

/-- **Main Pass-1 Vertex-Degree Bound** (ZERO `O(1/n)` error!):
For EVERY `n > 0`, `T : Tournament n`, `P : PartitionStats T`, and `v : Fin n`:
  `24 * degT11 T v / n^4 ≤ polyFull (wReal P) (outFrac T P v) (crossFrac T P v) + 4 * P.epsB + 6 * P.epsE`. -/
theorem degT11_le_polyFull {n : ℕ} (hn : 0 < n) (T : Tournament n) (P : PartitionStats T) (v : Fin n) :
    24 * (degT11 T v : ℝ) / (n : ℝ) ^ 4 ≤
      polyFull (wReal P) (outFrac T P v) (crossFrac T P v) + 4 * (P.epsB : ℝ) + 6 * (P.epsE : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn4_pos : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
  rw [div_le_iff₀ hn4_pos]
  let All4 := (((Finset.univ : Finset (Fin n)).erase v).powersetCard 4).filter (fun S => T.Induces T11 (insert v S))
  let HitB := All4.filter (fun S => ∃ u ∈ S, P.part u = none)
  let BadArc := All4.filter (fun S => (∀ u ∈ S, (P.part u).isSome) ∧
    ∃ u ∈ S, ∃ w ∈ S, ∃ i j : Fin 7, P.part u = some i ∧ P.part w = some j ∧ i ≠ j ∧ T.adj u w ≠ P7.adj i j)
  let Good := (good4Set T P v).filter (fun S => T.Induces T11 (insert v S))
  have hsub : All4 ⊆ HitB ∪ BadArc ∪ Good := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hS4, hSind⟩
    by_cases hB : ∃ u ∈ S, P.part u = none
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hS, hB⟩))
    · have hsome : ∀ u ∈ S, (P.part u).isSome := fun u hu => by
        cases h : P.part u with
        | none => exact absurd ⟨u, hu, h⟩ hB
        | some _ => rfl
      by_cases hbad : ∃ u ∈ S, ∃ w ∈ S, ∃ i j : Fin 7, P.part u = some i ∧ P.part w = some j ∧ i ≠ j ∧ T.adj u w ≠ P7.adj i j
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hS, hsome, hbad⟩))
      · push_neg at hbad
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hS4, hsome, hbad⟩, hSind⟩)
  -- 1. `24 * |HitB| ≤ 4 * |B| * n^3 = 4 * epsB * n^4`
  have hHitB : 24 * (HitB.card : ℝ) ≤ 4 * (P.epsB : ℝ) * (n : ℝ) ^ 4 := by
    have hcov : HitB ⊆ (P.badSet ×ˢ ((Finset.univ : Finset (Fin n)).powersetCard 3)).image (fun p => insert p.1 p.2) := by
      intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSA, ⟨u, huS, huB⟩⟩
      have hScard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSA).1).2
      refine Finset.mem_image.mpr ⟨(u, S.erase u), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huB⟩,
         Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem huS, hScard]⟩⟩,
        Finset.insert_erase huS⟩
    have hc : HitB.card ≤ P.badSet.card * Nat.choose n 3 := by
      calc HitB.card ≤ _ := Finset.card_le_card hcov
        _ ≤ (P.badSet ×ˢ ((Finset.univ : Finset (Fin n)).powersetCard 3)).card := Finset.card_image_le
        _ = P.badSet.card * Nat.choose n 3 := by simp [Finset.card_product, Finset.card_powersetCard]
    have hch : 6 * Nat.choose n 3 ≤ n ^ 3 := by
      have h := Nat.descFactorial_eq_factorial_mul_choose n 3
      have hle := Nat.descFactorial_le_pow n 3
      simpa [Nat.factorial] using h.symm.trans_le hle
    have h24 : 24 * HitB.card ≤ 4 * P.badSet.card * n ^ 3 := by nlinarith
    have h24R : 24 * (HitB.card : ℝ) ≤ 4 * (P.badSet.card : ℝ) * (n : ℝ) ^ 3 := by exact_mod_cast h24
    unfold PartitionStats.epsB; push_cast; field_simp [ne_of_gt hn_pos]; linarith
  -- 2. `24 * |BadArc| ≤ 6 * badCrossOrdered * n^2 = 6 * epsE * n^4`
  have hBadArc : 24 * (BadArc.card : ℝ) ≤ 6 * (P.epsE : ℝ) * (n : ℝ) ^ 4 := by
    let BadPairs := (Finset.univ : Finset (Fin n × Fin n)).filter fun uv =>
      match P.part uv.1, P.part uv.2 with
      | some i, some j => i ≠ j ∧ T.adj uv.1 uv.2 ≠ P7.adj i j
      | _, _ => false
    -- Each unordered bad crossing edge `{u, w}` corresponds to TWO ordered pairs `(u, w)` and `(w, u)` in `BadPairs`!
    -- Even better: require `u.val < w.val` (half of `BadPairs`!), so `2 * |BadPairsLt| = |BadPairs| = badCrossOrdered`!
    let BadLt := BadPairs.filter (fun uv => uv.1.val < uv.2.val)
    have hhalf : 2 * BadLt.card = P.badCrossOrdered := by
      have hgt : (BadPairs.filter (fun uv => uv.2.val < uv.1.val)).card = BadLt.card := by
        refine Finset.card_bij (fun uv _ => (uv.2, uv.1)) ?_ ?_ ?_
        · intro uv huv
          rcases Finset.mem_filter.mp huv with ⟨hB, hlt⟩
          have hb := (Finset.mem_filter.mp hB).2
          cases h1 : P.part uv.1 with
          | none => simp [h1] at hb
          | some i =>
            cases h2 : P.part uv.2 with
            | none => simp [h1, h2] at hb
            | some j =>
              simp only [h1, h2] at hb
              rcases hb with ⟨hij, hadj⟩
              have hne : uv.1 ≠ uv.2 := fun h => by rw [h, h2] at h1; exact hij (Option.some.inj h1.symm)
              have hadj' : T.adj uv.2 uv.1 ≠ P7.adj j i := by
                rcases T.total_cases uv.1 uv.2 hne with ⟨t1, t2⟩ | ⟨t1, t2⟩ <;>
                  rcases P7.total_cases i j hij with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> simp_all
              exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h1, h2, Ne.symm hij, hadj']⟩, hlt⟩
        · intro p1 _ p2 _ h; rcases Prod.mk.inj h with ⟨h2, h1⟩; exact Prod.ext h1 h2
        · intro uv huv
          rcases Finset.mem_filter.mp huv with ⟨hB, hlt⟩
          have hb := (Finset.mem_filter.mp hB).2
          cases h1 : P.part uv.1 with
          | none => simp [h1] at hb
          | some i =>
              cases h2 : P.part uv.2 with
              | none => simp [h1, h2] at hb
              | some j =>
                  simp only [h1, h2] at hb
                  rcases hb with ⟨hij, hadj⟩
                  have hne : uv.1 ≠ uv.2 := fun h => by rw [h, h2] at h1; exact hij (Option.some.inj h1.symm)
                  have hadj' : T.adj uv.2 uv.1 ≠ P7.adj j i := flip_ne_adj T hne hij hadj
                  exact ⟨(uv.2, uv.1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h1, h2, Ne.symm hij, hadj']⟩, hlt⟩, rfl⟩
      have hdisj : Disjoint BadLt (BadPairs.filter (fun uv => uv.2.val < uv.1.val)) := by
        rw [Finset.disjoint_left]; intro uv h1 h2
        have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2; omega
      have hunion : BadLt ∪ BadPairs.filter (fun uv => uv.2.val < uv.1.val) = BadPairs := by
        ext uv; simp only [BadLt, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hB
          have hb := (Finset.mem_filter.mp hB).2
          cases h1 : P.part uv.1 <;> cases h2 : P.part uv.2 <;> simp [h1, h2] at hb
          have hne : uv.1.val ≠ uv.2.val := fun h => by
            have := Fin.ext h; rw [this, h2] at h1; exact hb.1 (Option.some.inj h1.symm)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl ⟨hB, hlt⟩
          · exact Or.inr ⟨hB, hgt⟩
      have hc := Finset.card_union_of_disjoint hdisj
      rw [hunion, hgt] at hc; show 2 * BadLt.card = BadPairs.card; omega
    have hcov : BadArc ⊆ (BadLt ×ˢ ((Finset.univ : Finset (Fin n)).powersetCard 2)).image (fun p => insert p.1.1 (insert p.1.2 p.2)) := by
      intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSA, _, u, huS, w, hwS, i, j, hpi, hpj, hij, hadj⟩
      have hScard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSA).1).2
      have hne : u ≠ w := fun h => hij (Option.some.inj (hpi.symm.trans (h ▸ hpj)))
      have hex : ∃ a b : Fin n, a ∈ S ∧ b ∈ S ∧ (a, b) ∈ BadLt := by
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · exact ⟨u, w, huS, hwS, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hpi, hpj, hij, hadj]⟩, hlt⟩⟩
        · have hadj' : T.adj w u ≠ P7.adj j i := flip_ne_adj T hne hij hadj
          exact ⟨w, u, hwS, huS, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hpi, hpj, Ne.symm hij, hadj']⟩, hgt⟩⟩
      rcases hex with ⟨a, b, haS, hbS, hab⟩
      have hne_ab : a ≠ b := fun h => by have := (Finset.mem_filter.mp hab).2; simp [h] at this
      have hb_er : b ∈ S.erase a := Finset.mem_erase.mpr ⟨Ne.symm hne_ab, hbS⟩
      refine Finset.mem_image.mpr ⟨((a, b), (S.erase a).erase b), Finset.mem_product.mpr
        ⟨hab, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          rw [Finset.card_erase_of_mem hb_er, Finset.card_erase_of_mem haS, hScard]⟩⟩, ?_⟩
      rw [Finset.insert_erase hb_er, Finset.insert_erase haS]
    have hc : BadArc.card ≤ BadLt.card * Nat.choose n 2 := by
      calc BadArc.card ≤ _ := Finset.card_le_card hcov
        _ ≤ (BadLt ×ˢ ((Finset.univ : Finset (Fin n)).powersetCard 2)).card := Finset.card_image_le
        _ = BadLt.card * Nat.choose n 2 := by simp [Finset.card_product, Finset.card_powersetCard]
    have hch : 2 * Nat.choose n 2 ≤ n ^ 2 := by
      have h := Nat.descFactorial_eq_factorial_mul_choose n 2
      have hle := Nat.descFactorial_le_pow n 2
      simpa [Nat.factorial] using h.symm.trans_le hle
    have h24 : 24 * BadArc.card ≤ 6 * P.badCrossOrdered * n ^ 2 := by nlinarith
    have h24R : 24 * (BadArc.card : ℝ) ≤ 6 * (P.badCrossOrdered : ℝ) * (n : ℝ) ^ 2 := by exact_mod_cast h24
    unfold PartitionStats.epsE; push_cast; field_simp [ne_of_gt hn_pos]; linarith
  -- 3. `Good = Good1111 ⊔ Non1111`: bound `Good1111` via `card_1111_goodMask_le` + `T11_type1111_iff_d4Specs`,
  --    and `Non1111` via `card_good4_T11_decomp`!
  let Good1111 := Good.filter fun S => ∀ u ∈ S, ∀ u' ∈ S, P.part u = P.part u' → u = u'
  let Non1111 := Good.filter fun S => ¬ (∀ u ∈ S, ∀ u' ∈ S, P.part u = P.part u' → u = u')
  have hGsplit : Good.card = Good1111.card + Non1111.card :=
    (card_filter_add_not (s := Good) _).symm
  have hNon := card_good4_T11_decomp hn T P v false
  simp only [Bool.false_eq_true, ↓reduceIte, and_true, false_and] at hNon
  have h1111 : 24 * (Good1111.card : ℝ) ≤ (n : ℝ) ^ 4 * (d4Specs.map fun (a, b_, c, d, g0, g1, g2) =>
      24 * wReal P a * wReal P b_ * wReal P c * wReal P d *
        (maskFac4R (outFrac T P v) a b_ c d g0 + maskFac4R (outFrac T P v) a b_ c d g1 + maskFac4R (outFrac T P v) a b_ c d g2)).sum := by
    let Qbox (a b_ c d : Fin 7) (g0 g1 g2 : Nat) : Finset (Finset (Fin n)) :=
      (((((P.goodFiber a).erase v ×ˢ (P.goodFiber b_).erase v) ×ˢ
         ((P.goodFiber c).erase v ×ˢ (P.goodFiber d).erase v)).filter
        fun q => isGoodMask4 T v q.1.1 q.1.2 q.2.1 q.2.2 g0 g1 g2 = true).image
        fun q => ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)))
    have hcov : Good1111 ⊆ d4Specs.foldr (fun s acc => Qbox s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2 ∪ acc) ∅ := by
      intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSG, hSinj⟩
      rcases Finset.mem_filter.mp hSG with ⟨hSgood, hSind⟩
      rcases Finset.mem_filter.mp hSgood with ⟨hS4, hSsome, hSclean⟩
      rcases Finset.mem_powersetCard.mp hS4 with ⟨hSsub, hScard⟩
      have hvNot : v ∉ S := fun hv => (Finset.mem_erase.mp (hSsub hv)).1 rfl
      -- The 4 distinct parts of `S` form a sorted 4-tuple `a < b_ < c < d` in `Fin 7`!
      let Pset : Finset (Fin 7) := Finset.univ.filter (fun r => ∃ u ∈ S, P.part u = some r)
      have hPcard : Pset.card = 4 := by
        have hbij : Pset.card = S.card := by
          refine Finset.card_bij (fun r hr => Classical.choose (Finset.mem_filter.mp hr).2) ?_ ?_ ?_
          · intro r hr; exact (Classical.choose_spec (Finset.mem_filter.mp hr).2).1
          · intro r1 hr1 r2 hr2 heq
            have h1 := (Classical.choose_spec (Finset.mem_filter.mp hr1).2).2
            have h2 := (Classical.choose_spec (Finset.mem_filter.mp hr2).2).2
            exact Option.some.inj (h1.symm.trans (heq ▸ h2))
          · intro u hu
            cases hp : P.part u with
            | none => have := hSsome u hu; rw [hp] at this; simp at this
            | some r =>
                have hr : r ∈ Pset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, hp⟩
                refine ⟨r, hr, ?_⟩
                have hsp := Classical.choose_spec (Finset.mem_filter.mp hr).2
                exact hSinj _ hsp.1 u hu (hsp.2.trans hp.symm)
        rw [hbij, hScard]
      -- Sort `Pset` into `a < b_ < c < d` using `Finset.orderEmbOfFin`
      let emb : Fin 4 ↪o Fin 7 := Pset.orderEmbOfFin hPcard
      let a := emb 0; let b_ := emb 1; let c := emb 2; let d := emb 3
      have hab : a < b_ := emb.strictMono (by decide)
      have hbc : b_ < c := emb.strictMono (by decide)
      have hcd : c < d := emb.strictMono (by decide)
      have hpick : ∀ k : Fin 4, ∃ u ∈ S, P.part u = some (emb k) := fun k =>
        (Finset.mem_filter.mp (Pset.orderEmbOfFin_mem hPcard k)).2
      choose u huS hup using hpick
      have hu_inj : Function.Injective u := fun i j hij => emb.injective (Option.some.inj ((hup i).symm.trans (hij ▸ hup j)))
      have hu_nev : ∀ k : Fin 4, u k ≠ v := fun k hk => hvNot (hk ▸ huS k)
      have hS_eq : ({u 0, u 1, u 2, u 3} : Finset (Fin n)) = S := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> exact huS _
        · rw [hScard]; simp [hu_inj.ne (by decide : (0 : Fin 4) ≠ 1), hu_inj.ne (by decide : (0 : Fin 4) ≠ 2),
            hu_inj.ne (by decide : (0 : Fin 4) ≠ 3), hu_inj.ne (by decide : (1 : Fin 4) ≠ 2),
            hu_inj.ne (by decide : (1 : Fin 4) ≠ 3), hu_inj.ne (by decide : (2 : Fin 4) ≠ 3)]
      let f5 : Fin 5 → Fin n | 0 => u 0 | 1 => u 1 | 2 => u 2 | 3 => u 3 | 4 => v
      have hf5_inj : Function.Injective f5 := by
        intro x y hxy; fin_cases x <;> fin_cases y <;> simp [f5] at hxy ⊢ <;>
          first | rfl | exact absurd hxy (hu_inj.ne (by decide)) | exact absurd hxy (hu_nev _) | exact absurd hxy.symm (hu_nev _)
      have hf5_img : Finset.univ.image f5 = insert v S := by
        rw [← hS_eq]; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨k, rfl⟩; fin_cases k <;> simp [f5]
        · rintro (rfl | rfl | rfl | rfl | rfl)
          · exact ⟨4, rfl⟩
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
      have ht11 := (induces_T11_iff_isT11Fn T (insert v S) f5 hf5_inj hf5_img).mp hSind
      let mVal : Nat :=
        (if T.adj v (u 0) then 1 else 0) + (if T.adj v (u 1) then 2 else 0) +
        (if T.adj v (u 2) then 4 else 0) + (if T.adj v (u 3) then 8 else 0)
      have hmLt : mVal < 16 := by dsimp [mVal]; split_ifs <;> omega
      have hnot : ∀ p1 p2 : Fin n, p1 ≠ p2 → T.adj p2 p1 = !(T.adj p1 p2) := fun p1 p2 h => by
        rcases T.total_cases p1 p2 h with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> simp [a1, a2]
      have hbit : ∀ k : Fin 4, (((mVal >>> k.val) &&& 1) != 0) = T.adj v (u k) := by
        intro k; dsimp only [mVal]; rw [mask4_bit_eq]; fin_cases k <;> rfl
      have hadj_eq : (T.induced f5 hf5_inj).adj =
          fun x y =>
            if x == y then false
            else if hx : x.val < 4 then
              if hy : y.val < 4 then P7.adj (emb ⟨x.val, hx⟩) (emb ⟨y.val, hy⟩)
              else !(((mVal >>> x.val) &&& 1) != 0)
            else
              if hy : y.val < 4 then (((mVal >>> y.val) &&& 1) != 0)
              else false := by
        have hf5_lt : ∀ (k : Fin 5) (hk : k.val < 4), f5 k = u ⟨k.val, hk⟩ := fun k hk => by
          fin_cases k <;> simp only [f5] at hk ⊢ <;> first | rfl | omega
        funext x y
        by_cases hxy : x = y
        · subst hxy; simp [Tournament.induced, T.irrefl]
        · have hbeq : (x == y) = false := beq_false_of_ne hxy
          simp only [Tournament.induced, hbeq, Bool.false_eq_true, ↓reduceIte]
          by_cases hx : x.val < 4
          · by_cases hy : y.val < 4
            · simp only [hx, hy, ↓reduceDIte]
              rw [hf5_lt x hx, hf5_lt y hy]
              have hne4 : (⟨x.val, hx⟩ : Fin 4) ≠ ⟨y.val, hy⟩ := fun h => hxy (Fin.ext (Fin.mk.inj h))
              exact hSclean (u ⟨x.val, hx⟩) (huS _) (u ⟨y.val, hy⟩) (huS _) (emb _) (emb _)
                (hup _) (hup _) (emb.injective.ne hne4)
            · have hy4 : y = 4 := Fin.ext (by omega)
              subst hy4
              simp only [hx, hy, ↓reduceDIte]
              rw [hf5_lt x hx]
              exact (hnot v (u ⟨x.val, hx⟩) (Ne.symm (hu_nev _))).trans (congrArg Bool.not (hbit ⟨x.val, hx⟩).symm)
          · have hx4 : x = 4 := Fin.ext (by omega)
            subst hx4
            by_cases hy : y.val < 4
            · simp only [hx, hy, ↓reduceDIte]
              rw [hf5_lt y hy]
              exact (hbit ⟨y.val, hy⟩).symm
            · exfalso; exact hxy (Fin.ext (by omega))
      have hiff_raw := T11_type1111_iff_d4Specs a b_ c d ⟨mVal, hmLt⟩ hab hbc hcd
      dsimp only at hiff_raw
      have hparts_eq : (fun k : Fin 4 => match k with | 0 => a | 1 => b_ | 2 => c | 3 => d) = emb := by
        funext k; fin_cases k <;> rfl
      have ht11' : isT11Fn (fun x y =>
          if x == y then false
          else if hx : x.val < 4 then
            if hy : y.val < 4 then P7.adj (emb ⟨x.val, hx⟩) (emb ⟨y.val, hy⟩)
            else !(((mVal >>> x.val) &&& 1) != 0)
          else
            if hy : y.val < 4 then (((mVal >>> y.val) &&& 1) != 0)
            else false) = true := by rwa [← hadj_eq]
      rw [← hparts_eq] at ht11'
      rcases hiff_raw.mp ht11' with ⟨g0, g1, g2, hmem_d4, hm_eq⟩
      have hmem_fold : ∀ L : List (Fin 7 × Fin 7 × Fin 7 × Fin 7 × Nat × Nat × Nat),
          (a, b_, c, d, g0, g1, g2) ∈ L → S ∈ Qbox a b_ c d g0 g1 g2 →
          S ∈ L.foldr (fun s acc => Qbox s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2 ∪ acc) ∅ := by
        intro L hm hSQ; induction L with
        | nil => cases hm
        | cons s tl ih =>
            rcases List.mem_cons.mp hm with rfl | htl
            · exact Finset.mem_union_left _ hSQ
            · exact Finset.mem_union_right _ (ih htl)
      apply hmem_fold d4Specs hmem_d4
      refine Finset.mem_image.mpr ⟨((u 0, u 1), (u 2, u 3)), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hu_nev 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hup 0⟩⟩,
          Finset.mem_erase.mpr ⟨hu_nev 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hup 1⟩⟩⟩,
         Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hu_nev 2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hup 2⟩⟩,
          Finset.mem_erase.mpr ⟨hu_nev 3, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hup 3⟩⟩⟩⟩, ?_⟩, hS_eq⟩
      rcases hm_eq with h | h | h <;> simp [isGoodMask4, mVal, h]
    have hfold_le : ∀ L : List (Fin 7 × Fin 7 × Fin 7 × Fin 7 × Nat × Nat × Nat),
        (L.foldr (fun s acc => Qbox s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2 ∪ acc) ∅).card ≤
        (L.map fun s => (Qbox s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2).card).sum := by
      intro L; induction L with
      | nil => simp
      | cons s tl ih =>
          simp only [List.foldr_cons, List.map_cons, List.sum_cons]
          exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left ih _)
    have hmeta : ∀ s ∈ d4Specs, let (a, b_, c, d, g0, g1, g2) := s
        a < b_ ∧ b_ < c ∧ c < d ∧ g0 < 16 ∧ g1 < 16 ∧ g2 < 16 ∧ g0 ≠ g1 ∧ g0 ≠ g2 ∧ g1 ≠ g2 := fun ⟨a, b_, c, d, g0, g1, g2⟩ hs =>
      d4Specs_meta a b_ c d g0 g1 g2 hs
    have hsum_le : ∀ L : List (Fin 7 × Fin 7 × Fin 7 × Fin 7 × Nat × Nat × Nat),
        (∀ s ∈ L, let (a, b_, c, d, g0, g1, g2) := s
          a < b_ ∧ b_ < c ∧ c < d ∧ g0 < 16 ∧ g1 < 16 ∧ g2 < 16 ∧ g0 ≠ g1 ∧ g0 ≠ g2 ∧ g1 ≠ g2) →
        24 * ((L.map fun s => (Qbox s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2).card).sum : ℝ) ≤
        (n : ℝ) ^ 4 * (L.map fun (a, b_, c, d, g0, g1, g2) =>
          24 * wReal P a * wReal P b_ * wReal P c * wReal P d *
            (maskFac4R (outFrac T P v) a b_ c d g0 + maskFac4R (outFrac T P v) a b_ c d g1 + maskFac4R (outFrac T P v) a b_ c d g2)).sum := by
      intro L hL; induction L with
      | nil => simp
      | cons s tl ih =>
          rcases s with ⟨a, b_, c, d, g0, g1, g2⟩
          have hm := hL _ (List.mem_cons_self)
          have htl := ih (fun s' hs' => hL s' (List.mem_cons_of_mem _ hs'))
          rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Nat.cast_add, mul_add, mul_add]
          have hq := (card_1111_goodMask_le hn T P v hm.1 hm.2.1 hm.2.2.1 g0 g1 g2
            hm.2.2.2.1 hm.2.2.2.2.1 hm.2.2.2.2.2.1 hm.2.2.2.2.2.2.1 hm.2.2.2.2.2.2.2.1 hm.2.2.2.2.2.2.2.2).1
          have himg : ((Qbox a b_ c d g0 g1 g2).card : ℝ) ≤
              (((((P.goodFiber a).erase v ×ˢ (P.goodFiber b_).erase v) ×ˢ
                 ((P.goodFiber c).erase v ×ˢ (P.goodFiber d).erase v)).filter
                fun q => isGoodMask4 T v q.1.1 q.1.2 q.2.1 q.2.2 g0 g1 g2 = true).card : ℝ) := by
            exact_mod_cast Finset.card_image_le
          have hhead : 24 * ((Qbox a b_ c d g0 g1 g2).card : ℝ) ≤
              (n : ℝ) ^ 4 * (24 * wReal P a * wReal P b_ * wReal P c * wReal P d *
                (maskFac4R (outFrac T P v) a b_ c d g0 + maskFac4R (outFrac T P v) a b_ c d g1 + maskFac4R (outFrac T P v) a b_ c d g2)) := by
            linarith [show (n : ℝ) ^ 4 * (24 * wReal P a * wReal P b_ * wReal P c * wReal P d *
                (maskFac4R (outFrac T P v) a b_ c d g0 + maskFac4R (outFrac T P v) a b_ c d g1 + maskFac4R (outFrac T P v) a b_ c d g2)) =
              24 * ((n : ℝ) ^ 4 * (wReal P a * wReal P b_ * wReal P c * wReal P d *
                (maskFac4R (outFrac T P v) a b_ c d g0 + maskFac4R (outFrac T P v) a b_ c d g1 + maskFac4R (outFrac T P v) a b_ c d g2))) by ring]
          exact add_le_add hhead htl
    have hcard_le : (Good1111.card : ℝ) ≤
        ((d4Specs.map fun s => (Qbox s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2).card).sum : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hcov) (hfold_le d4Specs)
    linarith [hsum_le d4Specs hmeta]
  -- Assemble all 3 bounds!
  have hAll_le : (degT11 T v : ℝ) ≤ (HitB.card : ℝ) + (BadArc.card : ℝ) + (Good1111.card : ℝ) + (Non1111.card : ℝ) := by
    have hnat : All4.card ≤ HitB.card + BadArc.card + Good.card := by
      calc All4.card ≤ (HitB ∪ BadArc ∪ Good).card := Finset.card_le_card hsub
        _ ≤ (HitB ∪ BadArc).card + Good.card := Finset.card_union_le _ _
        _ ≤ HitB.card + BadArc.card + Good.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    rw [hGsplit, ← Nat.add_assoc] at hnat
    have : All4.card = degT11 T v := rfl
    rw [← this]; exact_mod_cast hnat
  unfold polyFull
  linarith

/-! ### Exact Reorientation Difference Decomposition (`V` and Clean `A`) -/

/-- Exact indicator `g(S)` on a 4-subset `S` of parts `(a, b, c, d)` (`0 < a < b < c < d`):
`true` iff `v`'s arcs to `S` match one of the 3 `T₁₁` masks in `d4Specs` (equivalently, `insert v S`
would induce `T₁₁` if the crossing arcs inside `S` matched `P₇`). -/
noncomputable def isQuad0Good {n : ℕ} (T : Tournament n) (P : PartitionStats T) (v : Fin n) (S : Finset (Fin n)) : Prop :=
  (∀ u ∈ S, ∃ j : Fin 7, j ≠ 0 ∧ P.part u = some j) ∧
  (∀ u ∈ S, ∀ u' ∈ S, P.part u = P.part u' → u = u') ∧
  ∃ f : Fin 4 ↪ Fin n, Finset.univ.image f = S ∧
    let p4 (k : Fin 4) : Fin 7 := (P.part (f k)).getD 0
    let adjG : Fin 5 → Fin 5 → Bool := fun x y =>
      if x == y then false
      else if hx : x.val < 4 then
        if hy : y.val < 4 then P7.adj (p4 ⟨x.val, hx⟩) (p4 ⟨y.val, hy⟩)
        else T.adj (f ⟨x.val, hx⟩) v
      else if hy : y.val < 4 then T.adj v (f ⟨y.val, hy⟩)
      else false
    isT11Fn adjG = true

/-- Helper: on any 4-subset `S` disjoint from `badNeighV T P 0 v`, `T` and `reorientVert T P 0 v`
induce identical sub-tournaments on `insert v S`. -/
lemma reorientVert_induces_iff_of_disjoint {n : ℕ} (T : Tournament n) (P : PartitionStats T) (v : Fin n)
    {S : Finset (Fin n)} (hSsub : S ⊆ (Finset.univ : Finset (Fin n)).erase v)
    (hdisj : Disjoint S (badNeighV T P 0 v)) :
    T.Induces T11 (insert v S) ↔ (reorientVert T P 0 v).Induces T11 (insert v S) := by
  have hadj_eq : ∀ a ∈ insert v S, ∀ b ∈ insert v S, (reorientVert T P 0 v).adj a b = T.adj a b := by
    intro a ha b hb
    have hnotbad : ∀ u ∈ S, match P.part u with | some j => j ≠ 0 → T.adj v u = P7.adj 0 j | none => True := by
      intro u hu
      have hnotin : u ∉ badNeighV T P 0 v := Finset.disjoint_left.mp hdisj hu
      cases hp : P.part u with
      | none => trivial
      | some j =>
          intro hj0
          by_contra hne
          exact hnotin (Finset.mem_filter.mpr ⟨hSsub hu, by simp [hp, hj0, hne]⟩)
    unfold reorientVert
    dsimp only
    by_cases hab : a = b
    · subst hab; simp [T.irrefl]
    · simp only [hab, ↓reduceIte]
      by_cases hav : a = v
      · subst hav; simp only [↓reduceIte]
        have hbS : b ∈ S := (Finset.mem_insert.mp hb).resolve_left (Ne.symm hab)
        have hnb := hnotbad b hbS
        cases hp : P.part b with
        | none => rfl
        | some j =>
            rw [hp] at hnb
            dsimp only
            split_ifs with hj
            · exact (hnb hj).symm
            · rfl
      · by_cases hbv : b = v
        · subst b; simp only [hav, ↓reduceIte]
          have haS : a ∈ S := (Finset.mem_insert.mp ha).resolve_left hav
          have hnb := hnotbad a haS
          cases hp : P.part a with
          | none => rfl
          | some j =>
              rw [hp] at hnb
              dsimp only
              split_ifs with hj
              · have h1 := hnb hj
                have hne_av : v ≠ a := Ne.symm hav
                rcases T.total_cases v a hne_av with ⟨t1, t2⟩ | ⟨t1, t2⟩ <;>
                  rcases P7.total_cases 0 j (Ne.symm hj) with ⟨p1, p2⟩ | ⟨p1, p2⟩
                · rw [t2, p2]
                · rw [t1, p1] at h1; cases h1
                · rw [t1, p1] at h1; cases h1
                · rw [t2, p2]
              · rfl
        · simp [hav, hbv]
  constructor
  · rintro ⟨f, ⟨hf_inj, hf_adj⟩, hf_img⟩
    refine ⟨f, ⟨hf_inj, fun i j => ?_⟩, hf_img⟩
    have hi : f i ∈ insert v S := hf_img ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)
    have hj : f j ∈ insert v S := hf_img ▸ Finset.mem_image_of_mem f (Finset.mem_univ j)
    rw [hadj_eq (f i) hi (f j) hj]; exact hf_adj i j
  · rintro ⟨f, ⟨hf_inj, hf_adj⟩, hf_img⟩
    refine ⟨f, ⟨hf_inj, fun i j => ?_⟩, hf_img⟩
    have hi : f i ∈ insert v S := hf_img ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)
    have hj : f j ∈ insert v S := hf_img ▸ Finset.mem_image_of_mem f (Finset.mem_univ j)
    rw [← hadj_eq (f i) hi (f j) hj]; exact hf_adj i j

/-- Helper: for any clean `1-1-1-1` 4-subset `S` with `0 ∉ parts(S)`, `reorientVert T P 0 v`
ALWAYS induces `T₁₁` on `insert v S` (since all 10 arcs match `P₇` on 5 distinct vertices!). -/
lemma reorientVert_induces_T11_of_clean_quad0 {n : ℕ} (T : Tournament n) (P : PartitionStats T) (v : Fin n)
    {S : Finset (Fin n)} (hSgood : S ∈ good4Set T P v)
    (hno0 : ∀ u ∈ S, ∃ j : Fin 7, j ≠ 0 ∧ P.part u = some j)
    (hinj : ∀ u ∈ S, ∀ u' ∈ S, P.part u = P.part u' → u = u') :
    (reorientVert T P 0 v).Induces T11 (insert v S) := by
  rcases Finset.mem_filter.mp hSgood with ⟨hS4, _, hSclean⟩
  rcases Finset.mem_powersetCard.mp hS4 with ⟨hSsub, hScard⟩
  have hvNot : v ∉ S := fun hv => (Finset.mem_erase.mp (hSsub hv)).1 rfl
  let pmap : Fin n → Fin 7 := fun u => if u = v then 0 else (P.part u).getD 0
  have hcard5 : (insert v S).card = 5 := by rw [Finset.card_insert_of_notMem hvNot, hScard]
  have hpmap_inj : Set.InjOn pmap ((insert v S : Finset (Fin n)) : Set (Fin n)) := by
    intro x hx y hy heq
    have hx' := Finset.mem_insert.mp (Finset.mem_coe.mp hx)
    have hy' := Finset.mem_insert.mp (Finset.mem_coe.mp hy)
    rcases hx' with hxv | hxS <;> rcases hy' with hyv | hyS
    · exact hxv.trans hyv.symm
    · rcases hno0 y hyS with ⟨jy, hjy0, hpy⟩
      have hyv : y ≠ v := fun h => hvNot (h ▸ hyS)
      rw [hxv] at heq; simp [pmap, hyv, hpy] at heq; exact absurd heq.symm hjy0
    · rcases hno0 x hxS with ⟨jx, hjx0, hpx⟩
      have hxv : x ≠ v := fun h => hvNot (h ▸ hxS)
      rw [hyv] at heq; simp [pmap, hxv, hpx] at heq; exact absurd heq hjx0
    · rcases hno0 x hxS with ⟨jx, _, hpx⟩
      rcases hno0 y hyS with ⟨jy, _, hpy⟩
      have hxv : x ≠ v := fun h => hvNot (h ▸ hxS)
      have hyv : y ≠ v := fun h => hvNot (h ▸ hyS)
      simp [pmap, hxv, hyv, hpx, hpy] at heq
      exact hinj x hxS y hyS (by rw [hpx, hpy, heq])
  have himg_card : ((insert v S).image pmap).card = 5 := by
    rw [Finset.card_image_of_injOn hpmap_inj, hcard5]
  rcases P7_subset5_induces_T11 ((insert v S).image pmap) himg_card with ⟨e, ⟨he_inj, he_adj⟩, he_img⟩
  have hpull : ∀ k : Fin 5, ∃ u ∈ insert v S, pmap u = e k := fun k =>
    Finset.mem_image.mp (he_img ▸ Finset.mem_image_of_mem e (Finset.mem_univ k))
  choose f hfM hfp using hpull
  have hf_inj : Function.Injective f := fun a b hab => he_inj (by rw [← hfp a, ← hfp b, hab])
  refine ⟨f, ⟨hf_inj, fun a b => ?_⟩, ?_⟩
  · by_cases hab : a = b
    · subst hab; rw [T11.irrefl, (reorientVert T P 0 v).irrefl]
    · have hpne : pmap (f a) ≠ pmap (f b) := by rw [hfp a, hfp b]; exact he_inj.ne hab
      rw [he_adj a b, ← hfp a, ← hfp b]
      rcases Finset.mem_insert.mp (hfM a) with ha | haS <;>
        rcases Finset.mem_insert.mp (hfM b) with hb | hbS
      · exfalso; exact hab (hf_inj (ha.trans hb.symm))
      · rcases hno0 (f b) hbS with ⟨jb, hjb0, hpb⟩
        have hbv : f b ≠ v := fun h => hvNot (h ▸ hbS)
        rw [ha]; simp [reorientVert, hbv.symm, hbv, hpb, hjb0, pmap]
      · rcases hno0 (f a) haS with ⟨ja, hja0, hpa⟩
        have hav : f a ≠ v := fun h => hvNot (h ▸ haS)
        rw [hb]; simp [reorientVert, hav, hpa, hja0, pmap]
      · rcases hno0 (f a) haS with ⟨ja, _, hpa⟩
        rcases hno0 (f b) hbS with ⟨jb, _, hpb⟩
        have hav : f a ≠ v := fun h => hvNot (h ▸ haS)
        have hbv : f b ≠ v := fun h => hvNot (h ▸ hbS)
        have hne_ab : ja ≠ jb := by simpa [pmap, hav, hbv, hpa, hpb] using hpne
        simp only [reorientVert, hf_inj.ne hab, hav, hbv, ↓reduceIte, pmap, hpa, hpb, Option.getD_some]
        exact (hSclean (f a) haS (f b) hbS ja jb hpa hpb hne_ab).symm
  · apply Finset.eq_of_subset_of_card_le
    · intro x hx; rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact hfM k
    · rw [hcard5, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]

/-- Helper: on any quad `0 < a < b < c < d`, if `q ∈ (Qa × Qb) × (Qc × Qd)` has NO vertex in `badNeighV T P 0 v`,
then `isGoodMask4 T v q.1.1 q.1.2 q.2.1 q.2.2 g0 g1 g2 = true`! -/
lemma isGoodMask4_of_disjoint_badNeigh {n : ℕ} (T : Tournament n) (P : PartitionStats T) (v : Fin n)
    {a b_ c d : Fin 7} {g0 g1 g2 : Nat} (hmem_d4 : (a, b_, c, d, g0, g1, g2) ∈ d4Specs)
    (ha0 : a ≠ 0) (hb0 : b_ ≠ 0) (hc0 : c ≠ 0) (hd0 : d ≠ 0)
    {u0 u1 u2 u3 : Fin n}
    (hu0 : u0 ∈ (P.goodFiber a).erase v) (hu1 : u1 ∈ (P.goodFiber b_).erase v)
    (hu2 : u2 ∈ (P.goodFiber c).erase v) (hu3 : u3 ∈ (P.goodFiber d).erase v)
    (hn0 : u0 ∉ badNeighV T P 0 v) (hn1 : u1 ∉ badNeighV T P 0 v)
    (hn2 : u2 ∉ badNeighV T P 0 v) (hn3 : u3 ∉ badNeighV T P 0 v) :
    isGoodMask4 T v u0 u1 u2 u3 g0 g1 g2 = true := by
  have hmeta := d4Specs_meta a b_ c d g0 g1 g2 hmem_d4
  have hab := hmeta.1; have hbc := hmeta.2.1; have hcd := hmeta.2.2.1
  have hadj : ∀ (j : Fin 7) (u : Fin n), j ≠ 0 → u ∈ (P.goodFiber j).erase v → u ∉ badNeighV T P 0 v →
      T.adj v u = P7.adj 0 j := by
    intro j u hj0 hu hnb
    have hpu : P.part u = some j := (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2
    have huv : u ≠ v := (Finset.mem_erase.mp hu).1
    by_contra hne
    exact hnb (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨huv, Finset.mem_univ _⟩, by simp [hpu, hj0, hne]⟩)
  have e0 := hadj a u0 ha0 hu0 hn0
  have e1 := hadj b_ u1 hb0 hu1 hn1
  have e2 := hadj c u2 hc0 hu2 hn2
  have e3 := hadj d u3 hd0 hu3 hn3
  unfold isGoodMask4
  rw [e0, e1, e2, e3]
  exact d4Specs_tab0 a b_ c d g0 g1 g2 hmem_d4 ha0 hb0 hc0 hd0

set_option maxHeartbeats 1600000 in
/-- Shared master reorientation inequality (used by BOTH `reorient_diff_le_polyReor_V` and
`reorient_diff_le_polyReor_A`): isolates the exact `HitB_N` and `BadArc_N` remainder sums! -/
lemma reorient_diff_master {n : ℕ} (hn : 0 < n) (T : Tournament n) (P : PartitionStats T) (v : Fin n) :
    let T' := reorientVert T P 0 v
    let N := badNeighV T P 0 v
    let All4N := (((Finset.univ : Finset (Fin n)).erase v).powersetCard 4).filter fun S => ¬ Disjoint S N
    let HitBN := All4N.filter fun S => ∃ u ∈ S, P.part u = none
    let BadArcN := All4N.filter fun S =>
      (∀ u ∈ S, (P.part u).isSome) ∧
      ∃ u ∈ S, ∃ w ∈ S, ∃ i j : Fin 7, P.part u = some i ∧ P.part w = some j ∧ i ≠ j ∧ T.adj u w ≠ P7.adj i j
    let d4No0 := d4Specs.filter fun s => s.1 != 0
    let Bad4Sum : ℕ :=
      (d4No0.map fun (a, b_, c, d, g0, g1, g2) =>
        let Qa := (P.goodFiber a).erase v; let Qb := (P.goodFiber b_).erase v
        let Qc := (P.goodFiber c).erase v; let Qd := (P.goodFiber d).erase v
        (((Qa ×ˢ Qb) ×ˢ (Qc ×ˢ Qd)).filter fun q =>
          ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)) ∈ BadArcN ∧
          isGoodMask4 T v q.1.1 q.1.2 q.2.1 q.2.2 g0 g1 g2 = false).card).sum
    let quadErr : ℝ := if P.part v = some 0 then 0 else 360 * (n : ℝ) ^ 3
    24 * ((degT11 T v : ℝ) - (degT11 T' v : ℝ)) ≤
      (n : ℝ) ^ 4 * polyReor (wReal P) (outFrac T P v) (crossFrac T P v) +
      quadErr +
      24 * (HitBN.card : ℝ) +
      24 * (∑ S ∈ BadArcN,
        ((if T.Induces T11 (insert v S) then (1 : ℝ) else 0) -
         (if T'.Induces T11 (insert v S) then (1 : ℝ) else 0))) +
      24 * (Bad4Sum : ℝ) := by
  intro T' N All4N HitBN BadArcN d4No0 Bad4Sum quadErr
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let All4 := ((Finset.univ : Finset (Fin n)).erase v).powersetCard 4
  let diffS (S : Finset (Fin n)) : ℝ :=
    (if T.Induces T11 (insert v S) then (1 : ℝ) else 0) -
    (if T'.Induces T11 (insert v S) then (1 : ℝ) else 0)
  have hdeg_diff : ((degT11 T v : ℝ) - (degT11 T' v : ℝ)) = ∑ S ∈ All4, diffS S := by
    unfold degT11
    simp only [Finset.card_filter, Nat.cast_sum, diffS, Finset.sum_sub_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
  -- Split `All4` into `Disjoint S N` (zero!) and `All4N`; then split `All4N` into `HitBN`, `BadArcN`, and `GoodN`.
  let GoodN := All4N.filter fun S =>
    (∀ u ∈ S, (P.part u).isSome) ∧
    (∀ u ∈ S, ∀ w ∈ S, ∀ i j : Fin 7, P.part u = some i → P.part w = some j → i ≠ j → T.adj u w = P7.adj i j)
  have hzero_disj : ∑ S ∈ All4.filter (fun S => Disjoint S N), diffS S = 0 := by
    apply Finset.sum_eq_zero; intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hS4, hdisj⟩
    have hiff := reorientVert_induces_iff_of_disjoint T P v (Finset.mem_powersetCard.mp hS4).1 hdisj
    dsimp only [diffS]; by_cases h : T.Induces T11 (insert v S)
    · rw [if_pos h, if_pos (hiff.mp h), sub_self]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h')), sub_self]
  have hsum_All4N : ∑ S ∈ All4, diffS S = ∑ S ∈ All4N, diffS S := by
    have hsp := Finset.sum_filter_add_sum_filter_not All4 (fun S => Disjoint S N) diffS
    rw [hzero_disj, zero_add] at hsp
    exact hsp.symm
  have hpart_All4N : ∑ S ∈ All4N, diffS S =
      (∑ S ∈ HitBN, diffS S) + (∑ S ∈ BadArcN, diffS S) + (∑ S ∈ GoodN, diffS S) := by
    have hsp1 := Finset.sum_filter_add_sum_filter_not All4N (fun S => ∃ u ∈ S, P.part u = none) diffS
    let NoB := All4N.filter (fun S => ¬ ∃ u ∈ S, P.part u = none)
    have hNoB_eq : ∀ S, S ∈ NoB ↔ S ∈ All4N ∧ ∀ u ∈ S, (P.part u).isSome := by
      intro S; simp only [NoB, Finset.mem_filter]; refine and_congr_right fun _ => ?_
      constructor
      · intro h u hu; cases hp : P.part u with
        | none => exact absurd ⟨u, hu, hp⟩ h
        | some _ => rfl
      · rintro h ⟨u, hu, hp⟩; have := h u hu; rw [hp] at this; simp at this
    have hsp2 := Finset.sum_filter_add_sum_filter_not NoB
      (fun S => ∃ u ∈ S, ∃ w ∈ S, ∃ i j : Fin 7, P.part u = some i ∧ P.part w = some j ∧ i ≠ j ∧ T.adj u w ≠ P7.adj i j) diffS
    have hBad_eq : NoB.filter (fun S => ∃ u ∈ S, ∃ w ∈ S, ∃ i j : Fin 7, P.part u = some i ∧ P.part w = some j ∧ i ≠ j ∧ T.adj u w ≠ P7.adj i j) = BadArcN := by
      ext S; simp only [Finset.mem_filter, hNoB_eq, BadArcN]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    have hGood_eq : NoB.filter (fun S => ¬ ∃ u ∈ S, ∃ w ∈ S, ∃ i j : Fin 7, P.part u = some i ∧ P.part w = some j ∧ i ≠ j ∧ T.adj u w ≠ P7.adj i j) = GoodN := by
      ext S; simp only [Finset.mem_filter, hNoB_eq, GoodN]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; refine ⟨h1, h2, fun u hu w hw i j hi hj hij => ?_⟩
        by_contra hne; exact h3 ⟨u, hu, w, hw, i, j, hi, hj, hij, hne⟩
      · rintro ⟨h1, h2, h3⟩; refine ⟨⟨h1, h2⟩, ?_⟩
        rintro ⟨u, hu, w, hw, i, j, hi, hj, hij, hne⟩; exact hne (h3 u hu w hw i j hi hj hij)
    rw [hBad_eq, hGood_eq] at hsp2
    linarith
  -- Bound `HitBN`: each term `diffS S ≤ 1`
  have hHitB_le : ∑ S ∈ HitBN, diffS S ≤ (HitBN.card : ℝ) := by
    calc ∑ S ∈ HitBN, diffS S ≤ ∑ _S ∈ HitBN, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro S _; dsimp [diffS]; split_ifs <;> norm_num
      _ = (HitBN.card : ℝ) := by simp
  -- Split `GoodN` into `Good1111_no0`, `Good1111_has0`, and `GoodNon1111`!
  -- Notice: for EVERY `S ∈ GoodN`, `S ∈ good4Set T P v` AND `¬ (∀ u ∈ S, P.part u = some 0)` (since `S` meets `N`!)
  let Good1111 := GoodN.filter fun S => ∀ u ∈ S, ∀ u' ∈ S, P.part u = P.part u' → u = u'
  let GoodNon1111 := GoodN.filter fun S => ¬ (∀ u ∈ S, ∀ u' ∈ S, P.part u = P.part u' → u = u')
  let Good1111_0 := Good1111.filter fun S => ∃ u ∈ S, P.part u = some 0
  let Good1111_no0 := Good1111.filter fun S => ¬ (∃ u ∈ S, P.part u = some 0)
  have hGood_split : ∑ S ∈ GoodN, diffS S =
      (∑ S ∈ Good1111_0, diffS S) + (∑ S ∈ Good1111_no0, diffS S) + (∑ S ∈ GoodNon1111, diffS S) := by
    have h1 := Finset.sum_filter_add_sum_filter_not GoodN (fun S => ∀ u ∈ S, ∀ u' ∈ S, P.part u = P.part u' → u = u') diffS
    have h2 := Finset.sum_filter_add_sum_filter_not Good1111 (fun S => ∃ u ∈ S, P.part u = some 0) diffS
    linarith
  -- 1. Bound `GoodNon1111` via `card_good4_T11_decomp hn T P v true`!
  have hNon_le : 24 * (∑ S ∈ GoodNon1111, diffS S) ≤ (n : ℝ) ^ 4 * (
      (∑ r : Fin 7, if r = 0 then 0 else 4 * wReal P r ^ 4 * outFrac T P v r * (1 - outFrac T P v r)) +
      (t211ASpecs.map fun (r, a, b_, ba, bb) =>
        24 * wReal P r ^ 2 * wReal P a * wReal P b_ * (outFrac T P v r * (1 - outFrac T P v r)) *
          bitFacR (outFrac T P v) a ba * bitFacR (outFrac T P v) b_ bb * crossFrac T P v r).sum +
      (t211BSpecs.map fun (r, a, b_, ba, bb) =>
        24 * wReal P r ^ 2 * wReal P a * wReal P b_ * (outFrac T P v r * (1 - outFrac T P v r)) *
          bitFacR (outFrac T P v) a ba * bitFacR (outFrac T P v) b_ bb * (1 - crossFrac T P v r)).sum +
      (∑ r : Fin 7, ∑ r2 : Fin 7, if r2 = r then 0 else
        24 * wReal P r ^ 3 * wReal P r2 *
          (if P7.adj r r2 then outFrac T P v r ^ 2 * (1 - outFrac T P v r) * (1 - outFrac T P v r2)
           else outFrac T P v r * (1 - outFrac T P v r) ^ 2 * outFrac T P v r2) *
          (crossFrac T P v r * (1 - crossFrac T P v r)))) := by
    have hdecomp := card_good4_T11_decomp hn T P v true
    simp only [↓reduceIte, true_and] at hdecomp
    let Target := ((good4Set T P v).filter fun S =>
      T.Induces T11 (insert v S) ∧ ¬ ∀ u ∈ S, P.part u = some 0).filter
      fun S => ¬ (∀ u ∈ S, ∀ u' ∈ S, P.part u = P.part u' → u = u')
    have hsum_le_card : ∑ S ∈ GoodNon1111, diffS S ≤ (Target.card : ℝ) := by
      have h1 : ∑ S ∈ GoodNon1111, diffS S ≤
          ((GoodNon1111.filter fun S => T.Induces T11 (insert v S)).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        apply Finset.sum_le_sum; intro S _; dsimp [diffS]; split_ifs <;> norm_num
      refine le_trans h1 ?_
      have hsub : GoodNon1111.filter (fun S => T.Induces T11 (insert v S)) ⊆ Target := by
        intro S hS
        rcases Finset.mem_filter.mp hS with ⟨hGN, hT11⟩
        rcases Finset.mem_filter.mp hGN with ⟨hG, hNot1111⟩
        simp only [GoodN, Finset.mem_filter] at hG
        rcases hG with ⟨hA4N, hsome, hclean⟩
        rcases Finset.mem_filter.mp hA4N with ⟨hS4, hnotDisj⟩
        have hnotAll0 : ¬ ∀ u ∈ S, P.part u = some 0 := by
          intro hall0
          apply hnotDisj; rw [Finset.disjoint_left]; intro u huS huN
          have hm := (Finset.mem_filter.mp huN).2
          rw [hall0 u huS] at hm; exact hm.1 rfl
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hS4, hsome, hclean⟩, hT11, hnotAll0⟩, hNot1111⟩
      exact_mod_cast Finset.card_le_card hsub
    linarith
  -- 2. Bound `Good1111_0` (quads with `a = 0`) and `Good1111_no0` (quads with `a ≠ 0`)!
  -- First, partition `d4Specs` into `a = 0` (`d4Has0`) and `a ≠ 0` (`d4No0`).
  let d4Has0 := d4Specs.filter fun s => s.1 == 0
  have hd4_split :
      (d4Specs.map fun (a, b_, c, d, g0, g1, g2) =>
        let gsum := maskFac4R (outFrac T P v) a b_ c d g0 + maskFac4R (outFrac T P v) a b_ c d g1 + maskFac4R (outFrac T P v) a b_ c d g2
        if a ≠ 0 ∧ b_ ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 then
          24 * wReal P a * wReal P b_ * wReal P c * wReal P d * (gsum - 1)
        else
          24 * wReal P a * wReal P b_ * wReal P c * wReal P d * gsum).sum =
      (d4Has0.map fun (a, b_, c, d, g0, g1, g2) =>
        24 * wReal P a * wReal P b_ * wReal P c * wReal P d *
          (maskFac4R (outFrac T P v) a b_ c d g0 + maskFac4R (outFrac T P v) a b_ c d g1 +
           maskFac4R (outFrac T P v) a b_ c d g2)).sum +
      (d4No0.map fun (a, b_, c, d, g0, g1, g2) =>
        24 * wReal P a * wReal P b_ * wReal P c * wReal P d *
          (maskFac4R (outFrac T P v) a b_ c d g0 + maskFac4R (outFrac T P v) a b_ c d g1 +
           maskFac4R (outFrac T P v) a b_ c d g2 - 1)).sum := by
    have hgen : ∀ (L : List (Fin 7 × Fin 7 × Fin 7 × Fin 7 × Nat × Nat × Nat))
        (f : (Fin 7 × Fin 7 × Fin 7 × Fin 7 × Nat × Nat × Nat) → ℝ),
        (L.map f).sum = ((L.filter fun s => s.1 == 0).map f).sum + ((L.filter fun s => s.1 != 0).map f).sum := by
      intro L f; induction L with
      | nil => simp
      | cons s tl ih =>
          by_cases h0 : s.1 = 0
          · simp [List.filter_cons, h0, ih]; ring
          · have hb : (s.1 == 0) = false := beq_false_of_ne h0
            have hbn : (s.1 != 0) = true := bne_iff_ne.mpr h0
            simp [List.filter_cons, hb, hbn, ih]; ring
    rw [hgen d4Specs]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine congrArg List.sum (List.map_congr_left fun s hs => ?_)
      have h0 : s.1 = 0 := beq_iff_eq.mp (List.mem_filter.mp hs).2
      rcases s with ⟨a, b_, c, d, g0, g1, g2⟩; dsimp only at h0 ⊢; simp [h0]
    · refine congrArg List.sum (List.map_congr_left fun s hs => ?_)
      have hmem := (List.mem_filter.mp hs).1
      have h0 : s.1 ≠ 0 := bne_iff_ne.mp (List.mem_filter.mp hs).2
      rcases s with ⟨a, b_, c, d, g0, g1, g2⟩; dsimp only at h0 ⊢
      have hm := d4Specs_meta a b_ c d g0 g1 g2 hmem
      have hb0 : b_ ≠ 0 := fun h => by subst h; exact absurd hm.1 (not_lt.mpr (Fin.zero_le a))
      have hc0 : c ≠ 0 := fun h => by subst h; exact absurd (lt_trans hm.1 hm.2.1) (not_lt.mpr (Fin.zero_le a))
      have hd0 : d ≠ 0 := fun h => by subst h; exact absurd (lt_trans hm.1 (lt_trans hm.2.1 hm.2.2.1)) (not_lt.mpr (Fin.zero_le a))
      simp [h0, hb0, hc0, hd0]
  -- Helper: any clean `1-1-1-1` `S ∈ good4Set T P v` maps bijectively onto a unique ordered 4-tuple
  -- in `(Qa × Qb) × (Qc × Qd)` for a unique `(a, b_, c, d, g0, g1, g2) ∈ d4Specs`, with
  -- `T.Induces T11 (insert v S) ↔ isGoodMask4 T v u0 u1 u2 u3 g0 g1 g2 = true`!
  let Qbox (a b_ c d : Fin 7) (g0 g1 g2 : Nat) : Finset (Finset (Fin n)) :=
    (((((P.goodFiber a).erase v ×ˢ (P.goodFiber b_).erase v) ×ˢ
       ((P.goodFiber c).erase v ×ˢ (P.goodFiber d).erase v)).filter
      fun q => isGoodMask4 T v q.1.1 q.1.2 q.2.1 q.2.2 g0 g1 g2 = true).image
      fun q => ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)))
  have hmeta : ∀ s ∈ d4Specs, let (a, b_, c, d, g0, g1, g2) := s
      a < b_ ∧ b_ < c ∧ c < d ∧ g0 < 16 ∧ g1 < 16 ∧ g2 < 16 ∧ g0 ≠ g1 ∧ g0 ≠ g2 ∧ g1 ≠ g2 := fun ⟨a, b_, c, d, g0, g1, g2⟩ hs =>
    d4Specs_meta a b_ c d g0 g1 g2 hs
  -- 2a. Bound `Good1111_0` via `d4Has0` (exact same cover as `h1111` in `degT11_le_polyFull`!)
  have h1111_0 : 24 * (∑ S ∈ Good1111_0, diffS S) ≤ (n : ℝ) ^ 4 * (d4Has0.map fun (a, b_, c, d, g0, g1, g2) =>
      24 * wReal P a * wReal P b_ * wReal P c * wReal P d *
        (maskFac4R (outFrac T P v) a b_ c d g0 + maskFac4R (outFrac T P v) a b_ c d g1 +
         maskFac4R (outFrac T P v) a b_ c d g2)).sum := by
    let T0 := Good1111_0.filter fun S => T.Induces T11 (insert v S)
    have hle_T0 : ∑ S ∈ Good1111_0, diffS S ≤ (T0.card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_le_sum; intro S _; dsimp [diffS]; split_ifs <;> norm_num
    have hcov : T0 ⊆ d4Has0.foldr (fun s acc => Qbox s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2 ∪ acc) ∅ := by
      intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hG0, hSind⟩
      rcases Finset.mem_filter.mp hG0 with ⟨hG1, ⟨u0_ex, hu0S, hpu0⟩⟩
      rcases Finset.mem_filter.mp hG1 with ⟨hGN, hSinj⟩
      simp only [GoodN, Finset.mem_filter] at hGN
      rcases hGN with ⟨hA4N, hSsome, hSclean⟩
      rcases Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA4N).1 with ⟨hSsub, hScard⟩
      have hvNot : v ∉ S := fun hv => (Finset.mem_erase.mp (hSsub hv)).1 rfl
      let Pset : Finset (Fin 7) := Finset.univ.filter (fun r => ∃ u ∈ S, P.part u = some r)
      have h0P : (0 : Fin 7) ∈ Pset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u0_ex, hu0S, hpu0⟩
      have hPcard : Pset.card = 4 := by
        have hbij : Pset.card = S.card := by
          refine Finset.card_bij (fun r hr => Classical.choose (Finset.mem_filter.mp hr).2) ?_ ?_ ?_
          · intro r hr; exact (Classical.choose_spec (Finset.mem_filter.mp hr).2).1
          · intro r1 hr1 r2 hr2 heq
            exact Option.some.inj ((Classical.choose_spec (Finset.mem_filter.mp hr1).2).2.symm.trans
              (heq ▸ (Classical.choose_spec (Finset.mem_filter.mp hr2).2).2))
          · intro u hu; cases hp : P.part u with
            | none => have := hSsome u hu; rw [hp] at this; simp at this
            | some r =>
                have hr : r ∈ Pset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, hp⟩
                refine ⟨r, hr, ?_⟩
                have hsp := Classical.choose_spec (Finset.mem_filter.mp hr).2
                exact hSinj _ hsp.1 u hu (hsp.2.trans hp.symm)
        rw [hbij, hScard]
      let emb : Fin 4 ↪o Fin 7 := Pset.orderEmbOfFin hPcard
      let a := emb 0; let b_ := emb 1; let c := emb 2; let d := emb 3
      have ha_zero : a = 0 := by
        have hle : a ≤ 0 := by
          have hmem0 := Pset.range_orderEmbOfFin hPcard
          have : (0 : Fin 7) ∈ Set.range emb := by rw [hmem0]; exact h0P
          rcases this with ⟨k, hk⟩
          rw [← hk]; exact emb.monotone (Fin.zero_le k)
        exact Fin.le_zero_iff.mp hle
      have hab : a < b_ := emb.strictMono (by decide)
      have hbc : b_ < c := emb.strictMono (by decide)
      have hcd : c < d := emb.strictMono (by decide)
      choose u huS hup using fun k : Fin 4 => (Finset.mem_filter.mp (Pset.orderEmbOfFin_mem hPcard k)).2
      have hu_inj : Function.Injective u := fun i j hij => emb.injective (Option.some.inj ((hup i).symm.trans (hij ▸ hup j)))
      have hu_nev : ∀ k : Fin 4, u k ≠ v := fun k hk => hvNot (hk ▸ huS k)
      have hS_eq : ({u 0, u 1, u 2, u 3} : Finset (Fin n)) = S := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> exact huS _
        · rw [hScard]; simp [hu_inj.ne (by decide : (0 : Fin 4) ≠ 1), hu_inj.ne (by decide : (0 : Fin 4) ≠ 2),
            hu_inj.ne (by decide : (0 : Fin 4) ≠ 3), hu_inj.ne (by decide : (1 : Fin 4) ≠ 2),
            hu_inj.ne (by decide : (1 : Fin 4) ≠ 3), hu_inj.ne (by decide : (2 : Fin 4) ≠ 3)]
      let f5 : Fin 5 → Fin n | 0 => u 0 | 1 => u 1 | 2 => u 2 | 3 => u 3 | 4 => v
      have hf5_inj : Function.Injective f5 := by
        intro x y hxy; fin_cases x <;> fin_cases y <;> simp [f5] at hxy ⊢ <;>
          first | rfl | exact absurd hxy (hu_inj.ne (by decide)) | exact absurd hxy (hu_nev _) | exact absurd hxy.symm (hu_nev _)
      have hf5_img : Finset.univ.image f5 = insert v S := by
        rw [← hS_eq]; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨k, rfl⟩; fin_cases k <;> simp [f5]
        · rintro (rfl | rfl | rfl | rfl | rfl)
          · exact ⟨4, rfl⟩
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
      have ht11 := (induces_T11_iff_isT11Fn T (insert v S) f5 hf5_inj hf5_img).mp hSind
      let mVal : Nat :=
        (if T.adj v (u 0) then 1 else 0) + (if T.adj v (u 1) then 2 else 0) +
        (if T.adj v (u 2) then 4 else 0) + (if T.adj v (u 3) then 8 else 0)
      have hmLt : mVal < 16 := by dsimp [mVal]; split_ifs <;> omega
      have hnot : ∀ p1 p2 : Fin n, p1 ≠ p2 → T.adj p2 p1 = !(T.adj p1 p2) := fun p1 p2 h => by
        rcases T.total_cases p1 p2 h with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> simp [a1, a2]
      have hbit : ∀ k : Fin 4, (((mVal >>> k.val) &&& 1) != 0) = T.adj v (u k) := by
        intro k; dsimp only [mVal]; rw [mask4_bit_eq]; fin_cases k <;> rfl
      have hadj_eq : (T.induced f5 hf5_inj).adj =
          fun x y =>
            if x == y then false
            else if hx : x.val < 4 then
              if hy : y.val < 4 then P7.adj (emb ⟨x.val, hx⟩) (emb ⟨y.val, hy⟩)
              else !(((mVal >>> x.val) &&& 1) != 0)
            else if hy : y.val < 4 then (((mVal >>> y.val) &&& 1) != 0) else false := by
        have hf5_lt : ∀ (k : Fin 5) (hk : k.val < 4), f5 k = u ⟨k.val, hk⟩ := fun k hk => by
          fin_cases k <;> simp only [f5] at hk ⊢ <;> first | rfl | omega
        funext x y
        by_cases hxy : x = y
        · subst hxy; simp [Tournament.induced, T.irrefl]
        · have hbeq : (x == y) = false := beq_false_of_ne hxy
          simp only [Tournament.induced, hbeq, Bool.false_eq_true, ↓reduceIte]
          by_cases hx : x.val < 4
          · by_cases hy : y.val < 4
            · simp only [hx, hy, ↓reduceDIte]
              rw [hf5_lt x hx, hf5_lt y hy]
              have hne4 : (⟨x.val, hx⟩ : Fin 4) ≠ ⟨y.val, hy⟩ := fun h => hxy (Fin.ext (Fin.mk.inj h))
              exact hSclean (u ⟨x.val, hx⟩) (huS _) (u ⟨y.val, hy⟩) (huS _) (emb _) (emb _)
                (hup _) (hup _) (emb.injective.ne hne4)
            · have hy4 : y = 4 := Fin.ext (by omega)
              subst hy4
              simp only [hx, hy, ↓reduceDIte]
              rw [hf5_lt x hx]
              exact (hnot v (u ⟨x.val, hx⟩) (Ne.symm (hu_nev _))).trans (congrArg Bool.not (hbit ⟨x.val, hx⟩).symm)
          · have hx4 : x = 4 := Fin.ext (by omega)
            subst hx4
            by_cases hy : y.val < 4
            · simp only [hx, hy, ↓reduceDIte]
              rw [hf5_lt y hy]
              exact (hbit ⟨y.val, hy⟩).symm
            · exfalso; exact hxy (Fin.ext (by omega))
      have hiff_raw := T11_type1111_iff_d4Specs a b_ c d ⟨mVal, hmLt⟩ hab hbc hcd
      dsimp only at hiff_raw
      have hparts_eq : (fun k : Fin 4 => match k with | 0 => a | 1 => b_ | 2 => c | 3 => d) = emb := by
        funext k; fin_cases k <;> rfl
      have ht11' : isT11Fn (fun x y =>
          if x == y then false
          else if hx : x.val < 4 then
            if hy : y.val < 4 then P7.adj (emb ⟨x.val, hx⟩) (emb ⟨y.val, hy⟩)
            else !(((mVal >>> x.val) &&& 1) != 0)
          else if hy : y.val < 4 then (((mVal >>> y.val) &&& 1) != 0) else false) = true := by rwa [← hadj_eq]
      rw [← hparts_eq] at ht11'
      rcases hiff_raw.mp ht11' with ⟨g0, g1, g2, hmem_d4, hm_eq⟩
      have hmem_0 : (a, b_, c, d, g0, g1, g2) ∈ d4Has0 :=
        List.mem_filter.mpr ⟨hmem_d4, by simp [ha_zero]⟩
      have hmem_fold : ∀ L : List (Fin 7 × Fin 7 × Fin 7 × Fin 7 × Nat × Nat × Nat),
          (a, b_, c, d, g0, g1, g2) ∈ L → S ∈ Qbox a b_ c d g0 g1 g2 →
          S ∈ L.foldr (fun s acc => Qbox s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2 ∪ acc) ∅ := by
        intro L hm hSQ; induction L with
        | nil => cases hm
        | cons s tl ih =>
            rcases List.mem_cons.mp hm with rfl | htl
            · exact Finset.mem_union_left _ hSQ
            · exact Finset.mem_union_right _ (ih htl)
      apply hmem_fold d4Has0 hmem_0
      refine Finset.mem_image.mpr ⟨((u 0, u 1), (u 2, u 3)), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hu_nev 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hup 0⟩⟩,
          Finset.mem_erase.mpr ⟨hu_nev 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hup 1⟩⟩⟩,
         Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hu_nev 2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hup 2⟩⟩,
          Finset.mem_erase.mpr ⟨hu_nev 3, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hup 3⟩⟩⟩⟩, ?_⟩, hS_eq⟩
      rcases hm_eq with h | h | h <;> simp [isGoodMask4, mVal, h]
    have hfold_le : ∀ L : List (Fin 7 × Fin 7 × Fin 7 × Fin 7 × Nat × Nat × Nat),
        (L.foldr (fun s acc => Qbox s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2 ∪ acc) ∅).card ≤
        (L.map fun s => (Qbox s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2).card).sum := by
      intro L; induction L with
      | nil => simp
      | cons s tl ih =>
          simp only [List.foldr_cons, List.map_cons, List.sum_cons]
          exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left ih _)
    have hsum_le : ∀ L : List (Fin 7 × Fin 7 × Fin 7 × Fin 7 × Nat × Nat × Nat),
        (∀ s ∈ L, s ∈ d4Specs) →
        24 * ((L.map fun s => (Qbox s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2).card).sum : ℝ) ≤
        (n : ℝ) ^ 4 * (L.map fun (a, b_, c, d, g0, g1, g2) =>
          24 * wReal P a * wReal P b_ * wReal P c * wReal P d *
            (maskFac4R (outFrac T P v) a b_ c d g0 + maskFac4R (outFrac T P v) a b_ c d g1 +
             maskFac4R (outFrac T P v) a b_ c d g2)).sum := by
      intro L hL; induction L with
      | nil => simp
      | cons s tl ih =>
          rcases s with ⟨a, b_, c, d, g0, g1, g2⟩
          have hm := hmeta _ (hL _ (List.mem_cons_self))
          have htl := ih (fun s' hs' => hL s' (List.mem_cons_of_mem _ hs'))
          rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Nat.cast_add, mul_add, mul_add]
          have hq := (card_1111_goodMask_le hn T P v hm.1 hm.2.1 hm.2.2.1 g0 g1 g2
            hm.2.2.2.1 hm.2.2.2.2.1 hm.2.2.2.2.2.1 hm.2.2.2.2.2.2.1 hm.2.2.2.2.2.2.2.1 hm.2.2.2.2.2.2.2.2).1
          have himg : ((Qbox a b_ c d g0 g1 g2).card : ℝ) ≤
              (((((P.goodFiber a).erase v ×ˢ (P.goodFiber b_).erase v) ×ˢ
                 ((P.goodFiber c).erase v ×ˢ (P.goodFiber d).erase v)).filter
                fun q => isGoodMask4 T v q.1.1 q.1.2 q.2.1 q.2.2 g0 g1 g2 = true).card : ℝ) := by
            exact_mod_cast Finset.card_image_le
          have hhead : 24 * ((Qbox a b_ c d g0 g1 g2).card : ℝ) ≤
              (n : ℝ) ^ 4 * (24 * wReal P a * wReal P b_ * wReal P c * wReal P d *
                (maskFac4R (outFrac T P v) a b_ c d g0 + maskFac4R (outFrac T P v) a b_ c d g1 +
                 maskFac4R (outFrac T P v) a b_ c d g2)) := by
            linarith [show (n : ℝ) ^ 4 * (24 * wReal P a * wReal P b_ * wReal P c * wReal P d *
                (maskFac4R (outFrac T P v) a b_ c d g0 + maskFac4R (outFrac T P v) a b_ c d g1 +
                 maskFac4R (outFrac T P v) a b_ c d g2)) =
              24 * ((n : ℝ) ^ 4 * (wReal P a * wReal P b_ * wReal P c * wReal P d *
                (maskFac4R (outFrac T P v) a b_ c d g0 + maskFac4R (outFrac T P v) a b_ c d g1 +
                 maskFac4R (outFrac T P v) a b_ c d g2))) by ring]
          exact add_le_add hhead htl
    have hcard_le : (T0.card : ℝ) ≤
        ((d4Has0.map fun s => (Qbox s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2).card).sum : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hcov) (hfold_le d4Has0)
    linarith [hsum_le d4Has0 (fun s hs => (List.mem_filter.mp hs).1)]
  -- 2b. EXACT equality + Bad4Sum correction on `Good1111_no0`!
  -- For EVERY `S ∈ Good1111_no0`, `T'.Induces T11 (insert v S)` is TRUE (`diffS S = 1_T(S) - 1 = -(1 - 1_T(S))`)!
  -- So `- ∑ S ∈ Good1111_no0, diffS S = #{S ∈ Good1111_no0 : ¬ T.Induces T11 (insert v S)}`!
  -- And on each quad `(a, b_, c, d, g0, g1, g2) ∈ d4No0`, every 4-tuple `q ∈ All(a,b_,c,d)` with `isGoodMask4 = false`
  -- has `S = {q.1.1, q.1.2, q.2.1, q.2.2} ∈ All4N` (by `isGoodMask4_of_disjoint_badNeigh`!), hence EITHER
  -- `S ∈ Good1111_no0` (and `¬ T.Induces T11 (insert v S)`) OR `S ∈ BadArcN`!
  have h1111_no0 : 24 * (∑ S ∈ Good1111_no0, diffS S) ≤
      (n : ℝ) ^ 4 * (d4No0.map fun (a, b_, c, d, g0, g1, g2) =>
        24 * wReal P a * wReal P b_ * wReal P c * wReal P d *
          (maskFac4R (outFrac T P v) a b_ c d g0 + maskFac4R (outFrac T P v) a b_ c d g1 +
           maskFac4R (outFrac T P v) a b_ c d g2 - 1)).sum +
      quadErr + 24 * (Bad4Sum : ℝ) := by
    let Lost := Good1111_no0.filter fun S => ¬ T.Induces T11 (insert v S)
    have hdiff_eq : ∑ S ∈ Good1111_no0, diffS S = -(Lost.card : ℝ) := by
      have hterm : ∀ S ∈ Good1111_no0, diffS S = if ¬ T.Induces T11 (insert v S) then (-1 : ℝ) else 0 := by
        intro S hS
        rcases Finset.mem_filter.mp hS with ⟨hG1, hno0⟩
        rcases Finset.mem_filter.mp hG1 with ⟨hGN, hSinj⟩
        simp only [GoodN, Finset.mem_filter] at hGN
        rcases hGN with ⟨hA4N, hSsome, hSclean⟩
        have hSgood : S ∈ good4Set T P v := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hA4N).1, hSsome, hSclean⟩
        have hno0' : ∀ u ∈ S, ∃ j : Fin 7, j ≠ 0 ∧ P.part u = some j := fun u hu => by
          cases hp : P.part u with
          | none => have := hSsome u hu; rw [hp] at this; simp at this
          | some j => exact ⟨j, fun hj0 => hno0 ⟨u, hu, hj0 ▸ hp⟩, rfl⟩
        have hT' : T'.Induces T11 (insert v S) := reorientVert_induces_T11_of_clean_quad0 T P v hSgood hno0' hSinj
        dsimp only [diffS]; rw [if_pos hT']
        by_cases hT : T.Induces T11 (insert v S) <;> simp [hT]
      rw [Finset.sum_congr rfl hterm]
      simp only [Lost, Finset.card_filter, Nat.cast_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
    -- On each `(a, b_, c, d, g0, g1, g2) ∈ d4No0`, count `FailBox = {q ∈ Qa×Qb×Qc×Qd | isGoodMask4 = false}`.
    -- Split `FailBox` into `FailGood` (`{q} ∈ Good1111_no0`) and `FailBad` (`{q} ∈ BadArcN`):
    -- `FailGood` injects into `Lost` (distinct quads give disjoint sets of `S` since `(a,b_,c,d)` is recovered from `S`!),
    -- so `∑_{d4No0} |FailGood| ≤ |Lost|`, while `∑_{d4No0} |FailBad| = Bad4Sum`!
    let FailBox (a b_ c d : Fin 7) (g0 g1 g2 : Nat) : Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
      ((((P.goodFiber a).erase v ×ˢ (P.goodFiber b_).erase v) ×ˢ
        ((P.goodFiber c).erase v ×ˢ (P.goodFiber d).erase v)).filter
        fun q => isGoodMask4 T v q.1.1 q.1.2 q.2.1 q.2.2 g0 g1 g2 = false)
    let FailGood (a b_ c d : Fin 7) (g0 g1 g2 : Nat) : Finset (Finset (Fin n)) :=
      ((FailBox a b_ c d g0 g1 g2).filter fun q =>
        ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)) ∉ BadArcN).image
        fun q => ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n))
    have hfail_card_le : ∀ s ∈ d4No0, let (a, b_, c, d, g0, g1, g2) := s
        (FailBox a b_ c d g0 g1 g2).card ≤
          (FailGood a b_ c d g0 g1 g2).card +
          (((((P.goodFiber a).erase v ×ˢ (P.goodFiber b_).erase v) ×ˢ
             ((P.goodFiber c).erase v ×ˢ (P.goodFiber d).erase v)).filter fun q =>
            ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)) ∈ BadArcN ∧
            isGoodMask4 T v q.1.1 q.1.2 q.2.1 q.2.2 g0 g1 g2 = false).card) := by
      intro s hs
      rcases s with ⟨a, b_, c, d, g0, g1, g2⟩
      have hm := hmeta _ (List.mem_filter.mp hs).1
      have hsp := card_filter_add_not
        (s := FailBox a b_ c d g0 g1 g2) (p := fun q => ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)) ∈ BadArcN)
      have hbad_eq : (FailBox a b_ c d g0 g1 g2).filter (fun q => ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)) ∈ BadArcN) =
          ((((P.goodFiber a).erase v ×ˢ (P.goodFiber b_).erase v) ×ˢ
            ((P.goodFiber c).erase v ×ˢ (P.goodFiber d).erase v)).filter fun q =>
            ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)) ∈ BadArcN ∧
            isGoodMask4 T v q.1.1 q.1.2 q.2.1 q.2.2 g0 g1 g2 = false) := by
        ext q; simp only [FailBox, Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h3, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
      have hgood_inj : Set.InjOn (fun q : (Fin n × Fin n) × (Fin n × Fin n) => ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)))
          ((FailBox a b_ c d g0 g1 g2).filter fun q => ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)) ∉ BadArcN : Set _) := by
        intro q1 hq1 q2 hq2 heq
        have hp1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq1).1).1
        have hp2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq2).1).1
        simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, PartitionStats.goodFiber] at hp1 hp2
        have hpick : ∀ x ∈ ({q2.1.1, q2.1.2, q2.2.1, q2.2.2} : Finset (Fin n)),
            (P.part x = some a → x = q2.1.1) ∧ (P.part x = some b_ → x = q2.1.2) ∧
            (P.part x = some c → x = q2.2.1) ∧ (P.part x = some d → x = q2.2.2) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;>
            first | rfl | exact absurd (Option.some.inj (by rw [← h, hp2.1.1.2])) (ne_of_lt hm.1)
                  | exact absurd (Option.some.inj (by rw [← h, hp2.1.1.2])) (ne_of_lt (lt_trans hm.1 hm.2.1))
                  | exact absurd (Option.some.inj (by rw [← h, hp2.1.1.2])) (ne_of_lt (lt_trans hm.1 (lt_trans hm.2.1 hm.2.2.1)))
                  | exact absurd (Option.some.inj (by rw [← h, hp2.1.2.2])) (ne_of_gt hm.1)
                  | exact absurd (Option.some.inj (by rw [← h, hp2.1.2.2])) (ne_of_lt hm.2.1)
                  | exact absurd (Option.some.inj (by rw [← h, hp2.1.2.2])) (ne_of_lt (lt_trans hm.2.1 hm.2.2.1))
                  | exact absurd (Option.some.inj (by rw [← h, hp2.2.1.2])) (ne_of_gt (lt_trans hm.1 hm.2.1))
                  | exact absurd (Option.some.inj (by rw [← h, hp2.2.1.2])) (ne_of_gt hm.2.1)
                  | exact absurd (Option.some.inj (by rw [← h, hp2.2.1.2])) (ne_of_lt hm.2.2.1)
                  | exact absurd (Option.some.inj (by rw [← h, hp2.2.2.2])) (ne_of_gt (lt_trans hm.1 (lt_trans hm.2.1 hm.2.2.1)))
                  | exact absurd (Option.some.inj (by rw [← h, hp2.2.2.2])) (ne_of_gt (lt_trans hm.2.1 hm.2.2.1))
                  | exact absurd (Option.some.inj (by rw [← h, hp2.2.2.2])) (ne_of_gt hm.2.2.1)
        dsimp only at heq
        have e0 := (hpick q1.1.1 (heq ▸ by simp)).1 hp1.1.1.2
        have e1 := (hpick q1.1.2 (heq ▸ by simp)).2.1 hp1.1.2.2
        have e2 := (hpick q1.2.1 (heq ▸ by simp)).2.2.1 hp1.2.1.2
        have e3 := (hpick q1.2.2 (heq ▸ by simp)).2.2.2 hp1.2.2.2
        exact Prod.ext (Prod.ext e0 e1) (Prod.ext e2 e3)
      have hcard_img := Finset.card_image_of_injOn hgood_inj
      rw [hbad_eq] at hsp
      change (FailGood a b_ c d g0 g1 g2).card = _ at hcard_img
      omega
    -- Every `FailGood s` (`s ∈ d4No0`) is a subset of `Lost`, and distinct `s ∈ d4No0` give pairwise disjoint `FailGood s`!
    have hFG_sub : ∀ s ∈ d4No0, FailGood s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2 ⊆ Lost := by
      intro s hs S hS
      rcases s with ⟨a, b_, c, d, g0, g1, g2⟩
      have hd4 := (List.mem_filter.mp hs).1
      have ha0 : a ≠ 0 := bne_iff_ne.mp (List.mem_filter.mp hs).2
      have hm := hmeta _ hd4
      have hb0 : b_ ≠ 0 := fun h => by subst h; exact absurd hm.1 (not_lt.mpr (Fin.zero_le a))
      have hc0 : c ≠ 0 := fun h => by subst h; exact absurd (lt_trans hm.1 hm.2.1) (not_lt.mpr (Fin.zero_le a))
      have hd0 : d ≠ 0 := fun h => by subst h; exact absurd (lt_trans hm.1 (lt_trans hm.2.1 hm.2.2.1)) (not_lt.mpr (Fin.zero_le a))
      rcases Finset.mem_image.mp hS with ⟨q, hq, rfl⟩
      rcases Finset.mem_filter.mp hq with ⟨hqF, hnotBad⟩
      rcases Finset.mem_filter.mp hqF with ⟨hqP, hmaskF⟩
      rcases Finset.mem_product.mp hqP with ⟨hq12, hq34⟩
      rcases Finset.mem_product.mp hq12 with ⟨hu0, hu1⟩
      rcases Finset.mem_product.mp hq34 with ⟨hu2, hu3⟩
      have hpu0 : P.part q.1.1 = some a := (Finset.mem_filter.mp (Finset.mem_erase.mp hu0).2).2
      have hpu1 : P.part q.1.2 = some b_ := (Finset.mem_filter.mp (Finset.mem_erase.mp hu1).2).2
      have hpu2 : P.part q.2.1 = some c := (Finset.mem_filter.mp (Finset.mem_erase.mp hu2).2).2
      have hpu3 : P.part q.2.2 = some d := (Finset.mem_filter.mp (Finset.mem_erase.mp hu3).2).2
      have hne01 : q.1.1 ≠ q.1.2 := fun h => ne_of_lt hm.1 (Option.some.inj (hpu0.symm.trans (h ▸ hpu1)))
      have hne02 : q.1.1 ≠ q.2.1 := fun h => ne_of_lt (lt_trans hm.1 hm.2.1) (Option.some.inj (hpu0.symm.trans (h ▸ hpu2)))
      have hne03 : q.1.1 ≠ q.2.2 := fun h => ne_of_lt (lt_trans hm.1 (lt_trans hm.2.1 hm.2.2.1)) (Option.some.inj (hpu0.symm.trans (h ▸ hpu3)))
      have hne12 : q.1.2 ≠ q.2.1 := fun h => ne_of_lt hm.2.1 (Option.some.inj (hpu1.symm.trans (h ▸ hpu2)))
      have hne13 : q.1.2 ≠ q.2.2 := fun h => ne_of_lt (lt_trans hm.2.1 hm.2.2.1) (Option.some.inj (hpu1.symm.trans (h ▸ hpu3)))
      have hne23 : q.2.1 ≠ q.2.2 := fun h => ne_of_lt hm.2.2.1 (Option.some.inj (hpu2.symm.trans (h ▸ hpu3)))
      have hS4 : ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)) ∈ ((Finset.univ : Finset (Fin n)).erase v).powersetCard 4 := by
        rw [Finset.mem_powersetCard]
        refine ⟨fun x hx => ?_, by simp [hne01, hne02, hne03, hne12, hne13, hne23]⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu0).1, Finset.mem_univ _⟩
        · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu1).1, Finset.mem_univ _⟩
        · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu2).1, Finset.mem_univ _⟩
        · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu3).1, Finset.mem_univ _⟩
      have hnotDisj : ¬ Disjoint ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)) N := by
        intro hd
        have ht := isGoodMask4_of_disjoint_badNeigh T P v hd4 ha0 hb0 hc0 hd0 hu0 hu1 hu2 hu3
          (Finset.disjoint_left.mp hd (by simp)) (Finset.disjoint_left.mp hd (by simp))
          (Finset.disjoint_left.mp hd (by simp)) (Finset.disjoint_left.mp hd (by simp))
        rw [ht] at hmaskF; cases hmaskF
      have hA4N : ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)) ∈ All4N :=
        Finset.mem_filter.mpr ⟨hS4, hnotDisj⟩
      have hsome : ∀ x ∈ ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)), (P.part x).isSome := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> simp [hpu0, hpu1, hpu2, hpu3]
      have hclean : ∀ u ∈ ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)),
          ∀ w ∈ ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)),
          ∀ i j : Fin 7, P.part u = some i → P.part w = some j → i ≠ j → T.adj u w = P7.adj i j := by
        intro u hu w hw i j hpi hpj hij
        by_contra hne
        exact hnotBad (Finset.mem_filter.mpr ⟨hA4N, hsome, u, hu, w, hw, i, j, hpi, hpj, hij, hne⟩)
      have hSinj : ∀ x ∈ ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)),
          ∀ y ∈ ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)), P.part x = P.part y → x = y := by
        intro x hx y hy hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
        all_goals first
          | rfl
          | exact absurd (Option.some.inj (by rw [← hpu0, hxy, hpu1])) (ne_of_lt hm.1)
          | exact absurd (Option.some.inj (by rw [← hpu0, hxy, hpu2])) (ne_of_lt (lt_trans hm.1 hm.2.1))
          | exact absurd (Option.some.inj (by rw [← hpu0, hxy, hpu3])) (ne_of_lt (lt_trans hm.1 (lt_trans hm.2.1 hm.2.2.1)))
          | exact absurd (Option.some.inj (by rw [← hpu1, hxy, hpu0])) (ne_of_gt hm.1)
          | exact absurd (Option.some.inj (by rw [← hpu1, hxy, hpu2])) (ne_of_lt hm.2.1)
          | exact absurd (Option.some.inj (by rw [← hpu1, hxy, hpu3])) (ne_of_lt (lt_trans hm.2.1 hm.2.2.1))
          | exact absurd (Option.some.inj (by rw [← hpu2, hxy, hpu0])) (ne_of_gt (lt_trans hm.1 hm.2.1))
          | exact absurd (Option.some.inj (by rw [← hpu2, hxy, hpu1])) (ne_of_gt hm.2.1)
          | exact absurd (Option.some.inj (by rw [← hpu2, hxy, hpu3])) (ne_of_lt hm.2.2.1)
          | exact absurd (Option.some.inj (by rw [← hpu3, hxy, hpu0])) (ne_of_gt (lt_trans hm.1 (lt_trans hm.2.1 hm.2.2.1)))
          | exact absurd (Option.some.inj (by rw [← hpu3, hxy, hpu1])) (ne_of_gt (lt_trans hm.2.1 hm.2.2.1))
          | exact absurd (Option.some.inj (by rw [← hpu3, hxy, hpu2])) (ne_of_gt hm.2.2.1)
      have hno0 : ¬ ∃ x ∈ ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)), P.part x = some 0 := by
        rintro ⟨x, hx, hx0⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact ha0 (Option.some.inj (hpu0.symm.trans hx0))
        · exact hb0 (Option.some.inj (hpu1.symm.trans hx0))
        · exact hc0 (Option.some.inj (hpu2.symm.trans hx0))
        · exact hd0 (Option.some.inj (hpu3.symm.trans hx0))
      -- Also `¬ T.Induces T11 (insert v S)` since `isGoodMask4 = false` and `S` is clean!
      have hnotT11 : ¬ T.Induces T11 (insert v ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n))) := by
        intro hT11
        let f5 : Fin 5 → Fin n | 0 => q.1.1 | 1 => q.1.2 | 2 => q.2.1 | 3 => q.2.2 | 4 => v
        have hnev0 : q.1.1 ≠ v := (Finset.mem_erase.mp hu0).1
        have hnev1 : q.1.2 ≠ v := (Finset.mem_erase.mp hu1).1
        have hnev2 : q.2.1 ≠ v := (Finset.mem_erase.mp hu2).1
        have hnev3 : q.2.2 ≠ v := (Finset.mem_erase.mp hu3).1
        have hf5_inj : Function.Injective f5 := by
          intro x y hxy; fin_cases x <;> fin_cases y <;> simp [f5] at hxy ⊢ <;>
            first | rfl | exact absurd hxy hne01 | exact absurd hxy.symm hne01 | exact absurd hxy hne02 | exact absurd hxy.symm hne02 |
                    exact absurd hxy hne03 | exact absurd hxy.symm hne03 | exact absurd hxy hne12 | exact absurd hxy.symm hne12 |
                    exact absurd hxy hne13 | exact absurd hxy.symm hne13 | exact absurd hxy hne23 | exact absurd hxy.symm hne23 |
                    exact absurd hxy hnev0 | exact absurd hxy.symm hnev0 | exact absurd hxy hnev1 | exact absurd hxy.symm hnev1 |
                    exact absurd hxy hnev2 | exact absurd hxy.symm hnev2 | exact absurd hxy hnev3 | exact absurd hxy.symm hnev3
        have hf5_img : Finset.univ.image f5 = insert v ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)) := by
          ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨k, rfl⟩; fin_cases k <;> simp [f5]
          · rintro (rfl | rfl | rfl | rfl | rfl)
            · exact ⟨4, rfl⟩
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
            · exact ⟨3, rfl⟩
        have ht11 := (induces_T11_iff_isT11Fn T _ f5 hf5_inj hf5_img).mp hT11
        let mVal : Nat :=
          (if T.adj v q.1.1 then 1 else 0) + (if T.adj v q.1.2 then 2 else 0) +
          (if T.adj v q.2.1 then 4 else 0) + (if T.adj v q.2.2 then 8 else 0)
        have hmLt : mVal < 16 := by dsimp [mVal]; split_ifs <;> omega
        have hnot : ∀ p1 p2 : Fin n, p1 ≠ p2 → T.adj p2 p1 = !(T.adj p1 p2) := fun p1 p2 h => by
          rcases T.total_cases p1 p2 h with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> simp [a1, a2]
        have hbit : ∀ k : Fin 4, (((mVal >>> k.val) &&& 1) != 0) = T.adj v (f5 ⟨k.val, by omega⟩) := by
          intro k; dsimp only [mVal]; rw [mask4_bit_eq]; fin_cases k <;> rfl
        let parts4 : Fin 4 → Fin 7 | 0 => a | 1 => b_ | 2 => c | 3 => d
        have hadj_eq : (T.induced f5 hf5_inj).adj =
            fun x y =>
              if x == y then false
              else if hx : x.val < 4 then
                if hy : y.val < 4 then P7.adj (parts4 ⟨x.val, hx⟩) (parts4 ⟨y.val, hy⟩)
                else !(((mVal >>> x.val) &&& 1) != 0)
              else if hy : y.val < 4 then (((mVal >>> y.val) &&& 1) != 0) else false := by
          funext x y
          by_cases hxy : x = y
          · subst hxy; simp [Tournament.induced, T.irrefl]
          · have hbeq : (x == y) = false := beq_false_of_ne hxy
            simp only [Tournament.induced, hbeq, Bool.false_eq_true, ↓reduceIte]
            by_cases hx : x.val < 4
            · by_cases hy : y.val < 4
              · simp only [hx, hy, ↓reduceDIte]
                have hne4 : (⟨x.val, hx⟩ : Fin 4) ≠ ⟨y.val, hy⟩ := fun h => hxy (Fin.ext (Fin.mk.inj h))
                let u4 : Fin 4 → Fin n | 0 => q.1.1 | 1 => q.1.2 | 2 => q.2.1 | 3 => q.2.2
                have hf5_lt : ∀ (k : Fin 5) (hk : k.val < 4), f5 k = u4 ⟨k.val, hk⟩ := fun k hk => by
                  fin_cases k <;> simp only [f5, u4] at hk ⊢ <;> first | rfl | omega
                have hu4S : ∀ k : Fin 4, u4 k ∈ ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)) := fun k => by
                  fin_cases k <;> simp [u4]
                have hu4p : ∀ k : Fin 4, P.part (u4 k) = some (parts4 k) := fun k => by
                  fin_cases k <;> simp [u4, parts4, hpu0, hpu1, hpu2, hpu3]
                have hp4_inj : Function.Injective parts4 := by
                  intro i j hij; fin_cases i <;> fin_cases j <;> simp [parts4] at hij ⊢ <;>
                    first | rfl | exact absurd hij (ne_of_lt hm.1)
                          | exact absurd hij (ne_of_lt (lt_trans hm.1 hm.2.1))
                          | exact absurd hij (ne_of_lt (lt_trans hm.1 (lt_trans hm.2.1 hm.2.2.1)))
                          | exact absurd hij (ne_of_gt hm.1)
                          | exact absurd hij (ne_of_lt hm.2.1)
                          | exact absurd hij (ne_of_lt (lt_trans hm.2.1 hm.2.2.1))
                          | exact absurd hij (ne_of_gt (lt_trans hm.1 hm.2.1))
                          | exact absurd hij (ne_of_gt hm.2.1)
                          | exact absurd hij (ne_of_lt hm.2.2.1)
                          | exact absurd hij (ne_of_gt (lt_trans hm.1 (lt_trans hm.2.1 hm.2.2.1)))
                          | exact absurd hij (ne_of_gt (lt_trans hm.2.1 hm.2.2.1))
                          | exact absurd hij (ne_of_gt hm.2.2.1)
                rw [hf5_lt x hx, hf5_lt y hy]
                exact hclean _ (hu4S _) _ (hu4S _) _ _ (hu4p _) (hu4p _) (hp4_inj.ne hne4)
              · have hy4 : y = 4 := Fin.ext (by omega)
                subst hy4
                simp only [hx, hy, ↓reduceDIte]
                fin_cases x <;> simp only [f5, Fin.val_zero, Fin.val_one, Fin.val_two] at hx ⊢
                · exact (hnot v q.1.1 (Ne.symm hnev0)).trans (congrArg Bool.not (hbit 0).symm)
                · exact (hnot v q.1.2 (Ne.symm hnev1)).trans (congrArg Bool.not (hbit 1).symm)
                · exact (hnot v q.2.1 (Ne.symm hnev2)).trans (congrArg Bool.not (hbit 2).symm)
                · exact (hnot v q.2.2 (Ne.symm hnev3)).trans (congrArg Bool.not (hbit 3).symm)
                · omega
            · have hx4 : x = 4 := Fin.ext (by omega)
              subst hx4
              by_cases hy : y.val < 4
              · simp only [hx, hy, ↓reduceDIte]
                fin_cases y <;> simp only [f5, Fin.val_zero, Fin.val_one, Fin.val_two] at hy ⊢
                · exact (hbit 0).symm
                · exact (hbit 1).symm
                · exact (hbit 2).symm
                · exact (hbit 3).symm
                · omega
              · exfalso; exact hxy (Fin.ext (by omega))
        have hiff_raw := T11_type1111_iff_d4Specs a b_ c d ⟨mVal, hmLt⟩ hm.1 hm.2.1 hm.2.2.1
        dsimp only at hiff_raw
        rw [hadj_eq] at ht11
        rcases hiff_raw.mp ht11 with ⟨g0', g1', g2', hmem', hm'⟩
        have huniq := d4Specs_tuple_uniq
        have heqs := huniq _ hmem' _ hd4 rfl rfl rfl rfl
        injection heqs with _ heqs1; injection heqs1 with _ heqs2; injection heqs2 with _ heqs3; injection heqs3 with _ heqs4
        injection heqs4 with hg0 heqs5; injection heqs5 with hg1 hg2
        subst hg0; subst hg1; subst hg2
        unfold isGoodMask4 at hmaskF; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hmaskF
        rcases hm' with h | h | h
        · exact hmaskF.1.1 h
        · exact hmaskF.1.2 h
        · exact hmaskF.2 h
      have hGN_mem : ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)) ∈ GoodN := by
        simp only [GoodN, Finset.mem_filter]; exact ⟨hA4N, hsome, hclean⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hGN_mem, hSinj⟩, hno0⟩, hnotT11⟩
    have hFG_disj : ∀ s1 ∈ d4No0, ∀ s2 ∈ d4No0, s1 ≠ s2 →
        Disjoint (FailGood s1.1 s1.2.1 s1.2.2.1 s1.2.2.2.1 s1.2.2.2.2.1 s1.2.2.2.2.2.1 s1.2.2.2.2.2.2)
                 (FailGood s2.1 s2.2.1 s2.2.2.1 s2.2.2.2.1 s2.2.2.2.2.1 s2.2.2.2.2.2.1 s2.2.2.2.2.2.2) := by
      intro s1 hs1 s2 hs2 hne
      rcases s1 with ⟨a1, b1, c1, d1, g01, g11, g21⟩
      rcases s2 with ⟨a2, b2, c2, d2, g02, g12, g22⟩
      rw [Finset.disjoint_left]; intro S h1 h2
      rcases Finset.mem_image.mp h1 with ⟨q1, hq1, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨q2, hq2, hSeq⟩
      have hp1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq1).1).1
      have hp2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq2).1).1
      simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, PartitionStats.goodFiber] at hp1 hp2
      have hset_eq : ({a1, b1, c1, d1} : Finset (Fin 7)) = {a2, b2, c2, d2} := by
        have h1 : ({q1.1.1, q1.1.2, q1.2.1, q1.2.2} : Finset (Fin n)).image P.part =
            ({some a1, some b1, some c1, some d1} : Finset (Option (Fin 7))) := by
          simp [hp1.1.1.2, hp1.1.2.2, hp1.2.1.2, hp1.2.2.2]
        have h2 : ({q2.1.1, q2.1.2, q2.2.1, q2.2.2} : Finset (Fin n)).image P.part =
            ({some a2, some b2, some c2, some d2} : Finset (Option (Fin 7))) := by
          simp [hp2.1.1.2, hp2.1.2.2, hp2.2.1.2, hp2.2.2.2]
        rw [← hSeq] at h1
        have hopt := h1.symm.trans h2
        ext r; have := Finset.ext_iff.mp hopt (some r); simpa using this
      have huniq : ∀ x ∈ d4No0, ∀ y ∈ d4No0,
          ({x.1, x.2.1, x.2.2.1, x.2.2.2.1} : Finset (Fin 7)) = {y.1, y.2.1, y.2.2.1, y.2.2.2.1} → x = y := d4No0_finset_uniq
      exact hne (huniq _ hs1 _ hs2 hset_eq)
    -- Therefore `∑_{s ∈ d4No0} |FailGood s| ≤ |Lost|`!
    have hsum_FG_le : (d4No0.map fun s => (FailGood s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2).card).sum ≤ Lost.card := by
      have hnodup : d4No0.Nodup := d4No0_nodup
      have hgo : ∀ L : List (Fin 7 × Fin 7 × Fin 7 × Fin 7 × Nat × Nat × Nat),
          L.Nodup → (∀ s ∈ L, s ∈ d4No0) →
          (L.map fun s => (FailGood s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2).card).sum =
          (L.foldr (fun s acc => FailGood s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2 ∪ acc) ∅).card := by
        intro L hnd hL; induction L with
        | nil => simp
        | cons s tl ih =>
            rcases List.nodup_cons.mp hnd with ⟨hnm, hnd_tl⟩
            simp only [List.map_cons, List.sum_cons, List.foldr_cons]
            rw [ih hnd_tl (fun x hx => hL x (List.mem_cons_of_mem _ hx))]
            symm; apply Finset.card_union_of_disjoint
            rw [Finset.disjoint_right]; intro S hS
            have hmem_ex : ∀ M : List (Fin 7 × Fin 7 × Fin 7 × Fin 7 × Nat × Nat × Nat),
                S ∈ M.foldr (fun x acc => FailGood x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 ∪ acc) ∅ →
                ∃ x ∈ M, S ∈ FailGood x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 := by
              intro M; induction M with
              | nil => intro h; simp at h
              | cons y mtl ihm =>
                  intro h; rcases Finset.mem_union.mp h with hy | hrest
                  · exact ⟨y, List.mem_cons_self, hy⟩
                  · rcases ihm hrest with ⟨x, hx, hSx⟩; exact ⟨x, List.mem_cons_of_mem _ hx, hSx⟩
            rcases hmem_ex tl hS with ⟨x, hx, hSx⟩
            exact Finset.disjoint_right.mp (hFG_disj s (hL s (List.mem_cons_self)) x (hL x (List.mem_cons_of_mem _ hx)) (fun h => hnm (h ▸ hx))) hSx
      rw [hgo d4No0 hnodup (fun _ h => h)]
      apply Finset.card_le_card
      intro S hS
      have hmem_ex : ∀ M : List (Fin 7 × Fin 7 × Fin 7 × Fin 7 × Nat × Nat × Nat),
          S ∈ M.foldr (fun x acc => FailGood x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 ∪ acc) ∅ →
          ∃ x ∈ M, S ∈ FailGood x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 := by
        intro M; induction M with
        | nil => intro h; simp at h
        | cons y mtl ihm =>
            intro h; rcases Finset.mem_union.mp h with hy | hrest
            · exact ⟨y, List.mem_cons_self, hy⟩
            · rcases ihm hrest with ⟨x, hx, hSx⟩; exact ⟨x, List.mem_cons_of_mem _ hx, hSx⟩
      rcases hmem_ex d4No0 hS with ⟨x, hx, hSx⟩
      exact hFG_sub x hx hSx
    -- Now relate `-(FailBox.card : ℝ) = |Gset| - |Qa × Qb × Qc × Qd|` to `(n^4)*w_a*w_b*w_c*w_d*(g0+g1+g2-1) + (0 or n^3)`!
    have hfail_bound : ∀ s ∈ d4No0, let (a, b_, c, d, g0, g1, g2) := s;
        -((FailBox a b_ c d g0 g1 g2).card : ℝ) ≤
          (n : ℝ) ^ 4 * (wReal P a * wReal P b_ * wReal P c * wReal P d *
            (maskFac4R (outFrac T P v) a b_ c d g0 + maskFac4R (outFrac T P v) a b_ c d g1 +
             maskFac4R (outFrac T P v) a b_ c d g2 - 1)) +
          (if P.part v = some 0 then 0 else (n : ℝ) ^ 3) := by
      intro s hs
      rcases s with ⟨a, b_, c, d, g0, g1, g2⟩
      have hd4 := (List.mem_filter.mp hs).1
      have ha0 : a ≠ 0 := bne_iff_ne.mp (List.mem_filter.mp hs).2
      have hm := hmeta _ hd4
      have hb0 : b_ ≠ 0 := fun h => by subst h; exact absurd hm.1 (not_lt.mpr (Fin.zero_le a))
      have hc0 : c ≠ 0 := fun h => by subst h; exact absurd (lt_trans hm.1 hm.2.1) (not_lt.mpr (Fin.zero_le a))
      have hd0 : d ≠ 0 := fun h => by subst h; exact absurd (lt_trans hm.1 (lt_trans hm.2.1 hm.2.2.1)) (not_lt.mpr (Fin.zero_le a))
      let Qa := (P.goodFiber a).erase v; let Qb := (P.goodFiber b_).erase v
      let Qc := (P.goodFiber c).erase v; let Qd := (P.goodFiber d).erase v
      let Gset := ((Qa ×ˢ Qb) ×ˢ (Qc ×ˢ Qd)).filter fun q => isGoodMask4 T v q.1.1 q.1.2 q.2.1 q.2.2 g0 g1 g2 = true
      have hsp := card_filter_add_not
        (s := (Qa ×ˢ Qb) ×ˢ (Qc ×ˢ Qd)) (p := fun q => isGoodMask4 T v q.1.1 q.1.2 q.2.1 q.2.2 g0 g1 g2 = true)
      have hneg : ((Qa ×ˢ Qb) ×ˢ (Qc ×ˢ Qd)).filter (fun q => ¬ isGoodMask4 T v q.1.1 q.1.2 q.2.1 q.2.2 g0 g1 g2 = true) =
          FailBox a b_ c d g0 g1 g2 := by
        ext q; simp [FailBox, Qa, Qb, Qc, Qd]
      rw [hneg] at hsp
      have hdiff_box : -((FailBox a b_ c d g0 g1 g2).card : ℝ) =
          (Gset.card : ℝ) - (((Qa ×ˢ Qb) ×ˢ (Qc ×ˢ Qd)).card : ℝ) := by
        have hR : (Gset.card : ℝ) + ((FailBox a b_ c d g0 g1 g2).card : ℝ) =
            (((Qa ×ˢ Qb) ×ˢ (Qc ×ˢ Qd)).card : ℝ) := by exact_mod_cast hsp
        linarith
      dsimp only
      rw [hdiff_box]
      have hmain := card_1111_goodMask_le hn T P v hm.1 hm.2.1 hm.2.2.1 g0 g1 g2
        hm.2.2.2.1 hm.2.2.2.2.1 hm.2.2.2.2.2.1 hm.2.2.2.2.2.2.1 hm.2.2.2.2.2.2.2.1 hm.2.2.2.2.2.2.2.2
      dsimp only at hmain
      by_cases hv0 : P.part v = some 0
      · rw [if_pos hv0, add_zero]
        have hnotmem : v ∉ P.goodFiber a ∧ v ∉ P.goodFiber b_ ∧ v ∉ P.goodFiber c ∧ v ∉ P.goodFiber d := by
          refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;>
            have h1 := (Finset.mem_filter.mp h).2 <;> rw [hv0] at h1 <;>
            first | exact ha0 (Option.some.inj h1).symm | exact hb0 (Option.some.inj h1).symm
                  | exact hc0 (Option.some.inj h1).symm | exact hd0 (Option.some.inj h1).symm
        exact le_of_eq (hmain.2 ⟨ha0, hb0, hc0, hd0⟩ hnotmem)
      · rw [if_neg hv0]
        -- At most ONE of `{a, b_, c, d}` contains `v`, so `|Qa*Qb*Qc*Qd| ≥ n^4*w_a*w_b*w_c*w_d - n^3`!
        have hw_eq : ∀ r : Fin 7, ((P.goodFiber r).card : ℝ) = (n : ℝ) * wReal P r := fun r => by
          unfold wReal; exact (mul_div_cancel₀ _ (ne_of_gt hn_pos)).symm
        have hQa : (Qa.card : ℝ) = (n : ℝ) * wReal P a - (if v ∈ P.goodFiber a then 1 else 0) := by
          have hw := hw_eq a
          by_cases h : v ∈ P.goodFiber a
          · rw [if_pos h, ← hw]; have hc := Finset.card_erase_of_mem h
            have hpos : 1 ≤ (P.goodFiber a).card := Finset.card_pos.mpr ⟨v, h⟩
            change (((P.goodFiber a).erase v).card : ℝ) = _; rw [hc, Nat.cast_sub hpos]; simp
          · rw [if_neg h, sub_zero, ← hw]; change (((P.goodFiber a).erase v).card : ℝ) = _; rw [Finset.erase_eq_of_notMem h]
        have hQb : (Qb.card : ℝ) = (n : ℝ) * wReal P b_ - (if v ∈ P.goodFiber b_ then 1 else 0) := by
          have hw := hw_eq b_
          by_cases h : v ∈ P.goodFiber b_
          · rw [if_pos h, ← hw]; have hc := Finset.card_erase_of_mem h
            have hpos : 1 ≤ (P.goodFiber b_).card := Finset.card_pos.mpr ⟨v, h⟩
            change (((P.goodFiber b_).erase v).card : ℝ) = _; rw [hc, Nat.cast_sub hpos]; simp
          · rw [if_neg h, sub_zero, ← hw]; change (((P.goodFiber b_).erase v).card : ℝ) = _; rw [Finset.erase_eq_of_notMem h]
        have hQc : (Qc.card : ℝ) = (n : ℝ) * wReal P c - (if v ∈ P.goodFiber c then 1 else 0) := by
          have hw := hw_eq c
          by_cases h : v ∈ P.goodFiber c
          · rw [if_pos h, ← hw]; have hc := Finset.card_erase_of_mem h
            have hpos : 1 ≤ (P.goodFiber c).card := Finset.card_pos.mpr ⟨v, h⟩
            change (((P.goodFiber c).erase v).card : ℝ) = _; rw [hc, Nat.cast_sub hpos]; simp
          · rw [if_neg h, sub_zero, ← hw]; change (((P.goodFiber c).erase v).card : ℝ) = _; rw [Finset.erase_eq_of_notMem h]
        have hQd : (Qd.card : ℝ) = (n : ℝ) * wReal P d - (if v ∈ P.goodFiber d then 1 else 0) := by
          have hw := hw_eq d
          by_cases h : v ∈ P.goodFiber d
          · rw [if_pos h, ← hw]; have hc := Finset.card_erase_of_mem h
            have hpos : 1 ≤ (P.goodFiber d).card := Finset.card_pos.mpr ⟨v, h⟩
            change (((P.goodFiber d).erase v).card : ℝ) = _; rw [hc, Nat.cast_sub hpos]; simp
          · rw [if_neg h, sub_zero, ← hw]; change (((P.goodFiber d).erase v).card : ℝ) = _; rw [Finset.erase_eq_of_notMem h]
        have hle1 : ∀ r : Fin 7, wReal P r ≤ 1 := fun r => by
          unfold wReal; rw [div_le_one hn_pos]
          have : (P.goodFiber r).card ≤ n := by
            calc (P.goodFiber r).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
              _ = n := by simp
          exact_mod_cast this
        have hnn : ∀ r : Fin 7, 0 ≤ wReal P r := fun r => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have h3_le : ∀ r1 r2 r3 : Fin 7, wReal P r1 * wReal P r2 * wReal P r3 ≤ 1 := fun r1 r2 r3 => by
          have h12 : wReal P r1 * wReal P r2 ≤ 1 := by
            calc wReal P r1 * wReal P r2 ≤ 1 * 1 := mul_le_mul (hle1 r1) (hle1 r2) (hnn r2) zero_le_one
              _ = 1 := one_mul 1
          calc wReal P r1 * wReal P r2 * wReal P r3 ≤ 1 * 1 := mul_le_mul h12 (hle1 r3) (hnn r3) zero_le_one
            _ = 1 := one_mul 1
        have hprod_lb : (n : ℝ) ^ 4 * (wReal P a * wReal P b_ * wReal P c * wReal P d) - (n : ℝ) ^ 3 ≤
            (((Qa ×ˢ Qb) ×ˢ (Qc ×ˢ Qd)).card : ℝ) := by
          simp only [Finset.card_product, Nat.cast_mul, hQa, hQb, hQc, hQd]
          have hdisj_v : ∀ r1 r2 : Fin 7, r1 ≠ r2 → v ∈ P.goodFiber r1 → v ∉ P.goodFiber r2 := fun r1 r2 hne h1 h2 =>
            hne (Option.some.inj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
          have hn3_nn : 0 ≤ (n : ℝ) ^ 3 := pow_nonneg (le_of_lt hn_pos) 3
          by_cases ha : v ∈ P.goodFiber a
          · have hb := hdisj_v a b_ (ne_of_lt hm.1) ha
            have hc := hdisj_v a c (ne_of_lt (lt_trans hm.1 hm.2.1)) ha
            have hd := hdisj_v a d (ne_of_lt (lt_trans hm.1 (lt_trans hm.2.1 hm.2.2.1))) ha
            simp only [ha, hb, hc, hd, ↓reduceIte, sub_zero]
            have hmul : (n : ℝ) ^ 3 * (wReal P b_ * wReal P c * wReal P d) ≤ (n : ℝ) ^ 3 := by
              simpa using mul_le_mul_of_nonneg_left (h3_le b_ c d) hn3_nn
            linarith [show ((n : ℝ) * wReal P a - 1) * ((n : ℝ) * wReal P b_) * (((n : ℝ) * wReal P c) * ((n : ℝ) * wReal P d)) =
              (n : ℝ) ^ 4 * (wReal P a * wReal P b_ * wReal P c * wReal P d) - (n : ℝ) ^ 3 * (wReal P b_ * wReal P c * wReal P d) by ring]
          · by_cases hb : v ∈ P.goodFiber b_
            · have hc := hdisj_v b_ c (ne_of_lt hm.2.1) hb
              have hd := hdisj_v b_ d (ne_of_lt (lt_trans hm.2.1 hm.2.2.1)) hb
              simp only [ha, hb, hc, hd, ↓reduceIte, sub_zero]
              have hmul : (n : ℝ) ^ 3 * (wReal P a * wReal P c * wReal P d) ≤ (n : ℝ) ^ 3 := by
                simpa using mul_le_mul_of_nonneg_left (h3_le a c d) hn3_nn
              linarith [show ((n : ℝ) * wReal P a) * ((n : ℝ) * wReal P b_ - 1) * (((n : ℝ) * wReal P c) * ((n : ℝ) * wReal P d)) =
                (n : ℝ) ^ 4 * (wReal P a * wReal P b_ * wReal P c * wReal P d) - (n : ℝ) ^ 3 * (wReal P a * wReal P c * wReal P d) by ring]
            · by_cases hc : v ∈ P.goodFiber c
              · have hd := hdisj_v c d (ne_of_lt hm.2.2.1) hc
                simp only [ha, hb, hc, hd, ↓reduceIte, sub_zero]
                have hmul : (n : ℝ) ^ 3 * (wReal P a * wReal P b_ * wReal P d) ≤ (n : ℝ) ^ 3 := by
                  simpa using mul_le_mul_of_nonneg_left (h3_le a b_ d) hn3_nn
                linarith [show ((n : ℝ) * wReal P a) * ((n : ℝ) * wReal P b_) * (((n : ℝ) * wReal P c - 1) * ((n : ℝ) * wReal P d)) =
                  (n : ℝ) ^ 4 * (wReal P a * wReal P b_ * wReal P c * wReal P d) - (n : ℝ) ^ 3 * (wReal P a * wReal P b_ * wReal P d) by ring]
              · by_cases hd : v ∈ P.goodFiber d
                · simp only [ha, hb, hc, hd, ↓reduceIte, sub_zero]
                  have hmul : (n : ℝ) ^ 3 * (wReal P a * wReal P b_ * wReal P c) ≤ (n : ℝ) ^ 3 := by
                    simpa using mul_le_mul_of_nonneg_left (h3_le a b_ c) hn3_nn
                  linarith [show ((n : ℝ) * wReal P a) * ((n : ℝ) * wReal P b_) * (((n : ℝ) * wReal P c) * ((n : ℝ) * wReal P d - 1)) =
                    (n : ℝ) ^ 4 * (wReal P a * wReal P b_ * wReal P c * wReal P d) - (n : ℝ) ^ 3 * (wReal P a * wReal P b_ * wReal P c) by ring]
                · simp only [ha, hb, hc, hd, ↓reduceIte, sub_zero]
                  linarith [show ((n : ℝ) * wReal P a) * ((n : ℝ) * wReal P b_) * (((n : ℝ) * wReal P c) * ((n : ℝ) * wReal P d)) =
                    (n : ℝ) ^ 4 * (wReal P a * wReal P b_ * wReal P c * wReal P d) by ring, hn3_nn]
        have h1 := hmain.1
        linarith [show (n : ℝ) ^ 4 * (wReal P a * wReal P b_ * wReal P c * wReal P d *
            (maskFac4R (outFrac T P v) a b_ c d g0 + maskFac4R (outFrac T P v) a b_ c d g1 +
             maskFac4R (outFrac T P v) a b_ c d g2 - 1)) =
          (n : ℝ) ^ 4 * (wReal P a * wReal P b_ * wReal P c * wReal P d *
            (maskFac4R (outFrac T P v) a b_ c d g0 + maskFac4R (outFrac T P v) a b_ c d g1 +
             maskFac4R (outFrac T P v) a b_ c d g2)) -
          (n : ℝ) ^ 4 * (wReal P a * wReal P b_ * wReal P c * wReal P d) by ring]
    -- Sum `hfail_card_le` and `hfail_bound` over `d4No0` (which has length 15)!
    have hlen15 : d4No0.length = 15 := d4No0_length
    have hsum_step :
        -(d4No0.map fun s => ((FailBox s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2).card : ℝ)).sum ≤
        (n : ℝ) ^ 4 * (d4No0.map fun (a, b_, c, d, g0, g1, g2) =>
          wReal P a * wReal P b_ * wReal P c * wReal P d *
            (maskFac4R (outFrac T P v) a b_ c d g0 + maskFac4R (outFrac T P v) a b_ c d g1 +
             maskFac4R (outFrac T P v) a b_ c d g2 - 1)).sum +
        (if P.part v = some 0 then 0 else 15 * (n : ℝ) ^ 3) := by
      have hgo : ∀ L : List (Fin 7 × Fin 7 × Fin 7 × Fin 7 × Nat × Nat × Nat), (∀ s ∈ L, s ∈ d4No0) →
          -(L.map fun s => ((FailBox s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2).card : ℝ)).sum ≤
          (n : ℝ) ^ 4 * (L.map fun (a, b_, c, d, g0, g1, g2) =>
            wReal P a * wReal P b_ * wReal P c * wReal P d *
              (maskFac4R (outFrac T P v) a b_ c d g0 + maskFac4R (outFrac T P v) a b_ c d g1 +
               maskFac4R (outFrac T P v) a b_ c d g2 - 1)).sum +
          (L.length : ℝ) * (if P.part v = some 0 then 0 else (n : ℝ) ^ 3) := by
        intro L hL; induction L with
        | nil => simp
        | cons s tl ih =>
            have h1 := hfail_bound s (hL s (List.mem_cons_self))
            have h2 := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
            rcases s with ⟨a, b_, c, d, g0, g1, g2⟩
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
            linarith
      have h := hgo d4No0 (fun _ hs => hs)
      rw [hlen15] at h; push_cast at h; split_ifs at h ⊢ <;> linarith
    have hsum_card_fail :
        (d4No0.map fun s => (FailBox s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2).card).sum ≤
        (d4No0.map fun s => (FailGood s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2).card).sum + Bad4Sum := by
      have hgo : ∀ L : List (Fin 7 × Fin 7 × Fin 7 × Fin 7 × Nat × Nat × Nat), (∀ s ∈ L, s ∈ d4No0) →
          (L.map fun s => (FailBox s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2).card).sum ≤
          (L.map fun s => (FailGood s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2).card).sum +
          (L.map fun (a, b_, c, d, g0, g1, g2) =>
            ((((P.goodFiber a).erase v ×ˢ (P.goodFiber b_).erase v) ×ˢ
              ((P.goodFiber c).erase v ×ˢ (P.goodFiber d).erase v)).filter fun q =>
              ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)) ∈ BadArcN ∧
              isGoodMask4 T v q.1.1 q.1.2 q.2.1 q.2.2 g0 g1 g2 = false).card).sum := by
        intro L hL; induction L with
        | nil => simp
        | cons s tl ih =>
            have h1 := hfail_card_le s (hL s (List.mem_cons_self))
            have h2 := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
            rcases s with ⟨a, b_, c, d, g0, g1, g2⟩
            dsimp only at h1
            simp only [List.map_cons, List.sum_cons]
            exact le_trans (Nat.add_le_add h1 h2) (le_of_eq (Nat.add_add_add_comm _ _ _ _))
      dsimp only [Bad4Sum]; exact hgo d4No0 (fun _ hs => hs)
    have hcast_fail :
        (d4No0.map fun s => ((FailBox s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2).card : ℝ)).sum ≤
        (Lost.card : ℝ) + (Bad4Sum : ℝ) := by
      have hnat : (d4No0.map fun s => (FailBox s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2).card).sum ≤
          Lost.card + Bad4Sum := le_trans hsum_card_fail (Nat.add_le_add_right hsum_FG_le _)
      have hmap : ∀ L : List (Fin 7 × Fin 7 × Fin 7 × Fin 7 × Nat × Nat × Nat),
          ((L.map fun s => (FailBox s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2).card).sum : ℝ) =
          (L.map fun s => ((FailBox s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2).card : ℝ)).sum := by
        intro L; induction L with | nil => simp | cons _ _ ih => simp [ih]
      rw [← hmap]; exact_mod_cast hnat
    have hmul24 : (d4No0.map fun (a, b_, c, d, g0, g1, g2) =>
        24 * wReal P a * wReal P b_ * wReal P c * wReal P d *
          (maskFac4R (outFrac T P v) a b_ c d g0 + maskFac4R (outFrac T P v) a b_ c d g1 +
           maskFac4R (outFrac T P v) a b_ c d g2 - 1)).sum =
        24 * (d4No0.map fun (a, b_, c, d, g0, g1, g2) =>
          wReal P a * wReal P b_ * wReal P c * wReal P d *
            (maskFac4R (outFrac T P v) a b_ c d g0 + maskFac4R (outFrac T P v) a b_ c d g1 +
             maskFac4R (outFrac T P v) a b_ c d g2 - 1)).sum := by
      have hgo : ∀ L : List (Fin 7 × Fin 7 × Fin 7 × Fin 7 × Nat × Nat × Nat),
          (L.map fun (a, b_, c, d, g0, g1, g2) =>
            24 * wReal P a * wReal P b_ * wReal P c * wReal P d *
              (maskFac4R (outFrac T P v) a b_ c d g0 + maskFac4R (outFrac T P v) a b_ c d g1 +
               maskFac4R (outFrac T P v) a b_ c d g2 - 1)).sum =
          24 * (L.map fun (a, b_, c, d, g0, g1, g2) =>
            wReal P a * wReal P b_ * wReal P c * wReal P d *
              (maskFac4R (outFrac T P v) a b_ c d g0 + maskFac4R (outFrac T P v) a b_ c d g1 +
               maskFac4R (outFrac T P v) a b_ c d g2 - 1)).sum := by
        intro L; induction L with | nil => simp | cons s tl ih => rcases s with ⟨a,b_,c,d,g0,g1,g2⟩; simp [ih]; ring
      exact hgo d4No0
    rw [hdiff_eq, hmul24]
    dsimp only [quadErr]; split_ifs at hsum_step ⊢ <;> linarith
  -- Assemble everything into `polyReor`!
  unfold polyReor
  rw [hdeg_diff, hsum_All4N, hpart_All4N, hGood_split, hd4_split]
  linarith

set_option maxHeartbeats 1600000 in
/-- **Main Reorientation Bound on Initial Partition `V`** (trivial `8 * epsE` bound, ZERO pair-counting lemma!):
For EVERY `n > 0`, `T : Tournament n`, `P : PartitionStats T`, `v : Fin n`, and `0 ≤ D ≤ 1/60` with
`∀ j, wReal P j ≤ 1/7 + D`:
  `24 * (degT11 T v - degT11 (reorientVert T P 0 v) v) / n^4 ≤
     polyReor w p x + 12 * epsB * (1/7 + D) * bsSum p + 8 * epsE + 360 / n`. -/
theorem reorient_diff_le_polyReor_V {n : ℕ} (hn : 0 < n) (T : Tournament n) (P : PartitionStats T) (v : Fin n)
    {D : ℝ} (hD0 : 0 ≤ D) (hD : D ≤ 1 / 60) (hwD : ∀ j : Fin 7, wReal P j ≤ 1 / 7 + D) :
    24 * ((degT11 T v : ℝ) - (degT11 (reorientVert T P 0 v) v : ℝ)) / (n : ℝ) ^ 4 ≤
      polyReor (wReal P) (outFrac T P v) (crossFrac T P v) +
      12 * (P.epsB : ℝ) * (1 / 7 + D) * bsSum (outFrac T P v) +
      8 * (P.epsE : ℝ) + 360 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn4_pos : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
  rw [div_le_iff₀ hn4_pos]
  have hM := reorient_diff_master hn T P v
  dsimp only at hM
  let N := badNeighV T P 0 v
  let All4N := (((Finset.univ : Finset (Fin n)).erase v).powersetCard 4).filter fun S => ¬ Disjoint S N
  let HitBN := All4N.filter fun S => ∃ u ∈ S, P.part u = none
  let BadArcN := All4N.filter fun S =>
    (∀ u ∈ S, (P.part u).isSome) ∧
    ∃ u ∈ S, ∃ w ∈ S, ∃ i j : Fin 7, P.part u = some i ∧ P.part w = some j ∧ i ≠ j ∧ T.adj u w ≠ P7.adj i j
  let d4No0 := d4Specs.filter fun s => s.1 != 0
  let Bad4Sum : ℕ :=
    (d4No0.map fun (a, b_, c, d, g0, g1, g2) =>
      let Qa := (P.goodFiber a).erase v; let Qb := (P.goodFiber b_).erase v
      let Qc := (P.goodFiber c).erase v; let Qd := (P.goodFiber d).erase v
      (((Qa ×ˢ Qb) ×ˢ (Qc ×ˢ Qd)).filter fun q =>
        ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)) ∈ BadArcN ∧
        isGoodMask4 T v q.1.1 q.1.2 q.2.1 q.2.2 g0 g1 g2 = false).card).sum
  -- 1. `24 * |HitBN| ≤ 12 * epsB * (1/7 + D) * bsSum p * n^4`
  have hHitBN : 24 * (HitBN.card : ℝ) ≤ 12 * (P.epsB : ℝ) * (1 / 7 + D) * bsSum (outFrac T P v) * (n : ℝ) ^ 4 := by
    have hcov : HitBN ⊆ ((N ×ˢ P.badSet) ×ˢ ((Finset.univ : Finset (Fin n)).powersetCard 2)).image
        (fun p => insert p.1.1 (insert p.1.2 p.2)) := by
      intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hA4N, ⟨b, hbS, hbB⟩⟩
      rcases Finset.mem_filter.mp hA4N with ⟨hS4, hnotDisj⟩
      have hScard := (Finset.mem_powersetCard.mp hS4).2
      rcases Finset.not_disjoint_iff.mp hnotDisj with ⟨u, huS, huN⟩
      have hub : u ≠ b := by
        intro h; subst h
        have hm := (Finset.mem_filter.mp huN).2; rw [hbB] at hm; simp at hm
      have hb_er : b ∈ S.erase u := Finset.mem_erase.mpr ⟨Ne.symm hub, hbS⟩
      refine Finset.mem_image.mpr ⟨((u, b), (S.erase u).erase b), Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨huN, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbB⟩⟩,
         Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
           rw [Finset.card_erase_of_mem hb_er, Finset.card_erase_of_mem huS, hScard]⟩⟩, ?_⟩
      rw [Finset.insert_erase hb_er, Finset.insert_erase huS]
    have hc : HitBN.card ≤ N.card * P.badSet.card * Nat.choose n 2 := by
      calc HitBN.card ≤ _ := Finset.card_le_card hcov
        _ ≤ _ := Finset.card_image_le
        _ = N.card * P.badSet.card * Nat.choose n 2 := by simp [Finset.card_product, Finset.card_powersetCard]
    have hch : 2 * Nat.choose n 2 ≤ n ^ 2 := by
      have h := Nat.descFactorial_eq_factorial_mul_choose n 2
      simpa [Nat.factorial] using h.symm.trans_le (Nat.descFactorial_le_pow n 2)
    have h24 : 24 * HitBN.card ≤ 12 * N.card * P.badSet.card * n ^ 2 := by
      calc 24 * HitBN.card ≤ 24 * (N.card * P.badSet.card * Nat.choose n 2) := Nat.mul_le_mul_left 24 hc
        _ = 12 * N.card * P.badSet.card * (2 * Nat.choose n 2) := by ring
        _ ≤ 12 * N.card * P.badSet.card * n ^ 2 := Nat.mul_le_mul_left _ hch
    have h24R : 24 * (HitBN.card : ℝ) ≤ 12 * (N.card : ℝ) * (P.badSet.card : ℝ) * (n : ℝ) ^ 2 := by exact_mod_cast h24
    have hNle := card_badNeighV_zero_le hn T P v hwD
    have hB_eq : (P.badSet.card : ℝ) = (P.epsB : ℝ) * (n : ℝ) := by
      unfold PartitionStats.epsB; push_cast; field_simp [ne_of_gt hn_pos]
    rw [hB_eq] at h24R
    have hBnn : (0 : ℝ) ≤ (P.epsB : ℝ) := by unfold PartitionStats.epsB; push_cast; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    calc 24 * (HitBN.card : ℝ)
        ≤ 12 * (N.card : ℝ) * ((P.epsB : ℝ) * (n : ℝ)) * (n : ℝ) ^ 2 := h24R
      _ ≤ 12 * ((n : ℝ) * (1 / 7 + D) * bsSum (outFrac T P v)) * ((P.epsB : ℝ) * (n : ℝ)) * (n : ℝ) ^ 2 := by
            gcongr
      _ = 12 * (P.epsB : ℝ) * (1 / 7 + D) * bsSum (outFrac T P v) * (n : ℝ) ^ 4 := by ring
  -- 2. `24 * ∑_{BadArcN} (1_T - 1_T') ≤ 6 * epsE * n^4` (trivial: each term ≤ 1, `|BadArcN| ≤ |BadLt| * C(n, 2)`!)
  let BadPairs := (Finset.univ : Finset (Fin n × Fin n)).filter fun uv =>
    match P.part uv.1, P.part uv.2 with
    | some i, some j => i ≠ j ∧ T.adj uv.1 uv.2 ≠ P7.adj i j
    | _, _ => false
  let BadLt := BadPairs.filter (fun uv => uv.1.val < uv.2.val)
  have hhalf : 2 * BadLt.card = P.badCrossOrdered := by
    have hgt : (BadPairs.filter (fun uv => uv.2.val < uv.1.val)).card = BadLt.card := by
      refine Finset.card_bij (fun uv _ => (uv.2, uv.1)) ?_ ?_ ?_
      · intro uv huv; rcases Finset.mem_filter.mp huv with ⟨hB, hlt⟩
        have hb := (Finset.mem_filter.mp hB).2
        cases h1 : P.part uv.1 with
        | none => simp [h1] at hb
        | some i =>
            cases h2 : P.part uv.2 with
            | none => simp [h1, h2] at hb
            | some j =>
                simp only [h1, h2] at hb
                have hne : uv.1 ≠ uv.2 := fun h => by rw [h, h2] at h1; exact hb.1 (Option.some.inj h1.symm)
                have hadj' : T.adj uv.2 uv.1 ≠ P7.adj j i := flip_ne_adj T hne hb.1 hb.2
                exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h1, h2, Ne.symm hb.1, hadj']⟩, hlt⟩
      · intro p1 _ p2 _ h; rcases Prod.mk.inj h with ⟨h2, h1⟩; exact Prod.ext h1 h2
      · intro uv huv; rcases Finset.mem_filter.mp huv with ⟨hB, hlt⟩
        have hb := (Finset.mem_filter.mp hB).2
        cases h1 : P.part uv.1 with
        | none => simp [h1] at hb
        | some i =>
            cases h2 : P.part uv.2 with
            | none => simp [h1, h2] at hb
            | some j =>
                simp only [h1, h2] at hb
                have hne : uv.1 ≠ uv.2 := fun h => by rw [h, h2] at h1; exact hb.1 (Option.some.inj h1.symm)
                have hadj' : T.adj uv.2 uv.1 ≠ P7.adj j i := flip_ne_adj T hne hb.1 hb.2
                exact ⟨(uv.2, uv.1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h1, h2, Ne.symm hb.1, hadj']⟩, hlt⟩, rfl⟩
    have hdisj : Disjoint BadLt (BadPairs.filter (fun uv => uv.2.val < uv.1.val)) := by
      rw [Finset.disjoint_left]; intro uv h1 h2
      have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2; omega
    have hunion : BadLt ∪ BadPairs.filter (fun uv => uv.2.val < uv.1.val) = BadPairs := by
      ext uv; simp only [BadLt, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hB; have hb := (Finset.mem_filter.mp hB).2
        cases h1 : P.part uv.1 <;> cases h2 : P.part uv.2 <;> simp [h1, h2] at hb
        have hne : uv.1.val ≠ uv.2.val := fun h => by
          have := Fin.ext h; rw [this, h2] at h1; exact hb.1 (Option.some.inj h1.symm)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hB, hlt⟩
        · exact Or.inr ⟨hB, hgt⟩
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion, hgt] at hc; show 2 * BadLt.card = BadPairs.card; omega
  have hBadArcN : 24 * (∑ S ∈ BadArcN,
      ((if T.Induces T11 (insert v S) then (1 : ℝ) else 0) -
       (if (reorientVert T P 0 v).Induces T11 (insert v S) then (1 : ℝ) else 0))) ≤
      6 * (P.epsE : ℝ) * (n : ℝ) ^ 4 := by
    have hle1 : ∑ S ∈ BadArcN,
        ((if T.Induces T11 (insert v S) then (1 : ℝ) else 0) -
         (if (reorientVert T P 0 v).Induces T11 (insert v S) then (1 : ℝ) else 0)) ≤ (BadArcN.card : ℝ) := by
      calc _ ≤ ∑ _S ∈ BadArcN, (1 : ℝ) := Finset.sum_le_sum fun S _ => by split_ifs <;> norm_num
        _ = (BadArcN.card : ℝ) := by simp
    have hcov : BadArcN ⊆ (BadLt ×ˢ ((Finset.univ : Finset (Fin n)).powersetCard 2)).image (fun p => insert p.1.1 (insert p.1.2 p.2)) := by
      intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hA4N, _, u, huS, w, hwS, i, j, hpi, hpj, hij, hadj⟩
      have hScard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA4N).1).2
      have hne : u ≠ w := fun h => hij (Option.some.inj (hpi.symm.trans (h ▸ hpj)))
      have hex : ∃ a b : Fin n, a ∈ S ∧ b ∈ S ∧ (a, b) ∈ BadLt := by
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · exact ⟨u, w, huS, hwS, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hpi, hpj, hij, hadj]⟩, hlt⟩⟩
        · have hadj' : T.adj w u ≠ P7.adj j i := flip_ne_adj T hne hij hadj
          exact ⟨w, u, hwS, huS, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hpi, hpj, Ne.symm hij, hadj']⟩, hgt⟩⟩
      rcases hex with ⟨a, b, haS, hbS, hab⟩
      have hne_ab : a ≠ b := fun h => by have := (Finset.mem_filter.mp hab).2; simp [h] at this
      have hb_er : b ∈ S.erase a := Finset.mem_erase.mpr ⟨Ne.symm hne_ab, hbS⟩
      refine Finset.mem_image.mpr ⟨((a, b), (S.erase a).erase b), Finset.mem_product.mpr
        ⟨hab, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          rw [Finset.card_erase_of_mem hb_er, Finset.card_erase_of_mem haS, hScard]⟩⟩, ?_⟩
      rw [Finset.insert_erase hb_er, Finset.insert_erase haS]
    have hc : BadArcN.card ≤ BadLt.card * Nat.choose n 2 := by
      calc BadArcN.card ≤ _ := Finset.card_le_card hcov
        _ ≤ _ := Finset.card_image_le
        _ = BadLt.card * Nat.choose n 2 := by simp [Finset.card_product, Finset.card_powersetCard]
    have hch : 2 * Nat.choose n 2 ≤ n ^ 2 := by
      have h := Nat.descFactorial_eq_factorial_mul_choose n 2
      simpa [Nat.factorial] using h.symm.trans_le (Nat.descFactorial_le_pow n 2)
    have h24 : 24 * BadArcN.card ≤ 6 * P.badCrossOrdered * n ^ 2 := by
      calc 24 * BadArcN.card ≤ 24 * (BadLt.card * Nat.choose n 2) := Nat.mul_le_mul_left 24 hc
        _ = 6 * (2 * BadLt.card) * (2 * Nat.choose n 2) := by ring
        _ = 6 * P.badCrossOrdered * (2 * Nat.choose n 2) := by rw [hhalf]
        _ ≤ 6 * P.badCrossOrdered * n ^ 2 := Nat.mul_le_mul_left _ hch
    have h24R : 24 * (BadArcN.card : ℝ) ≤ 6 * (P.badCrossOrdered : ℝ) * (n : ℝ) ^ 2 := by exact_mod_cast h24
    have hE_eq : (P.badCrossOrdered : ℝ) = (P.epsE : ℝ) * (n : ℝ) ^ 2 := by
      unfold PartitionStats.epsE; push_cast; field_simp [ne_of_gt hn_pos]
    rw [hE_eq] at h24R; linarith
  -- 3. `24 * Bad4Sum ≤ 72 * (1/7 + D)^2 * epsE * n^4 ≤ 2 * epsE * n^4`!
  -- Each tuple `q` counted in `Bad4Sum` gives a 4-subset `S = {q.1.1, q.1.2, q.2.1, q.2.2}` with 4 distinct
  -- parts in `{1..6}` containing an edge `(a, b) ∈ BadLt` and two vertices in 2 distinct parts `c < d` of `{1..6} \ {i, j}`!
  -- Count over `(a, b) ∈ BadLt`, `c < d ∈ {1..6}`, `x ∈ V_c`, `y ∈ V_d`: `|BadLt| * 6 * ((1/7+D)*n)^2`!
  have hBad4 : 24 * (Bad4Sum : ℝ) ≤ 2 * (P.epsE : ℝ) * (n : ℝ) ^ 4 := by
    let QBad4 : Finset (Finset (Fin n)) :=
      d4No0.foldr (fun s acc =>
        (((((P.goodFiber s.1).erase v ×ˢ (P.goodFiber s.2.1).erase v) ×ˢ
           ((P.goodFiber s.2.2.1).erase v ×ˢ (P.goodFiber s.2.2.2.1).erase v)).filter fun q =>
          ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)) ∈ BadArcN ∧
          isGoodMask4 T v q.1.1 q.1.2 q.2.1 q.2.2 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2 = false).image
          fun q => ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n))) ∪ acc) ∅
    have hBad4_le_Q : Bad4Sum ≤ QBad4.card := by
      -- Distinct `s ∈ d4No0` have disjoint images, and on each `s`, `q ↦ {q.1.1, q.1.2, q.2.1, q.2.2}` is injective!
      have hmeta : ∀ s ∈ d4No0, s.1 < s.2.1 ∧ s.2.1 < s.2.2.1 ∧ s.2.2.1 < s.2.2.2.1 := d4No0_sorted
      have hnodup : d4No0.Nodup := d4No0_nodup
      have hgo : ∀ L : List (Fin 7 × Fin 7 × Fin 7 × Fin 7 × Nat × Nat × Nat),
          L.Nodup → (∀ s ∈ L, s ∈ d4No0) →
          (L.map fun (a, b_, c, d, g0, g1, g2) =>
            ((((P.goodFiber a).erase v ×ˢ (P.goodFiber b_).erase v) ×ˢ
              ((P.goodFiber c).erase v ×ˢ (P.goodFiber d).erase v)).filter fun q =>
              ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)) ∈ BadArcN ∧
              isGoodMask4 T v q.1.1 q.1.2 q.2.1 q.2.2 g0 g1 g2 = false).card).sum =
          (L.foldr (fun s acc =>
            (((((P.goodFiber s.1).erase v ×ˢ (P.goodFiber s.2.1).erase v) ×ˢ
               ((P.goodFiber s.2.2.1).erase v ×ˢ (P.goodFiber s.2.2.2.1).erase v)).filter fun q =>
              ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)) ∈ BadArcN ∧
              isGoodMask4 T v q.1.1 q.1.2 q.2.1 q.2.2 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2 = false).image
              fun q => ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n))) ∪ acc) ∅).card := by
        intro L hnd hL; induction L with
        | nil => simp
        | cons s tl ih =>
            rcases List.nodup_cons.mp hnd with ⟨hnm, hnd_tl⟩
            rcases s with ⟨a, b_, c, d, g0, g1, g2⟩
            have hm := hmeta _ (hL _ (List.mem_cons_self))
            simp only [List.map_cons, List.sum_cons, List.foldr_cons]
            rw [ih hnd_tl (fun x hx => hL x (List.mem_cons_of_mem _ hx))]
            have hinj : Set.InjOn (fun q : (Fin n × Fin n) × (Fin n × Fin n) => ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)))
                (((((P.goodFiber a).erase v ×ˢ (P.goodFiber b_).erase v) ×ˢ
                   ((P.goodFiber c).erase v ×ˢ (P.goodFiber d).erase v)).filter fun q =>
                  ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)) ∈ BadArcN ∧
                  isGoodMask4 T v q.1.1 q.1.2 q.2.1 q.2.2 g0 g1 g2 = false) : Set _) := by
              intro q1 hq1 q2 hq2 heq
              have hp1 := (Finset.mem_filter.mp hq1).1; have hp2 := (Finset.mem_filter.mp hq2).1
              simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, PartitionStats.goodFiber] at hp1 hp2
              have hpick : ∀ x ∈ ({q2.1.1, q2.1.2, q2.2.1, q2.2.2} : Finset (Fin n)),
                  (P.part x = some a → x = q2.1.1) ∧ (P.part x = some b_ → x = q2.1.2) ∧
                  (P.part x = some c → x = q2.2.1) ∧ (P.part x = some d → x = q2.2.2) := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;>
                  first | rfl | exact absurd (Option.some.inj (by rw [← h, hp2.1.1.2])) (ne_of_lt hm.1)
                        | exact absurd (Option.some.inj (by rw [← h, hp2.1.1.2])) (ne_of_lt (lt_trans hm.1 hm.2.1))
                        | exact absurd (Option.some.inj (by rw [← h, hp2.1.1.2])) (ne_of_lt (lt_trans hm.1 (lt_trans hm.2.1 hm.2.2)))
                        | exact absurd (Option.some.inj (by rw [← h, hp2.1.2.2])) (ne_of_gt hm.1)
                        | exact absurd (Option.some.inj (by rw [← h, hp2.1.2.2])) (ne_of_lt hm.2.1)
                        | exact absurd (Option.some.inj (by rw [← h, hp2.1.2.2])) (ne_of_lt (lt_trans hm.2.1 hm.2.2))
                        | exact absurd (Option.some.inj (by rw [← h, hp2.2.1.2])) (ne_of_gt (lt_trans hm.1 hm.2.1))
                        | exact absurd (Option.some.inj (by rw [← h, hp2.2.1.2])) (ne_of_gt hm.2.1)
                        | exact absurd (Option.some.inj (by rw [← h, hp2.2.1.2])) (ne_of_lt hm.2.2)
                        | exact absurd (Option.some.inj (by rw [← h, hp2.2.2.2])) (ne_of_gt (lt_trans hm.1 (lt_trans hm.2.1 hm.2.2)))
                        | exact absurd (Option.some.inj (by rw [← h, hp2.2.2.2])) (ne_of_gt (lt_trans hm.2.1 hm.2.2))
                        | exact absurd (Option.some.inj (by rw [← h, hp2.2.2.2])) (ne_of_gt hm.2.2)
              dsimp only at heq
              exact Prod.ext (Prod.ext ((hpick q1.1.1 (heq ▸ by simp)).1 hp1.1.1.2) ((hpick q1.1.2 (heq ▸ by simp)).2.1 hp1.1.2.2))
                             (Prod.ext ((hpick q1.2.1 (heq ▸ by simp)).2.2.1 hp1.2.1.2) ((hpick q1.2.2 (heq ▸ by simp)).2.2.2 hp1.2.2.2))
            rw [← Finset.card_image_of_injOn hinj]
            symm; apply Finset.card_union_of_disjoint
            rw [Finset.disjoint_left]; intro S hS1 hS2
            have hmem_ex : ∀ M : List (Fin 7 × Fin 7 × Fin 7 × Fin 7 × Nat × Nat × Nat),
                S ∈ M.foldr (fun x acc =>
                  (((((P.goodFiber x.1).erase v ×ˢ (P.goodFiber x.2.1).erase v) ×ˢ
                     ((P.goodFiber x.2.2.1).erase v ×ˢ (P.goodFiber x.2.2.2.1).erase v)).filter fun q =>
                    ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)) ∈ BadArcN ∧
                    isGoodMask4 T v q.1.1 q.1.2 q.2.1 q.2.2 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 = false).image
                    fun q => ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n))) ∪ acc) ∅ →
                ∃ x ∈ M, S ∈ ((((P.goodFiber x.1).erase v ×ˢ (P.goodFiber x.2.1).erase v) ×ˢ
                  ((P.goodFiber x.2.2.1).erase v ×ˢ (P.goodFiber x.2.2.2.1).erase v)).image
                  fun q => ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n))) := by
              intro M; induction M with
              | nil => intro h; simp at h
              | cons y mtl ihm =>
                  intro h; rcases Finset.mem_union.mp h with hy | hrest
                  · refine ⟨y, List.mem_cons_self, ?_⟩
                    rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
                    exact Finset.mem_image.mpr ⟨q, (Finset.mem_filter.mp hq).1, rfl⟩
                  · rcases ihm hrest with ⟨x, hx, hSx⟩; exact ⟨x, List.mem_cons_of_mem _ hx, hSx⟩
            rcases hmem_ex tl hS2 with ⟨x, hx, hSx⟩
            rcases Finset.mem_image.mp hS1 with ⟨q1, hq1, rfl⟩
            rcases Finset.mem_image.mp hSx with ⟨q2, hq2, hSeq⟩
            have hp1 := (Finset.mem_filter.mp hq1).1
            simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, PartitionStats.goodFiber] at hp1 hq2
            have hset_eq : ({a, b_, c, d} : Finset (Fin 7)) = {x.1, x.2.1, x.2.2.1, x.2.2.2.1} := by
              have h1 : ({q1.1.1, q1.1.2, q1.2.1, q1.2.2} : Finset (Fin n)).image P.part =
                  ({some a, some b_, some c, some d} : Finset (Option (Fin 7))) := by
                simp [hp1.1.1.2, hp1.1.2.2, hp1.2.1.2, hp1.2.2.2]
              have h2 : ({q2.1.1, q2.1.2, q2.2.1, q2.2.2} : Finset (Fin n)).image P.part =
                  ({some x.1, some x.2.1, some x.2.2.1, some x.2.2.2.1} : Finset (Option (Fin 7))) := by
                simp [hq2.1.1.2, hq2.1.2.2, hq2.2.1.2, hq2.2.2.2]
              rw [← hSeq] at h1
              ext r; have := Finset.ext_iff.mp (h1.symm.trans h2) (some r); simpa using this
            have huniq' : ∀ z1 ∈ d4No0, ∀ z2 ∈ d4No0,
                ({z1.1, z1.2.1, z1.2.2.1, z1.2.2.2.1} : Finset (Fin 7)) = {z2.1, z2.2.1, z2.2.2.1, z2.2.2.2.1} → z1 = z2 :=
              d4No0_finset_uniq
            exact hnm ((huniq' _ (hL _ (List.mem_cons_self)) x (hL x (List.mem_cons_of_mem _ hx)) hset_eq) ▸ hx)
      exact le_of_eq (hgo d4No0 hnodup (fun _ hs => hs))
    -- Restrict `BadLt` to `BadLtNo0` (both endpoints in `{1..6}`): then `GoodPairs2 i j` ALWAYS has card 6!
    let BadLtNo0 := BadLt.filter fun e => P.part e.1 ≠ some 0 ∧ P.part e.2 ≠ some 0
    let GoodPairs2 (i j : Fin 7) : Finset (Finset (Fin 7)) :=
      (((Finset.univ : Finset (Fin 7)).erase 0).erase i |>.erase j).powersetCard 2
    have hGP2_card : ∀ i j : Fin 7, i ≠ 0 → j ≠ 0 → i ≠ j → (GoodPairs2 i j).card = 6 := by
      decide
    let Cover (e : Fin n × Fin n) : Finset (Finset (Fin n)) :=
      match P.part e.1, P.part e.2 with
      | some i, some j =>
          (GoodPairs2 i j).biUnion fun P2 =>
            (Finset.univ.filter fun xy : Fin n × Fin n =>
              ∃ c ∈ P2, ∃ d ∈ P2, c < d ∧ P.part xy.1 = some c ∧ P.part xy.2 = some d).image
              fun xy => ({e.1, e.2, xy.1, xy.2} : Finset (Fin n))
      | _, _ => ∅
    have hQ_sub : QBad4 ⊆ BadLtNo0.biUnion Cover := by
      intro S hS
      have hmem_ex : ∀ M : List (Fin 7 × Fin 7 × Fin 7 × Fin 7 × Nat × Nat × Nat),
          S ∈ M.foldr (fun x acc =>
            (((((P.goodFiber x.1).erase v ×ˢ (P.goodFiber x.2.1).erase v) ×ˢ
               ((P.goodFiber x.2.2.1).erase v ×ˢ (P.goodFiber x.2.2.2.1).erase v)).filter fun q =>
              ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)) ∈ BadArcN ∧
              isGoodMask4 T v q.1.1 q.1.2 q.2.1 q.2.2 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 = false).image
              fun q => ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n))) ∪ acc) ∅ →
          ∃ x ∈ M, S ∈ ((((P.goodFiber x.1).erase v ×ˢ (P.goodFiber x.2.1).erase v) ×ˢ
            ((P.goodFiber x.2.2.1).erase v ×ˢ (P.goodFiber x.2.2.2.1).erase v)).filter fun q =>
            ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)) ∈ BadArcN ∧
            isGoodMask4 T v q.1.1 q.1.2 q.2.1 q.2.2 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 = false).image
            fun q => ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)) := by
        intro M; induction M with
        | nil => intro h; simp at h
        | cons y mtl ihm =>
            intro h; rcases Finset.mem_union.mp h with hy | hrest
            · exact ⟨y, List.mem_cons_self, hy⟩
            · rcases ihm hrest with ⟨x, hx, hSx⟩; exact ⟨x, List.mem_cons_of_mem _ hx, hSx⟩
      rcases hmem_ex d4No0 hS with ⟨⟨a, b_, c, d, g0, g1, g2⟩, hs, hSq⟩
      have ha0 : a ≠ 0 := bne_iff_ne.mp (List.mem_filter.mp hs).2
      have hm : a < b_ ∧ b_ < c ∧ c < d := d4No0_sorted _ hs
      rcases Finset.mem_image.mp hSq with ⟨q, hq, rfl⟩
      rcases Finset.mem_filter.mp hq with ⟨hqP, hSbad, _⟩
      rcases Finset.mem_filter.mp hSbad with ⟨hA4N, _, u, huS, w, hwS, i, j, hpi, hpj, hij, hadj⟩
      have hScard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA4N).1).2
      have hne_uw : u ≠ w := fun h => hij (Option.some.inj (hpi.symm.trans (h ▸ hpj)))
      have hex : ∃ e1 e2 : Fin n, ∃ i1 i2 : Fin 7, e1 ∈ ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)) ∧
          e2 ∈ ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)) ∧ (e1, e2) ∈ BadLt ∧ P.part e1 = some i1 ∧ P.part e2 = some i2 := by
        rcases lt_or_gt_of_ne (fun h => hne_uw (Fin.ext h)) with hlt | hgt
        · exact ⟨u, w, i, j, huS, hwS, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hpi, hpj, hij, hadj]⟩, hlt⟩, hpi, hpj⟩
        · have hadj' : T.adj w u ≠ P7.adj j i := by
            rcases T.total_cases u w hne_uw with ⟨t1, t2⟩ | ⟨t1, t2⟩ <;>
              rcases P7.total_cases i j hij with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> simp_all
          exact ⟨w, u, j, i, hwS, huS, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hpi, hpj, Ne.symm hij, hadj']⟩, hgt⟩, hpj, hpi⟩
      rcases hex with ⟨e1, e2, i1, i2, he1S, he2S, heBad, hpe1, hpe2⟩
      have hne12 : e1 ≠ e2 := fun h => by have := (Finset.mem_filter.mp heBad).2; simp [h] at this
      have he2_er : e2 ∈ ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)).erase e1 := Finset.mem_erase.mpr ⟨Ne.symm hne12, he2S⟩
      have hrem_card : ((({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)).erase e1).erase e2).card = 2 := by
        rw [Finset.card_erase_of_mem he2_er, Finset.card_erase_of_mem he1S, hScard]
      rcases Finset.card_eq_two.mp hrem_card with ⟨x, y, hxy, hrem_eq⟩
      have hxS : x ∈ ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)) :=
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hrem_eq.symm ▸ Finset.mem_insert_self _ _))
      have hyS : y ∈ ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)) :=
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hrem_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      have hxne : x ≠ e1 ∧ x ≠ e2 :=
        ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase (hrem_eq.symm ▸ Finset.mem_insert_self _ _))).1,
         (Finset.mem_erase.mp (hrem_eq.symm ▸ Finset.mem_insert_self _ _)).1⟩
      have hyne : y ≠ e1 ∧ y ≠ e2 :=
        ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase (hrem_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).1,
         (Finset.mem_erase.mp (hrem_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1⟩
      simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, PartitionStats.goodFiber] at hqP
      have hpart_props : ∀ z ∈ ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)), ∃ r : Fin 7, r ≠ 0 ∧ P.part z = some r := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact ⟨a, ha0, hqP.1.1.2⟩
        · exact ⟨b_, fun h => by subst h; exact absurd hm.1 (not_lt.mpr (Fin.zero_le a)), hqP.1.2.2⟩
        · exact ⟨c, fun h => by subst h; exact absurd (lt_trans hm.1 hm.2.1) (not_lt.mpr (Fin.zero_le a)), hqP.2.1.2⟩
        · exact ⟨d, fun h => by subst h; exact absurd (lt_trans hm.1 (lt_trans hm.2.1 hm.2.2)) (not_lt.mpr (Fin.zero_le a)), hqP.2.2.2⟩
      have hpinj : ∀ z1 ∈ ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)),
          ∀ z2 ∈ ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)), P.part z1 = P.part z2 → z1 = z2 := by
        intro z1 hz1 z2 hz2 hzeq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
        rcases hz1 with rfl | rfl | rfl | rfl <;> rcases hz2 with rfl | rfl | rfl | rfl
        all_goals first
          | rfl
          | exact absurd (Option.some.inj (by rw [← hqP.1.1.2, hzeq, hqP.1.2.2])) (ne_of_lt hm.1)
          | exact absurd (Option.some.inj (by rw [← hqP.1.1.2, hzeq, hqP.2.1.2])) (ne_of_lt (lt_trans hm.1 hm.2.1))
          | exact absurd (Option.some.inj (by rw [← hqP.1.1.2, hzeq, hqP.2.2.2])) (ne_of_lt (lt_trans hm.1 (lt_trans hm.2.1 hm.2.2)))
          | exact absurd (Option.some.inj (by rw [← hqP.1.2.2, hzeq, hqP.1.1.2])) (ne_of_gt hm.1)
          | exact absurd (Option.some.inj (by rw [← hqP.1.2.2, hzeq, hqP.2.1.2])) (ne_of_lt hm.2.1)
          | exact absurd (Option.some.inj (by rw [← hqP.1.2.2, hzeq, hqP.2.2.2])) (ne_of_lt (lt_trans hm.2.1 hm.2.2))
          | exact absurd (Option.some.inj (by rw [← hqP.2.1.2, hzeq, hqP.1.1.2])) (ne_of_gt (lt_trans hm.1 hm.2.1))
          | exact absurd (Option.some.inj (by rw [← hqP.2.1.2, hzeq, hqP.1.2.2])) (ne_of_gt hm.2.1)
          | exact absurd (Option.some.inj (by rw [← hqP.2.1.2, hzeq, hqP.2.2.2])) (ne_of_lt hm.2.2)
          | exact absurd (Option.some.inj (by rw [← hqP.2.2.2, hzeq, hqP.1.1.2])) (ne_of_gt (lt_trans hm.1 (lt_trans hm.2.1 hm.2.2)))
          | exact absurd (Option.some.inj (by rw [← hqP.2.2.2, hzeq, hqP.1.2.2])) (ne_of_gt (lt_trans hm.2.1 hm.2.2))
          | exact absurd (Option.some.inj (by rw [← hqP.2.2.2, hzeq, hqP.2.1.2])) (ne_of_gt hm.2.2)
      rcases hpart_props e1 he1S with ⟨r1, hr10, hpr1⟩
      rcases hpart_props e2 he2S with ⟨r2, hr20, hpr2⟩
      rcases hpart_props x hxS with ⟨rx, hrx0, hpx⟩
      rcases hpart_props y hyS with ⟨ry, hry0, hpy⟩
      have hrx_ne : rx ≠ i1 ∧ rx ≠ i2 := ⟨fun h => hxne.1 (hpinj x hxS e1 he1S (by rw [hpx, hpe1, h])),
        fun h => hxne.2 (hpinj x hxS e2 he2S (by rw [hpx, hpe2, h]))⟩
      have hry_ne : ry ≠ i1 ∧ ry ≠ i2 := ⟨fun h => hyne.1 (hpinj y hyS e1 he1S (by rw [hpy, hpe1, h])),
        fun h => hyne.2 (hpinj y hyS e2 he2S (by rw [hpy, hpe2, h]))⟩
      have hrxy : rx ≠ ry := fun h => hxy (hpinj x hxS y hyS (by rw [hpx, hpy, h]))
      have hP2_mem : ({rx, ry} : Finset (Fin 7)) ∈ GoodPairs2 i1 i2 := by
        rw [Finset.mem_powersetCard]; refine ⟨fun r hr => ?_, by simp [hrxy]⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact Finset.mem_erase.mpr ⟨hrx_ne.2, Finset.mem_erase.mpr ⟨hrx_ne.1, Finset.mem_erase.mpr ⟨hrx0, Finset.mem_univ _⟩⟩⟩
        · exact Finset.mem_erase.mpr ⟨hry_ne.2, Finset.mem_erase.mpr ⟨hry_ne.1, Finset.mem_erase.mpr ⟨hry0, Finset.mem_univ _⟩⟩⟩
      have hSeq_xy : ({e1, e2, x, y} : Finset (Fin n)) = {q.1.1, q.1.2, q.2.1, q.2.2} := by
        have h1 : insert e1 (insert e2 ({x, y} : Finset (Fin n))) = {q.1.1, q.1.2, q.2.1, q.2.2} := by
          rw [← hrem_eq, Finset.insert_erase he2_er, Finset.insert_erase he1S]
        simpa using h1
      have heBadNo0 : (e1, e2) ∈ BadLtNo0 :=
        Finset.mem_filter.mpr ⟨heBad, fun h => hr10 (Option.some.inj (hpr1.symm.trans h)),
          fun h => hr20 (Option.some.inj (hpr2.symm.trans h))⟩
      refine Finset.mem_biUnion.mpr ⟨(e1, e2), heBadNo0, ?_⟩
      dsimp only [Cover]; rw [hpe1, hpe2]
      refine Finset.mem_biUnion.mpr ⟨{rx, ry}, hP2_mem, ?_⟩
      rcases lt_or_gt_of_ne hrxy with hlt | hgt
      · exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rx, by simp, ry, by simp, hlt, hpx, hpy⟩, hSeq_xy⟩
      · refine Finset.mem_image.mpr ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ry, by simp, rx, by simp, hgt, hpy, hpx⟩, ?_⟩
        rw [← hSeq_xy]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
    -- Bound `(Cover e).card ≤ 6 * ((1/7 + D) * n)^2` for every `e ∈ BadLtNo0`!
    have hCover_le : ∀ e ∈ BadLtNo0, ((Cover e).card : ℝ) ≤ 6 * ((1 / 7 + D) * (n : ℝ)) ^ 2 := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heBad, hne01, hne02⟩
      have hb := (Finset.mem_filter.mp (Finset.mem_filter.mp heBad).1).2
      cases h1 : P.part e.1 <;> cases h2 : P.part e.2 <;> simp [h1, h2] at hb hne01 hne02
      rename_i i j
      dsimp only [Cover]; rw [h1, h2]
      have hP2_le : ∀ P2 ∈ GoodPairs2 i j,
          (((Finset.univ.filter fun xy : Fin n × Fin n =>
              ∃ c ∈ P2, ∃ d ∈ P2, c < d ∧ P.part xy.1 = some c ∧ P.part xy.2 = some d).image
              fun xy => ({e.1, e.2, xy.1, xy.2} : Finset (Fin n))).card : ℝ) ≤ ((1 / 7 + D) * (n : ℝ)) ^ 2 := by
        intro P2 hP2
        rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hP2).2 with ⟨c1, c2, hc12, rfl⟩
        have hfilt_sub : (Finset.univ.filter fun xy : Fin n × Fin n =>
            ∃ c ∈ ({c1, c2} : Finset (Fin 7)), ∃ d ∈ ({c1, c2} : Finset (Fin 7)),
              c < d ∧ P.part xy.1 = some c ∧ P.part xy.2 = some d) ⊆
            if c1 < c2 then P.goodFiber c1 ×ˢ P.goodFiber c2 else P.goodFiber c2 ×ˢ P.goodFiber c1 := by
          intro xy hxy
          rcases (Finset.mem_filter.mp hxy).2 with ⟨c, hc, d, hd, hcd, hpc, hpd⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
          split_ifs with hlt
          · rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
            · exact absurd hcd (lt_irrefl _)
            · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpd⟩⟩
            · exact absurd (lt_trans hlt hcd) (lt_irrefl _)
            · exact absurd hcd (lt_irrefl _)
          · rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
            · exact absurd hcd (lt_irrefl _)
            · exact absurd hcd hlt
            · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpd⟩⟩
            · exact absurd hcd (lt_irrefl _)
        have hfib_le : ∀ r : Fin 7, ((P.goodFiber r).card : ℝ) ≤ (1 / 7 + D) * (n : ℝ) := fun r => by
          have := hwD r; unfold wReal at this; rwa [div_le_iff₀ hn_pos] at this
        have hc_img : (((Finset.univ.filter fun xy : Fin n × Fin n =>
              ∃ c ∈ ({c1, c2} : Finset (Fin 7)), ∃ d ∈ ({c1, c2} : Finset (Fin 7)),
                c < d ∧ P.part xy.1 = some c ∧ P.part xy.2 = some d).image
              fun xy => ({e.1, e.2, xy.1, xy.2} : Finset (Fin n))).card : ℝ) ≤
            (((if c1 < c2 then P.goodFiber c1 ×ˢ P.goodFiber c2 else P.goodFiber c2 ×ˢ P.goodFiber c1).card : ℕ) : ℝ) := by
          exact_mod_cast le_trans Finset.card_image_le (Finset.card_le_card hfilt_sub)
        refine le_trans hc_img ?_
        have hDn : 0 ≤ (1 / 7 + D) * (n : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
        split_ifs
        · simp only [Finset.card_product, Nat.cast_mul, sq]
          exact mul_le_mul (hfib_le c1) (hfib_le c2) (Nat.cast_nonneg _) hDn
        · simp only [Finset.card_product, Nat.cast_mul, sq]
          exact mul_le_mul (hfib_le c2) (hfib_le c1) (Nat.cast_nonneg _) hDn
      have hcard_bi : (((GoodPairs2 i j).biUnion fun P2 =>
          (Finset.univ.filter fun xy : Fin n × Fin n =>
            ∃ c ∈ P2, ∃ d ∈ P2, c < d ∧ P.part xy.1 = some c ∧ P.part xy.2 = some d).image
            fun xy => ({e.1, e.2, xy.1, xy.2} : Finset (Fin n))).card : ℝ) ≤
          ∑ P2 ∈ GoodPairs2 i j,
            (((Finset.univ.filter fun xy : Fin n × Fin n =>
              ∃ c ∈ P2, ∃ d ∈ P2, c < d ∧ P.part xy.1 = some c ∧ P.part xy.2 = some d).image
              fun xy => ({e.1, e.2, xy.1, xy.2} : Finset (Fin n))).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      calc _ ≤ ∑ _P2 ∈ GoodPairs2 i j, ((1 / 7 + D) * (n : ℝ)) ^ 2 :=
              le_trans hcard_bi (Finset.sum_le_sum fun P2 hP2 => hP2_le P2 hP2)
        _ = ((GoodPairs2 i j).card : ℝ) * ((1 / 7 + D) * (n : ℝ)) ^ 2 := by simp
        _ = 6 * ((1 / 7 + D) * (n : ℝ)) ^ 2 := by rw [hGP2_card i j hne01 hne02 hb.1]; norm_num
    have hQ_card : (Bad4Sum : ℝ) ≤ (BadLt.card : ℝ) * (6 * ((1 / 7 + D) * (n : ℝ)) ^ 2) := by
      have h1 : (Bad4Sum : ℝ) ≤ (QBad4.card : ℝ) := by exact_mod_cast hBad4_le_Q
      have h2 : (QBad4.card : ℝ) ≤ ∑ e ∈ BadLtNo0, ((Cover e).card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hQ_sub) Finset.card_biUnion_le
      have h3 : ∑ e ∈ BadLtNo0, ((Cover e).card : ℝ) ≤ (BadLtNo0.card : ℝ) * (6 * ((1 / 7 + D) * (n : ℝ)) ^ 2) := by
        calc _ ≤ ∑ _e ∈ BadLtNo0, (6 * ((1 / 7 + D) * (n : ℝ)) ^ 2) := Finset.sum_le_sum fun e he => hCover_le e he
          _ = _ := by simp
      have h4 : (BadLtNo0.card : ℝ) ≤ (BadLt.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      have hnn : (0 : ℝ) ≤ 6 * ((1 / 7 + D) * (n : ℝ)) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
      exact le_trans h1 (le_trans h2 (le_trans h3 (mul_le_mul_of_nonneg_right h4 hnn)))
    have hE_eq : 2 * (BadLt.card : ℝ) = (P.epsE : ℝ) * (n : ℝ) ^ 2 := by
      have hcast : 2 * (BadLt.card : ℝ) = (P.badCrossOrdered : ℝ) := by exact_mod_cast hhalf
      rw [hcast]; unfold PartitionStats.epsE; push_cast; field_simp [ne_of_gt hn_pos]
    have h72 : 72 * (1 / 7 + D) ^ 2 ≤ 2 := by
      calc 72 * (1 / 7 + D) ^ 2 ≤ 72 * (1 / 7 + 1 / 60) ^ 2 := by
            have h1 : 0 ≤ 1 / 7 + D := by linarith only [hD0]
            have h2 : 1 / 7 + D ≤ 1 / 7 + 1 / 60 := by linarith only [hD]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1 h2 2) (by norm_num)
        _ ≤ 2 := by norm_num
    have hEnn : (0 : ℝ) ≤ (P.epsE : ℝ) := by unfold PartitionStats.epsE; push_cast; exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) 2)
    have hstep1 : 24 * (Bad4Sum : ℝ) ≤ 72 * (1 / 7 + D) ^ 2 * ((P.epsE : ℝ) * (n : ℝ) ^ 4) := by
      calc 24 * (Bad4Sum : ℝ) ≤ 24 * ((BadLt.card : ℝ) * (6 * ((1 / 7 + D) * (n : ℝ)) ^ 2)) :=
              mul_le_mul_of_nonneg_left hQ_card (by norm_num)
        _ = 72 * (1 / 7 + D) ^ 2 * ((2 * (BadLt.card : ℝ)) * (n : ℝ) ^ 2) := by ring
        _ = 72 * (1 / 7 + D) ^ 2 * ((P.epsE : ℝ) * (n : ℝ) ^ 4) := by rw [hE_eq]; ring
    have hstep2 : 72 * (1 / 7 + D) ^ 2 * ((P.epsE : ℝ) * (n : ℝ) ^ 4) ≤ 2 * ((P.epsE : ℝ) * (n : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_right h72 (mul_nonneg hEnn (pow_nonneg (Nat.cast_nonneg _) 4))
    linarith
  have hquad_le : (if P.part v = some 0 then (0 : ℝ) else 360 * (n : ℝ) ^ 3) ≤ 360 * (n : ℝ) ^ 3 := by
    split_ifs
    · exact mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 3)
    · exact le_rfl
  have hdiv360 : 360 / (n : ℝ) * (n : ℝ) ^ 4 = 360 * (n : ℝ) ^ 3 := by field_simp [ne_of_gt hn_pos]
  linarith

set_option maxHeartbeats 1600000 in
/-- **Main Reorientation Bound on a Clean Partition `A`** (`B = ∅`, `P.part v = some 0`, ZERO `O(1/n)` error!):
Uses the pure-kernel `32/49` weighted bad-arc table (`badArcWeightAt_ge` + `badArcWeight_sum_le`)!
For EVERY `n > 0`, `T : Tournament n`, `P : PartitionStats T` with `P.badSet = ∅`, `v : Fin n` with
`P.part v = some 0`, `0 ≤ D`, `0 ≤ d0`, `∀ j, wReal P j ≤ 1/7 + D`, and
`∀ z, |badCrossNeigh(z)| ≤ d0 * n`:
  `24 * (degT11 T v - degT11 (reorientVert T P 0 v) v) / n^4 ≤
     polyReor w p x + (192 * (1/7 + D)^2 + 24 * d0) * epsE + 24 * epsE * (|badNeighV T P 0 v| / n)`. -/
theorem reorient_diff_le_polyReor_A {n : ℕ} (hn : 0 < n) (T : Tournament n) (P : PartitionStats T) (v : Fin n)
    (hB0 : P.badSet = ∅) (hv0 : P.part v = some 0)
    {D d0 : ℝ} (hD0 : 0 ≤ D) (hd0_nn : 0 ≤ d0)
    (hwD : ∀ j : Fin 7, wReal P j ≤ 1 / 7 + D)
    (hbadDeg : ∀ z : Fin n,
      (((Finset.univ : Finset (Fin n)).filter fun w =>
        match P.part z, P.part w with
        | some i, some j => i ≠ j ∧ T.adj z w ≠ P7.adj i j
        | _, _ => false).card : ℝ) ≤ d0 * (n : ℝ)) :
    24 * ((degT11 T v : ℝ) - (degT11 (reorientVert T P 0 v) v : ℝ)) / (n : ℝ) ^ 4 ≤
      polyReor (wReal P) (outFrac T P v) (crossFrac T P v) +
      (192 * (1 / 7 + D) ^ 2 + 24 * d0) * (P.epsE : ℝ) +
      24 * (P.epsE : ℝ) * (((badNeighV T P 0 v).card : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn4_pos : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
  rw [div_le_iff₀ hn4_pos]
  have hM := reorient_diff_master hn T P v
  dsimp only at hM
  rw [if_pos hv0, add_zero] at hM
  let T' := reorientVert T P 0 v
  let N := badNeighV T P 0 v
  let All4N := (((Finset.univ : Finset (Fin n)).erase v).powersetCard 4).filter fun S => ¬ Disjoint S N
  let HitBN := All4N.filter fun S => ∃ u ∈ S, P.part u = none
  let BadArcN := All4N.filter fun S =>
    (∀ u ∈ S, (P.part u).isSome) ∧
    ∃ u ∈ S, ∃ w ∈ S, ∃ i j : Fin 7, P.part u = some i ∧ P.part w = some j ∧ i ≠ j ∧ T.adj u w ≠ P7.adj i j
  let d4No0 := d4Specs.filter fun s => s.1 != 0
  let Bad4Sum : ℕ :=
    (d4No0.map fun (a, b_, c, d, g0, g1, g2) =>
      let Qa := (P.goodFiber a).erase v; let Qb := (P.goodFiber b_).erase v
      let Qc := (P.goodFiber c).erase v; let Qd := (P.goodFiber d).erase v
      (((Qa ×ˢ Qb) ×ˢ (Qc ×ˢ Qd)).filter fun q =>
        ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)) ∈ BadArcN ∧
        isGoodMask4 T v q.1.1 q.1.2 q.2.1 q.2.2 g0 g1 g2 = false).card).sum
  -- 0. `HitBN = ∅` since `P.badSet = ∅`!
  have hHitBN0 : HitBN.card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro S hS; rcases (Finset.mem_filter.mp hS).2 with ⟨u, _, huB⟩
    have : u ∈ P.badSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huB⟩
    rw [hB0] at this; cases this
  have hpart_some : ∀ u : Fin n, ∃ j : Fin 7, P.part u = some j := fun u => by
    cases h : P.part u with
    | none =>
        have : u ∈ P.badSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hB0] at this; cases this
    | some j => exact ⟨j, rfl⟩
  -- Rewrite `Bad4Sum` as a sum over `S ∈ BadArcN` of `gFail S ∈ {0, 1}`!
  let isQ0S (S : Finset (Fin n)) : Prop :=
    (∀ u ∈ S, P.part u ≠ some 0) ∧ (∀ u ∈ S, ∀ u' ∈ S, P.part u = P.part u' → u = u')
  let gFail (S : Finset (Fin n)) : ℝ :=
    if hq : ∃ s ∈ d4No0,
        let (a, b_, c, d, g0, g1, g2) := s
        ∃ q ∈ (((P.goodFiber a).erase v ×ˢ (P.goodFiber b_).erase v) ×ˢ
               ((P.goodFiber c).erase v ×ˢ (P.goodFiber d).erase v)),
          ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)) = S ∧
          isGoodMask4 T v q.1.1 q.1.2 q.2.1 q.2.2 g0 g1 g2 = false
    then 1 else 0
  have hBad4_eq_sum : (Bad4Sum : ℝ) ≤ ∑ S ∈ BadArcN, gFail S := by
    let QFail := BadArcN.filter fun S =>
      ∃ s ∈ d4No0, let (a, b_, c, d, g0, g1, g2) := s
        ∃ q ∈ (((P.goodFiber a).erase v ×ˢ (P.goodFiber b_).erase v) ×ˢ
               ((P.goodFiber c).erase v ×ˢ (P.goodFiber d).erase v)),
          ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)) = S ∧
          isGoodMask4 T v q.1.1 q.1.2 q.2.1 q.2.2 g0 g1 g2 = false
    have hsum_eq : ∑ S ∈ BadArcN, gFail S = (QFail.card : ℝ) := by
      simp only [QFail, gFail, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
    rw [hsum_eq]
    have hnat : Bad4Sum ≤ QFail.card := by
      -- Same disjointness + injectivity over `d4No0` as in `reorient_diff_le_polyReor_V`!
      have hmeta : ∀ s ∈ d4No0, s.1 < s.2.1 ∧ s.2.1 < s.2.2.1 ∧ s.2.2.1 < s.2.2.2.1 := d4No0_sorted
      have hnodup : d4No0.Nodup := d4No0_nodup
      have hgo : ∀ L : List (Fin 7 × Fin 7 × Fin 7 × Fin 7 × Nat × Nat × Nat),
          L.Nodup → (∀ s ∈ L, s ∈ d4No0) →
          (L.map fun (a, b_, c, d, g0, g1, g2) =>
            ((((P.goodFiber a).erase v ×ˢ (P.goodFiber b_).erase v) ×ˢ
              ((P.goodFiber c).erase v ×ˢ (P.goodFiber d).erase v)).filter fun q =>
              ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)) ∈ BadArcN ∧
              isGoodMask4 T v q.1.1 q.1.2 q.2.1 q.2.2 g0 g1 g2 = false).card).sum =
          (L.foldr (fun s acc =>
            (((((P.goodFiber s.1).erase v ×ˢ (P.goodFiber s.2.1).erase v) ×ˢ
               ((P.goodFiber s.2.2.1).erase v ×ˢ (P.goodFiber s.2.2.2.1).erase v)).filter fun q =>
              ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)) ∈ BadArcN ∧
              isGoodMask4 T v q.1.1 q.1.2 q.2.1 q.2.2 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2 = false).image
              fun q => ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n))) ∪ acc) ∅).card := by
        intro L hnd hL; induction L with
        | nil => simp
        | cons s tl ih =>
            rcases List.nodup_cons.mp hnd with ⟨hnm, hnd_tl⟩
            rcases s with ⟨a, b_, c, d, g0, g1, g2⟩
            have hm := hmeta _ (hL _ (List.mem_cons_self))
            simp only [List.map_cons, List.sum_cons, List.foldr_cons]
            rw [ih hnd_tl (fun x hx => hL x (List.mem_cons_of_mem _ hx))]
            have hinj : Set.InjOn (fun q : (Fin n × Fin n) × (Fin n × Fin n) => ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)))
                (((((P.goodFiber a).erase v ×ˢ (P.goodFiber b_).erase v) ×ˢ
                   ((P.goodFiber c).erase v ×ˢ (P.goodFiber d).erase v)).filter fun q =>
                  ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)) ∈ BadArcN ∧
                  isGoodMask4 T v q.1.1 q.1.2 q.2.1 q.2.2 g0 g1 g2 = false) : Set _) := by
              intro q1 hq1 q2 hq2 heq
              have hp1 := (Finset.mem_filter.mp hq1).1; have hp2 := (Finset.mem_filter.mp hq2).1
              simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, PartitionStats.goodFiber] at hp1 hp2
              have hpick : ∀ x ∈ ({q2.1.1, q2.1.2, q2.2.1, q2.2.2} : Finset (Fin n)),
                  (P.part x = some a → x = q2.1.1) ∧ (P.part x = some b_ → x = q2.1.2) ∧
                  (P.part x = some c → x = q2.2.1) ∧ (P.part x = some d → x = q2.2.2) := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;>
                  first | rfl | exact absurd (Option.some.inj (by rw [← h, hp2.1.1.2])) (ne_of_lt hm.1)
                        | exact absurd (Option.some.inj (by rw [← h, hp2.1.1.2])) (ne_of_lt (lt_trans hm.1 hm.2.1))
                        | exact absurd (Option.some.inj (by rw [← h, hp2.1.1.2])) (ne_of_lt (lt_trans hm.1 (lt_trans hm.2.1 hm.2.2)))
                        | exact absurd (Option.some.inj (by rw [← h, hp2.1.2.2])) (ne_of_gt hm.1)
                        | exact absurd (Option.some.inj (by rw [← h, hp2.1.2.2])) (ne_of_lt hm.2.1)
                        | exact absurd (Option.some.inj (by rw [← h, hp2.1.2.2])) (ne_of_lt (lt_trans hm.2.1 hm.2.2))
                        | exact absurd (Option.some.inj (by rw [← h, hp2.2.1.2])) (ne_of_gt (lt_trans hm.1 hm.2.1))
                        | exact absurd (Option.some.inj (by rw [← h, hp2.2.1.2])) (ne_of_gt hm.2.1)
                        | exact absurd (Option.some.inj (by rw [← h, hp2.2.1.2])) (ne_of_lt hm.2.2)
                        | exact absurd (Option.some.inj (by rw [← h, hp2.2.2.2])) (ne_of_gt (lt_trans hm.1 (lt_trans hm.2.1 hm.2.2)))
                        | exact absurd (Option.some.inj (by rw [← h, hp2.2.2.2])) (ne_of_gt (lt_trans hm.2.1 hm.2.2))
                        | exact absurd (Option.some.inj (by rw [← h, hp2.2.2.2])) (ne_of_gt hm.2.2)
              dsimp only at heq
              exact Prod.ext (Prod.ext ((hpick q1.1.1 (heq ▸ by simp)).1 hp1.1.1.2) ((hpick q1.1.2 (heq ▸ by simp)).2.1 hp1.1.2.2))
                             (Prod.ext ((hpick q1.2.1 (heq ▸ by simp)).2.2.1 hp1.2.1.2) ((hpick q1.2.2 (heq ▸ by simp)).2.2.2 hp1.2.2.2))
            rw [← Finset.card_image_of_injOn hinj]
            symm; apply Finset.card_union_of_disjoint
            rw [Finset.disjoint_left]; intro S hS1 hS2
            have hmem_ex : ∀ M : List (Fin 7 × Fin 7 × Fin 7 × Fin 7 × Nat × Nat × Nat),
                S ∈ M.foldr (fun x acc =>
                  (((((P.goodFiber x.1).erase v ×ˢ (P.goodFiber x.2.1).erase v) ×ˢ
                     ((P.goodFiber x.2.2.1).erase v ×ˢ (P.goodFiber x.2.2.2.1).erase v)).filter fun q =>
                    ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)) ∈ BadArcN ∧
                    isGoodMask4 T v q.1.1 q.1.2 q.2.1 q.2.2 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 = false).image
                    fun q => ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n))) ∪ acc) ∅ →
                ∃ x ∈ M, S ∈ ((((P.goodFiber x.1).erase v ×ˢ (P.goodFiber x.2.1).erase v) ×ˢ
                  ((P.goodFiber x.2.2.1).erase v ×ˢ (P.goodFiber x.2.2.2.1).erase v)).image
                  fun q => ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n))) := by
              intro M; induction M with
              | nil => intro h; simp at h
              | cons y mtl ihm =>
                  intro h; rcases Finset.mem_union.mp h with hy | hrest
                  · refine ⟨y, List.mem_cons_self, ?_⟩
                    rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
                    exact Finset.mem_image.mpr ⟨q, (Finset.mem_filter.mp hq).1, rfl⟩
                  · rcases ihm hrest with ⟨x, hx, hSx⟩; exact ⟨x, List.mem_cons_of_mem _ hx, hSx⟩
            rcases hmem_ex tl hS2 with ⟨x, hx, hSx⟩
            rcases Finset.mem_image.mp hS1 with ⟨q1, hq1, rfl⟩
            rcases Finset.mem_image.mp hSx with ⟨q2, hq2, hSeq⟩
            have hp1 := (Finset.mem_filter.mp hq1).1
            simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, PartitionStats.goodFiber] at hp1 hq2
            have hset_eq : ({a, b_, c, d} : Finset (Fin 7)) = {x.1, x.2.1, x.2.2.1, x.2.2.2.1} := by
              have h1 : ({q1.1.1, q1.1.2, q1.2.1, q1.2.2} : Finset (Fin n)).image P.part =
                  ({some a, some b_, some c, some d} : Finset (Option (Fin 7))) := by
                simp [hp1.1.1.2, hp1.1.2.2, hp1.2.1.2, hp1.2.2.2]
              have h2 : ({q2.1.1, q2.1.2, q2.2.1, q2.2.2} : Finset (Fin n)).image P.part =
                  ({some x.1, some x.2.1, some x.2.2.1, some x.2.2.2.1} : Finset (Option (Fin 7))) := by
                simp [hq2.1.1.2, hq2.1.2.2, hq2.2.1.2, hq2.2.2.2]
              rw [← hSeq] at h1
              ext r; have := Finset.ext_iff.mp (h1.symm.trans h2) (some r); simpa using this
            have huniq' : ∀ z1 ∈ d4No0, ∀ z2 ∈ d4No0,
                ({z1.1, z1.2.1, z1.2.2.1, z1.2.2.2.1} : Finset (Fin 7)) = {z2.1, z2.2.1, z2.2.2.1, z2.2.2.2.1} → z1 = z2 := d4No0_finset_uniq
            exact hnm ((huniq' _ (hL _ (List.mem_cons_self)) x (hL x (List.mem_cons_of_mem _ hx)) hset_eq) ▸ hx)
      dsimp only [Bad4Sum]; rw [hgo d4No0 hnodup (fun _ hs => hs)]
      apply Finset.card_le_card; intro S hS
      have hmem_ex : ∀ M : List (Fin 7 × Fin 7 × Fin 7 × Fin 7 × Nat × Nat × Nat),
          S ∈ M.foldr (fun x acc =>
            (((((P.goodFiber x.1).erase v ×ˢ (P.goodFiber x.2.1).erase v) ×ˢ
               ((P.goodFiber x.2.2.1).erase v ×ˢ (P.goodFiber x.2.2.2.1).erase v)).filter fun q =>
              ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)) ∈ BadArcN ∧
              isGoodMask4 T v q.1.1 q.1.2 q.2.1 q.2.2 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 = false).image
              fun q => ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n))) ∪ acc) ∅ →
          ∃ x ∈ M, S ∈ ((((P.goodFiber x.1).erase v ×ˢ (P.goodFiber x.2.1).erase v) ×ˢ
            ((P.goodFiber x.2.2.1).erase v ×ˢ (P.goodFiber x.2.2.2.1).erase v)).filter fun q =>
            ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)) ∈ BadArcN ∧
            isGoodMask4 T v q.1.1 q.1.2 q.2.1 q.2.2 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 = false).image
            fun q => ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)) := by
        intro M; induction M with
        | nil => intro h; simp at h
        | cons y mtl ihm =>
            intro h; rcases Finset.mem_union.mp h with hy | hrest
            · exact ⟨y, List.mem_cons_self, hy⟩
            · rcases ihm hrest with ⟨x, hx, hSx⟩; exact ⟨x, List.mem_cons_of_mem _ hx, hSx⟩
      rcases hmem_ex d4No0 hS with ⟨s, hs, hSq⟩
      rcases Finset.mem_image.mp hSq with ⟨q, hq, rfl⟩
      rcases Finset.mem_filter.mp hq with ⟨hqP, hSbad, hmaskF⟩
      exact Finset.mem_filter.mpr ⟨hSbad, s, hs, q, hqP, rfl, hmaskF⟩
    exact_mod_cast hnat
  -- Define total weight `W S := (1_T - 1_T') + gFail S ≤ 2` on `BadArcN`, and split `BadArcN` into:
  --   * `CaseA`: `∃ u w ∈ S` bad crossing arc AND `∃ z ∈ S ∩ N, z ≠ u ∧ z ≠ w` (`24 * 2 * |CaseA| ≤ 24 * epsE * |N| * n^3`)
  --   * `CaseB`: not `CaseA`, AND `∃ u ∈ S ∩ N, ∃ w1 w2 ∈ S, w1 ≠ w2`, both `(u, w1), (u, w2)` bad (`24 * 2 * |CaseB| ≤ 24 * d0 * epsE * n^4`)
  --   * `CaseC`: remaining `S ∈ BadArcN` (EXACTLY ONE bad crossing arc `{u, w}` in `S`, `u ∈ N`, and `S \ {u, w}` disjoint from `N` -> bounded by `badArcWeightAt_ge` + `badArcWeight_sum_le` -> `192 * (1/7 + D)^2 * epsE * n^4`!)
  let W (S : Finset (Fin n)) : ℝ :=
    ((if T.Induces T11 (insert v S) then (1 : ℝ) else 0) -
     (if T'.Induces T11 (insert v S) then (1 : ℝ) else 0)) + gFail S
  have hW_le2 : ∀ S, W S ≤ 2 := fun S => by
    dsimp only [W, gFail]; split_ifs <;> norm_num
  let BadPairs := (Finset.univ : Finset (Fin n × Fin n)).filter fun uv =>
    match P.part uv.1, P.part uv.2 with
    | some i, some j => i ≠ j ∧ T.adj uv.1 uv.2 ≠ P7.adj i j
    | _, _ => false
  let BadLt := BadPairs.filter (fun uv => uv.1.val < uv.2.val)
  have hhalf : 2 * BadLt.card = P.badCrossOrdered := by
    have hgt : (BadPairs.filter (fun uv => uv.2.val < uv.1.val)).card = BadLt.card := by
      refine Finset.card_bij (fun uv _ => (uv.2, uv.1)) ?_ ?_ ?_
      · intro uv huv; rcases Finset.mem_filter.mp huv with ⟨hB, hlt⟩
        have hb := (Finset.mem_filter.mp hB).2
        cases h1 : P.part uv.1 with
        | none => simp [h1] at hb
        | some i =>
            cases h2 : P.part uv.2 with
            | none => simp [h1, h2] at hb
            | some j =>
                simp only [h1, h2] at hb
                have hne : uv.1 ≠ uv.2 := fun h => by rw [h, h2] at h1; exact hb.1 (Option.some.inj h1.symm)
                have hadj' : T.adj uv.2 uv.1 ≠ P7.adj j i := flip_ne_adj T hne hb.1 hb.2
                exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h1, h2, Ne.symm hb.1, hadj']⟩, hlt⟩
      · intro p1 _ p2 _ h; rcases Prod.mk.inj h with ⟨h2, h1⟩; exact Prod.ext h1 h2
      · intro uv huv; rcases Finset.mem_filter.mp huv with ⟨hB, hlt⟩
        have hb := (Finset.mem_filter.mp hB).2
        cases h1 : P.part uv.1 with
        | none => simp [h1] at hb
        | some i =>
            cases h2 : P.part uv.2 with
            | none => simp [h1, h2] at hb
            | some j =>
                simp only [h1, h2] at hb
                have hne : uv.1 ≠ uv.2 := fun h => by rw [h, h2] at h1; exact hb.1 (Option.some.inj h1.symm)
                have hadj' : T.adj uv.2 uv.1 ≠ P7.adj j i := flip_ne_adj T hne hb.1 hb.2
                exact ⟨(uv.2, uv.1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h1, h2, Ne.symm hb.1, hadj']⟩, hlt⟩, rfl⟩
    have hdisj : Disjoint BadLt (BadPairs.filter (fun uv => uv.2.val < uv.1.val)) := by
      rw [Finset.disjoint_left]; intro uv h1 h2
      have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2; omega
    have hunion : BadLt ∪ BadPairs.filter (fun uv => uv.2.val < uv.1.val) = BadPairs := by
      ext uv; simp only [BadLt, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hB; have hb := (Finset.mem_filter.mp hB).2
        cases h1 : P.part uv.1 <;> cases h2 : P.part uv.2 <;> simp [h1, h2] at hb
        have hne : uv.1.val ≠ uv.2.val := fun h => by
          have := Fin.ext h; rw [this, h2] at h1; exact hb.1 (Option.some.inj h1.symm)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hB, hlt⟩
        · exact Or.inr ⟨hB, hgt⟩
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion, hgt] at hc; show 2 * BadLt.card = BadPairs.card; omega
  have hE_eq : (P.badCrossOrdered : ℝ) = (P.epsE : ℝ) * (n : ℝ) ^ 2 := by
    unfold PartitionStats.epsE; push_cast; field_simp [ne_of_gt hn_pos]
  let isBadPair (u w : Fin n) : Prop := (u, w) ∈ BadPairs
  let CaseA := BadArcN.filter fun S =>
    ∃ u ∈ S, ∃ w ∈ S, ∃ z ∈ S, isBadPair u w ∧ z ∈ N ∧ z ≠ u ∧ z ≠ w
  let Rem1 := BadArcN.filter fun S =>
    ¬ (∃ u ∈ S, ∃ w ∈ S, ∃ z ∈ S, isBadPair u w ∧ z ∈ N ∧ z ≠ u ∧ z ≠ w)
  let CaseB := Rem1.filter fun S =>
    ∃ u ∈ S, ∃ w1 ∈ S, ∃ w2 ∈ S, u ∈ N ∧ w1 ≠ w2 ∧ isBadPair u w1 ∧ isBadPair u w2
  let CaseC := Rem1.filter fun S =>
    ¬ (∃ u ∈ S, ∃ w1 ∈ S, ∃ w2 ∈ S, u ∈ N ∧ w1 ≠ w2 ∧ isBadPair u w1 ∧ isBadPair u w2)
  have hsplit_ABC : ∑ S ∈ BadArcN, W S = (∑ S ∈ CaseA, W S) + (∑ S ∈ CaseB, W S) + (∑ S ∈ CaseC, W S) := by
    have h1 := Finset.sum_filter_add_sum_filter_not BadArcN
      (fun S => ∃ u ∈ S, ∃ w ∈ S, ∃ z ∈ S, isBadPair u w ∧ z ∈ N ∧ z ≠ u ∧ z ≠ w) W
    have h2 := Finset.sum_filter_add_sum_filter_not Rem1
      (fun S => ∃ u ∈ S, ∃ w1 ∈ S, ∃ w2 ∈ S, u ∈ N ∧ w1 ≠ w2 ∧ isBadPair u w1 ∧ isBadPair u w2) W
    linarith
  -- Bound CaseA: `24 * ∑_{CaseA} W S ≤ 24 * epsE * |N| * n^3`
  have hCaseA : 24 * (∑ S ∈ CaseA, W S) ≤ 24 * (P.epsE : ℝ) * (N.card : ℝ) * (n : ℝ) ^ 3 := by
    have h1 : ∑ S ∈ CaseA, W S ≤ 2 * (CaseA.card : ℝ) := by
      calc _ ≤ ∑ _S ∈ CaseA, (2 : ℝ) := Finset.sum_le_sum fun S _ => hW_le2 S
        _ = 2 * (CaseA.card : ℝ) := by simp [mul_comm]
    have hcov : CaseA ⊆ ((BadLt ×ˢ N) ×ˢ (Finset.univ : Finset (Fin n))).image
        fun p => ({p.1.1.1, p.1.1.2, p.1.2, p.2} : Finset (Fin n)) := by
      intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSB, u, huS, w, hwS, z, hzS, hub, hzN, hzu, hzw⟩
      have hScard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hSB).1).1).2
      have hne_uw : u ≠ w := by
        have hb := (Finset.mem_filter.mp hub).2
        cases h1 : P.part u <;> cases h2 : P.part w <;> simp [h1, h2] at hb
        intro h; rw [h, h2] at h1; exact hb.1 (Option.some.inj h1.symm)
      have hex : ∃ a b : Fin n, a ∈ S ∧ b ∈ S ∧ (a, b) ∈ BadLt ∧ z ≠ a ∧ z ≠ b := by
        rcases lt_or_gt_of_ne (fun h => hne_uw (Fin.ext h)) with hlt | hgt
        · exact ⟨u, w, huS, hwS, Finset.mem_filter.mpr ⟨hub, hlt⟩, hzu, hzw⟩
        · have hwu : (w, u) ∈ BadPairs := by
            have hb := (Finset.mem_filter.mp hub).2
            cases h1 : P.part u with
            | none => simp [h1] at hb
            | some i =>
                cases h2 : P.part w with
                | none => simp [h1, h2] at hb
                | some j =>
                    simp only [h1, h2] at hb
                    have hadj' : T.adj w u ≠ P7.adj j i := flip_ne_adj T hne_uw hb.1 hb.2
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h1, h2, Ne.symm hb.1, hadj']⟩
          exact ⟨w, u, hwS, huS, Finset.mem_filter.mpr ⟨hwu, hgt⟩, hzw, hzu⟩
      rcases hex with ⟨a, b, haS, hbS, hab, hza, hzb⟩
      have hne_ab : a ≠ b := fun h => by have := (Finset.mem_filter.mp hab).2; simp [h] at this
      have hb_er : b ∈ S.erase a := Finset.mem_erase.mpr ⟨Ne.symm hne_ab, hbS⟩
      have hz_er : z ∈ (S.erase a).erase b := Finset.mem_erase.mpr ⟨hzb, Finset.mem_erase.mpr ⟨hza, hzS⟩⟩
      have hcard1 : (((S.erase a).erase b).erase z).card = 1 := by
        rw [Finset.card_erase_of_mem hz_er, Finset.card_erase_of_mem hb_er, Finset.card_erase_of_mem haS, hScard]
      rcases Finset.card_eq_one.mp hcard1 with ⟨y, hy_eq⟩
      refine Finset.mem_image.mpr ⟨(((a, b), z), y), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hab, hzN⟩, Finset.mem_univ _⟩, ?_⟩
      have h1 : insert a (insert b (insert z ({y} : Finset (Fin n)))) = S := by
        rw [← hy_eq, Finset.insert_erase hz_er, Finset.insert_erase hb_er, Finset.insert_erase haS]
      simpa using h1
    have hc : CaseA.card ≤ BadLt.card * N.card * n := by
      calc CaseA.card ≤ _ := Finset.card_le_card hcov
        _ ≤ _ := Finset.card_image_le
        _ = BadLt.card * N.card * n := by simp [Finset.card_product]
    have h48 : 48 * CaseA.card ≤ 24 * P.badCrossOrdered * N.card * n := by
      calc 48 * CaseA.card ≤ 48 * (BadLt.card * N.card * n) := Nat.mul_le_mul_left 48 hc
        _ = 24 * (2 * BadLt.card) * N.card * n := by ring
        _ = 24 * P.badCrossOrdered * N.card * n := by rw [hhalf]
    have h48R : 48 * (CaseA.card : ℝ) ≤ 24 * (P.badCrossOrdered : ℝ) * (N.card : ℝ) * (n : ℝ) := by exact_mod_cast h48
    rw [hE_eq] at h48R; linarith
  -- Bound CaseB: `24 * ∑_{CaseB} W S ≤ 24 * d0 * epsE * n^4`
  have hCaseB : 24 * (∑ S ∈ CaseB, W S) ≤ 24 * d0 * (P.epsE : ℝ) * (n : ℝ) ^ 4 := by
    have h1 : ∑ S ∈ CaseB, W S ≤ 2 * (CaseB.card : ℝ) := by
      calc _ ≤ ∑ _S ∈ CaseB, (2 : ℝ) := Finset.sum_le_sum fun S _ => hW_le2 S
        _ = 2 * (CaseB.card : ℝ) := by simp [mul_comm]
    let BadOf (u : Fin n) : Finset (Fin n) :=
      Finset.univ.filter fun w => (u, w) ∈ BadPairs
    have hcov : CaseB ⊆ (Finset.univ : Finset (Fin n)).biUnion fun u =>
        (((BadOf u).powersetCard 2) ×ˢ (Finset.univ : Finset (Fin n))).image
          fun p => insert u (insert p.2 p.1) := by
      intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSR, u, huS, w1, hw1S, w2, hw2S, _, hw12, hub1, hub2⟩
      have hScard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hSR).1).1).1).2
      have hne1 : u ≠ w1 := by
        have hb := (Finset.mem_filter.mp hub1).2
        cases h1 : P.part u <;> cases h2 : P.part w1 <;> simp [h1, h2] at hb
        intro h; rw [h, h2] at h1; exact hb.1 (Option.some.inj h1.symm)
      have hne2 : u ≠ w2 := by
        have hb := (Finset.mem_filter.mp hub2).2
        cases h1 : P.part u <;> cases h2 : P.part w2 <;> simp [h1, h2] at hb
        intro h; rw [h, h2] at h1; exact hb.1 (Option.some.inj h1.symm)
      have hw1_er : w1 ∈ S.erase u := Finset.mem_erase.mpr ⟨Ne.symm hne1, hw1S⟩
      have hw2_er : w2 ∈ (S.erase u).erase w1 := Finset.mem_erase.mpr ⟨Ne.symm hw12, Finset.mem_erase.mpr ⟨Ne.symm hne2, hw2S⟩⟩
      have hcard1 : (((S.erase u).erase w1).erase w2).card = 1 := by
        rw [Finset.card_erase_of_mem hw2_er, Finset.card_erase_of_mem hw1_er, Finset.card_erase_of_mem huS, hScard]
      rcases Finset.card_eq_one.mp hcard1 with ⟨y, hy_eq⟩
      refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, Finset.mem_image.mpr ⟨({w1, w2}, y), Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hub1⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hub2⟩,
          by simp [hw12]⟩, Finset.mem_univ _⟩, ?_⟩⟩
      have h1 : insert u (insert w1 (insert w2 ({y} : Finset (Fin n)))) = S := by
        rw [← hy_eq, Finset.insert_erase hw2_er, Finset.insert_erase hw1_er, Finset.insert_erase huS]
      rw [← h1]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
    have hc : CaseB.card ≤ ∑ u : Fin n, Nat.choose (BadOf u).card 2 * n := by
      calc CaseB.card ≤ _ := Finset.card_le_card hcov
        _ ≤ ∑ u : Fin n, ((((BadOf u).powersetCard 2) ×ˢ (Finset.univ : Finset (Fin n))).image
              fun p => insert u (insert p.2 p.1)).card := Finset.card_biUnion_le
        _ ≤ ∑ u : Fin n, Nat.choose (BadOf u).card 2 * n := Finset.sum_le_sum fun u _ => by
            calc _ ≤ (((BadOf u).powersetCard 2) ×ˢ (Finset.univ : Finset (Fin n))).card := Finset.card_image_le
              _ = Nat.choose (BadOf u).card 2 * n := by simp [Finset.card_product, Finset.card_powersetCard]
    have hch2 : ∀ u : Fin n, 2 * Nat.choose (BadOf u).card 2 ≤ (BadOf u).card ^ 2 := fun u => by
      have h := Nat.descFactorial_eq_factorial_mul_choose (BadOf u).card 2
      simpa [Nat.factorial] using h.symm.trans_le (Nat.descFactorial_le_pow (BadOf u).card 2)
    have hsum_deg : ∑ u : Fin n, (BadOf u).card = P.badCrossOrdered := by
      show ∑ u : Fin n, (BadOf u).card = BadPairs.card
      simp only [BadOf, Finset.card_filter]
      rw [← Fintype.sum_prod_type (fun p : Fin n × Fin n => if p ∈ BadPairs then 1 else 0)]
      simp [Finset.card_filter]
    have hsum_sq : (∑ u : Fin n, ((BadOf u).card : ℝ) ^ 2) ≤ d0 * (n : ℝ) * (P.badCrossOrdered : ℝ) := by
      have hdeg_le : ∀ u : Fin n, ((BadOf u).card : ℝ) ≤ d0 * (n : ℝ) := fun u => by
        have hset : BadOf u = (Finset.univ : Finset (Fin n)).filter fun w =>
            match P.part u, P.part w with
            | some i, some j => i ≠ j ∧ T.adj u w ≠ P7.adj i j
            | _, _ => false := by
          ext w
          simp only [BadOf, BadPairs, Finset.mem_filter, Finset.mem_univ, true_and]
          cases P.part u <;> cases P.part w <;> simp
        rw [hset]; exact hbadDeg u
      calc (∑ u : Fin n, ((BadOf u).card : ℝ) ^ 2)
          ≤ ∑ u : Fin n, (d0 * (n : ℝ)) * ((BadOf u).card : ℝ) := Finset.sum_le_sum fun u _ => by
              have hnn : (0 : ℝ) ≤ ((BadOf u).card : ℝ) := Nat.cast_nonneg _
              rw [sq]; exact mul_le_mul_of_nonneg_right (hdeg_le u) hnn
        _ = d0 * (n : ℝ) * ∑ u : Fin n, ((BadOf u).card : ℝ) := (Finset.mul_sum _ _ _).symm
        _ = d0 * (n : ℝ) * (P.badCrossOrdered : ℝ) := by rw [← Nat.cast_sum, hsum_deg]
    have h48R : 48 * (CaseB.card : ℝ) ≤ 24 * (n : ℝ) * ∑ u : Fin n, ((BadOf u).card : ℝ) ^ 2 := by
      have h2c : 2 * CaseB.card ≤ n * ∑ u : Fin n, (BadOf u).card ^ 2 := by
        calc 2 * CaseB.card ≤ 2 * ∑ u : Fin n, Nat.choose (BadOf u).card 2 * n := Nat.mul_le_mul_left 2 hc
          _ = ∑ u : Fin n, (2 * Nat.choose (BadOf u).card 2) * n := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ ∑ u : Fin n, (BadOf u).card ^ 2 * n := Finset.sum_le_sum fun u _ => Nat.mul_le_mul_right n (hch2 u)
          _ = n * ∑ u : Fin n, (BadOf u).card ^ 2 := by rw [← Finset.sum_mul, mul_comm]
      have h2R : 2 * (CaseB.card : ℝ) ≤ (n : ℝ) * ∑ u : Fin n, ((BadOf u).card : ℝ) ^ 2 := by exact_mod_cast h2c
      linarith
    have hbound : 24 * (n : ℝ) * ∑ u : Fin n, ((BadOf u).card : ℝ) ^ 2 ≤ 24 * d0 * (P.epsE : ℝ) * (n : ℝ) ^ 4 := by
      have hmul := mul_le_mul_of_nonneg_left hsum_sq (by positivity : (0 : ℝ) ≤ 24 * (n : ℝ))
      rw [hE_eq] at hmul; linarith
    linarith
  -- Bound CaseC: `24 * ∑_{CaseC} W S ≤ 192 * (1/7 + D)^2 * epsE * n^4` via `badArcWeightAt_ge` + `badArcWeight_sum_le`!
  -- Every `S ∈ CaseC` has:
  --   * A bad crossing edge `{u, w}` with `u ∈ N`,
  --   * NO other vertex of `S` in `N` (`∀ y ∈ S \ {u, w}, y ∉ N`),
  --   * NO other bad crossing arc in `S` (since any second bad arc either misses `u` -> CaseA, or shares `u` -> CaseB!)!
  -- Assign each `S ∈ CaseC` to its UNIQUE bad edge `e = (e1, e2) ∈ BadLt` (with `e1 ∈ N ∨ e2 ∈ N`),
  -- and sum `W S` over all `S ∈ CaseC` with bad edge `e`:
  -- For each ordered pair `(y1, y2)` of the remaining two vertices of `S` (`2` ordered pairs per unordered `S`!),
  -- `W S ≤ badArcWeightAt a b (part y1) (part y2) bothInN`, so:
  -- `2 * ∑_{S has edge e} W S ≤ ∑_{c, d : Fin 7} |V_c| * |V_d| * badArcWeightAt a b c d bothInN ≤ 32 * ((1/7+D)*n)^2`!
  -- Summing over `e ∈ BadLt`: `∑_{CaseC} W S ≤ 16 * |BadLt| * (1/7+D)^2 * n^2 = 8 * (1/7+D)^2 * epsE * n^4`!
  -- Multiply by 24: `192 * (1/7 + D)^2 * epsE * n^4`!
  have hCaseC : 24 * (∑ S ∈ CaseC, W S) ≤ 192 * (1 / 7 + D) ^ 2 * (P.epsE : ℝ) * (n : ℝ) ^ 4 := by
    let BadLtN := BadLt.filter fun e => e.1 ∈ N ∨ e.2 ∈ N
    let FibC (e : Fin n × Fin n) : Finset (Finset (Fin n)) :=
      CaseC.filter fun S => e.1 ∈ S ∧ e.2 ∈ S
    -- Every `S ∈ CaseC` belongs to `FibC e` for at least one `e ∈ BadLtN` (in fact a unique one!).
    have hcovC : CaseC ⊆ BadLtN.biUnion FibC := by
      intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSR, hnoB⟩
      rcases Finset.mem_filter.mp hSR with ⟨hSB, hnoA⟩
      rcases Finset.mem_filter.mp hSB with ⟨hA4N, _, u, huS, w, hwS, i, j, hpi, hpj, hij, hadj⟩
      have hnotDisj := (Finset.mem_filter.mp hA4N).2
      rcases Finset.not_disjoint_iff.mp hnotDisj with ⟨z, hzS, hzN⟩
      have hub : isBadPair u w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hpi, hpj, hij, hadj]⟩
      have hz_in : z = u ∨ z = w := by
        by_contra h; push_neg at h; exact hnoA ⟨u, huS, w, hwS, z, hzS, hub, hzN, h.1, h.2⟩
      have hne_uw : u ≠ w := fun h => hij (Option.some.inj (hpi.symm.trans (h ▸ hpj)))
      rcases lt_or_gt_of_ne (fun h => hne_uw (Fin.ext h)) with hlt | hgt
      · refine Finset.mem_biUnion.mpr ⟨(u, w), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hub, hlt⟩, ?_⟩,
          Finset.mem_filter.mpr ⟨hS, huS, hwS⟩⟩
        rcases hz_in with rfl | rfl
        · exact Or.inl hzN
        · exact Or.inr hzN
      · have hwu : (w, u) ∈ BadPairs := by
          have hadj' : T.adj w u ≠ P7.adj j i := flip_ne_adj T hne_uw hij hadj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hpi, hpj, Ne.symm hij, hadj']⟩
        refine Finset.mem_biUnion.mpr ⟨(w, u), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hwu, hgt⟩, ?_⟩,
          Finset.mem_filter.mpr ⟨hS, hwS, huS⟩⟩
        rcases hz_in with rfl | rfl
        · exact Or.inr hzN
        · exact Or.inl hzN
    -- Even simpler: since `W S` can be negative (Wait: `W S ≥ -1`!), use `max 0 (W S)` so summing over a cover is valid!
    have hle_pos : ∑ S ∈ CaseC, W S ≤ ∑ e ∈ BadLtN, ∑ S ∈ FibC e, max 0 (W S) := by
      calc ∑ S ∈ CaseC, W S
          ≤ ∑ S ∈ CaseC, max 0 (W S) := Finset.sum_le_sum fun S _ => le_max_right 0 (W S)
        _ ≤ ∑ S ∈ BadLtN.biUnion FibC, max 0 (W S) :=
            Finset.sum_le_sum_of_subset_of_nonneg hcovC (fun S _ _ => le_max_left 0 (W S))
        _ ≤ ∑ e ∈ BadLtN, ∑ S ∈ FibC e, max 0 (W S) := by
            -- Standard union bound for non-negative sums
            induction BadLtN using Finset.induction_on with
            | empty => simp
            | insert e s he ih =>
                rw [Finset.biUnion_insert, Finset.sum_insert he]
                have hun : ∑ S ∈ FibC e ∪ s.biUnion FibC, max 0 (W S) ≤
                    (∑ S ∈ FibC e, max 0 (W S)) + (∑ S ∈ s.biUnion FibC, max 0 (W S)) := by
                  have h1 := Finset.sum_union_inter (s₁ := FibC e) (s₂ := s.biUnion FibC) (f := fun S => max 0 (W S))
                  have hnn : 0 ≤ ∑ S ∈ FibC e ∩ s.biUnion FibC, max 0 (W S) :=
                    Finset.sum_nonneg fun S _ => le_max_left 0 _
                  linarith
                linarith
    -- For EVERY `e ∈ BadLtN`, bound `∑ S ∈ FibC e, max 0 (W S) ≤ 16 * ((1/7 + D) * n)^2`!
    have hFib_le : ∀ e ∈ BadLtN, ∑ S ∈ FibC e, max 0 (W S) ≤ 16 * ((1 / 7 + D) * (n : ℝ)) ^ 2 := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heBad, heN⟩
      have hb := (Finset.mem_filter.mp (Finset.mem_filter.mp heBad).1).2
      cases hp1 : P.part e.1 <;> cases hp2 : P.part e.2 <;> simp [hp1, hp2] at hb
      rename_i i1 i2
      -- Orient `(u0, u1)` so `u0 ∈ N` (and `a = part u0 ≠ 0`, `b = part u1 ≠ a`, `bothInN = decide (u1 ∈ N)`!)
      let u0 : Fin n := if e.1 ∈ N then e.1 else e.2
      let u1 : Fin n := if e.1 ∈ N then e.2 else e.1
      let a : Fin 7 := if e.1 ∈ N then i1 else i2
      let b : Fin 7 := if e.1 ∈ N then i2 else i1
      let bothInN : Bool := decide (u1 ∈ N)
      have hu0N : u0 ∈ N := by
        dsimp only [u0]
        split_ifs with h
        · exact h
        · exact heN.resolve_left h
      have hpu0 : P.part u0 = some a := by dsimp only [u0, a]; split_ifs <;> assumption
      have hpu1 : P.part u1 = some b := by dsimp only [u1, b]; split_ifs <;> assumption
      have hab : a ≠ b := by
        dsimp only [a, b]
        split_ifs
        · exact hb.1
        · exact Ne.symm hb.1
      have ha0 : a ≠ 0 := by
        have hm := (Finset.mem_filter.mp hu0N).2; rw [hpu0] at hm; exact hm.1
      have hb0_of_both : bothInN = true → b ≠ 0 := by
        intro hbt; have hu1N : u1 ∈ N := of_decide_eq_true hbt
        have hm := (Finset.mem_filter.mp hu1N).2; rw [hpu1] at hm; exact hm.1
      have hu01_ne : u0 ≠ u1 := fun h => hab (Option.some.inj (hpu0.symm.trans (h ▸ hpu1)))
      have hu01_bad : T.adj u0 u1 = !(P7.adj a b) := by
        have hbad_pair : T.adj u0 u1 ≠ P7.adj a b := by
          dsimp only [u0, u1, a, b]; split_ifs
          · exact hb.2
          · have hne : e.1 ≠ e.2 := fun h => hb.1 (Option.some.inj (hp1.symm.trans (h ▸ hp2)))
            exact flip_ne_adj T hne hb.1 hb.2
        cases h1 : T.adj u0 u1 <;> cases h2 : P7.adj a b <;> simp [h1, h2] at hbad_pair ⊢
      -- Key per-set bound: for EVERY `S ∈ FibC e` and ordered remaining pair `(y1, y2)` with `S = {u0, u1, y1, y2}`
      -- (`y1 ≠ y2`, parts `c, d`), `max 0 (W S) ≤ (badArcWeightAt a b c d bothInN : ℝ)`!
      have hpt_le : ∀ S ∈ FibC e, ∀ y1 y2 : Fin n, ∀ c d : Fin 7,
          y1 ∈ S → y2 ∈ S → y1 ≠ y2 → y1 ≠ u0 → y1 ≠ u1 → y2 ≠ u0 → y2 ≠ u1 →
          P.part y1 = some c → P.part y2 = some d →
          max 0 (W S) ≤ (badArcWeightAt a b c d bothInN : ℝ) := by
        intro S hS y1 y2 c d hy1S hy2S hy12 hy10 hy11 hy20 hy21 hpc hpd
        apply max_le (Nat.cast_nonneg _)
        rcases Finset.mem_filter.mp hS with ⟨hSC, he1S, he2S⟩
        rcases Finset.mem_filter.mp hSC with ⟨hSR, hnoB⟩
        rcases Finset.mem_filter.mp hSR with ⟨hSB, hnoA⟩
        rcases Finset.mem_filter.mp hSB with ⟨hA4N, _, _⟩
        rcases Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA4N).1 with ⟨hSsub, hScard⟩
        have hu0S : u0 ∈ S := by dsimp only [u0]; split_ifs <;> assumption
        have hu1S : u1 ∈ S := by dsimp only [u1]; split_ifs <;> assumption
        have hvNot : v ∉ S := fun hv => (Finset.mem_erase.mp (hSsub hv)).1 rfl
        have hS_eq : ({u0, u1, y1, y2} : Finset (Fin n)) = S := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption
          · rw [hScard]; simp [hu01_ne, Ne.symm hy10, Ne.symm hy20, Ne.symm hy11, Ne.symm hy21, hy12]
        -- Build the 5-vertex embedding `f5 : Fin 5 ↪ Fin n := ![u0, u1, y1, y2, v]`!
        let f5 : Fin 5 → Fin n | 0 => u0 | 1 => u1 | 2 => y1 | 3 => y2 | 4 => v
        have hnev : u0 ≠ v ∧ u1 ≠ v ∧ y1 ≠ v ∧ y2 ≠ v :=
          ⟨fun h => hvNot (h ▸ hu0S), fun h => hvNot (h ▸ hu1S), fun h => hvNot (h ▸ hy1S), fun h => hvNot (h ▸ hy2S)⟩
        have hf5_inj : Function.Injective f5 := by
          intro x y hxy; fin_cases x <;> fin_cases y <;> simp [f5] at hxy ⊢ <;>
            first | rfl | exact absurd hxy hu01_ne | exact absurd hxy.symm hu01_ne |
                    exact absurd hxy hy12 | exact absurd hxy.symm hy12 |
                    exact absurd hxy hy10 | exact absurd hxy.symm hy10 |
                    exact absurd hxy hy11 | exact absurd hxy.symm hy11 |
                    exact absurd hxy hy20 | exact absurd hxy.symm hy20 |
                    exact absurd hxy hy21 | exact absurd hxy.symm hy21 |
                    exact absurd hxy hnev.1 | exact absurd hxy.symm hnev.1 |
                    exact absurd hxy hnev.2.1 | exact absurd hxy.symm hnev.2.1 |
                    exact absurd hxy hnev.2.2.1 | exact absurd hxy.symm hnev.2.2.1 |
                    exact absurd hxy hnev.2.2.2 | exact absurd hxy.symm hnev.2.2.2
        have hf5_img : Finset.univ.image f5 = insert v S := by
          rw [← hS_eq]; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨k, rfl⟩; fin_cases k <;> simp [f5]
          · rintro (rfl | rfl | rfl | rfl | rfl)
            · exact ⟨4, rfl⟩
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
            · exact ⟨3, rfl⟩
        -- Verify `y1 ∉ N` and `y2 ∉ N` (else `CaseA` via `(u0, u1)` and `y_k`!)
        have hu01_bp : isBadPair u0 u1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp only [hpu0, hpu1]; refine ⟨hab, ?_⟩; rw [hu01_bad]; cases P7.adj a b <;> decide⟩
        have hy1_notN : y1 ∉ N := fun h => hnoA ⟨u0, hu0S, u1, hu1S, y1, hy1S, hu01_bp, h, hy10, hy11⟩
        have hy2_notN : y2 ∉ N := fun h => hnoA ⟨u0, hu0S, u1, hu1S, y2, hy2S, hu01_bp, h, hy20, hy21⟩
        -- Verify NO other pair `(x, y)` in `{u0, u1, y1, y2}` is a bad crossing pair!
        have hno_other_bad : ∀ p q : Fin n, p ∈ S → q ∈ S →
            ¬ ({p, q} : Finset (Fin n)) = {u0, u1} → ¬ isBadPair p q := by
          intro p q hpS hqS hneSet hbp
          by_cases hpu : p = u0
          · subst p
            have hqu1 : q ≠ u1 := fun h => hneSet (by rw [h])
            exact hnoB ⟨u0, hpS, u1, hu1S, q, hqS, hu0N, Ne.symm hqu1, hu01_bp, hbp⟩
          · by_cases hqu : q = u0
            · subst q
              have hpu1 : p ≠ u1 := fun h => hneSet (by rw [h, Finset.pair_comm])
              have hqp : isBadPair u0 p := by
                have hb' := (Finset.mem_filter.mp hbp).2
                cases h1 : P.part p with
                | none => simp [h1] at hb'
                | some ip =>
                    simp only [h1, hpu0] at hb'
                    have hne_pq : p ≠ u0 := hpu
                    have hadj' : T.adj u0 p ≠ P7.adj a ip := flip_ne_adj T hne_pq hb'.1 hb'.2
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h1, hpu0, Ne.symm hb'.1, hadj']⟩
              exact hnoB ⟨u0, hqS, u1, hu1S, p, hpS, hu0N, Ne.symm hpu1, hu01_bp, hqp⟩
            · exact hnoA ⟨p, hpS, q, hqS, u0, hu0S, hbp, hu0N, Ne.symm hpu, Ne.symm hqu⟩
        -- Check all hypotheses of `badArcWeightAt_ge` for `adjT := (T.induced f5 hf5_inj).adj`, `adjC := (T'.induced f5 hf5_inj).adj`!
        let adjT := (T.induced f5 hf5_inj).adj
        let adjC := (T'.induced f5 hf5_inj).adj
        have hnot_v : ∀ z : Fin n, ∀ r : Fin 7, z ∈ S → P.part z = some r → r ≠ 0 → z ∉ N →
            T.adj v z = P7.adj 0 r ∧ T'.adj v z = P7.adj 0 r := by
          intro z r hzS hprz hr0 hznotN
          have hzv : z ≠ v := fun h => hvNot (h ▸ hzS)
          have hTvz : T.adj v z = P7.adj 0 r := by
            by_contra hne
            exact hznotN (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ _⟩, by simp [hprz, hr0, hne]⟩)
          have hT'vz : T'.adj v z = P7.adj 0 r := by
            have hvz : v ≠ z := Ne.symm hzv
            dsimp only [T', reorientVert]; simp [hvz, hprz, hr0]
          exact ⟨hTvz, hT'vz⟩
        have hbad_v : ∀ z : Fin n, ∀ r : Fin 7, P.part z = some r → z ∈ N →
            T.adj v z = !(P7.adj 0 r) ∧ T'.adj v z = P7.adj 0 r := by
          intro z r hprz hzN
          have hvz : v ≠ z := Ne.symm (Finset.mem_erase.mp (Finset.mem_filter.mp hzN).1).1
          have hm := (Finset.mem_filter.mp hzN).2; rw [hprz] at hm
          have hTvz : T.adj v z = !(P7.adj 0 r) := by
            cases h1 : T.adj v z <;> cases h2 : P7.adj 0 r <;> simp [h1, h2] at hm ⊢
          have hT'vz : T'.adj v z = P7.adj 0 r := by dsimp only [T', reorientVert]; simp [hvz, hprz, hm.1]
          exact ⟨hTvz, hT'vz⟩
        have hfree_v : ∀ z : Fin n, P.part z = some 0 → T'.adj v z = T.adj v z := fun z hprz => by
          by_cases hvz : v = z
          · subst hvz; simp [T', reorientVert, T.irrefl]
          · dsimp only [T', reorientVert]; simp [hvz, hprz]
        have hT'_nonv : ∀ x y : Fin 4, adjC ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ = adjT ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ := by
          intro x y
          have hne_x : f5 ⟨x.val, by omega⟩ ≠ v := by fin_cases x <;> [exact hnev.1; exact hnev.2.1; exact hnev.2.2.1; exact hnev.2.2.2]
          have hne_y : f5 ⟨y.val, by omega⟩ ≠ v := by fin_cases y <;> [exact hnev.1; exact hnev.2.1; exact hnev.2.2.1; exact hnev.2.2.2]
          by_cases hxy : f5 ⟨x.val, by omega⟩ = f5 ⟨y.val, by omega⟩
          · dsimp only [adjC, adjT, Tournament.induced]; rw [hxy, T'.irrefl, T.irrefl]
          · dsimp only [adjC, adjT, Tournament.induced, T', reorientVert]; simp [hxy, hne_x, hne_y]
        have hge := badArcWeightAt_ge a b c d bothInN adjT adjC
          (fun x => (T.induced f5 hf5_inj).irrefl x)
          (fun x y hxy => (T.induced f5 hf5_inj).total y x (Ne.symm hxy))
          (fun x => (T'.induced f5 hf5_inj).irrefl x)
          (fun x y hxy => (T'.induced f5 hf5_inj).total y x (Ne.symm hxy))
          hu01_bad (by
            change adjC ⟨(0 : Fin 4).val, by omega⟩ ⟨(1 : Fin 4).val, by omega⟩ = !(P7.adj a b)
            rw [hT'_nonv 0 1]; exact hu01_bad)
          (hbad_v u0 a hpu0 hu0N).1 (hbad_v u0 a hpu0 hu0N).2
          (by
            dsimp only [bothInN]; split_ifs with h1
            · exact hbad_v u1 b hpu1 (of_decide_eq_true h1)
            · have hu1_notN : u1 ∉ N := fun hm => h1 (decide_eq_true hm)
              exact ⟨fun hb0 => hnot_v u1 b hu1S hpu1 hb0 hu1_notN, fun hb0 => hfree_v u1 (hb0 ▸ hpu1)⟩)
          ⟨fun hc0 => hnot_v y1 c hy1S hpc hc0 hy1_notN, fun hc0 => hfree_v y1 (hc0 ▸ hpc)⟩
          ⟨fun hd0 => hnot_v y2 d hy2S hpd hd0 hy2_notN, fun hd0 => hfree_v y2 (hd0 ▸ hpd)⟩
          (by
            intro x y hxy hne01
            let parts4 : Fin 4 → Fin 7 | 0 => a | 1 => b | 2 => c | 3 => d
            have hpx : P.part (f5 ⟨x.val, by omega⟩) = some (parts4 x) := by fin_cases x <;> assumption
            have hpy : P.part (f5 ⟨y.val, by omega⟩) = some (parts4 y) := by fin_cases y <;> assumption
            have hfxS : f5 ⟨x.val, by omega⟩ ∈ S := by fin_cases x <;> assumption
            have hfyS : f5 ⟨y.val, by omega⟩ ∈ S := by fin_cases y <;> assumption
            refine ⟨fun hne => ?_, fun _ => hT'_nonv x y⟩
            have hne_pair : ¬ ({f5 ⟨x.val, by omega⟩, f5 ⟨y.val, by omega⟩} : Finset (Fin n)) = {u0, u1} := by
              intro hEq
              have : ∀ z : Fin n, z = f5 ⟨x.val, by omega⟩ ∨ z = f5 ⟨y.val, by omega⟩ ↔ z = u0 ∨ z = u1 := fun z => by
                simpa using Finset.ext_iff.mp hEq z
              fin_cases x <;> fin_cases y <;> simp [f5] at hxy hne01 this
              all_goals first
                | exact Or.elim ((this y1).mp (Or.inr rfl)) hy10 hy11
                | exact Or.elim ((this y2).mp (Or.inr rfl)) hy20 hy21
                | exact Or.elim ((this y1).mp (Or.inl rfl)) hy10 hy11
            have hclean : T.adj (f5 ⟨x.val, by omega⟩) (f5 ⟨y.val, by omega⟩) = P7.adj (parts4 x) (parts4 y) := by
              by_contra hbad
              exact hno_other_bad _ _ hfxS hfyS hne_pair
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [hpx, hpy]; exact ⟨hne, hbad⟩⟩)
            exact ⟨hclean, (hT'_nonv x y).trans hclean⟩)
        -- Connect `isT11Fn adjT`, `isT11Fn adjC`, and `gFail S` to `badArcWeightAt_ge`!
        have hT_iff := induces_T11_iff_isT11Fn T (insert v S) f5 hf5_inj hf5_img
        have hC_iff := induces_T11_iff_isT11Fn T' (insert v S) f5 hf5_inj hf5_img
        have hgFail_le : gFail S ≤
            ((if (a != 0 && b != 0 && c != 0 && d != 0 && a != b && a != c && a != d && b != c && b != d && c != d) then
              (1 - (if isT11Fn (fun x y : Fin 5 =>
                let parts : Fin 4 → Fin 7 | 0 => a | 1 => b | 2 => c | 3 => d
                if x == y then false
                else if hx : x.val < 4 then
                  if hy : y.val < 4 then P7.adj (parts ⟨x.val, hx⟩) (parts ⟨y.val, hy⟩)
                  else
                    let px := parts ⟨x.val, hx⟩
                    let flip := (x.val == 0) || (bothInN && x.val == 1)
                    if flip then P7.adj 0 px else !(P7.adj 0 px)
                else if hy : y.val < 4 then
                  let py := parts ⟨y.val, hy⟩
                  let flip := (y.val == 0) || (bothInN && y.val == 1)
                  if flip then !(P7.adj 0 py) else P7.adj 0 py
                else false) then (1 : Int) else 0)) else 0) : ℝ) := by
          dsimp only [gFail]
          by_cases hq : ∃ s ∈ d4No0,
              let (a, b_, c, d, g0, g1, g2) := s
              ∃ q ∈ (((P.goodFiber a).erase v ×ˢ (P.goodFiber b_).erase v) ×ˢ
                     ((P.goodFiber c).erase v ×ˢ (P.goodFiber d).erase v)),
                ({q.1.1, q.1.2, q.2.1, q.2.2} : Finset (Fin n)) = S ∧
                isGoodMask4 T v q.1.1 q.1.2 q.2.1 q.2.2 g0 g1 g2 = false
          · rw [dif_pos hq]
            rcases hq with ⟨⟨a', b', c', d', g0, g1, g2⟩, hs, q, hqP, hqS, hmaskF⟩
            have hd4 := (List.mem_filter.mp hs).1
            have ha'0 : a' ≠ 0 := bne_iff_ne.mp (List.mem_filter.mp hs).2
            have hm := d4No0_sorted _ hs
            simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, PartitionStats.goodFiber] at hqP
            have hparts_eq : ({a, b, c, d} : Finset (Fin 7)) = {a', b', c', d'} := by
              have h1 : S.image P.part = {some a, some b, some c, some d} := by
                rw [← hS_eq]; simp [hpu0, hpu1, hpc, hpd]
              have h2 : S.image P.part = {some a', some b', some c', some d'} := by
                rw [← hqS]; simp [hqP.1.1.2, hqP.1.2.2, hqP.2.1.2, hqP.2.2.2]
              ext r; have := Finset.ext_iff.mp (h1.symm.trans h2) (some r); simpa using this
            have hcard4 : ({a, b, c, d} : Finset (Fin 7)).card = 4 := by
              rw [hparts_eq]; simp [ne_of_lt hm.1, ne_of_lt (lt_trans hm.1 hm.2.1), ne_of_lt (lt_trans hm.1 (lt_trans hm.2.1 hm.2.2)),
                ne_of_lt hm.2.1, ne_of_lt (lt_trans hm.2.1 hm.2.2), ne_of_lt hm.2.2]
            have h0not : (0 : Fin 7) ∉ ({a, b, c, d} : Finset (Fin 7)) := by
              rw [hparts_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨ha'0.symm, fun h => absurd hm.1 (by rw [← h]; exact not_lt.mpr (Fin.zero_le a')),
                fun h => absurd (lt_trans hm.1 hm.2.1) (by rw [← h]; exact not_lt.mpr (Fin.zero_le a')),
                fun h => absurd (lt_trans hm.1 (lt_trans hm.2.1 hm.2.2)) (by rw [← h]; exact not_lt.mpr (Fin.zero_le a'))⟩
            have hisQ0 : (a != 0 && b != 0 && c != 0 && d != 0 && a != b && a != c && a != d && b != c && b != d && c != d) = true := by
              have hdist : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
                by_contra h; push_neg at h
                have : ({a, b, c, d} : Finset (Fin 7)).card ≤ 3 := by
                  have hcard3 : ∀ x1 x2 x3 : Fin 7, ({x1, x2, x3} : Finset (Fin 7)).card ≤ 3 := fun x1 x2 x3 =>
                    le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) 1)
                  by_cases h1 : a = b
                  · rw [h1]
                    have heq : ({b, b, c, d} : Finset (Fin 7)) = {b, c, d} := by
                      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
                      exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
                    rw [heq]; exact hcard3 b c d
                  · by_cases h2 : a = c
                    · rw [h2]
                      have heq : ({c, b, c, d} : Finset (Fin 7)) = {c, b, d} := by
                        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
                        exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
                      rw [heq]; exact hcard3 c b d
                    · by_cases h3 : a = d
                      · rw [h3]
                        have heq : ({d, b, c, d} : Finset (Fin 7)) = {d, b, c} := by
                          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
                          exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
                        rw [heq]; exact hcard3 d b c
                      · by_cases h4 : b = c
                        · rw [h4]
                          have heq : ({a, c, c, d} : Finset (Fin 7)) = {a, c, d} := by
                            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
                            exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
                          rw [heq]; exact hcard3 a c d
                        · by_cases h5 : b = d
                          · rw [h5]
                            have heq : ({a, d, c, d} : Finset (Fin 7)) = {a, d, c} := by
                              ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
                              exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
                            rw [heq]; exact hcard3 a d c
                          · have h6 := h h1 h2 h3 h4 h5; rw [h6]
                            have heq : ({a, b, d, d} : Finset (Fin 7)) = {a, b, d} := by
                              ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
                              exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
                            rw [heq]; exact hcard3 a b d
                omega
              have hne0 : a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 := by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h0not
                exact ⟨Ne.symm h0not.1, Ne.symm h0not.2.1, Ne.symm h0not.2.2.1, Ne.symm h0not.2.2.2⟩
              simp [hne0.1, hne0.2.1, hne0.2.2.1, hne0.2.2.2, hdist.1, hdist.2.1, hdist.2.2.1, hdist.2.2.2.1, hdist.2.2.2.2.1, hdist.2.2.2.2.2]
            rw [if_pos hisQ0]
            -- Show `isT11Fn adjG = false` (since `adjG` is isomorphic to the `P₇`-on-`{a',b',c',d'}` + `v` tournament,
            -- whose mask fails `isGoodMask4`!)
            have hadjG_false : isT11Fn (fun x y : Fin 5 =>
                let parts : Fin 4 → Fin 7 | 0 => a | 1 => b | 2 => c | 3 => d
                if x == y then false
                else if hx : x.val < 4 then
                  if hy : y.val < 4 then P7.adj (parts ⟨x.val, hx⟩) (parts ⟨y.val, hy⟩)
                  else
                    let px := parts ⟨x.val, hx⟩
                    let flip := (x.val == 0) || (bothInN && x.val == 1)
                    if flip then P7.adj 0 px else !(P7.adj 0 px)
                else if hy : y.val < 4 then
                  let py := parts ⟨y.val, hy⟩
                  let flip := (y.val == 0) || (bothInN && y.val == 1)
                  if flip then !(P7.adj 0 py) else P7.adj 0 py
                else false) = false := by
              by_contra ht
              have htrue : isT11Fn _ = true := Bool.eq_true_of_not_eq_false ht
              let parts : Fin 4 → Fin 7 | 0 => a | 1 => b | 2 => c | 3 => d
              let parts' : Fin 4 → Fin 7 | 0 => a' | 1 => b' | 2 => c' | 3 => d'
              let qv : Fin 4 → Fin n | 0 => q.1.1 | 1 => q.1.2 | 2 => q.2.1 | 3 => q.2.2
              have hqv_S : ∀ k : Fin 4, qv k ∈ S := fun k => by rw [← hqS]; fin_cases k <;> simp [qv]
              have hqv_p : ∀ k : Fin 4, P.part (qv k) = some (parts' k) := fun k => by fin_cases k <;> simp [qv, parts', hqP]
              have hf5_p : ∀ k : Fin 4, P.part (f5 ⟨k.val, by omega⟩) = some (parts k) := fun k => by fin_cases k <;> simp [f5, parts, hpu0, hpu1, hpc, hpd]
              have hex_perm : ∀ k : Fin 4, ∃ j : Fin 4, f5 ⟨j.val, by omega⟩ = qv k := by
                intro k; have hm' := hqv_S k; rw [← hS_eq] at hm'
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
                rcases hm' with h | h | h | h
                · exact ⟨0, h.symm⟩
                · exact ⟨1, h.symm⟩
                · exact ⟨2, h.symm⟩
                · exact ⟨3, h.symm⟩
              choose π hπ using hex_perm
              have hπ_inj : Function.Injective π := fun x y hxy => by
                have heq : qv x = qv y := by rw [← hπ x, ← hπ y, hxy]
                have hpeq : parts' x = parts' y := Option.some.inj ((hqv_p x).symm.trans (heq ▸ hqv_p y))
                fin_cases x <;> fin_cases y <;> simp [parts'] at hpeq ⊢ <;>
                  first | rfl | exact absurd hpeq (ne_of_lt hm.1) | exact absurd hpeq (ne_of_lt (lt_trans hm.1 hm.2.1))
                        | exact absurd hpeq (ne_of_lt (lt_trans hm.1 (lt_trans hm.2.1 hm.2.2))) | exact absurd hpeq (ne_of_gt hm.1)
                        | exact absurd hpeq (ne_of_lt hm.2.1) | exact absurd hpeq (ne_of_lt (lt_trans hm.2.1 hm.2.2))
                        | exact absurd hpeq (ne_of_gt (lt_trans hm.1 hm.2.1)) | exact absurd hpeq (ne_of_gt hm.2.1)
                        | exact absurd hpeq (ne_of_lt hm.2.2) | exact absurd hpeq (ne_of_gt (lt_trans hm.1 (lt_trans hm.2.1 hm.2.2)))
                        | exact absurd hpeq (ne_of_gt (lt_trans hm.2.1 hm.2.2)) | exact absurd hpeq (ne_of_gt hm.2.2)
              have hπ_part : ∀ k : Fin 4, parts (π k) = parts' k := fun k =>
                Option.some.inj ((hf5_p (π k)).symm.trans (by rw [hπ k, hqv_p k]))
              -- Build tournament `H_G` on `Fin 5` matching `adjG`, and transport via `π` to `H'_G` matching `(a',b',c',d')` + `mVal`!
              let mVal : Nat :=
                (if T.adj v q.1.1 then 1 else 0) + (if T.adj v q.1.2 then 2 else 0) +
                (if T.adj v q.2.1 then 4 else 0) + (if T.adj v q.2.2 then 8 else 0)
              have hmLt : mVal < 16 := by dsimp [mVal]; split_ifs <;> omega
              let H_G : Tournament 5 :=
                { adj := fun x y =>
                    if x == y then false
                    else if hx : x.val < 4 then
                      if hy : y.val < 4 then P7.adj (parts ⟨x.val, hx⟩) (parts ⟨y.val, hy⟩)
                      else
                        let px := parts ⟨x.val, hx⟩
                        let flip := (x.val == 0) || (bothInN && x.val == 1)
                        if flip then P7.adj 0 px else !(P7.adj 0 px)
                    else if hy : y.val < 4 then
                      let py := parts ⟨y.val, hy⟩
                      let flip := (y.val == 0) || (bothInN && y.val == 1)
                      if flip then !(P7.adj 0 py) else P7.adj 0 py
                    else false
                  irrefl := fun x => by simp
                  total := fun x y hxy => by
                    have hne_parts : ∀ i j : Fin 4, i ≠ j → parts i ≠ parts j := by
                      simp only [Bool.and_eq_true, bne_iff_ne] at hisQ0
                      intro i j hij; fin_cases i <;> fin_cases j <;> simp [parts] at hij ⊢ <;>
                        first | exact hisQ0.1.1.1.1.1.2 | exact hisQ0.1.1.1.1.2 | exact hisQ0.1.1.1.2
                              | exact hisQ0.1.1.2 | exact hisQ0.1.2 | exact hisQ0.2
                              | exact Ne.symm hisQ0.1.1.1.1.1.2 | exact Ne.symm hisQ0.1.1.1.1.2 | exact Ne.symm hisQ0.1.1.1.2
                              | exact Ne.symm hisQ0.1.1.2 | exact Ne.symm hisQ0.1.2 | exact Ne.symm hisQ0.2
                    have h1 : (x == y) = false := beq_false_of_ne hxy
                    have h2 : (y == x) = false := beq_false_of_ne (Ne.symm hxy)
                    by_cases hx : x.val < 4 <;> by_cases hy : y.val < 4
                    · simp only [h1, h2, hx, hy, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
                      exact P7.total _ _ (hne_parts ⟨x.val, hx⟩ ⟨y.val, hy⟩ (fun h => hxy (Fin.ext (Fin.mk.inj h))))
                    · simp only [h1, h2, hx, hy, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
                      cases ((x.val == 0) || (bothInN && x.val == 1)) <;> cases P7.adj 0 (parts ⟨x.val, hx⟩) <;> simp
                    · simp only [h1, h2, hx, hy, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
                      cases ((y.val == 0) || (bothInN && y.val == 1)) <;> cases P7.adj 0 (parts ⟨y.val, hy⟩) <;> simp
                    · exfalso; exact hxy (Fin.ext (by omega)) }
              let H'_G : Tournament 5 :=
                { adj := fun x y =>
                    if x == y then false
                    else if hx : x.val < 4 then
                      if hy : y.val < 4 then P7.adj (parts' ⟨x.val, hx⟩) (parts' ⟨y.val, hy⟩)
                      else !(((mVal >>> x.val) &&& 1) != 0)
                    else if hy : y.val < 4 then (((mVal >>> y.val) &&& 1) != 0) else false
                  irrefl := fun x => by simp
                  total := fun x y hxy => by
                    have h1 : (x == y) = false := beq_false_of_ne hxy
                    have h2 : (y == x) = false := beq_false_of_ne (Ne.symm hxy)
                    by_cases hx : x.val < 4 <;> by_cases hy : y.val < 4
                    · simp only [h1, h2, hx, hy, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
                      have hne : parts' ⟨x.val, hx⟩ ≠ parts' ⟨y.val, hy⟩ := by
                        intro heq; apply hxy; apply Fin.ext
                        have : (⟨x.val, hx⟩ : Fin 4) = ⟨y.val, hy⟩ := by
                          fin_cases x <;> fin_cases y <;> simp [parts'] at hx hy heq ⊢ <;>
                            first | rfl | exact absurd heq (ne_of_lt hm.1) | exact absurd heq (ne_of_lt (lt_trans hm.1 hm.2.1))
                                  | exact absurd heq (ne_of_lt (lt_trans hm.1 (lt_trans hm.2.1 hm.2.2))) | exact absurd heq (ne_of_gt hm.1)
                                  | exact absurd heq (ne_of_lt hm.2.1) | exact absurd heq (ne_of_lt (lt_trans hm.2.1 hm.2.2))
                                  | exact absurd heq (ne_of_gt (lt_trans hm.1 hm.2.1)) | exact absurd heq (ne_of_gt hm.2.1)
                                  | exact absurd heq (ne_of_lt hm.2.2) | exact absurd heq (ne_of_gt (lt_trans hm.1 (lt_trans hm.2.1 hm.2.2)))
                                  | exact absurd heq (ne_of_gt (lt_trans hm.2.1 hm.2.2)) | exact absurd heq (ne_of_gt hm.2.2)
                        exact Fin.mk.inj this
                      exact P7.total _ _ hne
                    · simp only [h1, h2, hx, hy, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
                    · simp only [h1, h2, hx, hy, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]; simp
                    · exfalso; exact hxy (Fin.ext (by omega)) }
              have hiso_H : H'_G.IsIso H_G := by
                let φ5 : Fin 5 → Fin 5 := fun x => if hx : x.val < 4 then ⟨(π ⟨x.val, hx⟩).val, by omega⟩ else 4
                have hφ_inj : Function.Injective φ5 := by
                  intro x y hxy; by_cases hx : x.val < 4 <;> by_cases hy : y.val < 4
                  · simp only [φ5, hx, hy, ↓reduceDIte] at hxy
                    exact Fin.ext (Fin.mk.inj (hπ_inj (Fin.ext (Fin.mk.inj hxy))))
                  · simp only [φ5, hx, hy, ↓reduceDIte] at hxy; have := congrArg Fin.val hxy; dsimp at this; omega
                  · simp only [φ5, hx, hy, ↓reduceDIte] at hxy; have := congrArg Fin.val hxy; dsimp at this; omega
                  · exact Fin.ext (by omega)
                have hbit : ∀ k : Fin 4, (((mVal >>> k.val) &&& 1) != 0) = T.adj v (qv k) := by
                  intro k; dsimp only [mVal]; rw [mask4_bit_eq]; fin_cases k <;> rfl
                have hTv_eq : ∀ j : Fin 4,
                    (let flip := (j.val == 0) || (bothInN && j.val == 1)
                     if flip then !(P7.adj 0 (parts j)) else P7.adj 0 (parts j)) = T.adj v (f5 ⟨j.val, by omega⟩) := by
                  intro j; simp only [Bool.and_eq_true, bne_iff_ne] at hisQ0
                  fin_cases j <;> simp only [Fin.val_zero, Fin.val_one, Fin.val_two, parts, f5, beq_self_eq_true,
                    Bool.true_or, ↓reduceIte, beq_iff_eq, OfNat.one_ne_ofNat, OfNat.zero_ne_ofNat, Bool.false_or]
                  · exact (hbad_v u0 a hpu0 hu0N).1.symm
                  · dsimp only [bothInN]; by_cases h1 : u1 ∈ N
                    · simp [h1, (hbad_v u1 b hpu1 h1).1]
                    · simp [h1, (hnot_v u1 b hu1S hpu1 hisQ0.1.1.1.1.1.1.1.1.2 h1).1]
                  · simp [(hnot_v y1 c hy1S hpc hisQ0.1.1.1.1.1.1.1.2 hy1_notN).1]
                  · simp [(hnot_v y2 d hy2S hpd hisQ0.1.1.1.1.1.1.2 hy2_notN).1]
                refine ⟨Equiv.ofBijective φ5 (Finite.injective_iff_bijective.mp hφ_inj), fun x y => ?_⟩
                by_cases hxy : x = y
                · subst hxy; simp [H'_G.irrefl, H_G.irrefl]
                · have hneφ : φ5 x ≠ φ5 y := hφ_inj.ne hxy
                  have h1 : (x == y) = false := beq_false_of_ne hxy
                  have h2 : (φ5 x == φ5 y) = false := beq_false_of_ne hneφ
                  have h4 : ¬ ((4 : Fin 5).val < 4) := by decide
                  change H'_G.adj x y = H_G.adj (φ5 x) (φ5 y)
                  simp only [H'_G, H_G, h1, h2, Bool.false_eq_true, ↓reduceIte]
                  by_cases hx : x.val < 4 <;> by_cases hy : y.val < 4
                  · simp only [hx, hy, φ5, ↓reduceDIte, Fin.isLt, Fin.eta]
                    rw [hπ_part ⟨x.val, hx⟩, hπ_part ⟨y.val, hy⟩]
                  · simp only [hx, hy, φ5, ↓reduceDIte, Fin.isLt, h4, Fin.eta]
                    rw [hbit ⟨x.val, hx⟩, ← hπ ⟨x.val, hx⟩, ← hTv_eq (π ⟨x.val, hx⟩)]
                    cases (((π ⟨x.val, hx⟩).val == 0) || (bothInN && (π ⟨x.val, hx⟩).val == 1)) <;> simp
                  · simp only [hx, hy, φ5, ↓reduceDIte, Fin.isLt, h4, Fin.eta]
                    rw [hbit ⟨y.val, hy⟩, ← hπ ⟨y.val, hy⟩, ← hTv_eq (π ⟨y.val, hy⟩)]
                  · exfalso; exact hxy (Fin.ext (by omega))
              have hT11_H' : isT11Fn H'_G.adj = true :=
                (isT11Fn_iff H'_G).mpr (((isT11Fn_iff H_G).mp htrue).trans hiso_H.symm)
              have hiff_raw := T11_type1111_iff_d4Specs a' b' c' d' ⟨mVal, hmLt⟩ hm.1 hm.2.1 hm.2.2
              dsimp only at hiff_raw
              rcases hiff_raw.mp hT11_H' with ⟨g0', g1', g2', hmem', hm'⟩
              have huniq := d4Specs_tuple_uniq
              have heqs := huniq _ hmem' _ hd4 rfl rfl rfl rfl
              injection heqs with _ heqs1; injection heqs1 with _ heqs2; injection heqs2 with _ heqs3; injection heqs3 with _ heqs4
              injection heqs4 with hg0 heqs5; injection heqs5 with hg1 hg2
              subst hg0; subst hg1; subst hg2
              unfold isGoodMask4 at hmaskF; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hmaskF
              rcases hm' with h | h | h
              · exact hmaskF.1.1 h
              · exact hmaskF.1.2 h
              · exact hmaskF.2 h
            rw [hadjG_false]; norm_num
          · rw [dif_neg hq]; split_ifs <;> norm_num
        have hgeR : ((if isT11Fn adjT then (1 : ℝ) else 0) - (if isT11Fn adjC then (1 : ℝ) else 0) +
            ((if (a != 0 && b != 0 && c != 0 && d != 0 && a != b && a != c && a != d && b != c && b != d && c != d) then
              (1 - (if isT11Fn (fun x y : Fin 5 =>
                let parts : Fin 4 → Fin 7 | 0 => a | 1 => b | 2 => c | 3 => d
                if x == y then false
                else if hx : x.val < 4 then
                  if hy : y.val < 4 then P7.adj (parts ⟨x.val, hx⟩) (parts ⟨y.val, hy⟩)
                  else
                    let px := parts ⟨x.val, hx⟩
                    let flip := (x.val == 0) || (bothInN && x.val == 1)
                    if flip then P7.adj 0 px else !(P7.adj 0 px)
                else if hy : y.val < 4 then
                  let py := parts ⟨y.val, hy⟩
                  let flip := (y.val == 0) || (bothInN && y.val == 1)
                  if flip then !(P7.adj 0 py) else P7.adj 0 py
                else false) then (1 : Int) else 0)) else 0) : ℝ)) ≤ (badArcWeightAt a b c d bothInN : ℝ) := by
          exact_mod_cast hge
        have h1T : (if T.Induces T11 (insert v S) then (1 : ℝ) else 0) = (if isT11Fn adjT then 1 else 0) := by
          by_cases h : T.Induces T11 (insert v S)
          · rw [if_pos h, if_pos (hT_iff.mp h)]
          · rw [if_neg h, if_neg (fun ht => h (hT_iff.mpr ht))]
        have h1C : (if T'.Induces T11 (insert v S) then (1 : ℝ) else 0) = (if isT11Fn adjC then 1 else 0) := by
          by_cases h : T'.Induces T11 (insert v S)
          · rw [if_pos h, if_pos (hC_iff.mp h)]
          · rw [if_neg h, if_neg (fun ht => h (hC_iff.mpr ht))]
        dsimp only [W]; rw [h1T, h1C]; linarith
      -- Double-count ordered pairs `(y1, y2)` with `{u0, u1, y1, y2} ∈ FibC e` (`2` ordered pairs per `S ∈ FibC e`!):
      let OrdPairs := (Finset.univ : Finset (Fin n × Fin n)).filter fun y =>
        y.1 ≠ y.2 ∧ y.1 ≠ u0 ∧ y.1 ≠ u1 ∧ y.2 ≠ u0 ∧ y.2 ≠ u1 ∧ ({u0, u1, y.1, y.2} : Finset (Fin n)) ∈ FibC e
      have h2sum : 2 * ∑ S ∈ FibC e, max 0 (W S) = ∑ y ∈ OrdPairs, max 0 (W ({u0, u1, y.1, y.2} : Finset (Fin n))) := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := OrdPairs) (t := FibC e)
          (g := fun y : Fin n × Fin n => ({u0, u1, y.1, y.2} : Finset (Fin n)))
          (fun y hy => (Finset.mem_filter.mp hy).2.2.2.2.2.2)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hcongr : ∑ y ∈ OrdPairs.filter (fun y => ({u0, u1, y.1, y.2} : Finset (Fin n)) = S),
            max 0 (W ({u0, u1, y.1, y.2} : Finset (Fin n))) =
            ((OrdPairs.filter (fun y => ({u0, u1, y.1, y.2} : Finset (Fin n)) = S)).card : ℝ) * max 0 (W S) := by
          rw [Finset.sum_congr rfl (fun y hy => by rw [(Finset.mem_filter.mp hy).2]), Finset.sum_const, nsmul_eq_mul]
        rw [hcongr]
        have hfib2 : (OrdPairs.filter (fun y => ({u0, u1, y.1, y.2} : Finset (Fin n)) = S)).card = 2 := by
          rcases Finset.mem_filter.mp hS with ⟨hSC, he1S, he2S⟩
          have hu0S : u0 ∈ S := by dsimp only [u0]; split_ifs <;> assumption
          have hu1S : u1 ∈ S := by dsimp only [u1]; split_ifs <;> assumption
          have hScard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hSC).1).1).1).1).2
          have hu1_er : u1 ∈ S.erase u0 := Finset.mem_erase.mpr ⟨Ne.symm hu01_ne, hu1S⟩
          have hrem2 : ((S.erase u0).erase u1).card = 2 := by
            rw [Finset.card_erase_of_mem hu1_er, Finset.card_erase_of_mem hu0S, hScard]
          rcases Finset.card_eq_two.mp hrem2 with ⟨p1, p2, hp12, hrem_eq⟩
          have hne_p1 : p1 ≠ u0 ∧ p1 ≠ u1 :=
            ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase (hrem_eq.symm ▸ Finset.mem_insert_self _ _))).1,
             (Finset.mem_erase.mp (hrem_eq.symm ▸ Finset.mem_insert_self _ _)).1⟩
          have hne_p2 : p2 ≠ u0 ∧ p2 ≠ u1 :=
            ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase (hrem_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).1,
             (Finset.mem_erase.mp (hrem_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1⟩
          have hSeq1 : ({u0, u1, p1, p2} : Finset (Fin n)) = S := by
            have h1 : insert u0 (insert u1 ({p1, p2} : Finset (Fin n))) = S := by
              rw [← hrem_eq, Finset.insert_erase hu1_er, Finset.insert_erase hu0S]
            simpa using h1
          have hSeq2 : ({u0, u1, p2, p1} : Finset (Fin n)) = S := by
            rw [← hSeq1]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
          have heq_pair : OrdPairs.filter (fun y => ({u0, u1, y.1, y.2} : Finset (Fin n)) = S) = {(p1, p2), (p2, p1)} := by
            ext ⟨z1, z2⟩; simp only [OrdPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
            constructor
            · rintro ⟨⟨hz12, hz10, hz11, hz20, hz21, _⟩, hEq⟩
              have h1m : z1 ∈ ({p1, p2} : Finset (Fin n)) := by
                rw [← hrem_eq]; exact Finset.mem_erase.mpr ⟨hz11, Finset.mem_erase.mpr ⟨hz10, hEq ▸ by simp⟩⟩
              have h2m : z2 ∈ ({p1, p2} : Finset (Fin n)) := by
                rw [← hrem_eq]; exact Finset.mem_erase.mpr ⟨hz21, Finset.mem_erase.mpr ⟨hz20, hEq ▸ by simp⟩⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1m h2m
              rcases h1m with rfl | rfl <;> rcases h2m with rfl | rfl
              · exact absurd rfl hz12
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨rfl, rfl⟩
              · exact absurd rfl hz12
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact ⟨⟨hp12, hne_p1.1, hne_p1.2, hne_p2.1, hne_p2.2, hSeq1 ▸ hS⟩, hSeq1⟩
              · exact ⟨⟨Ne.symm hp12, hne_p2.1, hne_p2.2, hne_p1.1, hne_p1.2, hSeq2 ▸ hS⟩, hSeq2⟩
          rw [heq_pair]; simp [hp12]
        rw [hfib2]; norm_num
      have hsum_ord : ∑ y ∈ OrdPairs, max 0 (W ({u0, u1, y.1, y.2} : Finset (Fin n))) ≤
          ∑ c : Fin 7, ∑ d : Fin 7, ((P.goodFiber c).card : ℝ) * ((P.goodFiber d).card : ℝ) * (badArcWeightAt a b c d bothInN : ℝ) := by
        have hsub : OrdPairs ⊆ (Finset.univ : Finset (Fin 7 × Fin 7)).biUnion fun cd => P.goodFiber cd.1 ×ˢ P.goodFiber cd.2 := by
          intro y _; rcases hpart_some y.1 with ⟨c, hpc⟩; rcases hpart_some y.2 with ⟨d, hpd⟩
          exact Finset.mem_biUnion.mpr ⟨(c, d), Finset.mem_univ _, Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpd⟩⟩⟩
        have hdisj : ∀ cd1 cd2 : Fin 7 × Fin 7, cd1 ≠ cd2 →
            Disjoint (P.goodFiber cd1.1 ×ˢ P.goodFiber cd1.2) (P.goodFiber cd2.1 ×ˢ P.goodFiber cd2.2) := by
          intro cd1 cd2 hne; rw [Finset.disjoint_left]; intro y h1 h2
          rcases Finset.mem_product.mp h1 with ⟨ha1, hb1⟩; rcases Finset.mem_product.mp h2 with ⟨ha2, hb2⟩
          have e1 := Option.some.inj ((Finset.mem_filter.mp ha1).2.symm.trans (Finset.mem_filter.mp ha2).2)
          have e2 := Option.some.inj ((Finset.mem_filter.mp hb1).2.symm.trans (Finset.mem_filter.mp hb2).2)
          exact hne (Prod.ext e1 e2)
        calc ∑ y ∈ OrdPairs, max 0 (W ({u0, u1, y.1, y.2} : Finset (Fin n)))
            ≤ ∑ y ∈ OrdPairs, (badArcWeightAt a b ((P.part y.1).getD 0) ((P.part y.2).getD 0) bothInN : ℝ) := by
                apply Finset.sum_le_sum; intro y hy
                rcases Finset.mem_filter.mp hy with ⟨_, hy12, hy10, hy11, hy20, hy21, hSf⟩
                rcases hpart_some y.1 with ⟨c, hpc⟩; rcases hpart_some y.2 with ⟨d, hpd⟩
                rw [hpc, hpd, Option.getD_some, Option.getD_some]
                exact hpt_le _ hSf y.1 y.2 c d (by simp) (by simp) hy12 hy10 hy11 hy20 hy21 hpc hpd
          _ ≤ ∑ y ∈ (Finset.univ : Finset (Fin 7 × Fin 7)).biUnion (fun cd => P.goodFiber cd.1 ×ˢ P.goodFiber cd.2),
                (badArcWeightAt a b ((P.part y.1).getD 0) ((P.part y.2).getD 0) bothInN : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
          _ = ∑ cd : Fin 7 × Fin 7, ∑ y ∈ P.goodFiber cd.1 ×ˢ P.goodFiber cd.2,
                (badArcWeightAt a b ((P.part y.1).getD 0) ((P.part y.2).getD 0) bothInN : ℝ) :=
                Finset.sum_biUnion (fun cd1 _ cd2 _ hne => hdisj cd1 cd2 hne)
          _ = ∑ c : Fin 7, ∑ d : Fin 7, ((P.goodFiber c).card : ℝ) * ((P.goodFiber d).card : ℝ) * (badArcWeightAt a b c d bothInN : ℝ) := by
                rw [Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
                have hcon : ∑ y ∈ P.goodFiber c ×ˢ P.goodFiber d,
                    (badArcWeightAt a b ((P.part y.1).getD 0) ((P.part y.2).getD 0) bothInN : ℝ) =
                    ∑ _y ∈ P.goodFiber c ×ˢ P.goodFiber d, (badArcWeightAt a b c d bothInN : ℝ) :=
                  Finset.sum_congr rfl fun y hy => by
                    rcases Finset.mem_product.mp hy with ⟨h1, h2⟩
                    rw [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]; rfl
                rw [hcon, Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.cast_mul]
      have hfib_le : ∀ r : Fin 7, ((P.goodFiber r).card : ℝ) ≤ (1 / 7 + D) * (n : ℝ) := fun r => by
        have := hwD r; unfold wReal at this; rwa [div_le_iff₀ hn_pos] at this
      have h32 : ((∑ c : Fin 7, ∑ d : Fin 7, badArcWeightAt a b c d bothInN : ℕ) : ℝ) ≤ 32 := by
        exact_mod_cast badArcWeight_sum_le ha0 (Ne.symm hab) bothInN hb0_of_both
      have hsum_32 : ∑ c : Fin 7, ∑ d : Fin 7,
          ((P.goodFiber c).card : ℝ) * ((P.goodFiber d).card : ℝ) * (badArcWeightAt a b c d bothInN : ℝ) ≤
          32 * ((1 / 7 + D) * (n : ℝ)) ^ 2 := by
        have hDn : 0 ≤ (1 / 7 + D) * (n : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
        calc _ ≤ ∑ c : Fin 7, ∑ d : Fin 7, ((1 / 7 + D) * (n : ℝ)) ^ 2 * (badArcWeightAt a b c d bothInN : ℝ) :=
                Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => by
                  have h1 : ((P.goodFiber c).card : ℝ) * ((P.goodFiber d).card : ℝ) ≤ ((1 / 7 + D) * (n : ℝ)) ^ 2 := by
                    rw [sq]; exact mul_le_mul (hfib_le c) (hfib_le d) (Nat.cast_nonneg _) hDn
                  exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
          _ = ((1 / 7 + D) * (n : ℝ)) ^ 2 * ∑ c : Fin 7, ∑ d : Fin 7, (badArcWeightAt a b c d bothInN : ℝ) := by
                simp only [← Finset.mul_sum]
          _ ≤ ((1 / 7 + D) * (n : ℝ)) ^ 2 * 32 := by
                refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
                rw [Nat.cast_sum] at h32
                simp_rw [Nat.cast_sum] at h32
                exact h32
          _ = 32 * ((1 / 7 + D) * (n : ℝ)) ^ 2 := by ring
      linarith
    have hBadLtN_le : (BadLtN.card : ℝ) ≤ (BadLt.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
    have hE2 : 2 * (BadLt.card : ℝ) = (P.epsE : ℝ) * (n : ℝ) ^ 2 := by
      have : 2 * (BadLt.card : ℝ) = (P.badCrossOrdered : ℝ) := by exact_mod_cast hhalf
      rw [this, hE_eq]
    have hC_sum : ∑ S ∈ CaseC, W S ≤ (BadLt.card : ℝ) * (16 * ((1 / 7 + D) * (n : ℝ)) ^ 2) := by
      calc ∑ S ∈ CaseC, W S
          ≤ ∑ e ∈ BadLtN, ∑ S ∈ FibC e, max 0 (W S) := hle_pos
        _ ≤ ∑ _e ∈ BadLtN, (16 * ((1 / 7 + D) * (n : ℝ)) ^ 2) := Finset.sum_le_sum fun e he => hFib_le e he
        _ = (BadLtN.card : ℝ) * (16 * ((1 / 7 + D) * (n : ℝ)) ^ 2) := by simp
        _ ≤ (BadLt.card : ℝ) * (16 * ((1 / 7 + D) * (n : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right hBadLtN_le (mul_nonneg (by norm_num) (sq_nonneg _))
    calc 24 * (∑ S ∈ CaseC, W S)
        ≤ 24 * ((BadLt.card : ℝ) * (16 * ((1 / 7 + D) * (n : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left hC_sum (by norm_num)
      _ = 192 * (1 / 7 + D) ^ 2 * ((2 * (BadLt.card : ℝ)) * (n : ℝ) ^ 2) := by ring
      _ = 192 * (1 / 7 + D) ^ 2 * (P.epsE : ℝ) * (n : ℝ) ^ 4 := by rw [hE2]; ring
  -- Combine `hM`, `hHitBN0`, `hBad4_eq_sum`, `hsplit_ABC`, `hCaseA`, `hCaseB`, `hCaseC`!
  have hsum_W : (∑ S ∈ BadArcN,
      ((if T.Induces T11 (insert v S) then (1 : ℝ) else 0) -
       (if T'.Induces T11 (insert v S) then (1 : ℝ) else 0))) + (Bad4Sum : ℝ) ≤
      ∑ S ∈ BadArcN, W S := by
    have h1 : ∑ S ∈ BadArcN, W S = (∑ S ∈ BadArcN,
      ((if T.Induces T11 (insert v S) then (1 : ℝ) else 0) -
       (if T'.Induces T11 (insert v S) then (1 : ℝ) else 0))) + ∑ S ∈ BadArcN, gFail S :=
      Finset.sum_add_distrib
    linarith
  have hN_div : 24 * (P.epsE : ℝ) * ((N.card : ℝ) / (n : ℝ)) * (n : ℝ) ^ 4 =
      24 * (P.epsE : ℝ) * (N.card : ℝ) * (n : ℝ) ^ 3 := by
    field_simp [ne_of_gt hn_pos]
  rw [hHitBN0] at hM; simp only [Nat.cast_zero, mul_zero, add_zero] at hM
  have hring : (polyReor (wReal P) (outFrac T P v) (crossFrac T P v) +
      (192 * (1 / 7 + D) ^ 2 + 24 * d0) * (P.epsE : ℝ) +
      24 * (P.epsE : ℝ) * ((N.card : ℝ) / (n : ℝ))) * (n : ℝ) ^ 4 =
      (n : ℝ) ^ 4 * polyReor (wReal P) (outFrac T P v) (crossFrac T P v) +
      192 * (1 / 7 + D) ^ 2 * (P.epsE : ℝ) * (n : ℝ) ^ 4 +
      24 * d0 * (P.epsE : ℝ) * (n : ℝ) ^ 4 +
      24 * (P.epsE : ℝ) * ((N.card : ℝ) / (n : ℝ)) * (n : ℝ) ^ 4 := by ring
  linarith only [hM, hsum_W, hsplit_ABC, hCaseA, hCaseB, hCaseC, hN_div, hring]

end Paley7Inducibility.Bernstein


end
