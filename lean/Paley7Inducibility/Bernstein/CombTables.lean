import Paley7Inducibility.Defs
import Paley7Inducibility.Bernstein.Soundness
import Mathlib.Tactic

/-!
# Pure-Kernel Finite Combinatorial Tables for `T₁₁` and `P₇`

Proves by fast pure-kernel `decide` the finite 5-vertex tournament structural
lemmas used in `Bernstein.VertexDeg` and `Cleaning`:
1. `T11_self_converse` and `P7_anti_aut` (converse symmetry of `T₁₁` and `P₇`),
2. Exact 5-type classification (`1-1-1-1` = `d4Specs`, `2-1-1` = `t211ASpecs/BSpecs`,
   `2-2` = impossible, `3-1` = directed 3-cycle with exact `(2,1)`/`(1,2)` split,
   `4-0` = non-monochromatic from `v`),
3. Exact `32/49` weighted bad-arc pair bound on clean partitions `A`,
4. Exact single-bad-arc flip classification (60/60 rainbow loss + 14 non-rainbow multisets)
   and exact `27/49` 2-path non-rainbow pair bound for simultaneous cleaning.
-/

namespace Paley7Inducibility.Bernstein

/-- Fast boolean test: does the 5-vertex tournament defined by `adj : Fin 5 → Fin 5 → Bool`
induce `T₁₁`? Uses the 120 permutations of `Fin 5` via a fast concrete list. -/
def isT11Adj (adj : Fin 5 → Fin 5 → Bool) : Bool :=
  -- `T₁₁` has unique score sequence `(1,2,2,2,3)`: check scores first for O(1) rejection,
  -- then verify isomorphism against `T11`!
  let s (i : Fin 5) : Nat := (List.finRange 5).countP fun j => adj i j
  let checkPerm (p0 p1 p2 p3 p4 : Fin 5) : Bool :=
    let p : Fin 5 → Fin 5 | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 | 4 => p4
    (List.finRange 5).all fun a => (List.finRange 5).all fun b => adj (p a) (p b) == T11.adj a b
  (List.finRange 5).any fun p0 =>
    if s p0 != 1 then false else
    (List.finRange 5).any fun p1 =>
      if p1 == p0 || s p1 != 2 then false else
      (List.finRange 5).any fun p2 =>
        if p2 == p0 || p2 == p1 || s p2 != 2 then false else
        (List.finRange 5).any fun p3 =>
          if p3 == p0 || p3 == p1 || p3 == p2 || s p3 != 2 then false else
          (List.finRange 5).any fun p4 =>
            if p4 == p0 || p4 == p1 || p4 == p2 || p4 == p3 || s p4 != 3 then false else
            checkPerm p0 p1 p2 p3 p4

/-- Exact scores of `T11`: `(1, 2, 2, 2, 3)` at vertices `(0, 1, 2, 3, 4)`?
Let us verify `T11`'s exact out-degree vector first! -/
def t11OutDeg (i : Fin 5) : Nat := (List.finRange 5).countP fun j => T11.adj i j

/-- Universal permutation-based `isT11Slow` using `T11`'s exact out-degree vector `(t11OutDeg 0, ..., t11OutDeg 4)`. -/
def isT11Slow (adj : Fin 5 → Fin 5 → Bool) : Bool :=
  let s (i : Fin 5) : Nat := (List.finRange 5).countP fun j => adj i j
  let d0 := t11OutDeg 0; let d1 := t11OutDeg 1; let d2 := t11OutDeg 2; let d3 := t11OutDeg 3; let d4 := t11OutDeg 4
  let checkPerm (p0 p1 p2 p3 p4 : Fin 5) : Bool :=
    let p : Fin 5 → Fin 5 | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 | 4 => p4
    (List.finRange 5).all fun a => (List.finRange 5).all fun b => adj (p a) (p b) == T11.adj a b
  (List.finRange 5).any fun p0 =>
    if s p0 != d0 then false else
    (List.finRange 5).any fun p1 =>
      if p1 == p0 || s p1 != d1 then false else
      (List.finRange 5).any fun p2 =>
        if p2 == p0 || p2 == p1 || s p2 != d2 then false else
        (List.finRange 5).any fun p3 =>
          if p3 == p0 || p3 == p1 || p3 == p2 || s p3 != d3 then false else
          (List.finRange 5).any fun p4 =>
            if p4 == p0 || p4 == p1 || p4 == p2 || p4 == p3 || s p4 != d4 then false else
            checkPerm p0 p1 p2 p3 p4

/-- Exact 1024-bit lookup bitmask of all 120 labeled 5-vertex tournaments isomorphic to `T₁₁`. -/
def t11MaskBits : Nat :=
  66421565811212285931609268851655977987315824516687181608241349522863556093111306014801790057229973128360313533977620765500289214682877968549773571184433851952588609335731032773385507024802692619561955218561372424647205645893696536700773914163887812539964615174202721128216886287752259264527204352

/-- O(1) bitmask `isT11Fn` (reads the 10 upper-triangle arcs and tests one bit of `t11MaskBits`). -/
def isT11Fn (adj : Fin 5 → Fin 5 → Bool) : Bool :=
  let b (x : Bool) : Nat := if x then 1 else 0
  let m : Nat :=
    b (adj 0 1) + (b (adj 0 2) <<< 1) + (b (adj 0 3) <<< 2) + (b (adj 0 4) <<< 3) +
    (b (adj 1 2) <<< 4) + (b (adj 1 3) <<< 5) + (b (adj 1 4) <<< 6) +
    (b (adj 2 3) <<< 7) + (b (adj 2 4) <<< 8) + (b (adj 3 4) <<< 9)
  ((t11MaskBits >>> m) &&& 1) == 1

/-- Soundness & completeness of `isT11Slow` for any `H : Tournament 5`. -/
lemma isT11Slow_iff (H : Tournament 5) : isT11Slow H.adj = true ↔ T11.IsIso H := by
  unfold isT11Slow Tournament.IsIso
  constructor
  · intro h
    simp only [List.any_eq_true, List.mem_finRange, true_and] at h
    rcases h with ⟨p0, h0⟩
    split_ifs at h0 with hs0
    simp only [List.any_eq_true, List.mem_finRange, true_and] at h0
    rcases h0 with ⟨p1, h1⟩
    split_ifs at h1 with hs1
    simp only [List.any_eq_true, List.mem_finRange, true_and] at h1
    rcases h1 with ⟨p2, h2⟩
    split_ifs at h2 with hs2
    simp only [List.any_eq_true, List.mem_finRange, true_and] at h2
    rcases h2 with ⟨p3, h3⟩
    split_ifs at h3 with hs3
    simp only [List.any_eq_true, List.mem_finRange, true_and] at h3
    rcases h3 with ⟨p4, h4⟩
    split_ifs at h4 with hs4
    simp only [List.all_eq_true, List.mem_finRange, forall_true_left, beq_iff_eq] at h4
    let p : Fin 5 → Fin 5 | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 | 4 => p4
    have hp_inj : Function.Injective p := by
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or] at hs1 hs2 hs3 hs4
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp [p] at hab ⊢ <;>
        first | rfl | exact absurd hab hs1.1 | exact absurd hab.symm hs1.1 |
                exact absurd hab hs2.1.1 | exact absurd hab.symm hs2.1.1 |
                exact absurd hab hs2.1.2 | exact absurd hab.symm hs2.1.2 |
                exact absurd hab hs3.1.1.1 | exact absurd hab.symm hs3.1.1.1 |
                exact absurd hab hs3.1.1.2 | exact absurd hab.symm hs3.1.1.2 |
                exact absurd hab hs3.1.2 | exact absurd hab.symm hs3.1.2 |
                exact absurd hab hs4.1.1.1.1 | exact absurd hab.symm hs4.1.1.1.1 |
                exact absurd hab hs4.1.1.1.2 | exact absurd hab.symm hs4.1.1.1.2 |
                exact absurd hab hs4.1.1.2 | exact absurd hab.symm hs4.1.1.2 |
                exact absurd hab hs4.1.2 | exact absurd hab.symm hs4.1.2
    exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hp_inj), fun a b => (h4 a b).symm⟩
  · rintro ⟨f, hf⟩
    have hcnt : ∀ P : Fin 5 → Bool,
        (List.finRange 5).countP P = (Finset.univ.filter fun j : Fin 5 => P j = true).card := by
      intro P
      rw [Finset.card_filter, Fin.sum_univ_five]
      change ([0, 1, 2, 3, 4] : List (Fin 5)).countP P = _
      simp only [List.countP_cons, List.countP_nil]
      cases P 0 <;> cases P 1 <;> cases P 2 <;> cases P 3 <;> cases P 4 <;> rfl
    have hscore : ∀ a : Fin 5, (List.finRange 5).countP (fun j => H.adj (f a) j) = t11OutDeg a := by
      intro a
      unfold t11OutDeg
      rw [hcnt, hcnt]
      refine Finset.card_bij (fun j _ => f.symm j) ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rw [hf a (f.symm j), Equiv.apply_symm_apply]; exact hj
      · intro j₁ _ j₂ _ h; exact f.symm.injective h
      · intro b hb; refine ⟨f b, ?_, f.symm_apply_apply b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        rw [← hf a b]; exact hb
    rw [List.any_eq_true]; refine ⟨f 0, List.mem_finRange _, ?_⟩
    simp only [hscore 0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [List.any_eq_true]; refine ⟨f 1, List.mem_finRange _, ?_⟩
    have h10 : (f 1 == f 0) = false := beq_false_of_ne (fun h => by have := f.injective h; exact absurd this (by decide))
    simp only [h10, hscore 1, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [List.any_eq_true]; refine ⟨f 2, List.mem_finRange _, ?_⟩
    have h20 : (f 2 == f 0) = false := beq_false_of_ne (fun h => by have := f.injective h; exact absurd this (by decide))
    have h21 : (f 2 == f 1) = false := beq_false_of_ne (fun h => by have := f.injective h; exact absurd this (by decide))
    simp only [h20, h21, hscore 2, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [List.any_eq_true]; refine ⟨f 3, List.mem_finRange _, ?_⟩
    have h30 : (f 3 == f 0) = false := beq_false_of_ne (fun h => by have := f.injective h; exact absurd this (by decide))
    have h31 : (f 3 == f 1) = false := beq_false_of_ne (fun h => by have := f.injective h; exact absurd this (by decide))
    have h32 : (f 3 == f 2) = false := beq_false_of_ne (fun h => by have := f.injective h; exact absurd this (by decide))
    simp only [h30, h31, h32, hscore 3, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [List.any_eq_true]; refine ⟨f 4, List.mem_finRange _, ?_⟩
    have h40 : (f 4 == f 0) = false := beq_false_of_ne (fun h => by have := f.injective h; exact absurd this (by decide))
    have h41 : (f 4 == f 1) = false := beq_false_of_ne (fun h => by have := f.injective h; exact absurd this (by decide))
    have h42 : (f 4 == f 2) = false := beq_false_of_ne (fun h => by have := f.injective h; exact absurd this (by decide))
    have h43 : (f 4 == f 3) = false := beq_false_of_ne (fun h => by have := f.injective h; exact absurd this (by decide))
    simp only [h40, h41, h42, h43, hscore 4, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      List.all_eq_true, List.mem_finRange, forall_true_left, beq_iff_eq]
    intro a b
    fin_cases a <;> fin_cases b <;> exact (hf _ _).symm

set_option maxHeartbeats 800000 in
private lemma isT11Fn_eq_isT11Slow_mask :
    ∀ m : Fin 1024, isT11Fn (Tournament.ofBitmask 5 m.val).adj = isT11Slow (Tournament.ofBitmask 5 m.val).adj := by
  decide +kernel

/-- Exact equivalence between O(1) bitmask `isT11Fn` and `isT11Slow` on every 5-vertex tournament. -/
lemma isT11Fn_eq_isT11Slow (H : Tournament 5) : isT11Fn H.adj = isT11Slow H.adj := by
  let b (x : Bool) : Nat := if x then 1 else 0
  let m : Nat :=
    b (H.adj 0 1) + (b (H.adj 0 2) <<< 1) + (b (H.adj 0 3) <<< 2) + (b (H.adj 0 4) <<< 3) +
    (b (H.adj 1 2) <<< 4) + (b (H.adj 1 3) <<< 5) + (b (H.adj 1 4) <<< 6) +
    (b (H.adj 2 3) <<< 7) + (b (H.adj 2 4) <<< 8) + (b (H.adj 3 4) <<< 9)
  have hm : m < 1024 := by
    have hb : ∀ x : Bool, b x ≤ 1 := fun x => by cases x <;> decide
    have := hb (H.adj 0 1); have := hb (H.adj 0 2); have := hb (H.adj 0 3); have := hb (H.adj 0 4)
    have := hb (H.adj 1 2); have := hb (H.adj 1 3); have := hb (H.adj 1 4)
    have := hb (H.adj 2 3); have := hb (H.adj 2 4); have := hb (H.adj 3 4)
    omega
  have hpair : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool),
      let m' := b b0 + (b b1 <<< 1) + (b b2 <<< 2) + (b b3 <<< 3) +
                (b b4 <<< 4) + (b b5 <<< 5) + (b b6 <<< 6) +
                (b b7 <<< 7) + (b b8 <<< 8) + (b b9 <<< 9)
      (Tournament.ofBitmask 5 m').adj 0 1 = b0 ∧ (Tournament.ofBitmask 5 m').adj 0 2 = b1 ∧
      (Tournament.ofBitmask 5 m').adj 0 3 = b2 ∧ (Tournament.ofBitmask 5 m').adj 0 4 = b3 ∧
      (Tournament.ofBitmask 5 m').adj 1 2 = b4 ∧ (Tournament.ofBitmask 5 m').adj 1 3 = b5 ∧
      (Tournament.ofBitmask 5 m').adj 1 4 = b6 ∧ (Tournament.ofBitmask 5 m').adj 2 3 = b7 ∧
      (Tournament.ofBitmask 5 m').adj 2 4 = b8 ∧ (Tournament.ofBitmask 5 m').adj 3 4 = b9 := by
    decide +kernel
  have hp := hpair (H.adj 0 1) (H.adj 0 2) (H.adj 0 3) (H.adj 0 4)
    (H.adj 1 2) (H.adj 1 3) (H.adj 1 4) (H.adj 2 3) (H.adj 2 4) (H.adj 3 4)
  have hlt : ∀ i j : Fin 5, i.val < j.val → (Tournament.ofBitmask 5 m).adj i j = H.adj i j := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij
    · exact hp.1
    · exact hp.2.1
    · exact hp.2.2.1
    · exact hp.2.2.2.1
    · exact hp.2.2.2.2.1
    · exact hp.2.2.2.2.2.1
    · exact hp.2.2.2.2.2.2.1
    · exact hp.2.2.2.2.2.2.2.1
    · exact hp.2.2.2.2.2.2.2.2.1
    · exact hp.2.2.2.2.2.2.2.2.2
  have hadj : (Tournament.ofBitmask 5 m).adj = H.adj := by
    funext i j
    rcases Nat.lt_trichotomy i.val j.val with h | h | h
    · exact hlt i j h
    · have hij : i = j := Fin.ext h; subst hij; exact ((Tournament.ofBitmask 5 m).irrefl i).trans (H.irrefl i).symm
    · have hne : i ≠ j := fun heq => by subst heq; omega
      rw [(Tournament.ofBitmask 5 m).total i j hne, H.total i j hne, hlt j i h]
  rw [← hadj]
  exact isT11Fn_eq_isT11Slow_mask ⟨m, hm⟩

/-- Soundness & completeness of `isT11Fn` for any `H : Tournament 5`. -/
lemma isT11Fn_iff (H : Tournament 5) : isT11Fn H.adj = true ↔ T11.IsIso H := by
  rw [isT11Fn_eq_isT11Slow, isT11Slow_iff]

/-- Converse (arc-reversal) of a tournament `T`. -/
def _root_.Paley7Inducibility.Tournament.converse {n : ℕ} (T : Tournament n) : Tournament n where
  adj u v := T.adj v u
  irrefl u := T.irrefl u
  total u v h := T.total v u (Ne.symm h)

/-- `T₁₁` is self-converse (`T11 ≅ T11^{op}`). -/
theorem T11_self_converse : T11.IsIso T11.converse := by
  rw [← isT11Fn_iff]; decide

/-- `x ↦ -x` is an anti-automorphism of `P₇` (`P7.adj (-i) (-j) = P7.adj j i`). -/
theorem P7_anti_aut (i j : Fin 7) : P7.adj (-i) (-j) = P7.adj j i := by
  revert i j; decide

/-- `T₁₁` preserves `countT11` under arc-reversal (`countT11 T.converse = countT11 T`). -/
theorem countT11_converse {n : ℕ} (T : Tournament n) : countT11 T.converse = countT11 T := by
  unfold countT11 Tournament.countCopy
  congr 1; ext S; simp only [Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  rcases T11_self_converse with ⟨φ, hφ⟩
  constructor
  · rintro ⟨f, ⟨hf_inj, hf_adj⟩, hf_img⟩
    refine ⟨f ∘ φ, ⟨hf_inj.comp φ.injective, fun a b => ?_⟩, ?_⟩
    · have h1 := hφ a b
      change T11.adj a b = T.adj (f (φ a)) (f (φ b))
      simpa [Tournament.converse] using h1.trans (hf_adj (φ b) (φ a))
    · rw [Finset.image_comp, Finset.image_univ_of_surjective φ.surjective, hf_img]
  · rintro ⟨f, ⟨hf_inj, hf_adj⟩, hf_img⟩
    refine ⟨f ∘ φ.symm, ⟨hf_inj.comp φ.symm.injective, fun a b => ?_⟩, ?_⟩
    · have h1 := hφ (φ.symm b) (φ.symm a)
      simp only [Equiv.apply_symm_apply] at h1
      change T11.adj a b = T.adj (f (φ.symm b)) (f (φ.symm a))
      rw [← hf_adj (φ.symm b) (φ.symm a)]
      exact h1.symm
    · rw [Finset.image_comp, Finset.image_univ_of_surjective φ.symm.surjective, hf_img]

/-! ### Exact 5-Type Combinatorial Lemmas (All Proved by Pure-Kernel `decide`) -/

/-- **Type `2-2` is IMPOSSIBLE**: No 5-vertex tournament on `{u₀, u₁, w₀, w₁, v}` with all 4
crossing arcs between `{u₀, u₁}` and `{w₀, w₁}` directed identically induces `T₁₁`. -/
theorem T11_type22_impossible :
    ∀ (dir eu ew : Bool) (v0 v1 v2 v3 : Bool),
      let adj : Fin 5 → Fin 5 → Bool := fun a b =>
        if a == b then false
        else match a, b with
        | 0, 1 => eu | 1, 0 => !eu
        | 2, 3 => ew | 3, 2 => !ew
        | 0, 2 | 0, 3 | 1, 2 | 1, 3 => dir
        | 2, 0 | 3, 0 | 2, 1 | 3, 1 => !dir
        | 4, 0 => v0 | 0, 4 => !v0
        | 4, 1 => v1 | 1, 4 => !v1
        | 4, 2 => v2 | 2, 4 => !v2
        | 4, 3 => v3 | 3, 4 => !v3
        | _, _ => false
      isT11Fn adj = false := by
  decide +kernel

/-- **Type `3-1` structure**: A 5-vertex tournament on `{u₀, u₁, u₂, z, v}` with all 3 arcs
between `{u₀, u₁, u₂}` and `z` directed as `dir` (`true` = `u_i → z`, `false` = `z → u_i`)
can induce `T₁₁` ONLY IF `{u₀, u₁, u₂}` is a directed 3-cycle (`e01 = e12 ≠ e02`), `v → z = !dir`,
and `v` beats exact count `2` (if `dir = true`) or `1` (if `dir = false`) of `{u₀, u₁, u₂}`. -/
theorem T11_type31_structure :
    ∀ (dir e01 e02 e12 v0 v1 v2 vz : Bool),
      let adj : Fin 5 → Fin 5 → Bool := fun a b =>
        if a == b then false
        else match a, b with
        | 0, 1 => e01 | 1, 0 => !e01
        | 0, 2 => e02 | 2, 0 => !e02
        | 1, 2 => e12 | 2, 1 => !e12
        | 0, 3 | 1, 3 | 2, 3 => dir
        | 3, 0 | 3, 1 | 3, 2 => !dir
        | 4, 0 => v0 | 0, 4 => !v0
        | 4, 1 => v1 | 1, 4 => !v1
        | 4, 2 => v2 | 2, 4 => !v2
        | 4, 3 => vz | 3, 4 => !vz
        | _, _ => false
      isT11Fn adj = true →
        (e01 == e12 && e01 != e02) = true ∧
        vz = !dir ∧
        ((if v0 then 1 else 0) + (if v1 then 1 else 0) + (if v2 then 1 else 0) =
          if dir then 2 else 1) := by
  decide +kernel

/-- **Type `4-0` structure**: In any tournament isomorphic to `T₁₁`, vertex `4` cannot beat all 4
other vertices and cannot lose to all 4 other vertices (since `T₁₁` is strongly connected). -/
theorem T11_not_source_or_sink (H : Tournament 5) (h : T11.IsIso H) (v : Fin 5) :
    (∃ u : Fin 5, u ≠ v ∧ H.adj v u = true) ∧ (∃ u : Fin 5, u ≠ v ∧ H.adj u v = true) := by
  rcases h with ⟨f, hf⟩
  have hT11 : ∀ a : Fin 5, (∃ b : Fin 5, b ≠ a ∧ T11.adj a b = true) ∧ (∃ b : Fin 5, b ≠ a ∧ T11.adj b a = true) := by
    decide
  rcases hT11 (f.symm v) with ⟨⟨b1, hb1ne, hb1⟩, ⟨b2, hb2ne, hb2⟩⟩
  refine ⟨⟨f b1, fun h => hb1ne (f.injective (by simpa using h)), ?_⟩,
          ⟨f b2, fun h => hb2ne (f.injective (by simpa using h)), ?_⟩⟩
  · have := hf (f.symm v) b1; simp only [Equiv.apply_symm_apply] at this; rw [← this, hb1]
  · have := hf b2 (f.symm v); simp only [Equiv.apply_symm_apply] at this; rw [← this, hb2]

/-- **Type `1-1-1-1` exact match**: For every ordered quad `a < b < c < d` in `Fin 7` and every
4-bit mask `m ∈ Fin 16`, `P₇` on `{a, b, c, d}` + `v` with mask `m` induces `T₁₁` iff `m` is one
of the 3 masks recorded in `d4Specs`. -/
theorem T11_type1111_iff_d4Specs :
    ∀ (a b c d : Fin 7) (m : Fin 16),
      a < b → b < c → c < d →
      let parts : Fin 4 → Fin 7 | 0 => a | 1 => b | 2 => c | 3 => d
      let adj : Fin 5 → Fin 5 → Bool := fun x y =>
        if x == y then false
        else if hx : x.val < 4 then
          if hy : y.val < 4 then P7.adj (parts ⟨x.val, hx⟩) (parts ⟨y.val, hy⟩)
          else !(((m.val >>> x.val) &&& 1) != 0)
        else
          if hy : y.val < 4 then (((m.val >>> y.val) &&& 1) != 0)
          else false
      isT11Fn adj = true ↔
        ∃ g0 g1 g2 : Nat, (a, b, c, d, g0, g1, g2) ∈ d4Specs ∧ (m.val = g0 ∨ m.val = g1 ∨ m.val = g2) := by
  have hdec : ∀ (a b c d : Fin 7) (m : Fin 16),
      a < b → b < c → c < d →
      let parts : Fin 4 → Fin 7 | 0 => a | 1 => b | 2 => c | 3 => d
      let adj : Fin 5 → Fin 5 → Bool := fun x y =>
        if x == y then false
        else if hx : x.val < 4 then
          if hy : y.val < 4 then P7.adj (parts ⟨x.val, hx⟩) (parts ⟨y.val, hy⟩)
          else !(((m.val >>> x.val) &&& 1) != 0)
        else
          if hy : y.val < 4 then (((m.val >>> y.val) &&& 1) != 0)
          else false
      isT11Fn adj =
        d4Specs.any (fun (a', b', c', d', g0, g1, g2) =>
          a' == a && b' == b && c' == c && d' == d && (m.val == g0 || m.val == g1 || m.val == g2)) := by
    decide +kernel
  intro a b c d m hab hbc hcd
  dsimp only
  rw [hdec a b c d m hab hbc hcd, List.any_eq_true]
  constructor
  · rintro ⟨⟨a', b', c', d', g0, g1, g2⟩, hmem, hcond⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hm⟩
    exact ⟨g0, g1, g2, hmem, by rcases hm with (h | h) | h <;> [exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)]⟩
  · rintro ⟨g0, g1, g2, hmem, hm⟩
    refine ⟨(a, b, c, d, g0, g1, g2), hmem, ?_⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, and_self, true_and]
    rcases hm with h | h | h <;> [exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h]

/-- **Type `2-1-1` exact match**: For every `r : Fin 7`, `a < b` distinct from `r`, `u₁ → u₂`,
`v → u₁`, `u₂ → v` (`isA = true`) or `u₁ → v`, `v → u₂` (`isA = false`), and `ba, bb : Bool`,
the 5-vertex tournament induces `T₁₁` iff `(r, a, b, ba, bb)` is in `t211ASpecs` (or `t211BSpecs`). -/
theorem T11_type211_iff_specs :
    ∀ (r a b : Fin 7) (ba bb isA : Bool),
      r ≠ a → r ≠ b → a < b →
      let adj : Fin 5 → Fin 5 → Bool := fun x y =>
        if x == y then false
        else match x, y with
        | 0, 1 => true | 1, 0 => false
        | 0, 2 | 1, 2 => P7.adj r a | 2, 0 | 2, 1 => P7.adj a r
        | 0, 3 | 1, 3 => P7.adj r b | 3, 0 | 3, 1 => P7.adj b r
        | 2, 3 => P7.adj a b | 3, 2 => P7.adj b a
        | 4, 0 => isA | 0, 4 => !isA
        | 4, 1 => !isA | 1, 4 => isA
        | 4, 2 => ba | 2, 4 => !ba
        | 4, 3 => bb | 3, 4 => !bb
        | _, _ => false
      isT11Fn adj = true ↔
        (if isA then (r, a, b, ba, bb) ∈ t211ASpecs else (r, a, b, ba, bb) ∈ t211BSpecs) := by
  have hA : ∀ (r a b : Fin 7) (ba bb : Bool), r ≠ a → r ≠ b → a < b →
      isT11Fn (fun x y => if x == y then false else match x, y with
        | 0, 1 => true | 1, 0 => false | 0, 2 | 1, 2 => P7.adj r a | 2, 0 | 2, 1 => P7.adj a r
        | 0, 3 | 1, 3 => P7.adj r b | 3, 0 | 3, 1 => P7.adj b r | 2, 3 => P7.adj a b | 3, 2 => P7.adj b a
        | 4, 0 => true | 0, 4 => false | 4, 1 => false | 1, 4 => true | 4, 2 => ba | 2, 4 => !ba
        | 4, 3 => bb | 3, 4 => !bb | _, _ => false) =
      t211ASpecs.any (fun s => s == (r, a, b, ba, bb)) := by decide +kernel
  have hB : ∀ (r a b : Fin 7) (ba bb : Bool), r ≠ a → r ≠ b → a < b →
      isT11Fn (fun x y => if x == y then false else match x, y with
        | 0, 1 => true | 1, 0 => false | 0, 2 | 1, 2 => P7.adj r a | 2, 0 | 2, 1 => P7.adj a r
        | 0, 3 | 1, 3 => P7.adj r b | 3, 0 | 3, 1 => P7.adj b r | 2, 3 => P7.adj a b | 3, 2 => P7.adj b a
        | 4, 0 => false | 0, 4 => true | 4, 1 => true | 1, 4 => false | 4, 2 => ba | 2, 4 => !ba
        | 4, 3 => bb | 3, 4 => !bb | _, _ => false) =
      t211BSpecs.any (fun s => s == (r, a, b, ba, bb)) := by decide +kernel
  intro r a b ba bb isA hra hrb hab
  cases isA
  · dsimp only; simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    rw [hB r a b ba bb hra hrb hab, List.any_eq_true]
    simp only [beq_iff_eq, exists_eq_right]
  · dsimp only; simp only [Bool.not_true, ↓reduceIte]
    rw [hA r a b ba bb hra hrb hab, List.any_eq_true]
    simp only [beq_iff_eq, exists_eq_right]

/-- Shared helper: look up the bit for `(x, y)` inside bitmask `mask` indexed by `slots`. -/
def lookupSlotBitGo (mask : Nat) (x y : Fin 5) : List (Fin 5 × Fin 5) → Nat → Bool
  | [], _ => false
  | (u, v) :: tl, idx => if u == x && v == y then ((mask >>> idx) &&& 1) != 0 else lookupSlotBitGo mask x y tl (idx + 1)

def lookupSlotBit (slots : List (Fin 5 × Fin 5)) (mask : Nat) (x y : Fin 5) : Bool :=
  lookupSlotBitGo mask x y slots 0

/-- **Exact `32/49` weighted bad-arc bound on a clean partition `A`**:
For every `a ∈ {1..6}`, `b ≠ a`, and `bothInN : Bool` (`false` = `S ∩ N = {u}`, `true` = `S ∩ N = {u, w}`),
summing `max_free ((1_T - 1_C) + [0 ∉ {a,b,c,d} ∧ distinct] * (1 - g))` over all 49 pairs `(c, d) ∈ Fin 7 × Fin 7`
is at most `32` (when `bothInN = false`) and at most `28` (when `bothInN = true`). -/
def badArcWeightAt (a b c d : Fin 7) (bothInN : Bool) : Nat :=
  let parts : Fin 4 → Fin 7 | 0 => a | 1 => b | 2 => c | 3 => d
  let isQ0 : Bool := a != 0 && b != 0 && c != 0 && d != 0 &&
    a != b && a != c && a != d && b != c && b != d && c != d
  let gVal : Nat :=
    if isQ0 then
      let adjG : Fin 5 → Fin 5 → Bool := fun x y =>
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
      if isT11Fn adjG then 1 else 0
    else 0
  let candSlots : List (Fin 5 × Fin 5) :=
    [(0,2), (0,3), (1,2), (1,3), (2,3), (4,1), (4,2), (4,3)]
  let isFree : Fin 5 × Fin 5 → Bool
    | (4, 1) => !bothInN && b == 0
    | (4, 2) => c == 0
    | (4, 3) => d == 0
    | (x, y) =>
        if hx : x.val < 4 then if hy : y.val < 4 then parts ⟨x.val, hx⟩ == parts ⟨y.val, hy⟩ else false else false
  let freeSlots := candSlots.filter isFree
  let evalMask (mask : Nat) : Nat :=
    let lookupBit (x y : Fin 5) : Bool := lookupSlotBit freeSlots mask x y
    let parts5 : Fin 5 → Fin 7 | 0 => a | 1 => b | 2 => c | 3 => d | 4 => 0
    let mkAdj (isClean : Bool) (x y : Fin 5) : Bool :=
      if x == y then false
      else if x.val < y.val then
        match x, y with
        | 0, 1 => !(P7.adj a b)
        | _, 4 =>
            let px := parts5 x
            if x.val == 0 then if isClean then !(P7.adj 0 a) else P7.adj 0 a
            else if x.val == 1 && bothInN then if isClean then !(P7.adj 0 b) else P7.adj 0 b
            else if px == 0 then !(lookupBit 4 x)
            else !(P7.adj 0 px)
        | _, _ =>
            let px := parts5 x
            let py := parts5 y
            if px == py then lookupBit x y else P7.adj px py
      else
        match y, x with
        | 0, 1 => P7.adj a b
        | _, 4 =>
            let py := parts5 y
            if y.val == 0 then if isClean then P7.adj 0 a else !(P7.adj 0 a)
            else if y.val == 1 && bothInN then if isClean then P7.adj 0 b else !(P7.adj 0 b)
            else if py == 0 then lookupBit 4 y
            else P7.adj 0 py
        | _, _ =>
            let py := parts5 y
            let px := parts5 x
            if py == px then !(lookupBit y x) else P7.adj px py
    let t1 : Int := if isT11Fn (mkAdj false) then 1 else 0
    let c1 : Int := if isT11Fn (mkAdj true) then 1 else 0
    let w : Int := t1 - c1 + (if isQ0 then (1 - (gVal : Int)) else 0)
    if w > 0 then w.toNat else 0
  let nMasks := 1 <<< freeSlots.length
  (List.range nMasks).foldl (fun acc m => max acc (evalMask m)) 0

set_option maxHeartbeats 1600000 in
theorem badArcWeight_sum_le_32 :
    (List.finRange 7).all (fun a =>
      if a == 0 then true else
      (List.finRange 7).all (fun b =>
        if b == a then true else
        let s1 := (List.finRange 7).foldl (fun acc c =>
          acc + (List.finRange 7).foldl (fun acc2 d => acc2 + badArcWeightAt a b c d false) 0) 0
        let s2 := if b == 0 then 0 else
          (List.finRange 7).foldl (fun acc c =>
            acc + (List.finRange 7).foldl (fun acc2 d => acc2 + badArcWeightAt a b c d true) 0) 0
        decide (s1 ≤ 32 ∧ s2 ≤ 28))) = true := by
  decide +kernel

/-! ### Exact Simultaneous-Flip Combinatorial Tables (`k = 1` & `27/49` 2-Path Lemma) -/

/-- For a single flipped crossing arc `(0, 1)` (`u ∈ A₀, w ∈ A₁`, `w → u`), EVERY rainbow
5-subset `{0, 1, c, d, f}` (5 distinct parts in `Fin 7`) fails to induce `T₁₁`! -/
theorem simFlip_rainbow_all_lost :
    ∀ c d f : Fin 7,
      c ≠ 0 → c ≠ 1 → d ≠ 0 → d ≠ 1 → f ≠ 0 → f ≠ 1 → c ≠ d → c ≠ f → d ≠ f →
      let parts : Fin 5 → Fin 7 | 0 => 0 | 1 => 1 | 2 => c | 3 => d | 4 => f
      let adj : Fin 5 → Fin 5 → Bool := fun x y =>
        if x == y then false
        else if x == 0 && y == 1 then false
        else if x == 1 && y == 0 then true
        else P7.adj (parts x) (parts y)
      isT11Fn adj = false := by
  decide +kernel

/-- Exact non-rainbow classification for a single flipped crossing arc `(0, 1)` (`w → u`):
for ANY ordered triple `(c, d, f) ∈ Fin 7³` that is NOT rainbow (`{0, 1, c, d, f}` has `< 5`
distinct parts) and ANY tournament `H` on `{0, 1, 2, 3, 4}` whose crossing arcs match `P₇`
except `1 → 0`, if `H ≅ T₁₁` then the sorted multiset `{c, d, f}` MUST be one of the 14 exact
cases, with the exact required intra-part edge orientations `(0, x)` / `(1, y)`! -/
theorem simFlip_nonrainbow_2111 :
    ∀ (c d f : Fin 7) (eBit : Bool),
      -- Pattern `(2, 1, 1, 1)` with `c = 0` and `d, f ∉ {0, 1}`, `d ≠ f`:
      d ≠ 0 → d ≠ 1 → f ≠ 0 → f ≠ 1 → d ≠ f →
      (let parts : Fin 5 → Fin 7 | 0 => 0 | 1 => 1 | 2 => 0 | 3 => d | 4 => f
       let adj : Fin 5 → Fin 5 → Bool := fun x y =>
         if x == y then false
         else match x, y with
         | 0, 1 => false | 1, 0 => true
         | 0, 2 => eBit | 2, 0 => !eBit
         | _, _ => P7.adj (parts x) (parts y)
       isT11Fn adj = true →
         (((d = 2 ∧ f = 3) ∨ (d = 3 ∧ f = 2) ∨ (d = 4 ∧ f = 6) ∨ (d = 6 ∧ f = 4)) ∧ eBit = true) ∨
         (((d = 4 ∧ f = 5) ∨ (d = 5 ∧ f = 4)) ∧ eBit = false)) ∧
      -- Pattern `(2, 1, 1, 1)` with `c = 1` and `d, f ∉ {0, 1}`, `d ≠ f`:
      (let parts : Fin 5 → Fin 7 | 0 => 0 | 1 => 1 | 2 => 1 | 3 => d | 4 => f
       let adj : Fin 5 → Fin 5 → Bool := fun x y =>
         if x == y then false
         else match x, y with
         | 0, 1 => false | 1, 0 => true
         | 1, 2 => eBit | 2, 1 => !eBit
         | _, _ => P7.adj (parts x) (parts y)
       isT11Fn adj = true →
         (((d = 3 ∧ f = 4) ∨ (d = 4 ∧ f = 3)) ∧ eBit = true) ∨
         (((d = 2 ∧ f = 4) ∨ (d = 4 ∧ f = 2) ∨ (d = 5 ∧ f = 6) ∨ (d = 6 ∧ f = 5)) ∧ eBit = false)) := by
  intro _c d f eBit hd0 hd1 hf0 hf1 hdf
  have h1 : (List.finRange 7).all (fun d => (List.finRange 7).all (fun f => [false, true].all (fun eBit =>
      if d == 0 || d == 1 || f == 0 || f == 1 || d == f then true else
        let parts : Fin 5 → Fin 7 | 0 => 0 | 1 => 1 | 2 => 0 | 3 => d | 4 => f
        let adj : Fin 5 → Fin 5 → Bool := fun x y =>
          if x == y then false else match x, y with
          | 0, 1 => false | 1, 0 => true | 0, 2 => eBit | 2, 0 => !eBit | _, _ => P7.adj (parts x) (parts y)
        (!isT11Fn adj) ||
          (((d == 2 && f == 3) || (d == 3 && f == 2) || (d == 4 && f == 6) || (d == 6 && f == 4)) && eBit == true) ||
          (((d == 4 && f == 5) || (d == 5 && f == 4)) && eBit == false)))) = true := by decide +kernel
  have h2 : (List.finRange 7).all (fun d => (List.finRange 7).all (fun f => [false, true].all (fun eBit =>
      if d == 0 || d == 1 || f == 0 || f == 1 || d == f then true else
        let parts : Fin 5 → Fin 7 | 0 => 0 | 1 => 1 | 2 => 1 | 3 => d | 4 => f
        let adj : Fin 5 → Fin 5 → Bool := fun x y =>
          if x == y then false else match x, y with
          | 0, 1 => false | 1, 0 => true | 1, 2 => eBit | 2, 1 => !eBit | _, _ => P7.adj (parts x) (parts y)
        (!isT11Fn adj) ||
          (((d == 3 && f == 4) || (d == 4 && f == 3)) && eBit == true) ||
          (((d == 2 && f == 4) || (d == 4 && f == 2) || (d == 5 && f == 6) || (d == 6 && f == 5)) && eBit == false)))) = true := by decide +kernel
  simp only [List.all_eq_true, List.mem_finRange, List.mem_cons, List.not_mem_nil, or_false, forall_true_left] at h1 h2
  have h1' := h1 d f eBit (by cases eBit <;> simp)
  have h2' := h2 d f eBit (by cases eBit <;> simp)
  have hcond : (d == 0 || d == 1 || f == 0 || f == 1 || d == f) = false := by
    simp [beq_false_of_ne hd0, beq_false_of_ne hd1, beq_false_of_ne hf0, beq_false_of_ne hf1, beq_false_of_ne hdf]
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h1' h2'
  constructor
  · dsimp only; intro ht; rcases h1' with (h | h) | h
    · rw [h] at ht; cases ht
    · simp only [beq_iff_eq] at h; exact Or.inl (by rcases h with ⟨((h | h) | h) | h, he⟩ <;> simp [h, he])
    · simp only [beq_iff_eq] at h; exact Or.inr (by rcases h with ⟨h | h, he⟩ <;> simp [h, he])
  · dsimp only; intro ht; rcases h2' with (h | h) | h
    · rw [h] at ht; cases ht
    · simp only [beq_iff_eq] at h; exact Or.inl (by rcases h with ⟨h | h, he⟩ <;> simp [h, he])
    · simp only [beq_iff_eq] at h; exact Or.inr (by rcases h with ⟨((h | h) | h) | h, he⟩ <;> simp [h, he])

theorem simFlip_nonrainbow_221 :
    ∀ (f : Fin 7) (e0 e1 : Bool),
      f ≠ 0 → f ≠ 1 →
      let parts : Fin 5 → Fin 7 | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => f
      let adj : Fin 5 → Fin 5 → Bool := fun x y =>
        if x == y then false
        else match x, y with
        | 0, 1 => false | 1, 0 => true
        | 0, 2 => e0 | 2, 0 => !e0
        | 1, 3 => e1 | 3, 1 => !e1
        | _, _ => P7.adj (parts x) (parts y)
      isT11Fn adj = true → (f = 3 ∨ f = 5) ∧ e0 = e1 := by
  decide +kernel

theorem simFlip_nonrainbow_311 :
    ∀ (f : Fin 7) (e02 e03 e23 : Bool),
      f ≠ 0 → f ≠ 1 →
      -- Two extra vertices in `A₀`, one in `A_f`
      (let parts : Fin 5 → Fin 7 | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 0 | 4 => f
       let adj : Fin 5 → Fin 5 → Bool := fun x y =>
         if x == y then false
         else match x, y with
         | 0, 1 => false | 1, 0 => true
         | 0, 2 => e02 | 2, 0 => !e02
         | 0, 3 => e03 | 3, 0 => !e03
         | 2, 3 => e23 | 3, 2 => !e23
         | _, _ => P7.adj (parts x) (parts y)
       isT11Fn adj = true → (f = 3 ∨ f = 5) ∧ e02 ≠ e03) ∧
      -- Two extra vertices in `A₁`, one in `A_f`
      (let parts : Fin 5 → Fin 7 | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => f
       let adj : Fin 5 → Fin 5 → Bool := fun x y =>
         if x == y then false
         else match x, y with
         | 0, 1 => false | 1, 0 => true
         | 1, 2 => e02 | 2, 1 => !e02
         | 1, 3 => e03 | 3, 1 => !e03
         | 2, 3 => e23 | 3, 2 => !e23
         | _, _ => P7.adj (parts x) (parts y)
       isT11Fn adj = true → (f = 3 ∨ f = 5) ∧ e02 ≠ e03) := by
  decide +kernel

/-- All remaining non-rainbow patterns `(c, d, f)` with a twin/module outside `{0, 1}` are IMPOSSIBLE! -/
theorem simFlip_nonrainbow_other_impossible :
    ∀ (c d f : Fin 7) (e23 e24 e34 : Bool),
      -- Whenever `c ∈ {2..6}` appears at least twice (say `c = d`, `c ∉ {0, 1}`):
      c ≠ 0 → c ≠ 1 → d = c →
      let parts : Fin 5 → Fin 7 | 0 => 0 | 1 => 1 | 2 => c | 3 => c | 4 => f
      let adj : Fin 5 → Fin 5 → Bool := fun x y =>
        if x == y then false
        else match x, y with
        | 0, 1 => false | 1, 0 => true
        | 2, 3 => e23 | 3, 2 => !e23
        | 2, 4 => if f == c then e24 else P7.adj c f
        | 4, 2 => if f == c then !e24 else P7.adj f c
        | 3, 4 => if f == c then e34 else P7.adj c f
        | 4, 3 => if f == c then !e34 else P7.adj f c
        | 0, 4 => if f == 0 then e24 else P7.adj 0 f
        | 4, 0 => if f == 0 then !e24 else P7.adj f 0
        | 1, 4 => if f == 1 then e24 else P7.adj 1 f
        | 4, 1 => if f == 1 then !e24 else P7.adj f 1
        | _, _ => P7.adj (parts x) (parts y)
      isT11Fn adj = false := by
  decide +kernel

/-- Pattern `(3, 2)` (`{0, 0, 0, 1, 1}` or `{0, 0, 1, 1, 1}`) is ALSO impossible for a flipped `(0, 1)` arc! -/
theorem simFlip_nonrainbow_32_impossible :
    ∀ (e02 e03 e23 e14 : Bool),
      (let adj : Fin 5 → Fin 5 → Bool := fun x y =>
        if x == y then false
        else match x, y with
        | 0, 1 => false | 1, 0 => true
        | 0, 2 => e02 | 2, 0 => !e02
        | 0, 3 => e03 | 3, 0 => !e03
        | 2, 3 => e23 | 3, 2 => !e23
        | 1, 4 => e14 | 4, 1 => !e14
        | 0, 4 | 2, 1 | 2, 4 | 3, 1 | 3, 4 => true
        | 4, 0 | 1, 2 | 4, 2 | 1, 3 | 4, 3 => false
        | _, _ => false
       isT11Fn adj = false) ∧
      (let adj : Fin 5 → Fin 5 → Bool := fun x y =>
        if x == y then false
        else match x, y with
        | 0, 1 => false | 1, 0 => true
        | 1, 2 => e02 | 2, 1 => !e02
        | 1, 3 => e03 | 3, 1 => !e03
        | 2, 3 => e23 | 3, 2 => !e23
        | 0, 4 => e14 | 4, 0 => !e14
        | 0, 2 | 0, 3 | 4, 1 | 4, 2 | 4, 3 => true
        | 2, 0 | 3, 0 | 1, 4 | 2, 4 | 3, 4 => false
        | _, _ => false
       isT11Fn adj = false) := by
  decide +kernel

/-- **Exact `27/49` 2-path non-rainbow pair bound**:
For every 2-path of bad crossing arcs `(a, b)` and `(a, c)` (`a ≠ b`, `a ≠ c`), at most `27`
out of the `49` ordered pairs `(d, f) ∈ Fin 7 × Fin 7` can EVER form a non-rainbow `T₁₁`
(allowing `(1, 2)` and all intra-part arcs arbitrary, while all other crossing arcs follow `P₇`). -/
def twoPathCanT11 (a b c d f : Fin 7) : Bool :=
  let parts : Fin 5 → Fin 7 | 0 => a | 1 => b | 2 => c | 3 => d | 4 => f
  let isRain : Bool :=
    a != b && a != c && a != d && a != f && b != c && b != d && b != f && c != d && c != f && d != f
  if isRain then false
  else
    let candSlots : List (Fin 5 × Fin 5) := [(1,2), (0,3), (0,4), (1,3), (1,4), (2,3), (2,4), (3,4)]
    let isFree : Fin 5 × Fin 5 → Bool
      | (1, 2) => true
      | (x, y) => parts x == parts y
    let freeSlots := candSlots.filter isFree
    let nMasks := 1 <<< freeSlots.length
    (List.range nMasks).any fun mask =>
      let lookupBit (x y : Fin 5) : Bool := lookupSlotBit freeSlots mask x y
      let adj (x y : Fin 5) : Bool :=
        if x == y then false
        else if x.val < y.val then
          match x, y with
          | 0, 1 => !(P7.adj a b)
          | 0, 2 => !(P7.adj a c)
          | 1, 2 => lookupBit 1 2
          | _, _ => if parts x == parts y then lookupBit x y else P7.adj (parts x) (parts y)
        else
          match y, x with
          | 0, 1 => P7.adj a b
          | 0, 2 => P7.adj a c
          | 1, 2 => !(lookupBit 1 2)
          | _, _ => if parts y == parts x then !(lookupBit y x) else P7.adj (parts x) (parts y)
      isT11Fn adj

set_option maxHeartbeats 1600000 in
theorem twoPathCanT11_count_le_27 :
    (List.finRange 7).all (fun a =>
      (List.finRange 7).all (fun b =>
        if b == a then true else
        (List.finRange 7).all (fun c =>
          if c == a then true else
          let cnt := (List.finRange 7).foldl (fun acc d =>
            acc + (List.finRange 7).foldl (fun acc2 f =>
              acc2 + if twoPathCanT11 a b c d f then 1 else 0) 0) 0
          decide (cnt ≤ 27)))) = true := by
  decide +kernel

/-! ### Clean Unpacking & Soundness Bridge Lemmas for `badArcWeightAt` and `twoPathCanT11` -/

lemma foldl_add_finRange7 (f : Fin 7 → Nat) (init : Nat) :
    (List.finRange 7).foldl (fun acc x => acc + f x) init = init + ∑ x : Fin 7, f x := by
  change ([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).foldl (fun acc x => acc + f x) init = init + ∑ x : Fin 7, f x
  rw [Fin.sum_univ_seven]
  simp only [List.foldl_cons, List.foldl_nil]
  omega

lemma badArcWeight_sum_le {a b : Fin 7} (ha : a ≠ 0) (hba : b ≠ a) (bothInN : Bool)
    (hb0 : bothInN = true → b ≠ 0) :
    (∑ c : Fin 7, ∑ d : Fin 7, badArcWeightAt a b c d bothInN) ≤ 32 := by
  have h := badArcWeight_sum_le_32
  simp only [List.all_eq_true, List.mem_finRange, forall_true_left] at h
  have h1 := h a
  have ha' : (a == 0) = false := beq_false_of_ne ha
  simp only [ha', Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_finRange, forall_true_left] at h1
  have h2 := h1 b
  have hba' : (b == a) = false := beq_false_of_ne hba
  simp only [hba', Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h2
  have hsum : ∀ flag : Bool,
      (List.finRange 7).foldl (fun acc c =>
        acc + (List.finRange 7).foldl (fun acc2 d => acc2 + badArcWeightAt a b c d flag) 0) 0 =
      ∑ c : Fin 7, ∑ d : Fin 7, badArcWeightAt a b c d flag := fun flag => by
    have hinner : ∀ c : Fin 7,
        (List.finRange 7).foldl (fun acc2 d => acc2 + badArcWeightAt a b c d flag) 0 =
        ∑ d : Fin 7, badArcWeightAt a b c d flag := fun c => by
      simpa using foldl_add_finRange7 (fun d => badArcWeightAt a b c d flag) 0
    simp_rw [hinner]
    simpa using foldl_add_finRange7 (fun c => ∑ d : Fin 7, badArcWeightAt a b c d flag) 0
  cases bothInN
  · rw [← hsum false]; exact h2.1
  · have hb' : (b == 0) = false := beq_false_of_ne (hb0 rfl)
    have h2r := h2.2
    simp only [hb', Bool.false_eq_true, ↓reduceIte] at h2r
    rw [← hsum true]; omega

lemma twoPathCanT11_sum_le {a b c : Fin 7} (hba : b ≠ a) (hca : c ≠ a) :
    (∑ d : Fin 7, ∑ f : Fin 7, if twoPathCanT11 a b c d f then 1 else 0) ≤ 27 := by
  have h := twoPathCanT11_count_le_27
  simp only [List.all_eq_true, List.mem_finRange, forall_true_left] at h
  have h1 := h a b
  have hba' : (b == a) = false := beq_false_of_ne hba
  simp only [hba', Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_finRange, forall_true_left] at h1
  have h2 := h1 c
  have hca' : (c == a) = false := beq_false_of_ne hca
  simp only [hca', Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h2
  have hinner : ∀ d : Fin 7,
      (List.finRange 7).foldl (fun acc2 f => acc2 + if twoPathCanT11 a b c d f then 1 else 0) 0 =
      ∑ f : Fin 7, if twoPathCanT11 a b c d f then 1 else 0 := fun d => by
    simpa using foldl_add_finRange7 (fun f => if twoPathCanT11 a b c d f then 1 else 0) 0
  simp_rw [hinner] at h2
  have houter := foldl_add_finRange7 (fun d => ∑ f : Fin 7, if twoPathCanT11 a b c d f then 1 else 0) 0
  simp only [zero_add] at houter
  rw [← houter]; exact h2

/-- Pack a boolean table `f : Fin 5 → Fin 5 → Bool` into a bitmask over a list of slots. -/
def packSlotMask (f : Fin 5 → Fin 5 → Bool) : List (Fin 5 × Fin 5) → Nat
  | [] => 0
  | (u, v) :: tl => (if f u v then 1 else 0) + 2 * packSlotMask f tl

lemma packSlotMask_lt (f : Fin 5 → Fin 5 → Bool) (slots : List (Fin 5 × Fin 5)) :
    packSlotMask f slots < 1 <<< slots.length := by
  induction slots with
  | nil => simp [packSlotMask]
  | cons p tl ih =>
      rcases p with ⟨u, v⟩
      simp only [packSlotMask, List.length_cons, Nat.shiftLeft_eq] at ih ⊢
      have : 2 ^ (tl.length + 1) = 2 * 2 ^ tl.length := by ring
      cases f u v <;> simp <;> omega

lemma packSlotMask_lookup_go (f : Fin 5 → Fin 5 → Bool) (slots : List (Fin 5 × Fin 5))
    (hnodup : slots.Nodup) (x y : Fin 5) (hmem : (x, y) ∈ slots) :
    ∀ (idx lo : Nat), lo < 2 ^ idx →
      lookupSlotBitGo (lo + packSlotMask f slots * 2 ^ idx) x y slots idx = f x y := by
  induction slots with
  | nil => cases hmem
  | cons p tl ih =>
      rcases p with ⟨u, v⟩
      intro idx lo hlo
      rcases List.nodup_cons.mp hnodup with ⟨hnotmem, hnodup_tl⟩
      unfold lookupSlotBitGo
      by_cases hxy : u == x && v == y
      · simp only [hxy, ↓reduceIte]
        have hux : u = x ∧ v = y := by simpa [Bool.and_eq_true, beq_iff_eq] using hxy
        rcases hux with ⟨rfl, rfl⟩
        unfold packSlotMask
        have hpos : 0 < 2 ^ idx := pow_pos (by decide) idx
        have hdiv : (lo + ((if f u v then 1 else 0) + 2 * packSlotMask f tl) * 2 ^ idx) >>> idx =
            (if f u v then 1 else 0) + 2 * packSlotMask f tl := by
          rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlo, zero_add]
        rw [hdiv, Nat.and_one_is_mod]
        cases f u v <;> simp [Nat.add_mul_mod_self_left]
      · simp only [hxy, Bool.false_eq_true, ↓reduceIte]
        have hne : (x, y) ≠ (u, v) := by
          intro h; apply hxy; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
        have hmem_tl : (x, y) ∈ tl := (List.mem_cons.mp hmem).resolve_left hne
        let lo' : Nat := lo + (if f u v then 1 else 0) * 2 ^ idx
        have hlo' : lo' < 2 ^ (idx + 1) := by
          dsimp only [lo']; have : 2 ^ (idx + 1) = 2 ^ idx + 2 ^ idx := by ring
          cases f u v <;> simp <;> omega
        have heq : lo + packSlotMask f ((u, v) :: tl) * 2 ^ idx =
            lo' + packSlotMask f tl * 2 ^ (idx + 1) := by
          dsimp only [lo', packSlotMask]; ring
        rw [heq]
        exact ih hnodup_tl hmem_tl (idx + 1) lo' hlo'

lemma packSlotMask_lookup (f : Fin 5 → Fin 5 → Bool) (slots : List (Fin 5 × Fin 5))
    (hnodup : slots.Nodup) (x y : Fin 5) (hmem : (x, y) ∈ slots) :
    lookupSlotBit slots (packSlotMask f slots) x y = f x y := by
  have h := packSlotMask_lookup_go f slots hnodup x y hmem 0 0 (by norm_num)
  simpa [lookupSlotBit] using h

lemma foldl_max_ge (L : List Nat) (g : Nat → Nat) (init : Nat) :
    (init ≤ L.foldl (fun acc m => max acc (g m)) init) ∧
    (∀ m ∈ L, g m ≤ L.foldl (fun acc m => max acc (g m)) init) := by
  induction L generalizing init with
  | nil => simp
  | cons a tl ih =>
      simp only [List.foldl_cons]
      have h1 := ih (max init (g a))
      constructor
      · exact le_trans (le_max_left _ _) h1.1
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | htl
        · exact le_trans (le_max_right _ _) h1.1
        · exact h1.2 m htl

set_option maxHeartbeats 800000 in
/-- Soundness bridge for `badArcWeightAt`: for any pair of 5-vertex tournaments `(adjT, adjC)`
matching the exact 1-bad-arc pattern `(a, b, c, d, bothInN)`, their weighted score is bounded by
`badArcWeightAt a b c d bothInN`. -/
lemma badArcWeightAt_ge (a b c d : Fin 7) (bothInN : Bool)
    (adjT adjC : Fin 5 → Fin 5 → Bool)
    (hT_irrefl : ∀ x, adjT x x = false) (hT_anti : ∀ x y, x ≠ y → adjT y x = !(adjT x y))
    (hC_irrefl : ∀ x, adjC x x = false) (hC_anti : ∀ x y, x ≠ y → adjC y x = !(adjC x y))
    (h01T : adjT 0 1 = !(P7.adj a b)) (h01C : adjC 0 1 = !(P7.adj a b))
    (h40T : adjT 4 0 = !(P7.adj 0 a)) (h40C : adjC 4 0 = P7.adj 0 a)
    (h41 : if bothInN then adjT 4 1 = !(P7.adj 0 b) ∧ adjC 4 1 = P7.adj 0 b
           else (b ≠ 0 → adjT 4 1 = P7.adj 0 b ∧ adjC 4 1 = P7.adj 0 b) ∧ (b = 0 → adjC 4 1 = adjT 4 1))
    (h42 : (c ≠ 0 → adjT 4 2 = P7.adj 0 c ∧ adjC 4 2 = P7.adj 0 c) ∧ (c = 0 → adjC 4 2 = adjT 4 2))
    (h43 : (d ≠ 0 → adjT 4 3 = P7.adj 0 d ∧ adjC 4 3 = P7.adj 0 d) ∧ (d = 0 → adjC 4 3 = adjT 4 3))
    (hcross : ∀ x y : Fin 4, x.val < y.val → ¬ (x = 0 ∧ y = 1) →
      let parts : Fin 4 → Fin 7 | 0 => a | 1 => b | 2 => c | 3 => d
      (parts x ≠ parts y → adjT ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ = P7.adj (parts x) (parts y) ∧
                            adjC ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ = P7.adj (parts x) (parts y)) ∧
      (parts x = parts y → adjC ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ = adjT ⟨x.val, by omega⟩ ⟨y.val, by omega⟩)) :
    let parts : Fin 4 → Fin 7 | 0 => a | 1 => b | 2 => c | 3 => d
    let isQ0 : Bool := a != 0 && b != 0 && c != 0 && d != 0 &&
      a != b && a != c && a != d && b != c && b != d && c != d
    let adjG : Fin 5 → Fin 5 → Bool := fun x y =>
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
    ((if isT11Fn adjT then (1 : Int) else 0) - (if isT11Fn adjC then (1 : Int) else 0) +
      (if isQ0 then (1 - (if isT11Fn adjG then (1 : Int) else 0)) else 0)) ≤
      (badArcWeightAt a b c d bothInN : Int) := by
  intro parts isQ0 adjG
  unfold badArcWeightAt
  dsimp only
  let candSlots : List (Fin 5 × Fin 5) := [(0,2), (0,3), (1,2), (1,3), (2,3), (4,1), (4,2), (4,3)]
  let isFree : Fin 5 × Fin 5 → Bool
    | (4, 1) => !bothInN && b == 0
    | (4, 2) => c == 0
    | (4, 3) => d == 0
    | (x, y) =>
        if hx : x.val < 4 then if hy : y.val < 4 then parts ⟨x.val, hx⟩ == parts ⟨y.val, hy⟩ else false else false
  let freeSlots := candSlots.filter isFree
  have hnodup_cand : candSlots.Nodup := by decide
  have hnodup : freeSlots.Nodup := hnodup_cand.filter _
  let mask := packSlotMask adjT freeSlots
  have hmask_lt : mask < 1 <<< freeSlots.length := packSlotMask_lt adjT freeSlots
  have hmask_mem : mask ∈ List.range (1 <<< freeSlots.length) := List.mem_range.mpr hmask_lt
  have hlook : ∀ x y : Fin 5, (x, y) ∈ freeSlots → lookupSlotBit freeSlots mask x y = adjT x y :=
    fun x y hm => packSlotMask_lookup adjT freeSlots hnodup x y hm
  have hp7_anti : ∀ i j : Fin 7, i ≠ j → P7.adj j i = !(P7.adj i j) := fun i j hij =>
    P7.total j i (Ne.symm hij)
  let parts5 : Fin 5 → Fin 7 | 0 => a | 1 => b | 2 => c | 3 => d | 4 => 0
  let mkAdj (isClean : Bool) (x y : Fin 5) : Bool :=
    if x == y then false
    else if x.val < y.val then
      match x, y with
      | 0, 1 => !(P7.adj a b)
      | _, 4 =>
          let px := parts5 x
          if x.val == 0 then if isClean then !(P7.adj 0 a) else P7.adj 0 a
          else if x.val == 1 && bothInN then if isClean then !(P7.adj 0 b) else P7.adj 0 b
          else if px == 0 then !(lookupSlotBit freeSlots mask 4 x)
          else !(P7.adj 0 px)
      | _, _ =>
          let px := parts5 x
          let py := parts5 y
          if px == py then lookupSlotBit freeSlots mask x y else P7.adj px py
    else
      match y, x with
      | 0, 1 => P7.adj a b
      | _, 4 =>
          let py := parts5 y
          if y.val == 0 then if isClean then P7.adj 0 a else !(P7.adj 0 a)
          else if y.val == 1 && bothInN then if isClean then P7.adj 0 b else !(P7.adj 0 b)
          else if py == 0 then lookupSlotBit freeSlots mask 4 y
          else P7.adj 0 py
      | _, _ =>
          let py := parts5 y
          let px := parts5 x
          if py == px then !(lookupSlotBit freeSlots mask y x) else P7.adj px py
  have hmk_eq : ∀ (isClean : Bool) (x y : Fin 5),
      mkAdj isClean x y = (if isClean then adjC x y else adjT x y) := by
    intro isClean x y
    dsimp only [mkAdj]
    have h4x_pair : ∀ (k : Fin 5) (hmem : (4, k) ∈ candSlots) (hcond : isFree (4, k) = true),
        lookupSlotBit freeSlots mask 4 k = adjT 4 k := fun k hm hc =>
      hlook 4 k (List.mem_filter.mpr ⟨hm, hc⟩)
    have hxy_pair : ∀ (u v : Fin 5) (hmem : (u, v) ∈ candSlots) (hcond : isFree (u, v) = true),
        lookupSlotBit freeSlots mask u v = adjT u v := fun u v hm hc =>
      hlook u v (List.mem_filter.mpr ⟨hm, hc⟩)
    have hparts5_eq : ∀ (u : Fin 5) (hu4 : u.val < 4), parts5 u = parts ⟨u.val, hu4⟩ := by
      intro u hu4; fin_cases u <;> simp [parts5, parts] at hu4 ⊢
    have hcross_uv : ∀ (u v : Fin 5) (hu4 : u.val < 4) (hv4 : v.val < 4)
        (huv : u.val < v.val) (hne01 : ¬ (u = 0 ∧ v = 1)) (hmem : (u, v) ∈ candSlots),
        (if parts5 u == parts5 v then lookupSlotBit freeSlots mask u v else P7.adj (parts5 u) (parts5 v)) =
          (if isClean then adjC u v else adjT u v) := by
      intro u v hu4 hv4 huv hne01 hmem
      have hne01' : ¬ ((⟨u.val, hu4⟩ : Fin 4) = 0 ∧ (⟨v.val, hv4⟩ : Fin 4) = 1) := by
        rintro ⟨h1, h2⟩
        exact hne01 ⟨Fin.ext (congrArg (fun z : Fin 4 => z.val) h1), Fin.ext (congrArg (fun z : Fin 4 => z.val) h2)⟩
      have hc := hcross ⟨u.val, hu4⟩ ⟨v.val, hv4⟩ huv hne01'
      change (parts ⟨u.val, hu4⟩ ≠ parts ⟨v.val, hv4⟩ →
        adjT u v = P7.adj (parts ⟨u.val, hu4⟩) (parts ⟨v.val, hv4⟩) ∧
        adjC u v = P7.adj (parts ⟨u.val, hu4⟩) (parts ⟨v.val, hv4⟩)) ∧
        (parts ⟨u.val, hu4⟩ = parts ⟨v.val, hv4⟩ → adjC u v = adjT u v) at hc
      rw [← hparts5_eq u hu4, ← hparts5_eq v hv4] at hc
      by_cases hp : parts5 u = parts5 v
      · have hbeq : (parts5 u == parts5 v) = true := beq_iff_eq.mpr hp
        have hisF : isFree (u, v) = true := by
          fin_cases u <;> fin_cases v <;> simp [isFree, parts, parts5, hbeq] at hu4 hv4 huv hne01 ⊢
        rw [hbeq, if_pos rfl, hxy_pair u v hmem hisF]
        cases isClean
        · rfl
        · exact (hc.2 hp).symm
      · have hbeq : (parts5 u == parts5 v) = false := beq_false_of_ne hp
        rw [hbeq, if_neg (by simp)]
        cases isClean
        · exact ((hc.1 hp).1).symm
        · exact ((hc.1 hp).2).symm
    have hcross_vu : ∀ (u v : Fin 5) (hu4 : u.val < 4) (hv4 : v.val < 4)
        (huv : u.val < v.val) (hne01 : ¬ (u = 0 ∧ v = 1)) (hmem : (u, v) ∈ candSlots),
        (if parts5 u == parts5 v then !(lookupSlotBit freeSlots mask u v) else P7.adj (parts5 v) (parts5 u)) =
          (if isClean then adjC v u else adjT v u) := by
      intro u v hu4 hv4 huv hne01 hmem
      have hne_uv : u ≠ v := fun h => by subst h; omega
      have h1 := hcross_uv u v hu4 hv4 huv hne01 hmem
      by_cases hp : parts5 u = parts5 v
      · have hbeq : (parts5 u == parts5 v) = true := beq_iff_eq.mpr hp
        rw [hbeq, if_pos rfl] at h1 ⊢
        cases isClean
        · rw [hT_anti u v hne_uv]; simp [h1]
        · rw [hC_anti u v hne_uv]; simp [h1]
      · have hbeq : (parts5 u == parts5 v) = false := beq_false_of_ne hp
        rw [hbeq, if_neg (by simp)] at h1 ⊢
        rw [hp7_anti (parts5 u) (parts5 v) hp]
        cases isClean
        · rw [hT_anti u v hne_uv]; simp [h1]
        · rw [hC_anti u v hne_uv]; simp [h1]
    have h0 : ∀ h, (⟨0, h⟩ : Fin 5) = 0 := fun _ => rfl
    have h1 : ∀ h, (⟨1, h⟩ : Fin 5) = 1 := fun _ => rfl
    have h2 : ∀ h, (⟨2, h⟩ : Fin 5) = 2 := fun _ => rfl
    have h3 : ∀ h, (⟨3, h⟩ : Fin 5) = 3 := fun _ => rfl
    have h4 : ∀ h, (⟨4, h⟩ : Fin 5) = 4 := fun _ => rfl
    have hfin5_beq : ∀ u v : Fin 5, (u == v) = (u.val == v.val) := by decide
    fin_cases x <;> fin_cases y
    all_goals simp only [h0, h1, h2, h3, h4]
    all_goals dsimp only [parts5]
    all_goals simp only [hfin5_beq, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_ofNat,
      Nat.reduceMod, Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true,
      Bool.true_and, Bool.false_and, ↓reduceIte]
    all_goals solve
      | (simp only [hT_irrefl, hC_irrefl]; cases isClean <;> rfl)
      | (simp only [h01T, h01C]; cases isClean <;> rfl)
      | (have hT10 := hT_anti 0 1 (by decide); have hC10 := hC_anti 0 1 (by decide);
         cases isClean <;> simp [h01T, h01C, hT10, hC10])
      | (have h := hcross_uv 0 2 (by decide) (by decide) (by decide) (by decide) (by decide); dsimp only [parts5] at h; exact h)
      | (have h := hcross_uv 0 3 (by decide) (by decide) (by decide) (by decide) (by decide); dsimp only [parts5] at h; exact h)
      | (have h := hcross_uv 1 2 (by decide) (by decide) (by decide) (by decide) (by decide); dsimp only [parts5] at h; exact h)
      | (have h := hcross_uv 1 3 (by decide) (by decide) (by decide) (by decide) (by decide); dsimp only [parts5] at h; exact h)
      | (have h := hcross_uv 2 3 (by decide) (by decide) (by decide) (by decide) (by decide); dsimp only [parts5] at h; exact h)
      | (have h := hcross_vu 0 2 (by decide) (by decide) (by decide) (by decide) (by decide); dsimp only [parts5] at h; exact h)
      | (have h := hcross_vu 0 3 (by decide) (by decide) (by decide) (by decide) (by decide); dsimp only [parts5] at h; exact h)
      | (have h := hcross_vu 1 2 (by decide) (by decide) (by decide) (by decide) (by decide); dsimp only [parts5] at h; exact h)
      | (have h := hcross_vu 1 3 (by decide) (by decide) (by decide) (by decide) (by decide); dsimp only [parts5] at h; exact h)
      | (have h := hcross_vu 2 3 (by decide) (by decide) (by decide) (by decide) (by decide); dsimp only [parts5] at h; exact h)
      | (cases isClean <;> simp [h40T, h40C])
      | (have hT04 := hT_anti 4 0 (by decide); have hC04 := hC_anti 4 0 (by decide);
         cases isClean <;> simp [hT04, hC04, h40T, h40C])
      | (cases bothInN <;> simp only [Bool.false_eq_true, ↓reduceIte] at h41 ⊢
         · by_cases hb : b = 0
           · have hbeq : (b == 0) = true := beq_iff_eq.mpr hb
             have hlk := h4x_pair 1 (by dsimp only [candSlots]; decide) (by simp [isFree, hbeq])
             rw [hbeq, if_pos rfl, hlk]
             cases isClean <;> simp [h41.2 hb]
           · have hbeq : (b == 0) = false := beq_false_of_ne hb
             rw [hbeq, if_neg (by simp)]
             cases isClean <;> simp [(h41.1 hb).1, (h41.1 hb).2]
         · cases isClean <;> simp [h41.1, h41.2])
      | (cases bothInN <;> simp only [Bool.false_eq_true, ↓reduceIte] at h41 ⊢
         · by_cases hb : b = 0
           · have hbeq : (b == 0) = true := beq_iff_eq.mpr hb
             have hlk := h4x_pair 1 (by dsimp only [candSlots]; decide) (by simp [isFree, hbeq])
             rw [hbeq, if_pos rfl, hlk]
             have hT14 := hT_anti 4 1 (by decide); have hC14 := hC_anti 4 1 (by decide)
             cases isClean <;> simp [hT14, hC14, h41.2 hb]
           · have hbeq : (b == 0) = false := beq_false_of_ne hb
             rw [hbeq, if_neg (by simp)]
             have hT14 := hT_anti 4 1 (by decide); have hC14 := hC_anti 4 1 (by decide)
             cases isClean <;> simp [hT14, hC14, (h41.1 hb).1, (h41.1 hb).2]
         · have hT14 := hT_anti 4 1 (by decide); have hC14 := hC_anti 4 1 (by decide)
           cases isClean <;> simp [hT14, hC14, h41.1, h41.2])
      | (by_cases hc : c = 0
         · have hbeq : (c == 0) = true := beq_iff_eq.mpr hc
           have hlk := h4x_pair 2 (by decide) (by simp [isFree, hbeq])
           rw [hbeq, if_pos rfl, hlk]
           cases isClean <;> simp [h42.2 hc]
         · have hbeq : (c == 0) = false := beq_false_of_ne hc
           rw [hbeq, if_neg (by simp)]
           cases isClean <;> simp [(h42.1 hc).1, (h42.1 hc).2])
      | (by_cases hc : c = 0
         · have hbeq : (c == 0) = true := beq_iff_eq.mpr hc
           have hlk := h4x_pair 2 (by decide) (by simp [isFree, hbeq])
           rw [hbeq, if_pos rfl, hlk]
           have hT24 := hT_anti 4 2 (by decide); have hC24 := hC_anti 4 2 (by decide)
           cases isClean <;> simp [hT24, hC24, h42.2 hc]
         · have hbeq : (c == 0) = false := beq_false_of_ne hc
           rw [hbeq, if_neg (by simp)]
           have hT24 := hT_anti 4 2 (by decide); have hC24 := hC_anti 4 2 (by decide)
           cases isClean <;> simp [hT24, hC24, (h42.1 hc).1, (h42.1 hc).2])
      | (by_cases hd : d = 0
         · have hbeq : (d == 0) = true := beq_iff_eq.mpr hd
           have hlk := h4x_pair 3 (by decide) (by simp [isFree, hbeq])
           rw [hbeq, if_pos rfl, hlk]
           cases isClean <;> simp [h43.2 hd]
         · have hbeq : (d == 0) = false := beq_false_of_ne hd
           rw [hbeq, if_neg (by simp)]
           cases isClean <;> simp [(h43.1 hd).1, (h43.1 hd).2])
      | (by_cases hd : d = 0
         · have hbeq : (d == 0) = true := beq_iff_eq.mpr hd
           have hlk := h4x_pair 3 (by decide) (by simp [isFree, hbeq])
           rw [hbeq, if_pos rfl, hlk]
           have hT34 := hT_anti 4 3 (by decide); have hC34 := hC_anti 4 3 (by decide)
           cases isClean <;> simp [hT34, hC34, h43.2 hd]
         · have hbeq : (d == 0) = false := beq_false_of_ne hd
           rw [hbeq, if_neg (by simp)]
           have hT34 := hT_anti 4 3 (by decide); have hC34 := hC_anti 4 3 (by decide)
           cases isClean <;> simp [hT34, hC34, (h43.1 hd).1, (h43.1 hd).2])
  have hmkF : mkAdj false = adjT := funext fun x => funext fun y => by simpa using hmk_eq false x y
  have hmkT : mkAdj true = adjC := funext fun x => funext fun y => by simpa using hmk_eq true x y
  refine le_trans ?_ (Int.ofNat_le.mpr ((foldl_max_ge (List.range (1 <<< freeSlots.length)) _ 0).2 mask hmask_mem))
  let gVal : Nat := if isQ0 = true then if isT11Fn adjG = true then 1 else 0 else 0
  have hg : (if isQ0 = true then (1 : Int) - (gVal : Int) else 0) =
      (if isQ0 = true then 1 - (if isT11Fn adjG = true then (1 : Int) else 0) else 0) := by
    change (if isQ0 = true then (1 : Int) - ((if isQ0 = true then if isT11Fn adjG = true then (1 : Nat) else 0 else 0) : Int) else 0) = _
    cases isQ0 <;> simp
  let w : Int := (if isT11Fn adjT = true then 1 else 0) - (if isT11Fn adjC = true then 1 else 0) +
    (if isQ0 = true then (1 - (if isT11Fn adjG = true then 1 else 0)) else 0)
  change w ≤ ((if ((if isT11Fn (mkAdj false) = true then (1 : Int) else 0) - (if isT11Fn (mkAdj true) = true then 1 else 0) +
      (if isQ0 = true then (1 : Int) - (gVal : Int) else 0)) > 0
    then ((if isT11Fn (mkAdj false) = true then (1 : Int) else 0) - (if isT11Fn (mkAdj true) = true then 1 else 0) +
      (if isQ0 = true then (1 : Int) - (gVal : Int) else 0)).toNat
    else 0 : Nat) : Int)
  rw [hmkF, hmkT, hg]
  change w ≤ ((if w > 0 then w.toNat else 0 : Nat) : Int)
  by_cases hw : w > 0
  · rw [if_pos hw]; exact le_of_eq (Int.toNat_of_nonneg (le_of_lt hw)).symm
  · rw [if_neg hw]; push_neg at hw; exact_mod_cast hw

/-- Soundness bridge for `twoPathCanT11`: if a non-rainbow 5-vertex tournament on `(a, b, c, d, f)`
with bad crossing arcs `(0, 1)` and `(0, 2)` and clean remaining crossing arcs induces `T₁₁`,
then `twoPathCanT11 a b c d f = true`. -/
lemma twoPathCanT11_of_adj (a b c d f : Fin 7) (adjT : Fin 5 → Fin 5 → Bool)
    (hnonRain : ¬ (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ f ∧ b ≠ c ∧ b ≠ d ∧ b ≠ f ∧ c ≠ d ∧ c ≠ f ∧ d ≠ f))
    (hIrrefl : ∀ x, adjT x x = false) (hAnti : ∀ x y, x ≠ y → adjT y x = !(adjT x y))
    (h01 : adjT 0 1 = !(P7.adj a b)) (h02 : adjT 0 2 = !(P7.adj a c))
    (hcross : ∀ x y : Fin 5, x.val < y.val → ¬ (x = 0 ∧ y = 1) → ¬ (x = 0 ∧ y = 2) → ¬ (x = 1 ∧ y = 2) →
      let parts : Fin 5 → Fin 7 | 0 => a | 1 => b | 2 => c | 3 => d | 4 => f
      parts x ≠ parts y → adjT x y = P7.adj (parts x) (parts y))
    (hT11 : isT11Fn adjT = true) :
    twoPathCanT11 a b c d f = true := by
  unfold twoPathCanT11
  dsimp only
  have hrainF : (a != b && a != c && a != d && a != f && b != c && b != d && b != f && c != d && c != f && d != f) = false := by
    by_contra h
    have ht : (a != b && a != c && a != d && a != f && b != c && b != d && b != f && c != d && c != f && d != f) = true :=
      Bool.eq_true_of_not_eq_false h
    simp only [Bool.and_eq_true, bne_iff_ne] at ht
    exact hnonRain ⟨ht.1.1.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.1.1.2, ht.1.1.1.1.1.1.1.2, ht.1.1.1.1.1.1.2,
      ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2, ht.2⟩
  rw [hrainF, if_neg (by simp)]
  let parts : Fin 5 → Fin 7 | 0 => a | 1 => b | 2 => c | 3 => d | 4 => f
  let candSlots : List (Fin 5 × Fin 5) := [(1,2), (0,3), (0,4), (1,3), (1,4), (2,3), (2,4), (3,4)]
  let isFree : Fin 5 × Fin 5 → Bool
    | (1, 2) => true
    | (x, y) => parts x == parts y
  let freeSlots := candSlots.filter isFree
  have hnodup : freeSlots.Nodup := (by decide : candSlots.Nodup).filter _
  let mask := packSlotMask adjT freeSlots
  rw [List.any_eq_true]
  refine ⟨mask, List.mem_range.mpr (packSlotMask_lt adjT freeSlots), ?_⟩
  have hlook : ∀ x y : Fin 5, (x, y) ∈ freeSlots → lookupSlotBit freeSlots mask x y = adjT x y :=
    fun x y hm => packSlotMask_lookup adjT freeSlots hnodup x y hm
  have hp7_anti : ∀ i j : Fin 7, i ≠ j → P7.adj j i = !(P7.adj i j) := fun i j hij =>
    P7.total j i (Ne.symm hij)
  have hadj_eq : (fun x y : Fin 5 =>
      if x == y then false
      else if x.val < y.val then
        match x, y with
        | 0, 1 => !(P7.adj a b)
        | 0, 2 => !(P7.adj a c)
        | 1, 2 => lookupSlotBit freeSlots mask 1 2
        | _, _ => if parts x == parts y then lookupSlotBit freeSlots mask x y else P7.adj (parts x) (parts y)
      else
        match y, x with
        | 0, 1 => P7.adj a b
        | 0, 2 => P7.adj a c
        | 1, 2 => !(lookupSlotBit freeSlots mask 1 2)
        | _, _ => if parts y == parts x then !(lookupSlotBit freeSlots mask y x) else P7.adj (parts x) (parts y)) = adjT := by
    have hpair_lt : ∀ (u v : Fin 5) (huv : u.val < v.val)
        (h1 : ¬ (u = 0 ∧ v = 1)) (h2 : ¬ (u = 0 ∧ v = 2)) (h3 : ¬ (u = 1 ∧ v = 2))
        (hmem : (u, v) ∈ candSlots),
        (if parts u == parts v then lookupSlotBit freeSlots mask u v else P7.adj (parts u) (parts v)) = adjT u v := by
      intro u v huv h1 h2 h3 hmem
      by_cases hp : parts u = parts v
      · have hbeq : (parts u == parts v) = true := beq_iff_eq.mpr hp
        have hisF : isFree (u, v) = true := by
          fin_cases u <;> fin_cases v <;> simp [isFree, parts, hbeq] at huv h1 h2 h3 ⊢
        rw [hbeq, if_pos rfl, hlook u v (List.mem_filter.mpr ⟨hmem, hisF⟩)]
      · have hbeq : (parts u == parts v) = false := beq_false_of_ne hp
        rw [hbeq, if_neg (by simp)]
        exact (hcross u v huv h1 h2 h3 hp).symm
    have hpair_gt : ∀ (u v : Fin 5) (huv : u.val < v.val)
        (h1 : ¬ (u = 0 ∧ v = 1)) (h2 : ¬ (u = 0 ∧ v = 2)) (h3 : ¬ (u = 1 ∧ v = 2))
        (hmem : (u, v) ∈ candSlots),
        (if parts u == parts v then !(lookupSlotBit freeSlots mask u v) else P7.adj (parts v) (parts u)) = adjT v u := by
      intro u v huv h1 h2 h3 hmem
      have hne_uv : u ≠ v := fun h => by subst h; omega
      have hlt := hpair_lt u v huv h1 h2 h3 hmem
      rw [hAnti u v hne_uv]
      by_cases hp : parts u = parts v
      · have hbeq : (parts u == parts v) = true := beq_iff_eq.mpr hp
        rw [hbeq, if_pos rfl] at hlt ⊢; rw [hlt]
      · have hbeq : (parts u == parts v) = false := beq_false_of_ne hp
        rw [hbeq, if_neg (by simp)] at hlt ⊢; rw [hp7_anti (parts u) (parts v) hp, hlt]
    have h12 : lookupSlotBit freeSlots mask 1 2 = adjT 1 2 :=
      hlook 1 2 (List.mem_filter.mpr ⟨by decide, by simp [isFree]⟩)
    funext x y
    fin_cases x <;> fin_cases y
    all_goals simp only [Fin.reduceBEq, Bool.false_eq_true, ← Fin.lt_def, Fin.reduceLT, ↓reduceIte]
    all_goals solve
      | (simp [hIrrefl])
      | (exact h01.symm)
      | (exact h02.symm)
      | (exact h12)
      | (simp [hAnti 0 1 (by decide), h01])
      | (simp [hAnti 0 2 (by decide), h02])
      | (simp [hAnti 1 2 (by decide), h12])
      | (simpa [parts] using hpair_lt 0 3 (by decide) (by decide) (by decide) (by decide) (by decide))
      | (simpa [parts] using hpair_lt 0 4 (by decide) (by decide) (by decide) (by decide) (by decide))
      | (simpa [parts] using hpair_lt 1 3 (by decide) (by decide) (by decide) (by decide) (by decide))
      | (simpa [parts] using hpair_lt 1 4 (by decide) (by decide) (by decide) (by decide) (by decide))
      | (simpa [parts] using hpair_lt 2 3 (by decide) (by decide) (by decide) (by decide) (by decide))
      | (simpa [parts] using hpair_lt 2 4 (by decide) (by decide) (by decide) (by decide) (by decide))
      | (simpa [parts] using hpair_lt 3 4 (by decide) (by decide) (by decide) (by decide) (by decide))
      | (simpa [parts] using hpair_gt 0 3 (by decide) (by decide) (by decide) (by decide) (by decide))
      | (simpa [parts] using hpair_gt 0 4 (by decide) (by decide) (by decide) (by decide) (by decide))
      | (simpa [parts] using hpair_gt 1 3 (by decide) (by decide) (by decide) (by decide) (by decide))
      | (simpa [parts] using hpair_gt 1 4 (by decide) (by decide) (by decide) (by decide) (by decide))
      | (simpa [parts] using hpair_gt 2 3 (by decide) (by decide) (by decide) (by decide) (by decide))
      | (simpa [parts] using hpair_gt 2 4 (by decide) (by decide) (by decide) (by decide) (by decide))
      | (simpa [parts] using hpair_gt 3 4 (by decide) (by decide) (by decide) (by decide) (by decide))
  rw [hadj_eq]; exact hT11

/-- `Aut(P₇)` is arc-transitive: for every arc `i → j` in `P₇`, there exists an explicit
automorphism `σ(x) = a*x + b` (`a ∈ {1, 2, 4}`) with `σ 0 = i` and `σ 1 = j`. -/
theorem p7_arc_transitive :
    ∀ i j : Fin 7, P7.adj i j = true →
      ∃ a : Fin 3, ∃ b : Fin 7,
        let mult : Fin 7 := match a with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 4
        let σ : Fin 7 → Fin 7 := fun x => ⟨(mult.val * x.val + b.val) % 7, Nat.mod_lt _ (by decide)⟩
        (∀ x y : Fin 7, σ x = σ y → x = y) ∧
        (∀ x y : Fin 7, P7.adj (σ x) (σ y) = P7.adj x y) ∧
        σ 0 = i ∧ σ 1 = j := by
  decide +kernel

/-- Pattern `(4, 1)` (`{0, 0, 0, 0, 1}` or `{0, 1, 1, 1, 1}`) for a flipped `(0, 1)` arc:
can induce `T₁₁` ONLY IF vertex `0` beats exact count `2` of `{2, 3, 4}` (for `{0, 0, 0, 0, 1}`),
or vertex `1` beats exact count `1` of `{2, 3, 4}` (for `{0, 1, 1, 1, 1}`). -/
theorem simFlip_nonrainbow_41 :
    ∀ (e02 e03 e04 e23 e24 e34 : Bool),
      (let adj : Fin 5 → Fin 5 → Bool := fun x y =>
        if x == y then false
        else match x, y with
        | 0, 1 => false | 1, 0 => true
        | 2, 1 | 3, 1 | 4, 1 => true
        | 1, 2 | 1, 3 | 1, 4 => false
        | 0, 2 => e02 | 2, 0 => !e02
        | 0, 3 => e03 | 3, 0 => !e03
        | 0, 4 => e04 | 4, 0 => !e04
        | 2, 3 => e23 | 3, 2 => !e23
        | 2, 4 => e24 | 4, 2 => !e24
        | 3, 4 => e34 | 4, 3 => !e34
        | _, _ => false
       isT11Fn adj = true →
         (if e02 then 1 else 0) + (if e03 then 1 else 0) + (if e04 then 1 else 0) = 2) ∧
      (let adj : Fin 5 → Fin 5 → Bool := fun x y =>
        if x == y then false
        else match x, y with
        | 0, 1 => false | 1, 0 => true
        | 0, 2 | 0, 3 | 0, 4 => true
        | 2, 0 | 3, 0 | 4, 0 => false
        | 1, 2 => e02 | 2, 1 => !e02
        | 1, 3 => e03 | 3, 1 => !e03
        | 1, 4 => e04 | 4, 1 => !e04
        | 2, 3 => e23 | 3, 2 => !e23
        | 2, 4 => e24 | 4, 2 => !e24
        | 3, 4 => e34 | 4, 3 => !e34
        | _, _ => false
       isT11Fn adj = true →
         (if e02 then 1 else 0) + (if e03 then 1 else 0) + (if e04 then 1 else 0) = 1) := by
  decide +kernel

/-- Combined rainbow + non-rainbow 2-path weight `twoPathTotalWeight a b c d f`:
* If `{a, b, c, d, f}` is rainbow: `1 + (if T₁₁ with (0,1) and (0,2) flipped and (1,2) clean then 1 else 0)`,
* Otherwise (non-rainbow): `if twoPathCanT11 a b c d f then 1 else 0`.
Summing over all 49 pairs `(d, f) ∈ Fin 7 × Fin 7` is at most `43` for every `b ≠ a, c ≠ a`! -/
def twoPathTotalWeight (a b c d f : Fin 7) : Nat :=
  let parts : Fin 5 → Fin 7 | 0 => a | 1 => b | 2 => c | 3 => d | 4 => f
  let isRain : Bool :=
    a != b && a != c && a != d && a != f && b != c && b != d && b != f && c != d && c != f && d != f
  if isRain then
    let adjR (x y : Fin 5) : Bool :=
      if x == y then false
      else if (x == 0 && y == 1) || (x == 1 && y == 0) || (x == 0 && y == 2) || (x == 2 && y == 0) then
        !(P7.adj (parts x) (parts y))
      else P7.adj (parts x) (parts y)
    1 + if isT11Fn adjR then 1 else 0
  else
    if twoPathCanT11 a b c d f then 1 else 0

set_option maxHeartbeats 1600000 in
theorem twoPathTotalWeight_count_le_43 :
    (List.finRange 7).all (fun a =>
      (List.finRange 7).all (fun b =>
        if b == a then true else
        (List.finRange 7).all (fun c =>
          if c == a then true else
          let cnt := (List.finRange 7).foldl (fun acc d =>
            acc + (List.finRange 7).foldl (fun acc2 f =>
              acc2 + twoPathTotalWeight a b c d f) 0) 0
          decide (cnt ≤ 43)))) = true := by
  decide +kernel

lemma twoPathTotalWeight_sum_le {a b c : Fin 7} (hba : b ≠ a) (hca : c ≠ a) :
    (∑ d : Fin 7, ∑ f : Fin 7, twoPathTotalWeight a b c d f) ≤ 43 := by
  have h := twoPathTotalWeight_count_le_43
  simp only [List.all_eq_true, List.mem_finRange, forall_true_left] at h
  have h1 := h a b
  have hba' : (b == a) = false := beq_false_of_ne hba
  simp only [hba', Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_finRange, forall_true_left] at h1
  have h2 := h1 c
  have hca' : (c == a) = false := beq_false_of_ne hca
  simp only [hca', Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h2
  have hinner : ∀ d : Fin 7,
      (List.finRange 7).foldl (fun acc2 f => acc2 + twoPathTotalWeight a b c d f) 0 =
      ∑ f : Fin 7, twoPathTotalWeight a b c d f := fun d => by
    simpa using foldl_add_finRange7 (fun f => twoPathTotalWeight a b c d f) 0
  simp_rw [hinner] at h2
  have houter := foldl_add_finRange7 (fun d => ∑ f : Fin 7, twoPathTotalWeight a b c d f) 0
  simp only [zero_add] at houter
  rw [← houter]; exact h2

end Paley7Inducibility.Bernstein
