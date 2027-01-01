module

public import Paley7Inducibility.Defs
public import Paley7Inducibility.SimplexIneq
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Tactic

@[expose] public section

/-!
# Exact Blow-Up Counting and Lower Bound `I(T₁₁) ≥ 3/20`

This file proves:
1. `countT11_clean_blowup`: For ANY clean blow-up `T` of `P₇` with partition
   `part : Fin n → Fin 7` (meaning `part u ≠ part v → T.adj u v = P7.adj (part u) (part v)`),
     `countT11 T = e5Fun (fun i => (part⁻¹' {i}).card) + ∑ i : Fin 7, countT11 (T|_{part⁻¹' {i}})`.
   This follows directly from `T11_prime` (no non-trivial modules) and `P7_subset5_induces_T11`.
2. `P7Iter k`: the `k`-fold iterated balanced blow-up of `P₇` on `7^k` vertices.
3. `countT11_P7Iter`: `800 * countT11 (P7Iter k) = (7 ^ k) ^ 5 - 7 ^ k`.
4. `lower_bound_tendsto`: `(countT11 (P7Iter k) : ℝ) / (Nat.choose (7 ^ k) 5 : ℝ) → 3 / 20`.
-/

namespace Paley7Inducibility

/-- A tournament `T` on `n` vertices is a clean blow-up of `P₇` along `part : Fin n → Fin 7`
if every crossing arc matches `P₇`. -/
def IsCleanP7Blowup {n : ℕ} (T : Tournament n) (part : Fin n → Fin 7) : Prop :=
  ∀ u v : Fin n, part u ≠ part v → T.adj u v = P7.adj (part u) (part v)

/-- The part fiber `A i = {v : Fin n | part v = i}`. -/
def partFiber {n : ℕ} (part : Fin n → Fin 7) (i : Fin 7) : Finset (Fin n) :=
  Finset.univ.filter (fun v => part v = i)

/-- Every 5-subset `S` inducing `T₁₁` in a clean `P₇` blow-up EITHER lies entirely inside
one part fiber `A i`, OR meets 5 distinct parts (so `part` is injective on `S`). -/
lemma clean_blowup_T11_dichotomy {n : ℕ} (T : Tournament n) (part : Fin n → Fin 7)
    (hclean : IsCleanP7Blowup T part) {S : Finset (Fin n)} (hS : T.Induces T11 S) :
    (∃ i : Fin 7, ∀ v ∈ S, part v = i) ∨
    (∀ u ∈ S, ∀ v ∈ S, part u = part v → u = v) := by
  rcases hS with ⟨f, ⟨hf_inj, hf_adj⟩, hf_img⟩
  by_cases hall : ∃ i : Fin 7, ∀ k : Fin 5, part (f k) = i
  · left
    rcases hall with ⟨i, hi⟩
    refine ⟨i, fun v hv => ?_⟩
    rw [← hf_img] at hv
    rcases Finset.mem_image.mp hv with ⟨k, _, rfl⟩
    exact hi k
  · right
    intro u hu v hv hpuv
    rw [← hf_img] at hu hv
    rcases Finset.mem_image.mp hu with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨b, _, rfl⟩
    -- Consider the fiber M = {k : Fin 5 | part (f k) = part (f a)}
    let M : Finset (Fin 5) := Finset.univ.filter (fun k => part (f k) = part (f a))
    have hM_mod : IsModule T11 M := by
      intro x hx y₁ hy₁ y₂ hy₂
      have hx' : part (f x) ≠ part (f a) := by
        simpa [M] using hx
      have hy₁' : part (f y₁) = part (f a) := (Finset.mem_filter.mp hy₁).2
      have hy₂' : part (f y₂) = part (f a) := (Finset.mem_filter.mp hy₂).2
      rw [hf_adj x y₁, hf_adj x y₂]
      rw [hclean (f x) (f y₁) (by rw [hy₁']; exact hx')]
      rw [hclean (f x) (f y₂) (by rw [hy₂']; exact hx')]
      rw [hy₁', hy₂']
    have hprime := T11_prime M hM_mod
    have haM : a ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩
    have hbM : b ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hpuv.symm⟩
    rcases hprime with h0 | h1 | h5
    · exfalso
      have hpos : 0 < M.card := Finset.card_pos.mpr ⟨a, haM⟩
      omega
    · rcases Finset.card_eq_one.mp h1 with ⟨c, hc⟩
      rw [hc, Finset.mem_singleton] at haM hbM
      rw [haM, hbM]
    · exfalso
      have hMuniv : M = Finset.univ := Finset.eq_univ_of_card M (by simpa using h5)
      apply hall
      refine ⟨part (f a), fun k => ?_⟩
      have hk : k ∈ M := by rw [hMuniv]; exact Finset.mem_univ k
      exact (Finset.mem_filter.mp hk).2

/-- Conversely, EVERY 5-subset `S` meeting 5 distinct parts of a clean `P₇` blow-up induces `T₁₁`! -/
lemma clean_blowup_rainbow_induces_T11 {n : ℕ} (T : Tournament n) (part : Fin n → Fin 7)
    (hclean : IsCleanP7Blowup T part) {S : Finset (Fin n)} (hcard : S.card = 5)
    (hinj : ∀ u ∈ S, ∀ v ∈ S, part u = part v → u = v) : T.Induces T11 S := by
  have himg_card : (S.image part).card = 5 := by
    rw [Finset.card_image_of_injOn (fun u hu v hv h => hinj u hu v hv h), hcard]
  rcases P7_subset5_induces_T11 (S.image part) himg_card with ⟨e, ⟨he_inj, he_adj⟩, he_img⟩
  -- Pull back `e : Fin 5 → Fin 7` along the bijection `part : S → S.image part`
  have hpull : ∀ k : Fin 5, ∃ u ∈ S, part u = e k := by
    intro k
    have hk : e k ∈ S.image part := by
      rw [← he_img]; exact Finset.mem_image_of_mem e (Finset.mem_univ k)
    exact Finset.mem_image.mp hk
  choose f hfS hfp using hpull
  have hf_inj : Function.Injective f := by
    intro a b hab
    exact he_inj (by rw [← hfp a, ← hfp b, hab])
  refine ⟨f, ⟨hf_inj, fun a b => ?_⟩, ?_⟩
  · by_cases hab : a = b
    · subst hab; rw [T11.irrefl, T.irrefl]
    · have hne : part (f a) ≠ part (f b) := by
        rw [hfp a, hfp b]; exact fun h => hab (he_inj h)
      rw [he_adj a b, hclean (f a) (f b) hne, hfp a, hfp b]
  · apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      exact hfS k
    · rw [hcard, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]

/-- Number of rainbow 5-subsets of `Fin n` under `part : Fin n → Fin 7` equals `e5Fun` of fiber sizes. -/
lemma card_rainbow5 {n : ℕ} (part : Fin n → Fin 7) :
    (((Finset.univ : Finset (Fin n)).powersetCard 5).filter
      (fun S => ∀ u ∈ S, ∀ v ∈ S, part u = part v → u = v)).card =
    e5Fun (fun i => (partFiber part i).card) := by
  -- Biject rainbow 5-subsets with pairs `(P : Finset (Fin 7), card = 5)` and choice of 1 vertex in each fiber `i ∈ P`.
  let R := ((Finset.univ : Finset (Fin n)).powersetCard 5).filter
    (fun S => ∀ u ∈ S, ∀ v ∈ S, part u = part v → u = v)
  let P5 := (Finset.univ : Finset (Fin 7)).powersetCard 5
  have hpart_fib : ∀ S ∈ R, S.image part ∈ P5 := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hS5, hSinj⟩
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injOn (fun u hu v hv h => hSinj u hu v hv h),
        (Finset.mem_powersetCard.mp hS5).2]
  have hsum : R.card = ∑ P ∈ P5, (R.filter (fun S => S.image part = P)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext S; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hS; exact ⟨S.image part, hpart_fib S hS, hS, rfl⟩
      · rintro ⟨_, _, hS, _⟩; exact hS
    · intro P₁ _ P₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro S h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  -- For each 5-subset `P` of `Fin 7`, the fiber `R.filter (image part = P)` has card `∏ i ∈ P, (partFiber part i).card`
  have hfib_card : ∀ P ∈ P5, (R.filter (fun S => S.image part = P)).card =
      ∏ i ∈ P, (partFiber part i).card := by
    intro P hP
    have hPcard : P.card = 5 := (Finset.mem_powersetCard.mp hP).2
    let F := Fintype.piFinset (fun i : P => partFiber part i.val)
    have hFcard : F.card = ∏ i ∈ P, (partFiber part i).card := by
      rw [Fintype.card_piFinset]
      exact Finset.prod_coe_sort P (fun i => (partFiber part i).card)
    rw [← hFcard]
    symm
    refine Finset.card_bij (fun (g : ∀ i : P, Fin n) _ => Finset.univ.image (fun i : P => g i)) ?_ ?_ ?_
    · intro g hg
      have hg_mem : ∀ i : P, part (g i) = i.val := fun i =>
        (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hg i)).2
      have hg_inj : Function.Injective (fun i : P => g i) := by
        intro a b hab
        dsimp only at hab
        apply Subtype.ext
        rw [← hg_mem a, ← hg_mem b, hab]
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩, ?_⟩
      · rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_coe, hPcard]
      · intro u hu v hv hpuv
        rcases Finset.mem_image.mp hu with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨b, _, rfl⟩
        have hab : a = b := Subtype.ext (by rw [← hg_mem a, ← hg_mem b, hpuv])
        rw [hab]
      · ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; rw [hg_mem i]; exact i.property
        · intro hx; exact ⟨g ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, hg_mem ⟨x, hx⟩⟩
    · intro g₁ hg₁ g₂ hg₂ heq
      have h1 : ∀ i : P, part (g₁ i) = i.val := fun i =>
        (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hg₁ i)).2
      have h2 : ∀ i : P, part (g₂ i) = i.val := fun i =>
        (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hg₂ i)).2
      funext i
      have hmem : g₁ i ∈ Finset.univ.image (fun j : P => g₂ j) := by
        rw [← heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
      have hij : j = i := Subtype.ext (by rw [← h2 j, ← h1 i, hj])
      rw [← hj, hij]
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSR, hSimg⟩
      rcases Finset.mem_filter.mp hSR with ⟨_, hSinj⟩
      have hpick : ∀ i : P, ∃ u ∈ S, part u = i.val := by
        intro i
        have hi : i.val ∈ S.image part := by rw [hSimg]; exact i.property
        exact Finset.mem_image.mp hi
      choose g hgS hgp using hpick
      refine ⟨g, Fintype.mem_piFinset.mpr (fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgp i⟩), ?_⟩
      ext u
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact hgS i
      · intro hu
        have hpu : part u ∈ P := by rw [← hSimg]; exact Finset.mem_image_of_mem part hu
        refine ⟨⟨part u, hpu⟩, ?_⟩
        exact hSinj (g ⟨part u, hpu⟩) (hgS ⟨part u, hpu⟩) u hu (hgp ⟨part u, hpu⟩)
  rw [hsum, Finset.sum_congr rfl hfib_card]
  -- Evaluate the explicit sum over the 21 5-subsets of `Fin 7`
  have hP5_eq : P5 =
      ({({0,1,2,3,4} : Finset (Fin 7)), {0,1,2,3,5}, {0,1,2,3,6}, {0,1,2,4,5}, {0,1,2,4,6},
        {0,1,2,5,6}, {0,1,3,4,5}, {0,1,3,4,6}, {0,1,3,5,6}, {0,1,4,5,6}, {0,2,3,4,5},
        {0,2,3,4,6}, {0,2,3,5,6}, {0,2,4,5,6}, {0,3,4,5,6}, {1,2,3,4,5}, {1,2,3,4,6},
        {1,2,3,5,6}, {1,2,4,5,6}, {1,3,4,5,6}, {2,3,4,5,6}} : Finset (Finset (Fin 7))) := by
    decide
  rw [hP5_eq]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  repeat rw [Finset.prod_insert (by decide)]
  simp only [Finset.prod_singleton, e5Fun]
  ring

/-- Number of copies of `T₁₁` inside a subset `A ⊆ Fin n`. -/
noncomputable def countT11In {n : ℕ} (T : Tournament n) (A : Finset (Fin n)) : ℕ :=
  (A.powersetCard 5).filter (fun S => T.Induces T11 S) |>.card

/-- `countT11In T A` equals `countT11` of the induced tournament on `Fin A.card`. -/
lemma countT11In_eq_induced {n : ℕ} (T : Tournament n) (A : Finset (Fin n)) :
    ∃ T_A : Tournament A.card, countT11In T A = countT11 T_A := by
  let e : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let f : Fin A.card → Fin n := fun i => (e i).val
  have hf_inj : Function.Injective f := fun i j hij => e.injective (Subtype.ext hij)
  refine ⟨T.induced f hf_inj, ?_⟩
  unfold countT11In countT11 Tournament.countCopy
  refine Finset.card_bij (fun S _ => S.preimage f (hf_inj.injOn)) ?_ ?_ ?_
  · intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSA, hSind⟩
    rcases Finset.mem_powersetCard.mp hSA with ⟨hSsub, hScard⟩
    have himg : (S.preimage f (hf_inj.injOn)).image f = S := by
      ext x; simp only [Finset.mem_image, Finset.mem_preimage]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hx
        have hxA : x ∈ A := hSsub hx
        exact ⟨e.symm ⟨x, hxA⟩, by simp [f, hx], by simp [f]⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · have hc := Finset.card_image_of_injective (S.preimage f (hf_inj.injOn)) hf_inj
      rw [himg, hScard] at hc; exact hc.symm
    · rcases hSind with ⟨g, ⟨hg_inj, hg_adj⟩, hg_img⟩
      have hgA : ∀ k : Fin 5, g k ∈ A := fun k =>
        hSsub (by rw [← hg_img]; exact Finset.mem_image_of_mem g (Finset.mem_univ k))
      let g' : Fin 5 → Fin A.card := fun k => e.symm ⟨g k, hgA k⟩
      have hfg' : ∀ k, f (g' k) = g k := fun k => by simp [f, g']
      have hg'_inj : Function.Injective g' := fun a b hab =>
        hg_inj (by rw [← hfg' a, ← hfg' b, hab])
      refine ⟨g', ⟨hg'_inj, fun a b => ?_⟩, ?_⟩
      · change T11.adj a b = T.adj (f (g' a)) (f (g' b))
        rw [hfg' a, hfg' b, hg_adj a b]
      · ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_preimage]
        rw [← hg_img]; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨k, rfl⟩; exact ⟨k, (hfg' k).symm⟩
        · rintro ⟨k, hk⟩; exact ⟨k, hf_inj (by rw [hfg' k, hk])⟩
  · intro S₁ hS₁ S₂ hS₂ heq
    have hsub₁ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₁).1).1
    have hsub₂ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₂).1).1
    ext x
    constructor
    · intro hx
      have hxA : x ∈ A := hsub₁ hx
      have hpre : e.symm ⟨x, hxA⟩ ∈ S₁.preimage f (hf_inj.injOn) := by simp [f, hx]
      rw [heq] at hpre; simpa [f] using hpre
    · intro hx
      have hxA : x ∈ A := hsub₂ hx
      have hpre : e.symm ⟨x, hxA⟩ ∈ S₂.preimage f (hf_inj.injOn) := by simp [f, hx]
      rw [← heq] at hpre; simpa [f] using hpre
  · intro S' hS'
    rcases Finset.mem_filter.mp hS' with ⟨hS'5, hS'ind⟩
    refine ⟨S'.image f, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact (e i).property
      · rw [Finset.card_image_of_injective _ hf_inj, (Finset.mem_powersetCard.mp hS'5).2]
      · rcases hS'ind with ⟨g', ⟨hg'_inj, hg'_adj⟩, hg'_img⟩
        refine ⟨f ∘ g', ⟨hf_inj.comp hg'_inj, fun a b => hg'_adj a b⟩, ?_⟩
        rw [Finset.image_comp, hg'_img]
    · ext i; simp [hf_inj.eq_iff]

/-- **Exact Clean Blow-Up Decomposition**:
For any clean `P₇` blow-up `T` along `part : Fin n → Fin 7`,
  `countT11 T = e5Fun (fun i => (partFiber part i).card) + ∑ i : Fin 7, countT11In T (partFiber part i)`. -/
theorem countT11_clean_blowup {n : ℕ} (T : Tournament n) (part : Fin n → Fin 7)
    (hclean : IsCleanP7Blowup T part) :
    countT11 T =
      e5Fun (fun i => (partFiber part i).card) +
      ∑ i : Fin 7, countT11In T (partFiber part i) := by
  let All := ((Finset.univ : Finset (Fin n)).powersetCard 5).filter (fun S => T.Induces T11 S)
  let Rain := ((Finset.univ : Finset (Fin n)).powersetCard 5).filter
    (fun S => ∀ u ∈ S, ∀ v ∈ S, part u = part v → u = v)
  let Mono (i : Fin 7) := ((partFiber part i).powersetCard 5).filter (fun S => T.Induces T11 S)
  have hdisj_mono : ∀ i j : Fin 7, i ≠ j → Disjoint (Mono i) (Mono j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro S hSi hSj
    have hcard : S.card = 5 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSi).1).2
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨v, hv⟩
    have hvi : part v = i := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSi).1).1 hv)).2
    have hvj : part v = j := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSj).1).1 hv)).2
    exact hij (hvi.symm.trans hvj)
  have hdisj_rain : Disjoint Rain (Finset.univ.biUnion Mono) := by
    rw [Finset.disjoint_left]
    intro S hSR hSM
    rcases Finset.mem_biUnion.mp hSM with ⟨i, _, hSi⟩
    have hcard : S.card = 5 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSi).1).2
    have hsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSi).1).1
    have hSinj := (Finset.mem_filter.mp hSR).2
    have hlt : 1 < S.card := by omega
    rcases Finset.one_lt_card.mp hlt with ⟨u, hu, v, hv, huv⟩
    have hpu : part u = i := (Finset.mem_filter.mp (hsub hu)).2
    have hpv : part v = i := (Finset.mem_filter.mp (hsub hv)).2
    exact huv (hSinj u hu v hv (hpu.trans hpv.symm))
  have hunion : All = Rain ∪ Finset.univ.biUnion Mono := by
    ext S
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro hS
      rcases Finset.mem_filter.mp hS with ⟨hS5, hSind⟩
      rcases clean_blowup_T11_dichotomy T part hclean hSind with ⟨i, hi⟩ | hrain
      · right
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, (Finset.mem_powersetCard.mp hS5).2⟩, hSind⟩⟩
        intro v hv; exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hi v hv⟩
      · left; exact Finset.mem_filter.mpr ⟨hS5, hrain⟩
    · rintro (hSR | ⟨i, hSi⟩)
      · rcases Finset.mem_filter.mp hSR with ⟨hS5, hrain⟩
        exact Finset.mem_filter.mpr ⟨hS5, clean_blowup_rainbow_induces_T11 T part hclean
          (Finset.mem_powersetCard.mp hS5).2 hrain⟩
      · rcases Finset.mem_filter.mp hSi with ⟨hSi5, hSind⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          (Finset.mem_powersetCard.mp hSi5).2⟩, hSind⟩
  show All.card = _
  rw [hunion, Finset.card_union_of_disjoint hdisj_rain,
      Finset.card_biUnion (fun i _ j _ hij => hdisj_mono i j hij), card_rainbow5]
  rfl

/-- Balanced 7-blowup of a tournament `T` on `n` vertices into `P₇` (on `7 * n` vertices). -/
def blowupP7 {n : ℕ} (T : Tournament n) : Tournament (7 * n) where
  adj u v :=
    if u.val / n = v.val / n then
      T.adj ⟨u.val % n, Nat.mod_lt _ (by
        by_contra h; push_neg at h
        have hn : n = 0 := Nat.le_zero.mp h
        subst hn; exact Fin.elim0 u)⟩
        ⟨v.val % n, Nat.mod_lt _ (by
        by_contra h; push_neg at h
        have hn : n = 0 := Nat.le_zero.mp h
        subst hn; exact Fin.elim0 v)⟩
    else
      P7.adj ⟨u.val / n, Nat.div_lt_of_lt_mul (by have := u.isLt; omega)⟩
             ⟨v.val / n, Nat.div_lt_of_lt_mul (by have := v.isLt; omega)⟩
  irrefl u := by simp [T.irrefl]
  total u v huv := by
    by_cases hq : u.val / n = v.val / n
    · simp only [hq, ↓reduceIte]
      have hrm : u.val % n ≠ v.val % n := by
        intro hr
        apply huv; apply Fin.ext
        have hu := Nat.div_add_mod u.val n
        have hv := Nat.div_add_mod v.val n
        rw [hq, hr] at hu; linarith
      exact T.total _ _ (fun h => hrm (congrArg Fin.val h))
    · have hq' : v.val / n ≠ u.val / n := Ne.symm hq
      simp only [hq, hq', ↓reduceIte]
      exact P7.total _ _ (fun h => hq (congrArg Fin.val h))

/-- The `k`-fold iterated balanced blow-up of `P₇` on `7^k` vertices. -/
def P7Iter : (k : ℕ) → Tournament (7 ^ k)
  | 0 => { adj := fun _ _ => false, irrefl := fun _ => rfl,
           total := fun i j h => (h (Fin.ext (by have := i.isLt; have := j.isLt; simp at *))).elim }
  | k + 1 =>
      -- Transport `blowupP7 (P7Iter k)` across `7 * 7^k = 7^(k+1)`
      (blowupP7 (P7Iter k)).induced
        (fun i : Fin (7 ^ (k + 1)) => ⟨i.val, by rw [← pow_succ']; exact i.isLt⟩)
        (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))

/-- Exact recurrence for `countT11 (P7Iter k)`:
`countT11 (P7Iter (k + 1)) = 21 * (7 ^ k) ^ 5 + 7 * countT11 (P7Iter k)`. -/
theorem countT11_P7Iter_succ (k : ℕ) :
    countT11 (P7Iter (k + 1)) = 21 * (7 ^ k) ^ 5 + 7 * countT11 (P7Iter k) := by
  have hpos : 0 < 7 ^ k := pow_pos (by decide) k
  let part : Fin (7 ^ (k + 1)) → Fin 7 := fun u =>
    ⟨u.val / 7 ^ k, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_succ']; exact u.isLt)⟩
  have hclean : IsCleanP7Blowup (P7Iter (k + 1)) part := by
    intro u v huv
    have hq : u.val / 7 ^ k ≠ v.val / 7 ^ k := fun h => huv (Fin.ext h)
    simp [P7Iter, Tournament.induced, blowupP7, part, hq]
  rw [countT11_clean_blowup (P7Iter (k + 1)) part hclean]
  have hcard_fib : ∀ i : Fin 7, (partFiber part i).card = 7 ^ k := by
    intro i
    let g : Fin (7 ^ k) → Fin (7 ^ (k + 1)) := fun r =>
      ⟨i.val * 7 ^ k + r.val, by
        have hi : i.val + 1 ≤ 7 := i.isLt
        calc i.val * 7 ^ k + r.val < i.val * 7 ^ k + 7 ^ k := by omega
          _ = (i.val + 1) * 7 ^ k := by ring
          _ ≤ 7 * 7 ^ k := Nat.mul_le_mul_right _ hi
          _ = 7 ^ (k + 1) := (pow_succ' 7 k).symm⟩
    have hg_inj : Function.Injective g := fun a b hab => by
      have : i.val * 7 ^ k + a.val = i.val * 7 ^ k + b.val := congrArg Fin.val hab
      exact Fin.ext (by omega)
    have himg : Finset.univ.image g = partFiber part i := by
      ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, partFiber, Finset.mem_filter]
      constructor
      · rintro ⟨r, rfl⟩
        apply Fin.ext
        change (i.val * 7 ^ k + r.val) / 7 ^ k = i.val
        rw [mul_comm i.val (7 ^ k), Nat.mul_add_div hpos, Nat.div_eq_of_lt r.isLt, add_zero]
      · intro hu
        have hq : u.val / 7 ^ k = i.val := congrArg Fin.val hu
        refine ⟨⟨u.val % 7 ^ k, Nat.mod_lt _ hpos⟩, Fin.ext ?_⟩
        change i.val * 7 ^ k + u.val % 7 ^ k = u.val
        rw [← hq, mul_comm]
        exact Nat.div_add_mod u.val (7 ^ k)
    rw [← himg, Finset.card_image_of_injective _ hg_inj, Finset.card_fin]
  have hpart_count : ∀ i : Fin 7, countT11In (P7Iter (k + 1)) (partFiber part i) = countT11 (P7Iter k) := by
    intro i
    let g : Fin (7 ^ k) → Fin (7 ^ (k + 1)) := fun r =>
      ⟨i.val * 7 ^ k + r.val, by
        have hi : i.val + 1 ≤ 7 := i.isLt
        calc i.val * 7 ^ k + r.val < i.val * 7 ^ k + 7 ^ k := by omega
          _ = (i.val + 1) * 7 ^ k := by ring
          _ ≤ 7 * 7 ^ k := Nat.mul_le_mul_right _ hi
          _ = 7 ^ (k + 1) := (pow_succ' 7 k).symm⟩
    have hg_inj : Function.Injective g := fun a b hab => by
      have : i.val * 7 ^ k + a.val = i.val * 7 ^ k + b.val := congrArg Fin.val hab
      exact Fin.ext (by omega)
    have hg_div : ∀ r : Fin (7 ^ k), (g r).val / 7 ^ k = i.val := fun r => by
      change (i.val * 7 ^ k + r.val) / 7 ^ k = i.val
      rw [mul_comm i.val (7 ^ k), Nat.mul_add_div hpos, Nat.div_eq_of_lt r.isLt, add_zero]
    have hg_mod : ∀ r : Fin (7 ^ k), (g r).val % 7 ^ k = r.val := fun r => by
      change (i.val * 7 ^ k + r.val) % 7 ^ k = r.val
      rw [mul_comm i.val (7 ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    have hg_adj : ∀ a b : Fin (7 ^ k), (P7Iter (k + 1)).adj (g a) (g b) = (P7Iter k).adj a b := by
      intro a b
      simp only [P7Iter, Tournament.induced, blowupP7, hg_div a, hg_div b, ↓reduceIte]
      congr 1 <;> exact Fin.ext (hg_mod _)
    unfold countT11In countT11 Tournament.countCopy
    refine Finset.card_bij (fun S _ => S.preimage g (hg_inj.injOn)) ?_ ?_ ?_
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hS5, hSind⟩
      rcases Finset.mem_powersetCard.mp hS5 with ⟨hSsub, hScard⟩
      have himg : (S.preimage g (hg_inj.injOn)).image g = S := by
        ext u; simp only [Finset.mem_image, Finset.mem_preimage]
        constructor
        · rintro ⟨r, hr, rfl⟩; exact hr
        · intro hu
          have hq : u.val / 7 ^ k = i.val := congrArg Fin.val (Finset.mem_filter.mp (hSsub hu)).2
          refine ⟨⟨u.val % 7 ^ k, Nat.mod_lt _ hpos⟩, ?_, ?_⟩
          · have hgu : g ⟨u.val % 7 ^ k, Nat.mod_lt _ hpos⟩ = u := by
              apply Fin.ext; change i.val * 7 ^ k + u.val % 7 ^ k = u.val
              rw [← hq, mul_comm]; exact Nat.div_add_mod u.val (7 ^ k)
            rw [hgu]; exact hu
          · apply Fin.ext; change i.val * 7 ^ k + u.val % 7 ^ k = u.val
            rw [← hq, mul_comm]; exact Nat.div_add_mod u.val (7 ^ k)
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · have hc := Finset.card_image_of_injective (S.preimage g (hg_inj.injOn)) hg_inj
        rw [himg, hScard] at hc; exact hc.symm
      · rcases hSind with ⟨f, ⟨hf_inj, hf_adj⟩, hf_img⟩
        let f' : Fin 5 → Fin (7 ^ k) := fun m => ⟨(f m).val % 7 ^ k, Nat.mod_lt _ hpos⟩
        have hgf' : ∀ m, g (f' m) = f m := fun m => by
          have hmS : f m ∈ S := by rw [← hf_img]; exact Finset.mem_image_of_mem f (Finset.mem_univ m)
          have hq : (f m).val / 7 ^ k = i.val := congrArg Fin.val (Finset.mem_filter.mp (hSsub hmS)).2
          apply Fin.ext; change i.val * 7 ^ k + (f m).val % 7 ^ k = (f m).val
          rw [← hq, mul_comm]; exact Nat.div_add_mod (f m).val (7 ^ k)
        refine ⟨f', ⟨fun a b hab => hf_inj (by rw [← hgf' a, ← hgf' b, hab]), fun a b => ?_⟩, ?_⟩
        · rw [← hg_adj (f' a) (f' b), hgf' a, hgf' b, hf_adj a b]
        · ext r; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_preimage]
          rw [← hf_img]; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨m, rfl⟩; exact ⟨m, (hgf' m).symm⟩
          · rintro ⟨m, hm⟩; exact ⟨m, hg_inj (by rw [hgf' m, hm])⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      have hsub₁ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₁).1).1
      have hsub₂ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₂).1).1
      ext u
      constructor
      · intro hu
        have hq : u.val / 7 ^ k = i.val := congrArg Fin.val (Finset.mem_filter.mp (hsub₁ hu)).2
        have hgu : g ⟨u.val % 7 ^ k, Nat.mod_lt _ hpos⟩ = u := by
          apply Fin.ext; change i.val * 7 ^ k + u.val % 7 ^ k = u.val
          rw [← hq, mul_comm]; exact Nat.div_add_mod u.val (7 ^ k)
        have hpre : (⟨u.val % 7 ^ k, Nat.mod_lt _ hpos⟩ : Fin (7 ^ k)) ∈ S₁.preimage g (hg_inj.injOn) := by
          rw [Finset.mem_preimage, hgu]; exact hu
        rw [heq, Finset.mem_preimage, hgu] at hpre; exact hpre
      · intro hu
        have hq : u.val / 7 ^ k = i.val := congrArg Fin.val (Finset.mem_filter.mp (hsub₂ hu)).2
        have hgu : g ⟨u.val % 7 ^ k, Nat.mod_lt _ hpos⟩ = u := by
          apply Fin.ext; change i.val * 7 ^ k + u.val % 7 ^ k = u.val
          rw [← hq, mul_comm]; exact Nat.div_add_mod u.val (7 ^ k)
        have hpre : (⟨u.val % 7 ^ k, Nat.mod_lt _ hpos⟩ : Fin (7 ^ k)) ∈ S₂.preimage g (hg_inj.injOn) := by
          rw [Finset.mem_preimage, hgu]; exact hu
        rw [← heq, Finset.mem_preimage, hgu] at hpre; exact hpre
    · intro S' hS'
      rcases Finset.mem_filter.mp hS' with ⟨hS'5, hS'ind⟩
      refine ⟨S'.image g, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro u hu; rcases Finset.mem_image.mp hu with ⟨r, _, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (hg_div r)⟩
        · rw [Finset.card_image_of_injective _ hg_inj, (Finset.mem_powersetCard.mp hS'5).2]
        · rcases hS'ind with ⟨f', ⟨hf'_inj, hf'_adj⟩, hf'_img⟩
          refine ⟨g ∘ f', ⟨hg_inj.comp hf'_inj, fun a b => by simp [hg_adj, hf'_adj]⟩, ?_⟩
          rw [Finset.image_comp, hf'_img]
      · ext r; simp [hg_inj.eq_iff]
  simp only [hcard_fib, hpart_count, e5Fun, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- **Exact Closed Form**: `800 * countT11 (P7Iter k) = (7 ^ k) ^ 5 - 7 ^ k` for all `k ≥ 0`. -/
theorem countT11_P7Iter (k : ℕ) :
    800 * countT11 (P7Iter k) = (7 ^ k) ^ 5 - 7 ^ k := by
  induction k with
  | zero =>
      have h0 : countT11 (P7Iter 0) = 0 := by
        unfold countT11 Tournament.countCopy
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro S hS
        have hc := (Finset.mem_powersetCard.mp hS).2
        have hle : S.card ≤ 1 := by
          calc S.card ≤ (Finset.univ : Finset (Fin (7 ^ 0))).card := Finset.card_le_card (Finset.subset_univ S)
            _ = 1 := by simp
        omega
      simp [h0]
  | succ k ih =>
      rw [countT11_P7Iter_succ]
      have hpow : 7 ^ k ≤ (7 ^ k) ^ 5 := Nat.le_self_pow (by decide) (7 ^ k)
      have hpow1 : 7 ^ (k + 1) ≤ (7 ^ (k + 1)) ^ 5 := Nat.le_self_pow (by decide) (7 ^ (k + 1))
      zify [hpow, hpow1] at ih ⊢
      rw [pow_succ']
      ring_nf at ih ⊢
      linarith

/-- Lower bound for `maxCountT11 (7 ^ k)`. -/
theorem maxCountT11_ge_P7Iter (k : ℕ) :
    countT11 (P7Iter k) ≤ maxCountT11 (7 ^ k) := by
  unfold maxCountT11
  apply le_csSup
  · refine ⟨Nat.choose (7 ^ k) 5, ?_⟩
    rintro c ⟨T, rfl⟩
    unfold countT11 Tournament.countCopy
    calc (((Finset.univ : Finset (Fin (7 ^ k))).powersetCard 5).filter (fun S => T.Induces T11 S)).card
        ≤ ((Finset.univ : Finset (Fin (7 ^ k))).powersetCard 5).card := Finset.card_filter_le _ _
      _ = Nat.choose (7 ^ k) 5 := by rw [Finset.card_powersetCard, Finset.card_fin]
  · exact ⟨P7Iter k, rfl⟩

/-- Transitive tournament on `n` vertices (base case for `n < 7`). -/
def transTourn (n : ℕ) : Tournament n where
  adj u v := decide (u.val < v.val)
  irrefl u := by simp
  total u v h := by
    have hne : u.val ≠ v.val := fun hv => h (Fin.ext hv)
    by_cases hlt : u.val < v.val
    · simp [hlt, show ¬ (v.val < u.val) by omega]
    · simp [hlt, show v.val < u.val by omega]

/-- Part size `balSize n i` of fiber `i : Fin 7` in the balanced mod-7 partition of `Fin n`. -/
def balSize (n : ℕ) (i : Fin 7) : ℕ :=
  (n + 6 - i.val) / 7

lemma balSize_lt {n : ℕ} (hn : 7 ≤ n) (i : Fin 7) : balSize n i < n := by
  unfold balSize; omega

lemma balSize_ge_div (n : ℕ) (i : Fin 7) : n / 7 ≤ balSize n i := by
  unfold balSize; omega

lemma balSize_le_div_succ (n : ℕ) (i : Fin 7) : balSize n i ≤ n / 7 + 1 := by
  unfold balSize; omega

/-- Recursive balanced iterated `P₇` blow-up on an arbitrary number `n : ℕ` of vertices. -/
def P7Balanced (n : ℕ) : Tournament n :=
  if hn : n < 7 then
    transTourn n
  else
    { adj := fun u v =>
        if hmod : u.val % 7 = v.val % 7 then
          have _hlt : balSize n ⟨u.val % 7, Nat.mod_lt _ (by decide)⟩ < n :=
            balSize_lt (by omega) _
          (P7Balanced (balSize n ⟨u.val % 7, Nat.mod_lt _ (by decide)⟩)).adj
            ⟨u.val / 7, by unfold balSize; dsimp only; have := u.isLt; omega⟩
            ⟨v.val / 7, by unfold balSize; dsimp only; have := v.isLt; omega⟩
        else
          P7.adj ⟨u.val % 7, Nat.mod_lt _ (by decide)⟩ ⟨v.val % 7, Nat.mod_lt _ (by decide)⟩
      irrefl := fun u => by
        simp only [↓reduceDIte]
        have _hlt : balSize n ⟨u.val % 7, Nat.mod_lt _ (by decide)⟩ < n :=
          balSize_lt (by omega) _
        exact (P7Balanced _).irrefl _
      total := fun u v huv => by
        by_cases hmod : u.val % 7 = v.val % 7
        · have hmod' : v.val % 7 = u.val % 7 := hmod.symm
          rw [dif_pos hmod, dif_pos hmod']
          have _hlt : balSize n ⟨u.val % 7, Nat.mod_lt _ (by decide)⟩ < n :=
            balSize_lt (by omega) _
          have hdiv : u.val / 7 ≠ v.val / 7 := by
            intro hd; apply huv; apply Fin.ext; omega
          have hsub : (⟨v.val % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) = ⟨u.val % 7, Nat.mod_lt _ (by decide)⟩ :=
            Fin.ext hmod'
          have htot := (P7Balanced (balSize n ⟨u.val % 7, Nat.mod_lt _ (by decide)⟩)).total
            ⟨u.val / 7, by unfold balSize; dsimp only; have := u.isLt; omega⟩
            ⟨v.val / 7, by unfold balSize; dsimp only; have := v.isLt; omega⟩
            (fun h => hdiv (congrArg Fin.val h))
          have hca : ∀ (j : Fin 7) (hj : j = ⟨u.val % 7, Nat.mod_lt _ (by decide)⟩)
              (a b : Fin (balSize n j)) (ha : a.val = v.val / 7) (hb : b.val = u.val / 7),
              (P7Balanced (balSize n j)).adj a b =
              (P7Balanced (balSize n ⟨u.val % 7, Nat.mod_lt _ (by decide)⟩)).adj
                ⟨v.val / 7, by unfold balSize; dsimp only; have := v.isLt; omega⟩
                ⟨u.val / 7, by unfold balSize; dsimp only; have := u.isLt; omega⟩ := by
            rintro _ rfl a b ha hb
            congr 1
            · exact Fin.ext ha
            · exact Fin.ext hb
          rw [hca _ hsub _ _ rfl rfl]
          exact htot
        · have hmod' : v.val % 7 ≠ u.val % 7 := Ne.symm hmod
          rw [dif_neg hmod, dif_neg hmod']
          exact P7.total _ _ (fun h => hmod (congrArg Fin.val h)) }
termination_by n
decreasing_by all_goals exact balSize_lt (by omega) _

/-- **Universal Quantitative Lower Bound** (for EVERY `n : ℕ`):
`n ^ 5 ≤ 800 * countT11 (P7Balanced n) + 1000 * n ^ 4`. -/
theorem countT11_P7Balanced_lb : ∀ n : ℕ,
    n ^ 5 ≤ 800 * countT11 (P7Balanced n) + 1000 * n ^ 4 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < 7
    · have h1 : n ^ 5 ≤ 1000 * n ^ 4 := by
        calc n ^ 5 = n * n ^ 4 := by ring
          _ ≤ 1000 * n ^ 4 := Nat.mul_le_mul_right _ (by omega)
      omega
    · have hn7 : 7 ≤ n := by omega
      let part : Fin n → Fin 7 := fun u => ⟨u.val % 7, Nat.mod_lt _ (by decide)⟩
      have hclean : IsCleanP7Blowup (P7Balanced n) part := by
        intro u v huv
        have hmod : u.val % 7 ≠ v.val % 7 := fun h => huv (Fin.ext h)
        rw [P7Balanced]
        simp only [hn, ↓reduceDIte, hmod, part]
      rw [countT11_clean_blowup (P7Balanced n) part hclean]
      -- Identify fiber sizes `(partFiber part i).card = balSize n i`
      have hcard_fib : ∀ i : Fin 7, (partFiber part i).card = balSize n i := by
        intro i
        let g : Fin (balSize n i) → Fin n := fun q =>
          ⟨7 * q.val + i.val, by have := q.isLt; unfold balSize at this; omega⟩
        have hg_inj : Function.Injective g := fun a b hab => by
          have : 7 * a.val + i.val = 7 * b.val + i.val := congrArg Fin.val hab
          exact Fin.ext (by omega)
        have himg : Finset.univ.image g = partFiber part i := by
          ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, partFiber, Finset.mem_filter, part]
          constructor
          · rintro ⟨q, rfl⟩; apply Fin.ext; change (7 * q.val + i.val) % 7 = i.val; omega
          · intro hu
            have hrem : u.val % 7 = i.val := congrArg Fin.val hu
            refine ⟨⟨u.val / 7, by unfold balSize; omega⟩, Fin.ext ?_⟩
            change 7 * (u.val / 7) + i.val = u.val; omega
        rw [← himg, Finset.card_image_of_injective _ hg_inj, Finset.card_fin]
      -- Identify fiber counts `countT11In (P7Balanced n) (partFiber part i) = countT11 (P7Balanced (balSize n i))`
      have hfib_cnt : ∀ i : Fin 7, countT11In (P7Balanced n) (partFiber part i) = countT11 (P7Balanced (balSize n i)) := by
        intro i
        let g : Fin (balSize n i) → Fin n := fun q =>
          ⟨7 * q.val + i.val, by have := q.isLt; unfold balSize at this; omega⟩
        have hg_inj : Function.Injective g := fun a b hab => by
          have : 7 * a.val + i.val = 7 * b.val + i.val := congrArg Fin.val hab
          exact Fin.ext (by omega)
        have hg_mod : ∀ q : Fin (balSize n i), (g q).val % 7 = i.val := fun q => by
          change (7 * q.val + i.val) % 7 = i.val; omega
        have hg_div : ∀ q : Fin (balSize n i), (g q).val / 7 = q.val := fun q => by
          change (7 * q.val + i.val) / 7 = q.val; omega
        have hg_adj : ∀ a b : Fin (balSize n i), (P7Balanced n).adj (g a) (g b) = (P7Balanced (balSize n i)).adj a b := by
          intro a b
          rw [P7Balanced]
          simp only [hn, ↓reduceDIte]
          have hmod : (g a).val % 7 = (g b).val % 7 := by rw [hg_mod a, hg_mod b]
          rw [dif_pos hmod]
          have hfin : (⟨(g a).val % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) = i := Fin.ext (hg_mod a)
          have hca : ∀ (j : Fin 7) (hj : j = i) (u v : Fin (balSize n j))
              (hu : u.val = a.val) (hv : v.val = b.val),
              (P7Balanced (balSize n j)).adj u v = (P7Balanced (balSize n i)).adj a b := by
            rintro _ rfl u v hu hv
            rw [Fin.ext hu, Fin.ext hv]
          exact hca _ hfin _ _ (hg_div a) (hg_div b)
        unfold countT11In countT11 Tournament.countCopy
        refine Finset.card_bij (fun S _ => S.preimage g (hg_inj.injOn)) ?_ ?_ ?_
        · intro S hS
          rcases Finset.mem_filter.mp hS with ⟨hS5, hSind⟩
          rcases Finset.mem_powersetCard.mp hS5 with ⟨hSsub, hScard⟩
          have himg : (S.preimage g (hg_inj.injOn)).image g = S := by
            ext u; simp only [Finset.mem_image, Finset.mem_preimage]
            constructor
            · rintro ⟨q, hq, rfl⟩; exact hq
            · intro hu
              have hrem : u.val % 7 = i.val := congrArg Fin.val (Finset.mem_filter.mp (hSsub hu)).2
              have hgu : g ⟨u.val / 7, by unfold balSize; omega⟩ = u := by
                apply Fin.ext; change 7 * (u.val / 7) + i.val = u.val; omega
              exact ⟨⟨u.val / 7, by unfold balSize; omega⟩, by rw [hgu]; exact hu, hgu⟩
          rw [Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
          · have hc := Finset.card_image_of_injective (S.preimage g (hg_inj.injOn)) hg_inj
            rw [himg, hScard] at hc; exact hc.symm
          · rcases hSind with ⟨f, ⟨hf_inj, hf_adj⟩, hf_img⟩
            let f' : Fin 5 → Fin (balSize n i) := fun m =>
              ⟨(f m).val / 7, by
                have hmS : f m ∈ S := by rw [← hf_img]; exact Finset.mem_image_of_mem f (Finset.mem_univ m)
                have hrem : (f m).val % 7 = i.val := congrArg Fin.val (Finset.mem_filter.mp (hSsub hmS)).2
                unfold balSize; omega⟩
            have hgf' : ∀ m, g (f' m) = f m := fun m => by
              have hmS : f m ∈ S := by rw [← hf_img]; exact Finset.mem_image_of_mem f (Finset.mem_univ m)
              have hrem : (f m).val % 7 = i.val := congrArg Fin.val (Finset.mem_filter.mp (hSsub hmS)).2
              apply Fin.ext; change 7 * ((f m).val / 7) + i.val = (f m).val; omega
            refine ⟨f', ⟨fun a b hab => hf_inj (by rw [← hgf' a, ← hgf' b, hab]), fun a b => ?_⟩, ?_⟩
            · rw [← hg_adj (f' a) (f' b), hgf' a, hgf' b, hf_adj a b]
            · ext q; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_preimage]
              rw [← hf_img]; simp only [Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨m, rfl⟩; exact ⟨m, (hgf' m).symm⟩
              · rintro ⟨m, hm⟩; exact ⟨m, hg_inj (by rw [hgf' m, hm])⟩
        · intro S₁ hS₁ S₂ hS₂ heq
          have hsub₁ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₁).1).1
          have hsub₂ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₂).1).1
          ext u
          constructor
          · intro hu
            have hrem : u.val % 7 = i.val := congrArg Fin.val (Finset.mem_filter.mp (hsub₁ hu)).2
            have hgu : g ⟨u.val / 7, by unfold balSize; omega⟩ = u := by
              apply Fin.ext; change 7 * (u.val / 7) + i.val = u.val; omega
            have hpre : (⟨u.val / 7, by unfold balSize; omega⟩ : Fin (balSize n i)) ∈ S₁.preimage g (hg_inj.injOn) := by
              rw [Finset.mem_preimage, hgu]; exact hu
            rw [heq, Finset.mem_preimage, hgu] at hpre; exact hpre
          · intro hu
            have hrem : u.val % 7 = i.val := congrArg Fin.val (Finset.mem_filter.mp (hsub₂ hu)).2
            have hgu : g ⟨u.val / 7, by unfold balSize; omega⟩ = u := by
              apply Fin.ext; change 7 * (u.val / 7) + i.val = u.val; omega
            have hpre : (⟨u.val / 7, by unfold balSize; omega⟩ : Fin (balSize n i)) ∈ S₂.preimage g (hg_inj.injOn) := by
              rw [Finset.mem_preimage, hgu]; exact hu
            rw [← heq, Finset.mem_preimage, hgu] at hpre; exact hpre
        · intro S' hS'
          rcases Finset.mem_filter.mp hS' with ⟨hS'5, hS'ind⟩
          refine ⟨S'.image g, ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_powersetCard]
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · intro u hu; rcases Finset.mem_image.mp hu with ⟨q, _, rfl⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (hg_mod q)⟩
            · rw [Finset.card_image_of_injective _ hg_inj, (Finset.mem_powersetCard.mp hS'5).2]
            · rcases hS'ind with ⟨f', ⟨hf'_inj, hf'_adj⟩, hf'_img⟩
              refine ⟨g ∘ f', ⟨hg_inj.comp hf'_inj, fun a b => by simp [hg_adj, hf'_adj]⟩, ?_⟩
              rw [Finset.image_comp, hf'_img]
          · ext q; simp [hg_inj.eq_iff]
      simp_rw [hcard_fib, hfib_cnt]
      let q := n / 7
      have hq1 : 1 ≤ q := by omega
      have hnq_lo : 7 * q ≤ n := by omega
      have hnq_hi : n ≤ 7 * q + 6 := by omega
      have he5_ge : 21 * q ^ 5 ≤ e5Fun (balSize n) := by
        unfold e5Fun
        have hge : ∀ i : Fin 7, q ≤ balSize n i := fun i => balSize_ge_div n i
        have hprod : ∀ a b c d e : Fin 7, q ^ 5 ≤ balSize n a * balSize n b * balSize n c * balSize n d * balSize n e := by
          intro a b c d e
          have := hge a; have := hge b; have := hge c; have := hge d; have := hge e
          have h1 : q * q ≤ balSize n a * balSize n b := Nat.mul_le_mul (hge a) (hge b)
          have h2 : q * q * q ≤ balSize n a * balSize n b * balSize n c := Nat.mul_le_mul h1 (hge c)
          have h3 : q * q * q * q ≤ balSize n a * balSize n b * balSize n c * balSize n d := Nat.mul_le_mul h2 (hge d)
          have h4 : q * q * q * q * q ≤ balSize n a * balSize n b * balSize n c * balSize n d * balSize n e :=
            Nat.mul_le_mul h3 (hge e)
          simpa [pow_succ, pow_zero] using h4
        linarith [hprod 0 1 2 3 4, hprod 0 1 2 3 5, hprod 0 1 2 3 6, hprod 0 1 2 4 5,
                  hprod 0 1 2 4 6, hprod 0 1 2 5 6, hprod 0 1 3 4 5, hprod 0 1 3 4 6,
                  hprod 0 1 3 5 6, hprod 0 1 4 5 6, hprod 0 2 3 4 5, hprod 0 2 3 4 6,
                  hprod 0 2 3 5 6, hprod 0 2 4 5 6, hprod 0 3 4 5 6, hprod 1 2 3 4 5,
                  hprod 1 2 3 4 6, hprod 1 2 3 5 6, hprod 1 2 4 5 6, hprod 1 3 4 5 6,
                  hprod 2 3 4 5 6]
      have hih_sum : ∑ i : Fin 7, (balSize n i) ^ 5 ≤
          800 * (∑ i : Fin 7, countT11 (P7Balanced (balSize n i))) +
          1000 * (∑ i : Fin 7, (balSize n i) ^ 4) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => ih (balSize n i) (balSize_lt hn7 i)
      have hsum5_ge : 7 * q ^ 5 ≤ ∑ i : Fin 7, (balSize n i) ^ 5 := by
        calc 7 * q ^ 5 = ∑ _i : Fin 7, q ^ 5 := by simp
          _ ≤ ∑ i : Fin 7, (balSize n i) ^ 5 :=
              Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left (balSize_ge_div n i) 5
      have hsum4_le : ∑ i : Fin 7, (balSize n i) ^ 4 ≤ 7 * (q + 1) ^ 4 := by
        calc ∑ i : Fin 7, (balSize n i) ^ 4
            ≤ ∑ _i : Fin 7, (q + 1) ^ 4 :=
              Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left (balSize_le_div_succ n i) 4
          _ = 7 * (q + 1) ^ 4 := by simp
      -- Cast to `ℤ` for clean nonlinear polynomial closure!
      have hq1_z : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq1
      have hnq_lo_z : 7 * (q : ℤ) ≤ (n : ℤ) := by exact_mod_cast hnq_lo
      have hnq_hi_z : (n : ℤ) ≤ 7 * (q : ℤ) + 6 := by exact_mod_cast hnq_hi
      have hkey : (n : ℤ) ^ 5 + 7000 * ((q : ℤ) + 1) ^ 4 ≤ 16807 * (q : ℤ) ^ 5 + 1000 * (n : ℤ) ^ 4 := by
        have hn5 : (n : ℤ) ^ 5 ≤ (7 * (q : ℤ) + 6) ^ 5 := by
          exact pow_le_pow_left₀ (by linarith) hnq_hi_z 5
        have hn4 : (7 * (q : ℤ)) ^ 4 ≤ (n : ℤ) ^ 4 := by
          exact pow_le_pow_left₀ (by linarith) hnq_lo_z 4
        nlinarith [sq_nonneg ((q : ℤ) - 1), sq_nonneg (((q : ℤ) - 1) ^ 2)]
      have hkey_nat : n ^ 5 + 7000 * (q + 1) ^ 4 ≤ 16807 * q ^ 5 + 1000 * n ^ 4 := by
        exact_mod_cast hkey
      linarith

/-- Universal lower bound for `maxCountT11 n` for EVERY `n : ℕ`. -/
theorem maxCountT11_lower_bound (n : ℕ) :
    n ^ 5 ≤ 800 * maxCountT11 n + 1000 * n ^ 4 := by
  have hge : countT11 (P7Balanced n) ≤ maxCountT11 n := by
    unfold maxCountT11
    apply le_csSup
    · refine ⟨Nat.choose n 5, ?_⟩
      rintro c ⟨T, rfl⟩
      unfold countT11 Tournament.countCopy
      calc (((Finset.univ : Finset (Fin n)).powersetCard 5).filter (fun S => T.Induces T11 S)).card
          ≤ ((Finset.univ : Finset (Fin n)).powersetCard 5).card := Finset.card_filter_le _ _
        _ = Nat.choose n 5 := by rw [Finset.card_powersetCard, Finset.card_fin]
    · exact ⟨P7Balanced n, rfl⟩
  have hlb := countT11_P7Balanced_lb n
  omega

end Paley7Inducibility

end
