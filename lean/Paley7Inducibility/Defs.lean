module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Core Definitions: Tournaments, Paley(7), and `T₁₁`

This file defines finite tournaments, the 7-vertex Paley tournament `P7`,
the 5-vertex strongly connected prime tournament `T11`, induced sub-tournaments,
isomorphism, `T11`-counts, and proves by pure kernel reduction (`decide`) that:
- `|Aut(T11)| = 1` (`aut_T11_trivial`)
- `T11` is prime / module-free (`T11_prime`)
- `T11` is strongly connected (`T11_strongly_connected`)
- Every 5-subset of `P7` induces `T11`, so `countT11 P7 = 21` (`countT11_P7`).
-/

namespace Paley7Inducibility

/-- A tournament on `n` vertices represented by a decidable Boolean adjacency relation. -/
structure Tournament (n : ℕ) where
  adj : Fin n → Fin n → Bool
  irrefl : ∀ i : Fin n, adj i i = false
  total : ∀ i j : Fin n, i ≠ j → adj i j = !(adj j i)
deriving DecidableEq

namespace Tournament

/-- In a tournament, `adj i j = true` implies `adj j i = false`. -/
lemma adj_antisymm {n : ℕ} (T : Tournament n) {i j : Fin n} (h : T.adj i j = true) :
    T.adj j i = false := by
  by_cases hij : i = j
  · subst hij; rw [T.irrefl] at h; cases h
  · have ht := T.total i j hij
    rw [h] at ht
    cases hji : T.adj j i
    · rfl
    · rw [hji] at ht; cases ht

/-- In a tournament, if `i ≠ j` and `adj i j = false` then `adj j i = true`. -/
lemma adj_of_ne_false {n : ℕ} (T : Tournament n) {i j : Fin n} (hij : i ≠ j)
    (h : T.adj i j = false) : T.adj j i = true := by
  have ht := T.total i j hij
  rw [h] at ht
  cases hji : T.adj j i
  · rw [hji] at ht; cases ht
  · rfl

/-- Construct a tournament on `n` vertices from a bitmask encoding upper-triangular pairs `i < j`. -/
def pairBitIndex (n i j : ℕ) : ℕ :=
  i * n - i * (i + 1) / 2 + (j - i - 1)

def ofBitmask (n : ℕ) (mask : ℕ) : Tournament n where
  adj i j :=
    if i.val < j.val then mask.testBit (pairBitIndex n i.val j.val)
    else if j.val < i.val then !(mask.testBit (pairBitIndex n j.val i.val))
    else false
  irrefl i := by simp
  total i j hij := by
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hnot : ¬ (j.val < i.val) := not_lt.mpr (le_of_lt hlt)
      simp [hlt, hnot]
    · have hnot : ¬ (i.val < j.val) := not_lt.mpr (le_of_lt hgt)
      simp [hgt, hnot]

/-- Induced sub-tournament along an injective embedding `f : Fin k → Fin n`. -/
def induced {n k : ℕ} (T : Tournament n) (f : Fin k → Fin n) (hf : Function.Injective f) :
    Tournament k where
  adj i j := T.adj (f i) (f j)
  irrefl i := T.irrefl (f i)
  total i j hij := T.total (f i) (f j) (fun h => hij (hf h))

/-- Tournament isomorphism. -/
def IsIso {n : ℕ} (T₁ T₂ : Tournament n) : Prop :=
  ∃ e : Fin n ≃ Fin n, ∀ i j : Fin n, T₁.adj i j = T₂.adj (e i) (e j)

lemma IsIso.refl {n : ℕ} (T : Tournament n) : IsIso T T :=
  ⟨Equiv.refl _, fun _ _ => rfl⟩

lemma IsIso.symm {n : ℕ} {T₁ T₂ : Tournament n} (h : IsIso T₁ T₂) : IsIso T₂ T₁ := by
  rcases h with ⟨e, he⟩
  refine ⟨e.symm, fun i j => ?_⟩
  have := he (e.symm i) (e.symm j)
  simpa using this.symm

lemma IsIso.trans {n : ℕ} {T₁ T₂ T₃ : Tournament n} (h₁ : IsIso T₁ T₂) (h₂ : IsIso T₂ T₃) :
    IsIso T₁ T₃ := by
  rcases h₁ with ⟨e₁, he₁⟩
  rcases h₂ with ⟨e₂, he₂⟩
  refine ⟨e₁.trans e₂, fun i j => ?_⟩
  rw [he₁ i j, he₂ (e₁ i) (e₁ j)]
  rfl

/-- An ordered embedding of `H` into `T` as an induced sub-tournament. -/
def IsEmb {k n : ℕ} (H : Tournament k) (T : Tournament n) (f : Fin k → Fin n) : Prop :=
  Function.Injective f ∧ ∀ i j : Fin k, H.adj i j = T.adj (f i) (f j)

/-- A `k`-element subset `S ⊆ Fin n` induces a copy of `H` in `T`. -/
def Induces {k n : ℕ} (T : Tournament n) (H : Tournament k) (S : Finset (Fin n)) : Prop :=
  ∃ f : Fin k → Fin n, IsEmb H T f ∧ Finset.image f Finset.univ = S

noncomputable instance instDecidableInduces {k n : ℕ} (T : Tournament n) (H : Tournament k)
    (S : Finset (Fin n)) : Decidable (T.Induces H S) :=
  Classical.propDecidable _

/-- The number of `k`-subsets of `T` inducing `H`. -/
noncomputable def countCopy {k n : ℕ} (H : Tournament k) (T : Tournament n) : ℕ :=
  ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => T.Induces H S) |>.card

end Tournament

/-- Quadratic residue predicate mod 7: `d ∈ {1, 2, 4}`. -/
def isQR7 (i j : Fin 7) : Bool :=
  let d := (j.val + 7 - i.val) % 7
  d == 1 || d == 2 || d == 4

/-- The 7-vertex Paley tournament `P₇ = QR₇`. -/
def P7 : Tournament 7 where
  adj := isQR7
  irrefl := by decide
  total := by decide

/-- The 5-vertex strongly connected prime tournament `T₁₁`, obtained by restricting `P₇` to `{0,1,2,3,4}`. -/
def T11 : Tournament 5 :=
  P7.induced (fun i : Fin 5 => ⟨i.val, by omega⟩) (fun i j h => Fin.ext (by simpa using congrArg Fin.val h))

/-- Number of induced copies of `T₁₁` in a tournament `T`. -/
noncomputable def countT11 {n : ℕ} (T : Tournament n) : ℕ :=
  Tournament.countCopy T11 T

/-- Maximum number of induced copies of `T₁₁` over all tournaments on `n` vertices. -/
noncomputable def maxCountT11 (n : ℕ) : ℕ :=
  sSup {c : ℕ | ∃ T : Tournament n, countT11 T = c}

private def vec5 (p0 p1 p2 p3 p4 : Fin 5) : Fin 5 → Fin 5
  | ⟨0, _⟩ => p0 | ⟨1, _⟩ => p1 | ⟨2, _⟩ => p2 | ⟨3, _⟩ => p3 | ⟨4, _⟩ => p4

private def checkAutT11Trivial : Bool :=
  (List.finRange 5).all fun p0 =>
    (List.finRange 5).all fun p1 =>
      (List.finRange 5).all fun p2 =>
        (List.finRange 5).all fun p3 =>
          (List.finRange 5).all fun p4 =>
            let f := vec5 p0 p1 p2 p3 p4
            let inj := (List.finRange 5).all fun i => (List.finRange 5).all fun j =>
              (i == j) || (f i != f j)
            let hom := (List.finRange 5).all fun i => (List.finRange 5).all fun j =>
              T11.adj i j == T11.adj (f i) (f j)
            !(inj && hom) || (p0 == 0 && p1 == 1 && p2 == 2 && p3 == 3 && p4 == 4)

private lemma checkAutT11Trivial_ok : checkAutT11Trivial = true := by decide

/-- `T₁₁` has trivial automorphism group (`|Aut(T₁₁)| = 1`). -/
theorem aut_T11_trivial :
    ∀ e : Equiv.Perm (Fin 5), (∀ i j : Fin 5, T11.adj i j = T11.adj (e i) (e j)) →
      e = Equiv.refl (Fin 5) := by
  intro e he
  have hchk := checkAutT11Trivial_ok
  unfold checkAutT11Trivial at hchk
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at hchk
  have hspec := hchk (e 0) (e 1) (e 2) (e 3) (e 4)
  have hvec : ∀ i : Fin 5, vec5 (e 0) (e 1) (e 2) (e 3) (e 4) i = e i := by
    intro i; fin_cases i <;> rfl
  have hinj : ((List.finRange 5).all fun i => (List.finRange 5).all fun j =>
      (i == j) || (vec5 (e 0) (e 1) (e 2) (e 3) (e 4) i != vec5 (e 0) (e 1) (e 2) (e 3) (e 4) j)) = true := by
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
    intro i j
    by_cases hij : i = j
    · exact Or.inl hij
    · exact Or.inr (by rw [hvec i, hvec j]; exact fun h => hij (e.injective h))
  have hhom : ((List.finRange 5).all fun i => (List.finRange 5).all fun j =>
      T11.adj i j == T11.adj (vec5 (e 0) (e 1) (e 2) (e 3) (e 4) i) (vec5 (e 0) (e 1) (e 2) (e 3) (e 4) j)) = true := by
    simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
    intro i j; rw [hvec i, hvec j]; exact he i j
  rw [hinj, hhom] at hspec
  simp only [Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hspec
  rcases hspec with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
  ext i
  fin_cases i <;> simp [h0, h1, h2, h3, h4]

/-- Every embedding of `T₁₁` onto a given 5-subset `S` is unique. -/
lemma emb_T11_unique {n : ℕ} (T : Tournament n) {f g : Fin 5 → Fin n}
    (hf : Tournament.IsEmb T11 T f) (hg : Tournament.IsEmb T11 T g)
    (himg : Finset.image f Finset.univ = Finset.image g Finset.univ) : f = g := by
  have hmem : ∀ i : Fin 5, ∃ j : Fin 5, g j = f i := by
    intro i
    have hi : f i ∈ Finset.image g Finset.univ := by
      rw [← himg]; exact Finset.mem_image_of_mem f (Finset.mem_univ i)
    rcases Finset.mem_image.mp hi with ⟨j, _, hj⟩
    exact ⟨j, hj⟩
  choose e he using hmem
  have he_inj : Function.Injective e := by
    intro a b hab
    have h1 : f a = f b := by rw [← he a, ← he b, hab]
    exact hf.1 h1
  have he_bij : Function.Bijective e := Finite.injective_iff_bijective.mp he_inj
  let perm : Equiv.Perm (Fin 5) := Equiv.ofBijective e he_bij
  have hperm_aut : ∀ i j : Fin 5, T11.adj i j = T11.adj (perm i) (perm j) := by
    intro i j
    rw [hf.2 i j, hg.2 (perm i) (perm j)]
    show T.adj (f i) (f j) = T.adj (g (e i)) (g (e j))
    rw [he i, he j]
  have hrefl := aut_T11_trivial perm hperm_aut
  funext i
  have hpi : e i = i := by
    change perm i = Equiv.refl (Fin 5) i
    rw [hrefl]
  rw [← he i, hpi]

/-- A subset `M` of a tournament is a module if every external vertex sees `M` uniformly. -/
def IsModule {n : ℕ} (T : Tournament n) (M : Finset (Fin n)) : Prop :=
  ∀ v : Fin n, v ∉ M → ∀ u₁ ∈ M, ∀ u₂ ∈ M, T.adj v u₁ = T.adj v u₂

private def isModuleMask (m : Fin 32) : Bool :=
  let inM (i : Fin 5) : Bool := ((m.val >>> i.val) &&& 1) != 0
  (List.finRange 5).all fun v =>
    if inM v then true
    else (List.finRange 5).all fun u1 =>
      if !inM u1 then true
      else (List.finRange 5).all fun u2 =>
        if !inM u2 then true
        else T11.adj v u1 == T11.adj v u2

private def popcount5 (m : Fin 32) : Nat :=
  ((m.val &&& 1) + ((m.val >>> 1) &&& 1) + ((m.val >>> 2) &&& 1) +
   ((m.val >>> 3) &&& 1) + ((m.val >>> 4) &&& 1))

private lemma T11_prime_mask :
    ∀ m : Fin 32, isModuleMask m = true →
      popcount5 m = 0 ∨ popcount5 m = 1 ∨ popcount5 m = 5 := by
  decide

/-- `T₁₁` is prime (has no non-trivial modules of size 2, 3, or 4). -/
theorem T11_prime :
    ∀ M : Finset (Fin 5), IsModule T11 M → M.card = 0 ∨ M.card = 1 ∨ M.card = 5 := by
  intro M hM
  let b (i : Fin 5) : Nat := if i ∈ M then 1 else 0
  let mv : Nat := b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3 + 16 * b 4
  have hlt : mv < 32 := by
    have h0 : b 0 ≤ 1 := by dsimp [b]; split_ifs <;> omega
    have h1 : b 1 ≤ 1 := by dsimp [b]; split_ifs <;> omega
    have h2 : b 2 ≤ 1 := by dsimp [b]; split_ifs <;> omega
    have h3 : b 3 ≤ 1 := by dsimp [b]; split_ifs <;> omega
    have h4 : b 4 ≤ 1 := by dsimp [b]; split_ifs <;> omega
    omega
  let m : Fin 32 := ⟨mv, hlt⟩
  have hbit : ∀ i : Fin 5, (((m.val >>> i.val) &&& 1) != 0) = decide (i ∈ M) := by
    intro i; dsimp only [m, mv, b]
    fin_cases i <;>
      by_cases c0 : (0 : Fin 5) ∈ M <;> by_cases c1 : (1 : Fin 5) ∈ M <;>
      by_cases c2 : (2 : Fin 5) ∈ M <;> by_cases c3 : (3 : Fin 5) ∈ M <;>
      by_cases c4 : (4 : Fin 5) ∈ M <;> simp [c0, c1, c2, c3, c4]
  have hcard : popcount5 m = M.card := by
    have hsum : M.card = ∑ i : Fin 5, b i := by
      dsimp [b]
      rw [← Finset.sum_filter]
      simp [Finset.filter_mem_eq_inter]
    rw [hsum, Fin.sum_univ_five]
    dsimp only [popcount5, m, mv, b]
    by_cases c0 : (0 : Fin 5) ∈ M <;> by_cases c1 : (1 : Fin 5) ∈ M <;>
    by_cases c2 : (2 : Fin 5) ∈ M <;> by_cases c3 : (3 : Fin 5) ∈ M <;>
    by_cases c4 : (4 : Fin 5) ∈ M <;> simp [c0, c1, c2, c3, c4]
  have hmod : isModuleMask m = true := by
    unfold isModuleMask
    simp only [List.all_eq_true, List.mem_finRange, true_implies]
    intro v
    simp only [hbit v]
    by_cases hv : v ∈ M
    · simp [hv]
    · simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.all_eq_true, List.mem_finRange, true_implies]
      intro u1; simp only [hbit u1]
      by_cases hu1 : u1 ∈ M
      · simp only [hu1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.all_eq_true, List.mem_finRange, true_implies]
        intro u2; simp only [hbit u2]
        by_cases hu2 : u2 ∈ M
        · simp only [hu2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
          exact hM v hv u1 hu1 u2 hu2
        · simp [hu2]
      · simp [hu1]
  rw [← hcard]
  exact T11_prime_mask m hmod

/-- `T₁₁` is strongly connected (every vertex reaches every other vertex in at most 4 steps). -/
def reachesIn (T : Tournament 5) : ℕ → Fin 5 → Fin 5 → Bool
  | 0, u, v => u == v
  | k + 1, u, v =>
      reachesIn T k u v ||
      (List.finRange 5).any fun w => T.adj u w && reachesIn T k w v

theorem T11_strongly_connected :
    ∀ u v : Fin 5, reachesIn T11 4 u v = true := by
  decide

/-- Multiplier `{1, 2, 4}` for `Aut(P₇)`. -/
def p7Mult : Fin 3 → Fin 7
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 4

/-- For any two distinct vertices `u ≠ v` in `P₇`, there is an explicit embedding of `T₁₁`
onto `Fin 7 \ {u, v}` (using the 21-element automorphism group of `P₇`!). -/
def p7AutEmb (a b : Fin 7) (i : Fin 5) : Fin 7 :=
  ⟨(a.val * i.val + b.val) % 7, Nat.mod_lt _ (by decide)⟩

lemma p7Aut_exists_for_pair :
    ∀ u v : Fin 7, u ≠ v →
      ∃ a : Fin 3, ∃ b : Fin 7,
        let e := p7AutEmb (p7Mult a) b
        (∀ i j : Fin 5, i ≠ j → e i ≠ e j) ∧
        (∀ i : Fin 5, e i ≠ u ∧ e i ≠ v) ∧
        (∀ i j : Fin 5, T11.adj i j = P7.adj (e i) (e j)) := by
  decide

/-- Every 5-element subset of `P₇` induces `T₁₁`. -/
theorem P7_subset5_induces_T11 (S : Finset (Fin 7)) (hcard : S.card = 5) :
    P7.Induces T11 S := by
  have hcompl_card : (Finset.univ \ S).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hcard]
  rcases Finset.card_eq_two.mp hcompl_card with ⟨u, v, huv, hcompl⟩
  rcases p7Aut_exists_for_pair u v huv with ⟨a, b, hinj', hdisj, hadj⟩
  let e := p7AutEmb (p7Mult a) b
  have hinj : Function.Injective e := fun i j hij => by
    by_contra hne
    exact hinj' i j hne hij
  refine ⟨e, ⟨hinj, hadj⟩, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    by_contra hxS
    have hx_compl : e i ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxS⟩
    rw [hcompl, Finset.mem_insert, Finset.mem_singleton] at hx_compl
    rcases hx_compl with h1 | h2
    · exact (hdisj i).1 h1
    · exact (hdisj i).2 h2
  · rw [hcard, Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- `P₇` contains all `C(7, 5) = 21` induced copies of `T₁₁`. -/
theorem countT11_P7 : countT11 P7 = 21 := by
  unfold countT11 Tournament.countCopy
  have hall : ∀ S ∈ ((Finset.univ : Finset (Fin 7)).powersetCard 5), P7.Induces T11 S := by
    intro S hS
    exact P7_subset5_induces_T11 S (Finset.mem_powersetCard.mp hS).2
  rw [Finset.filter_true_of_mem hall, Finset.card_powersetCard, Finset.card_fin]
  decide

end Paley7Inducibility

end
