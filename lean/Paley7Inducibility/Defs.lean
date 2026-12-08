import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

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
    cases hji : T.adj j i <;> simp_all

/-- In a tournament, if `i ≠ j` and `adj i j = false` then `adj j i = true`. -/
lemma adj_of_ne_false {n : ℕ} (T : Tournament n) {i j : Fin n} (hij : i ≠ j)
    (h : T.adj i j = false) : T.adj j i = true := by
  have ht := T.total i j hij
  rw [h] at ht
  cases hji : T.adj j i <;> simp_all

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
  P7.induced (fun i : Fin 5 => ⟨i.val, by omega⟩) (fun i j h => by
    have : i.val = j.val := congrArg Fin.val h
    exact Fin.ext this)

/-- Number of induced copies of `T₁₁` in a tournament `T`. -/
noncomputable def countT11 {n : ℕ} (T : Tournament n) : ℕ :=
  T.countCopy T11

/-- Maximum number of induced copies of `T₁₁` over all tournaments on `n` vertices. -/
noncomputable def maxCountT11 (n : ℕ) : ℕ :=
  sSup {c : ℕ | ∃ T : Tournament n, countT11 T = c}

/-- Fast decidable check for whether a 5-tournament is isomorphic to `T₁₁`. -/
def isT11Bool (T : Tournament 5) : Bool :=
  (Finset.univ : Finset (Equiv.Perm (Fin 5))).any fun e =>
    (Finset.univ : Finset (Fin 5)).all fun i =>
      (Finset.univ : Finset (Fin 5)).all fun j =>
        T.adj i j == T11.adj (e i) (e j)

lemma isT11Bool_iff (T : Tournament 5) : isT11Bool T = true ↔ T.IsIso T11 := by
  unfold isT11Bool Tournament.IsIso
  simp only [Finset.any_eq_true, Finset.all_eq_true, Finset.mem_univ, true_and, beq_iff_eq]

/-- `T₁₁` has trivial automorphism group (`|Aut(T₁₁)| = 1`). -/
theorem aut_T11_trivial :
    ∀ e : Equiv.Perm (Fin 5), (∀ i j : Fin 5, T11.adj i j = T11.adj (e i) (e j)) →
      e = Equiv.refl (Fin 5) := by
  decide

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

/-- `T₁₁` is prime (has no non-trivial modules of size 2, 3, or 4). -/
theorem T11_prime :
    ∀ M : Finset (Fin 5), IsModule T11 M → M.card = 0 ∨ M.card = 1 ∨ M.card = 5 := by
  decide

/-- `T₁₁` is strongly connected (every vertex reaches every other vertex in at most 4 steps). -/
def reachesIn (T : Tournament 5) : ℕ → Fin 5 → Fin 5 → Bool
  | 0, u, v => u == v
  | k + 1, u, v =>
      reachesIn T k u v ||
      (Finset.univ : Finset (Fin 5)).any fun w => T.adj u w && reachesIn T k w v

theorem T11_strongly_connected :
    ∀ u v : Fin 5, reachesIn T11 4 u v = true := by
  decide

/-- For any two distinct vertices `u ≠ v` in `P₇`, there is an explicit embedding of `T₁₁`
onto `Fin 7 \ {u, v}` (using the 21-element automorphism group of `P₇`!).
Note: for any `{u, v} ⊂ Fin 7`, `P₇` is edge-transitive, so there exists `a ∈ {1, 2, 4}` and
`b ∈ Fin 7` mapping `{5, 6}` to `{u, v}`! -/
def p7AutEmb (a b : Fin 7) (i : Fin 5) : Fin 7 :=
  ⟨(a.val * i.val + b.val) % 7, Nat.mod_lt _ (by decide)⟩

lemma p7Aut_exists_for_pair :
    ∀ u v : Fin 7, u ≠ v →
      ∃ a : Fin 3, ∃ b : Fin 7,
        let mult : Fin 7 := match a with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 4
        let e := p7AutEmb mult b
        (∀ i j : Fin 5, i ≠ j → e i ≠ e j) ∧
        (∀ i : Fin 5, e i ≠ u ∧ e i ≠ v) ∧
        (∀ i j : Fin 5, T11.adj i j = P7.adj (e i) (e j)) := by
  decide

/-- Every 5-element subset of `P₇` induces `T₁₁`. -/
theorem P7_subset5_induces_T11 (S : Finset (Fin 7)) (hcard : S.card = 5) :
    P7.Induces T11 S := by
  have hcompl_card : (Finset.univ \ S).card = 2 := by
    rw [Finset.card_sdiff (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hcard]
  rcases Finset.card_eq_two.mp hcompl_card with ⟨u, v, huv, hcompl⟩
  rcases p7Aut_exists_for_pair u v huv with ⟨a, b, hinj', hdisj, hadj⟩
  let mult : Fin 7 := match a with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 4
  let e := p7AutEmb mult b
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
