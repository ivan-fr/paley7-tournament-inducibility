module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

import Paley7Inducibility

/-!
# Palomar Registry Solution: Exact Inducibility of `T₁₁` (`I(T₁₁) = 3 / 20`)

Repeats the verbatim `Paley7Inducibility.Spec` definitions from `Challenge.lean`
and proves all 7 headline theorems by delegating to `Paley7Inducibility`.
-/

namespace Paley7Inducibility.Spec

@[expose] public section

open Filter Topology

/-- A finite tournament on `n` vertices represented by a decidable Boolean adjacency relation. -/
structure Tournament (n : ℕ) where
  adj : Fin n → Fin n → Bool
  irrefl : ∀ i : Fin n, adj i i = false
  total : ∀ i j : Fin n, i ≠ j → adj i j = !(adj j i)
deriving DecidableEq

namespace Tournament

/-- Induced sub-tournament along an injective embedding `f : Fin k → Fin n`. -/
def induced {n k : ℕ} (T : Tournament n) (f : Fin k → Fin n) (hf : Function.Injective f) :
    Tournament k where
  adj i j := T.adj (f i) (f j)
  irrefl i := T.irrefl (f i)
  total i j hij := T.total (f i) (f j) (fun h => hij (hf h))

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
  P7.induced
    (fun i : Fin 5 => ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_of_lt (Nat.lt_succ_self 5))⟩)
    (fun _ _ h => Fin.ext (Fin.mk.inj h))

/-- Number of induced copies of `T₁₁` in a tournament `T`. -/
noncomputable def countT11 {n : ℕ} (T : Tournament n) : ℕ :=
  Tournament.countCopy T11 T

/-- Maximum number of induced copies of `T₁₁` over all tournaments on `n` vertices. -/
noncomputable def maxCountT11 (n : ℕ) : ℕ :=
  sSup {c : ℕ | ∃ T : Tournament n, countT11 T = c}

/-- A subset `M` of a tournament is a module if every external vertex sees `M` uniformly. -/
def IsModule {n : ℕ} (T : Tournament n) (M : Finset (Fin n)) : Prop :=
  ∀ v : Fin n, v ∉ M → ∀ u₁ ∈ M, ∀ u₂ ∈ M, T.adj v u₁ = T.adj v u₂

/-! ### Private Equivalence Bridge between `Paley7Inducibility.Spec` and `Paley7Inducibility` -/

private def toOrig {n : ℕ} (T : Tournament n) : Paley7Inducibility.Tournament n where
  adj := T.adj
  irrefl := T.irrefl
  total := T.total

private def ofOrig {n : ℕ} (T : Paley7Inducibility.Tournament n) : Tournament n where
  adj := T.adj
  irrefl := T.irrefl
  total := T.total

private lemma countT11_eq_orig {n : ℕ} (T : Tournament n) :
    countT11 T = Paley7Inducibility.countT11 (toOrig T) := by
  unfold countT11 Paley7Inducibility.countT11 Tournament.countCopy Paley7Inducibility.Tournament.countCopy
  congr 1
  ext S
  simp only [Finset.mem_filter]
  exact and_congr_right fun _ => Iff.rfl

private lemma maxCountT11_eq_orig (n : ℕ) :
    maxCountT11 n = Paley7Inducibility.maxCountT11 n := by
  unfold maxCountT11 Paley7Inducibility.maxCountT11
  congr 1
  ext c
  constructor
  · rintro ⟨T, rfl⟩
    exact ⟨toOrig T, (countT11_eq_orig T).symm⟩
  · rintro ⟨T, rfl⟩
    exact ⟨ofOrig T, countT11_eq_orig (ofOrig T)⟩

/-! ### Proofs of All 7 Headline Theorems -/

/-- Exact inducibility of the 5-vertex Paley subtournament `T₁₁`. -/
theorem paley7_inducibility_exact :
    Tendsto (fun n : ℕ => (maxCountT11 n : ℝ) / (Nat.choose n 5 : ℝ)) atTop (nhds (3 / 20 : ℝ)) := by
  simpa only [maxCountT11_eq_orig] using Paley7Inducibility.paley7_inducibility_exact

/-- Quantitative finite-order upper bound for every tournament `T` on `n` vertices. -/
theorem finite_upper_bound : ∀ (n : ℕ) (T : Tournament n),
    800 * countT11 T ≤ n ^ 5 + 7 * 10 ^ 15 * n ^ 4 := by
  intro n T
  rw [countT11_eq_orig T]
  exact Paley7Inducibility.finite_upper_bound n (toOrig T)

/-- Universal upper bound for `maxCountT11 n` for every `n : ℕ`. -/
theorem maxCountT11_upper_bound (n : ℕ) :
    800 * maxCountT11 n ≤ n ^ 5 + 7 * 10 ^ 15 * n ^ 4 := by
  rw [maxCountT11_eq_orig n]
  exact Paley7Inducibility.maxCountT11_upper_bound n

/-- Universal lower bound for `maxCountT11 n` for every `n : ℕ`. -/
theorem maxCountT11_lower_bound (n : ℕ) :
    n ^ 5 ≤ 800 * maxCountT11 n + 1000 * n ^ 4 := by
  rw [maxCountT11_eq_orig n]
  exact Paley7Inducibility.maxCountT11_lower_bound n

/-- `P₇` contains all `C(7, 5) = 21` induced copies of `T₁₁`. -/
theorem countT11_P7 : countT11 P7 = 21 := by
  rw [countT11_eq_orig P7]
  exact Paley7Inducibility.countT11_P7

/-- `T₁₁` has trivial automorphism group (`|Aut(T₁₁)| = 1`). -/
theorem aut_T11_trivial :
    ∀ e : Equiv.Perm (Fin 5), (∀ i j : Fin 5, T11.adj i j = T11.adj (e i) (e j)) →
      e = Equiv.refl (Fin 5) :=
  Paley7Inducibility.aut_T11_trivial

/-- `T₁₁` is prime (has no non-trivial modules of size 2, 3, or 4). -/
theorem T11_prime :
    ∀ M : Finset (Fin 5), IsModule T11 M → M.card = 0 ∨ M.card = 1 ∨ M.card = 5 :=
  Paley7Inducibility.T11_prime

end

end Paley7Inducibility.Spec
