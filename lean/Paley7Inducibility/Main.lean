module

public import Paley7Inducibility.Defs
public import Paley7Inducibility.SimplexIneq
public import Paley7Inducibility.LowerBound
public import Paley7Inducibility.Cleaning
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Tactic

@[expose] public section

/-!
# Definitive Closure of the Last Open 5-Vertex Strongly Connected Tournament Inducibility Conjecture

Proves unconditionally (pure kernel, strictly `[propext, Classical.choice, Quot.sound]`):

1. `finite_upper_bound`: For EVERY `n : ℕ` and EVERY tournament `T : Tournament n`:
     `800 * countT11 T ≤ n ^ 5 + 7 * N0_flag * n ^ 4`
   where `N0_flag = 10^15`.
2. `maxCountT11_upper_bound`: For EVERY `n : ℕ`:
     `800 * maxCountT11 n ≤ n ^ 5 + 7 * N0_flag * n ^ 4`.
3. `paley7_inducibility_exact`:
     `Tendsto (fun n => (maxCountT11 n : ℝ) / (Nat.choose n 5 : ℝ)) atTop (nhds (3 / 20))`,
   establishing `I(T₁₁) = 3 / 20` (Coregliano, Parente, and Sato, *Electron. J. Combin.*
   26(1) P1.44, 2019; `arXiv:1505.05200`).
-/

namespace Paley7Inducibility

open FlagCert Bernstein Filter Topology

private lemma countT11_le_choose5 {n : ℕ} (T : Tournament n) :
    countT11 T ≤ Nat.choose n 5 := by
  unfold countT11 Tournament.countCopy
  calc (((Finset.univ : Finset (Fin n)).powersetCard 5).filter (fun S => T.Induces T11 S)).card
      ≤ ((Finset.univ : Finset (Fin n)).powersetCard 5).card := Finset.card_filter_le _ _
    _ = Nat.choose n 5 := by rw [Finset.card_powersetCard, Finset.card_fin]

private lemma exists_extremal_tournament (n : ℕ) :
    ∃ T : Tournament n, countT11 T = maxCountT11 n ∧ ∀ T' : Tournament n, countT11 T' ≤ countT11 T := by
  let S : Set ℕ := { c | ∃ T : Tournament n, countT11 T = c }
  have hne : S.Nonempty := ⟨countT11 (P7Balanced n), P7Balanced n, rfl⟩
  have hbdd : BddAbove S := ⟨Nat.choose n 5, fun c ⟨T, hT⟩ => hT ▸ countT11_le_choose5 T⟩
  have hmem : sSup S ∈ S := Nat.sSup_mem hne hbdd
  rcases hmem with ⟨T, hT⟩
  refine ⟨T, hT, fun T' => ?_⟩
  rw [hT]
  exact le_csSup hbdd ⟨T', rfl⟩

private lemma sum_pow4_le_pow4_sum (a : Fin 7 → ℕ) :
    ∑ i : Fin 7, a i ^ 4 ≤ (∑ i : Fin 7, a i) ^ 4 := by
  have h1 : ∀ i : Fin 7, a i ^ 4 ≤ a i * (∑ j : Fin 7, a j) ^ 3 := fun i => by
    have hle : a i ≤ ∑ j : Fin 7, a j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hpow : a i ^ 3 ≤ (∑ j : Fin 7, a j) ^ 3 := Nat.pow_le_pow_left hle 3
    calc a i ^ 4 = a i * a i ^ 3 := by ring
      _ ≤ a i * (∑ j : Fin 7, a j) ^ 3 := Nat.mul_le_mul_left _ hpow
  calc ∑ i : Fin 7, a i ^ 4
      ≤ ∑ i : Fin 7, a i * (∑ j : Fin 7, a j) ^ 3 := Finset.sum_le_sum fun i _ => h1 i
    _ = (∑ i : Fin 7, a i) * (∑ j : Fin 7, a j) ^ 3 := by rw [← Finset.sum_mul]
    _ = (∑ i : Fin 7, a i) ^ 4 := by ring

/-- **Main Quantitative Finite-Order Upper Bound**:
For EVERY `n : ℕ` and EVERY tournament `T : Tournament n`:
  `800 * countT11 T ≤ n ^ 5 + 7 * N0_flag * n ^ 4`. -/
theorem finite_upper_bound : ∀ (n : ℕ) (T : Tournament n),
    800 * countT11 T ≤ n ^ 5 + 7 * FlagCert.N0_flag * n ^ 4 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < FlagCert.N0_flag
    · intro T
      have h1 : 120 * countT11 T ≤ n ^ 5 := by
        have hch := countT11_le_choose5 T
        have hdesc := Nat.descFactorial_eq_factorial_mul_choose n 5
        have hle := Nat.descFactorial_le_pow n 5
        have hfac : Nat.factorial 5 = 120 := by decide
        rw [hfac] at hdesc
        nlinarith
      have h2 : 800 * countT11 T ≤ 7 * n ^ 5 := by omega
      have h3 : n ^ 5 ≤ FlagCert.N0_flag * n ^ 4 := by
        calc n ^ 5 = n * n ^ 4 := by ring
          _ ≤ FlagCert.N0_flag * n ^ 4 := Nat.mul_le_mul_right _ (le_of_lt hn)
      nlinarith
    · have hn_ge : FlagCert.N0_flag ≤ n := le_of_not_gt hn
      cases n with
      | zero => unfold N0_flag at hn_ge; omega
      | succ m =>
      intro T
      by_contra hbad
      push_neg at hbad
      -- Pick a global maximizer `Tmax` on `Fin (m + 1)`
      rcases exists_extremal_tournament (m + 1) with ⟨Tmax, _, hmax⟩
      have hgt : (m + 1) ^ 5 + 7 * FlagCert.N0_flag * (m + 1) ^ 4 < 800 * countT11 Tmax := by
        have := hmax T; omega
      -- Every vertex of `Tmax` satisfies `5 * (m+1)^4 < 800 * degT11 Tmax v` via `ih m`!
      have hdeg : ∀ v : Fin (m + 1), 5 * (m + 1) ^ 4 < 800 * Bernstein.degT11 Tmax v := by
        intro v
        have hdel := countT11_eq_delete_add_deg Tmax v
        have hih := ih m (Nat.lt_succ_self m) (deleteVert Tmax v)
        have hm_ge : 10 ≤ m := by unfold N0_flag at hn_ge; omega
        have hC_ge : 100 ≤ 7 * FlagCert.N0_flag := by unfold N0_flag; norm_num
        -- `(m+1)^5 + C*(m+1)^4 - (m^5 + C*m^4) > 5*(m+1)^4`!
        have hstep : m ^ 5 + 7 * FlagCert.N0_flag * m ^ 4 + 5 * (m + 1) ^ 4 ≤
            (m + 1) ^ 5 + 7 * FlagCert.N0_flag * (m + 1) ^ 4 := by
          have hZ : ((m : ℤ) ^ 5 + (7 * (FlagCert.N0_flag : ℤ)) * (m : ℤ) ^ 4 + 5 * ((m : ℤ) + 1) ^ 4) ≤
              ((m : ℤ) + 1) ^ 5 + (7 * (FlagCert.N0_flag : ℤ)) * ((m : ℤ) + 1) ^ 4 := by
            have hmZ : (10 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm_ge
            have hCZ : (100 : ℤ) ≤ 7 * (FlagCert.N0_flag : ℤ) := by exact_mod_cast hC_ge
            have hdiff : ((m : ℤ) + 1) ^ 5 + (7 * (FlagCert.N0_flag : ℤ)) * ((m : ℤ) + 1) ^ 4 -
                ((m : ℤ) ^ 5 + (7 * (FlagCert.N0_flag : ℤ)) * (m : ℤ) ^ 4 + 5 * ((m : ℤ) + 1) ^ 4) =
                (4 * (7 * (FlagCert.N0_flag : ℤ)) - 10) * (m : ℤ) ^ 3 +
                (6 * (7 * (FlagCert.N0_flag : ℤ)) - 20) * (m : ℤ) ^ 2 +
                (4 * (7 * (FlagCert.N0_flag : ℤ)) - 15) * (m : ℤ) +
                ((7 * (FlagCert.N0_flag : ℤ)) - 4) := by ring
            nlinarith [pow_nonneg (by linarith : (0 : ℤ) ≤ (m : ℤ)) 2,
                       pow_nonneg (by linarith : (0 : ℤ) ≤ (m : ℤ)) 3]
          exact_mod_cast hZ
        omega
      -- By `extremal_is_clean_P7_blowup`, `Tmax` is a clean `P₇` blow-up with all 7 parts `< m + 1`!
      rcases extremal_is_clean_P7_blowup hn_ge Tmax hmax hgt hdeg with ⟨part, hclean, hlt_n⟩
      have hblow := countT11_clean_blowup Tmax part hclean
      let a : Fin 7 → ℕ := fun i => (partFiber part i).card
      have hsum_a : ∑ i : Fin 7, a i = m + 1 := by
        dsimp [a, partFiber]
        rw [← Finset.card_biUnion]
        · have huniv : Finset.univ.biUnion (fun i : Fin 7 => Finset.univ.filter (fun v : Fin (m + 1) => part v = i)) =
              Finset.univ := by ext v; simp
          rw [huniv, Finset.card_univ, Fintype.card_fin]
        · intro i _ j _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro v h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      -- Apply strong induction hypothesis to each of the 7 part fibers!
      have hfib_ub : ∀ i : Fin 7, 800 * countT11In Tmax (partFiber part i) ≤
          a i ^ 5 + 7 * FlagCert.N0_flag * a i ^ 4 := by
        intro i
        rcases countT11In_eq_induced Tmax (partFiber part i) with ⟨Ti, hTi⟩
        rw [hTi]
        exact ih (a i) (hlt_n i) Ti
      have hsum_fib : 800 * (∑ i : Fin 7, countT11In Tmax (partFiber part i)) ≤
          (∑ i : Fin 7, a i ^ 5) + 7 * FlagCert.N0_flag * (∑ i : Fin 7, a i ^ 4) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => hfib_ub i
      have hsimp := simplex_ineq_nat a
      have hpow4 := sum_pow4_le_pow4_sum a
      rw [hsum_a] at hsimp hpow4
      have hblow' : countT11 Tmax = e5Fun a + ∑ i : Fin 7, countT11In Tmax (partFiber part i) := hblow
      have htot : 800 * countT11 Tmax ≤ (m + 1) ^ 5 + 7 * FlagCert.N0_flag * (m + 1) ^ 4 := by
        rw [hblow', mul_add]
        have h1 : 7 * FlagCert.N0_flag * (∑ i : Fin 7, a i ^ 4) ≤ 7 * FlagCert.N0_flag * (m + 1) ^ 4 :=
          Nat.mul_le_mul_left _ hpow4
        omega
      omega

/-- Universal upper bound for `maxCountT11 n` for EVERY `n : ℕ`. -/
theorem maxCountT11_upper_bound (n : ℕ) :
    800 * maxCountT11 n ≤ n ^ 5 + 7 * FlagCert.N0_flag * n ^ 4 := by
  rcases exists_extremal_tournament n with ⟨T, hT, _⟩
  rw [← hT]
  exact finite_upper_bound n T

private lemma tendsto_choose5_div_pow5 :
    Tendsto (fun n : ℕ => (Nat.choose n 5 : ℝ) / ((n : ℝ) ^ 5)) atTop (nhds (1 / 120 : ℝ)) := by
  have h_eq : ∀ᶠ n : ℕ in atTop,
      (Nat.choose n 5 : ℝ) / ((n : ℝ) ^ 5) =
        (1 / 120 : ℝ) * (1 - 1 / (n : ℝ)) * (1 - 2 / (n : ℝ)) * (1 - 3 / (n : ℝ)) * (1 - 4 / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 5] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdesc : n.descFactorial 5 = 120 * Nat.choose n 5 := by
      have h := Nat.descFactorial_eq_factorial_mul_choose n 5
      have hf : Nat.factorial 5 = 120 := by decide
      rw [hf] at h; exact h
    have hsub : ∀ k : ℕ, k ≤ n → ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := fun k hk => by
      have : ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := by omega
      exact_mod_cast this
    have hdescR : 120 * (Nat.choose n 5 : ℝ) =
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) := by
      have h1 : (n.descFactorial 5 : ℝ) = 120 * (Nat.choose n 5 : ℝ) := by exact_mod_cast hdesc
      rw [← h1]
      simp only [Nat.descFactorial, Nat.sub_zero]; push_cast
      rw [hsub 1 (by omega), hsub 2 (by omega), hsub 3 (by omega), hsub 4 (by omega)]; ring
    field_simp [hn0]
    linarith
  have hlim : Tendsto (fun n : ℕ =>
      (1 / 120 : ℝ) * (1 - 1 / (n : ℝ)) * (1 - 2 / (n : ℝ)) * (1 - 3 / (n : ℝ)) * (1 - 4 / (n : ℝ)))
      atTop (nhds ((1 / 120 : ℝ) * (1 - 0) * (1 - 0) * (1 - 0) * (1 - 0))) := by
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hmul : ∀ c : ℝ, Tendsto (fun n : ℕ => c / (n : ℝ)) atTop (nhds 0) := fun c => by
      simpa [div_eq_mul_inv] using hinv.const_mul c
    exact ((((tendsto_const_nhds.mul (tendsto_const_nhds.sub (hmul 1))).mul
      (tendsto_const_nhds.sub (hmul 2))).mul
      (tendsto_const_nhds.sub (hmul 3))).mul
      (tendsto_const_nhds.sub (hmul 4)))
  simpa using hlim.congr' (h_eq.mono fun _ h => h.symm)

/-- **Exact Inducibility of the 5-Vertex Paley Subtournament `T₁₁`**:
  `I(T₁₁) = lim_{n → ∞} maxCountT11(n) / C(n, 5) = 3 / 20`. -/
theorem paley7_inducibility_exact :
    Tendsto (fun n : ℕ => (maxCountT11 n : ℝ) / (Nat.choose n 5 : ℝ)) atTop (nhds (3 / 20 : ℝ)) := by
  have hpow5 : Tendsto (fun n : ℕ => (maxCountT11 n : ℝ) / ((n : ℝ) ^ 5)) atTop (nhds (1 / 800 : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun n : ℕ => (1 / 800 : ℝ) - (1000 / 800 : ℝ) / (n : ℝ))
      (h := fun n : ℕ => (1 / 800 : ℝ) + ((7 * FlagCert.N0_flag : ℝ) / 800) / (n : ℝ))
      ?_ ?_ ?_ ?_
    · have h0 : Tendsto (fun n : ℕ => (1000 / 800 : ℝ) / (n : ℝ)) atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using tendsto_one_div_atTop_nhds_zero_nat.const_mul (1000 / 800 : ℝ)
      simpa using tendsto_const_nhds.sub h0
    · have h0 : Tendsto (fun n : ℕ => ((7 * FlagCert.N0_flag : ℝ) / 800) / (n : ℝ)) atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using tendsto_one_div_atTop_nhds_zero_nat.const_mul ((7 * FlagCert.N0_flag : ℝ) / 800)
      simpa using tendsto_const_nhds.add h0
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlb : (n : ℝ) ^ 5 ≤ 800 * (maxCountT11 n : ℝ) + 1000 * (n : ℝ) ^ 4 := by
        exact_mod_cast maxCountT11_lower_bound n
      have hmul : ((1 / 800 : ℝ) - (1000 / 800 : ℝ) / (n : ℝ)) * (n : ℝ) ^ 5 =
          ((n : ℝ) ^ 5 - 1000 * (n : ℝ) ^ 4) / 800 := by field_simp [ne_of_gt hn_pos]
      rw [le_div_iff₀ (pow_pos hn_pos 5), hmul]
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hub : 800 * (maxCountT11 n : ℝ) ≤ (n : ℝ) ^ 5 + (7 * FlagCert.N0_flag : ℝ) * (n : ℝ) ^ 4 := by
        exact_mod_cast maxCountT11_upper_bound n
      have hmul : ((1 / 800 : ℝ) + ((7 * FlagCert.N0_flag : ℝ) / 800) / (n : ℝ)) * (n : ℝ) ^ 5 =
          ((n : ℝ) ^ 5 + (7 * FlagCert.N0_flag : ℝ) * (n : ℝ) ^ 4) / 800 := by
        field_simp [ne_of_gt hn_pos]
      rw [div_le_iff₀ (pow_pos hn_pos 5), hmul]
      linarith
  have hdiv := hpow5.div tendsto_choose5_div_pow5 (by norm_num : (1 / 120 : ℝ) ≠ 0)
  have heq : ∀ᶠ n : ℕ in atTop,
      ((maxCountT11 n : ℝ) / ((n : ℝ) ^ 5)) / ((Nat.choose n 5 : ℝ) / ((n : ℝ) ^ 5)) =
      (maxCountT11 n : ℝ) / (Nat.choose n 5 : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn5 : (n : ℝ) ^ 5 ≠ 0 := pow_ne_zero 5 (Nat.cast_ne_zero.mpr (by omega))
    field_simp [hn5]
  have hlim : (1 / 800 : ℝ) / (1 / 120 : ℝ) = 3 / 20 := by norm_num
  rw [hlim] at hdiv
  exact hdiv.congr' heq

end Paley7Inducibility

end
