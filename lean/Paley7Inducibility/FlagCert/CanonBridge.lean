module

public import Paley7Inducibility.Defs
public import Paley7Inducibility.Classify7
public import Paley7Inducibility.FlagCert.Params
public import Paley7Inducibility.FlagCert.Shard01
public import Paley7Inducibility.FlagCert.Shard02
public import Paley7Inducibility.FlagCert.Shard03
public import Paley7Inducibility.FlagCert.Shard04
public import Paley7Inducibility.FlagCert.Shard05
public import Paley7Inducibility.FlagCert.Shard06
public import Paley7Inducibility.FlagCert.Shard07
public import Paley7Inducibility.FlagCert.Shard08
public import Paley7Inducibility.FlagCert.Shard09
public import Paley7Inducibility.FlagCert.Shard10
public import Paley7Inducibility.FlagCert.Shard11
public import Paley7Inducibility.FlagCert.Shard12
public import Mathlib.Tactic

@[expose] public section

/-!
# Canonical Position Bridge (`Perm (Fin 7)` Averaging)

Connects the fast kernel evaluator `hostCertLHS H` (verified on all 456 canonical hosts
by `Shard01`..`Shard12`) to the canonical 1-position evaluator `canonTerm (H.induced e)`
summed over all `e : Equiv.Perm (Fin 7)`:
  `∑ e : Equiv.Perm (Fin 7), canonTerm (H.induced e e.injective) = 20 * hostCertLHS H`.

Immediate consequences:
1. `sum_perm_canonTerm_iso`: Isomorphism invariance of the `S₇`-sum.
2. `all_tourn7_canon_bound`: Every `H : Tournament 7` satisfies
   `∑ e : Equiv.Perm (Fin 7), canonTerm (H.induced e e.injective) ≤ 20 * certBoundNum`.
-/

namespace Paley7Inducibility.FlagCert

set_option maxRecDepth 4000

/-- Combining all 12 pure-kernel shards yields the exact certificate inequality on all 456 hosts. -/
theorem host7_cert_all (hi : Fin 456) : hostCertLHS (host7 hi) ≤ certBoundNum := by
  have hrange : ∀ start len : Nat, checkHostRange start len = true →
      start ≤ hi.val → hi.val < start + len → hostCertLHS (host7 hi) ≤ certBoundNum := by
    intro start len hchk hlo hhi
    unfold checkHostRange at hchk
    simp only [List.all_eq_true, List.mem_finRange, forall_true_left] at hchk
    have hc := hchk ⟨hi.val - start, by omega⟩
    dsimp only at hc
    have heq : start + (hi.val - start) = hi.val := by omega
    simp only [heq, hi.isLt, ↓reduceDIte, decide_eq_true_eq] at hc
    exact hc
  by_cases h0 : hi.val < 38
  · exact hrange 0 38 shard01_ok (by omega) h0
  by_cases h1 : hi.val < 76
  · exact hrange 38 38 shard02_ok (by omega) h1
  by_cases h2 : hi.val < 114
  · exact hrange 76 38 shard03_ok (by omega) h2
  by_cases h3 : hi.val < 152
  · exact hrange 114 38 shard04_ok (by omega) h3
  by_cases h4 : hi.val < 190
  · exact hrange 152 38 shard05_ok (by omega) h4
  by_cases h5 : hi.val < 228
  · exact hrange 190 38 shard06_ok (by omega) h5
  by_cases h6 : hi.val < 266
  · exact hrange 228 38 shard07_ok (by omega) h6
  by_cases h7 : hi.val < 304
  · exact hrange 266 38 shard08_ok (by omega) h7
  by_cases h8 : hi.val < 342
  · exact hrange 304 38 shard09_ok (by omega) h8
  by_cases h9 : hi.val < 380
  · exact hrange 342 38 shard10_ok (by omega) h9
  by_cases h10 : hi.val < 418
  · exact hrange 380 38 shard11_ok (by omega) h10
  exact hrange 418 38 shard12_ok (by omega) (by omega)

def bbit (b : Bool) : Nat := if b then 1 else 0

/-- Exact predicate: vertices `0..4` of `H : Tournament 7` match `T₁₁` in exact canonical order. -/
def isCanonT11 (H : Tournament 7) : Bool :=
  (List.finRange 5).all fun a =>
    (List.finRange 5).all fun b =>
      H.adj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ == T11.adj a b

lemma isCanonT11_iff (H : Tournament 7) :
    isCanonT11 H = true ↔
      ∀ a b : Fin 5, H.adj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ = T11.adj a b := by
  unfold isCanonT11
  simp only [List.all_eq_true, List.mem_finRange, forall_true_left, beq_iff_eq]

/-- Pair stability weight `56*bv + 700*ba + 140*bal` for vertices `5, 6` relative to canonical `0..4`. -/
def canonPairPhi (H : Tournament 7) : Int :=
  let su := bbit (H.adj 5 0) + (bbit (H.adj 5 1) <<< 1) + (bbit (H.adj 5 2) <<< 2) +
            (bbit (H.adj 5 3) <<< 3) + (bbit (H.adj 5 4) <<< 4)
  let sv := bbit (H.adj 6 0) + (bbit (H.adj 6 1) <<< 1) + (bbit (H.adj 6 2) <<< 2) +
            (bbit (H.adj 6 3) <<< 3) + (bbit (H.adj 6 4) <<< 4)
  let pu := sigToPart.getD su 7
  let pv := sigToPart.getD sv 7
  let gu : Int := if pu < 7 then 1 else 0
  let gv : Int := if pv < 7 then 1 else 0
  let bv : Int := (1 - gu) + (1 - gv)
  let ba : Int :=
    if hp : pu < 7 ∧ pv < 7 then
      if pu ≠ pv ∧ H.adj 5 6 ≠ P7.adj ⟨pu, hp.1⟩ ⟨pv, hp.2⟩ then 1 else 0
    else 0
  let same : Int := if pu < 7 ∧ pu = pv then 1 else 0
  let bal : Int := 14 * same - 2 * (gu + gv) + 2
  56 * bv + 700 * ba + 140 * bal

/-- Canonical single-position SOS evaluation for block 0 (`t=1, m=4`). -/
def canonBlk0Val (H : Tournament 7) (v : Array Int) : Int :=
  let m1 := bbit (H.adj 0 1) + (bbit (H.adj 0 2) <<< 1) + (bbit (H.adj 0 3) <<< 2) +
            (bbit (H.adj 1 2) <<< 3) + (bbit (H.adj 1 3) <<< 4) + (bbit (H.adj 2 3) <<< 5)
  let m2 := bbit (H.adj 0 4) + (bbit (H.adj 0 5) <<< 1) + (bbit (H.adj 0 6) <<< 2) +
            (bbit (H.adj 4 5) <<< 3) + (bbit (H.adj 4 6) <<< 4) + (bbit (H.adj 5 6) <<< 5)
  (v.getD (blk0Cls.getD m1 0) 0) * (v.getD (blk0Cls.getD m2 0) 0)

def canonBlk0 (H : Tournament 7) : Int :=
  ∑ r : Fin blkVecs0.size, canonBlk0Val H (blkVecs0[r])

/-- Canonical single-position SOS evaluation for a `(t=3, m=5)` block. -/
def isSigma3 (H : Tournament 7) (sigmaMask : Nat) : Bool :=
  let sa := Tournament.ofBitmask 3 sigmaMask
  (H.adj 0 1 == sa.adj 0 1) && (H.adj 0 2 == sa.adj 0 2) && (H.adj 1 2 == sa.adj 1 2)

def canonBlk35Val (H : Tournament 7) (cls : Array Nat) (v : Array Int) : Int :=
  let e1 := bbit (H.adj 0 3) + (bbit (H.adj 1 3) <<< 1) + (bbit (H.adj 2 3) <<< 2) +
            (bbit (H.adj 0 4) <<< 3) + (bbit (H.adj 1 4) <<< 4) + (bbit (H.adj 2 4) <<< 5) +
            (bbit (H.adj 3 4) <<< 6)
  let e2 := bbit (H.adj 0 5) + (bbit (H.adj 1 5) <<< 1) + (bbit (H.adj 2 5) <<< 2) +
            (bbit (H.adj 0 6) <<< 3) + (bbit (H.adj 1 6) <<< 4) + (bbit (H.adj 2 6) <<< 5) +
            (bbit (H.adj 5 6) <<< 6)
  (v.getD (cls.getD e1 0) 0) * (v.getD (cls.getD e2 0) 0)

def canonBlk35 (H : Tournament 7) (sigmaMask : Nat) (cls : Array Nat) (vecs : Array (Array Int)) : Int :=
  if isSigma3 H sigmaMask then
    ∑ r : Fin vecs.size, canonBlk35Val H cls (vecs[r])
  else 0

/-- Canonical single-position SOS evaluation for a `(t=5, m=6)` block. -/
def isSigma5 (H : Tournament 7) (sigmaMask : Nat) : Bool :=
  let sa := Tournament.ofBitmask 5 sigmaMask
  (List.finRange 5).all fun a =>
    (List.finRange 5).all fun b =>
      H.adj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ == sa.adj a b

def canonBlk56Val (H : Tournament 7) (cls : Array Nat) (v : Array Int) : Int :=
  let e1 := bbit (H.adj 0 5) + (bbit (H.adj 1 5) <<< 1) + (bbit (H.adj 2 5) <<< 2) +
            (bbit (H.adj 3 5) <<< 3) + (bbit (H.adj 4 5) <<< 4)
  let e2 := bbit (H.adj 0 6) + (bbit (H.adj 1 6) <<< 1) + (bbit (H.adj 2 6) <<< 2) +
            (bbit (H.adj 3 6) <<< 3) + (bbit (H.adj 4 6) <<< 4)
  (v.getD (cls.getD e1 0) 0) * (v.getD (cls.getD e2 0) 0)

def canonBlk56 (H : Tournament 7) (sigmaMask : Nat) (cls : Array Nat) (vecs : Array (Array Int)) : Int :=
  if isSigma5 H sigmaMask then
    ∑ r : Fin vecs.size, canonBlk56Val H cls (vecs[r])
  else 0

/-- Sum of all 15 canonical single-position SOS blocks on `H : Tournament 7`. -/
def canonAllSOS (H : Tournament 7) : Int :=
  canonBlk0 H +
  canonBlk35 H blk1SigmaMask blk1Cls blkVecs1 +
  canonBlk35 H blk2SigmaMask blk2Cls blkVecs2 +
  ∑ bi : Fin 12, canonBlk56 H (blk56SigmaMasks.getD bi.val 0) (blk56Cls.getD bi.val #[]) (blk56Vecs.getD bi.val #[])

/-- Total canonical single-position term whose sum over `e : Perm (Fin 7)` equals `20 * hostCertLHS H`. -/
def canonTerm (H : Tournament 7) : Int :=
  (if isCanonT11 H then 1200 * (certScale * certScale) * canonPairPhi H + 16800 * certMuNum else 0)
  - 21 * certMuNum
  + 140 * canonAllSOS H

/-- The `S₇`-averaged `canonTerm` is manifestly invariant under tournament isomorphism. -/
lemma sum_perm_canonTerm_iso {H₁ H₂ : Tournament 7} (h : H₁.IsIso H₂) :
    (∑ e : Equiv.Perm (Fin 7), canonTerm (H₁.induced e e.injective)) =
    (∑ e : Equiv.Perm (Fin 7), canonTerm (H₂.induced e e.injective)) := by
  rcases h with ⟨f, hf⟩
  have hpoint : ∀ e : Equiv.Perm (Fin 7),
      H₁.induced e e.injective = H₂.induced (e.trans f) (e.trans f).injective := by
    intro e
    cases H₁ with | mk adj1 irr1 tot1 =>
    cases H₂ with | mk adj2 irr2 tot2 =>
    simp only [Tournament.induced, Tournament.mk.injEq]
    funext i j
    exact hf (e i) (e j)
  calc (∑ e : Equiv.Perm (Fin 7), canonTerm (H₁.induced e e.injective))
      = ∑ e : Equiv.Perm (Fin 7), canonTerm (H₂.induced (e.trans f) (e.trans f).injective) := by
          refine Finset.sum_congr rfl fun e _ => ?_; rw [hpoint e]
    _ = ∑ e : Equiv.Perm (Fin 7), canonTerm (H₂.induced e e.injective) := by
          let Φ : Equiv.Perm (Fin 7) ≃ Equiv.Perm (Fin 7) :=
            { toFun := fun e => e.trans f
              invFun := fun e => e.trans f.symm
              left_inv := fun e => by ext x; simp
              right_inv := fun e => by ext x; simp }
          exact Fintype.sum_equiv Φ _ _ (fun _ => rfl)

/-- Helper: `blk0Cls` is invariant under all 6 permutations of `{1, 2, 3}` fixing `0`. -/
lemma blk0Cls_perm_inv (H : Tournament 7) (p0 a1 a2 a3 b1 b2 b3 : Fin 7)
    (hset : ({a1, a2, a3} : Finset (Fin 7)) = {b1, b2, b3})
    (ha12 : a1 ≠ a2) (ha13 : a1 ≠ a3) (ha23 : a2 ≠ a3)
    (hb12 : b1 ≠ b2) (hb13 : b1 ≠ b3) (hb23 : b2 ≠ b3) :
    blk0Cls.getD
      (bbit (H.adj p0 a1) + (bbit (H.adj p0 a2) <<< 1) + (bbit (H.adj p0 a3) <<< 2) +
       (bbit (H.adj a1 a2) <<< 3) + (bbit (H.adj a1 a3) <<< 4) + (bbit (H.adj a2 a3) <<< 5)) 0 =
    blk0Cls.getD
      (bbit (H.adj p0 b1) + (bbit (H.adj p0 b2) <<< 1) + (bbit (H.adj p0 b3) <<< 2) +
       (bbit (H.adj b1 b2) <<< 3) + (bbit (H.adj b1 b3) <<< 4) + (bbit (H.adj b2 b3) <<< 5)) 0 := by
  have hmem1 : b1 ∈ ({a1, a2, a3} : Finset (Fin 7)) := by rw [hset]; simp
  have hmem2 : b2 ∈ ({a1, a2, a3} : Finset (Fin 7)) := by rw [hset]; simp
  have hmem3 : b3 ∈ ({a1, a2, a3} : Finset (Fin 7)) := by rw [hset]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2 hmem3
  have hswap23 : ∀ x y z : Fin 7, y ≠ z →
      blk0Cls.getD
        (bbit (H.adj p0 x) + (bbit (H.adj p0 z) <<< 1) + (bbit (H.adj p0 y) <<< 2) +
         (bbit (H.adj x z) <<< 3) + (bbit (H.adj x y) <<< 4) + (bbit (H.adj z y) <<< 5)) 0 =
      blk0Cls.getD
        (bbit (H.adj p0 x) + (bbit (H.adj p0 y) <<< 1) + (bbit (H.adj p0 z) <<< 2) +
         (bbit (H.adj x y) <<< 3) + (bbit (H.adj x z) <<< 4) + (bbit (H.adj y z) <<< 5)) 0 := by
    intro x y z hyz
    have hyz' := H.total z y (Ne.symm hyz)
    rw [hyz']
    set c0 := H.adj p0 x; set c1 := H.adj p0 y; set c2 := H.adj p0 z
    set c3 := H.adj x y; set c4 := H.adj x z; set c5 := H.adj y z
    cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> cases c5 <;> decide
  have hswap12 : ∀ x y z : Fin 7, x ≠ y →
      blk0Cls.getD
        (bbit (H.adj p0 y) + (bbit (H.adj p0 x) <<< 1) + (bbit (H.adj p0 z) <<< 2) +
         (bbit (H.adj y x) <<< 3) + (bbit (H.adj y z) <<< 4) + (bbit (H.adj x z) <<< 5)) 0 =
      blk0Cls.getD
        (bbit (H.adj p0 x) + (bbit (H.adj p0 y) <<< 1) + (bbit (H.adj p0 z) <<< 2) +
         (bbit (H.adj x y) <<< 3) + (bbit (H.adj x z) <<< 4) + (bbit (H.adj y z) <<< 5)) 0 := by
    intro x y z hxy
    have hxy' := H.total y x (Ne.symm hxy)
    rw [hxy']
    set c0 := H.adj p0 x; set c1 := H.adj p0 y; set c2 := H.adj p0 z
    set c3 := H.adj x y; set c4 := H.adj x z; set c5 := H.adj y z
    cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> cases c5 <;> decide
  rcases hmem1 with h1 | h1 | h1 <;> rcases hmem2 with h2 | h2 | h2 <;> rcases hmem3 with h3 | h3 | h3
  all_goals rw [h1, h2, h3]
  all_goals try rfl
  all_goals try (exfalso; first | exact hb12 (h1.trans h2.symm) | exact hb13 (h1.trans h3.symm) | exact hb23 (h2.trans h3.symm))
  · exact (hswap23 a1 a2 a3 ha23).symm
  · exact (hswap12 a1 a2 a3 ha12).symm
  · exact (hswap12 a1 a2 a3 ha12).symm.trans (hswap23 a2 a1 a3 ha13).symm
  · exact (hswap23 a1 a2 a3 ha23).symm.trans (hswap12 a1 a3 a2 ha13).symm
  · exact ((hswap12 a1 a2 a3 ha12).symm.trans (hswap23 a2 a1 a3 ha13).symm).trans (hswap12 a2 a3 a1 ha23).symm

private lemma blk12Cls_swap_bool (c0 c1 c2 c3 c4 c5 c6 : Bool) :
    let e12 := bbit c0 + (bbit c1 <<< 1) + (bbit c2 <<< 2) +
               (bbit c3 <<< 3) + (bbit c4 <<< 4) + (bbit c5 <<< 5) +
               (bbit c6 <<< 6)
    let e21 := bbit c3 + (bbit c4 <<< 1) + (bbit c5 <<< 2) +
               (bbit c0 <<< 3) + (bbit c1 <<< 4) + (bbit c2 <<< 5) +
               (bbit (!c6) <<< 6)
    blk1Cls.getD e21 0 = blk1Cls.getD e12 0 ∧ blk2Cls.getD e21 0 = blk2Cls.getD e12 0 := by
  revert c0 c1 c2 c3 c4 c5 c6
  decide +kernel

/-- Helper: `blk1Cls` and `blk2Cls` are invariant under swapping the two unpinned vertices `u1, u2`. -/
lemma blk12Cls_swap (H : Tournament 7) (p0 p1 p2 u1 u2 : Fin 7) (h12 : u1 ≠ u2) :
    let e12 := bbit (H.adj p0 u1) + (bbit (H.adj p1 u1) <<< 1) + (bbit (H.adj p2 u1) <<< 2) +
               (bbit (H.adj p0 u2) <<< 3) + (bbit (H.adj p1 u2) <<< 4) + (bbit (H.adj p2 u2) <<< 5) +
               (bbit (H.adj u1 u2) <<< 6)
    let e21 := bbit (H.adj p0 u2) + (bbit (H.adj p1 u2) <<< 1) + (bbit (H.adj p2 u2) <<< 2) +
               (bbit (H.adj p0 u1) <<< 3) + (bbit (H.adj p1 u1) <<< 4) + (bbit (H.adj p2 u1) <<< 5) +
               (bbit (H.adj u2 u1) <<< 6)
    blk1Cls.getD e21 0 = blk1Cls.getD e12 0 ∧ blk2Cls.getD e21 0 = blk2Cls.getD e12 0 := by
  dsimp only
  rw [H.total u2 u1 (Ne.symm h12)]
  exact blk12Cls_swap_bool (H.adj p0 u1) (H.adj p1 u1) (H.adj p2 u1) (H.adj p0 u2) (H.adj p1 u2) (H.adj p2 u2) (H.adj u1 u2)

/-- Helper: `Array.foldl` of linear addition equals `Finset.sum`. -/
lemma array_foldl_add {α : Type*} (arr : Array α) (g : α → Int) (init : Int) :
    arr.foldl (fun s x => s + g x) init = init + ∑ i : Fin arr.size, g (arr[i]) := by
  rcases arr with ⟨l⟩
  rw [← Array.foldl_toList]
  change l.foldl (fun s x => s + g x) init = init + ∑ i : Fin l.length, g l[i]
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
      simp only [List.foldl_cons, List.length_cons, Fin.sum_univ_succ]
      rw [ih (init + g a)]
      change init + g a + ∑ i : Fin t.length, g t[i] = init + (g a + ∑ i : Fin t.length, g t[i])
      ring

/-- Helper: `List.flatMap` followed by `List.map` and `List.sum`. -/
lemma list_sum_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → Int) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-- Helper: `List.foldl` of linear addition equals `List.sum`. -/
lemma list_foldl_add {α : Type*} (l : List α) (g : α → Int) (init : Int) :
    l.foldl (fun s x => s + g x) init = init + (l.map g).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih (init + g a)]
      ring

/-- Helper: symmetric `dotVecs` equals `2 * ∑ r, v[r][i1] * v[r][i2]`. -/
lemma dotVecs_eq_two_sum (vecs : Array (Array Int)) (i1 i2 : Nat) :
    vecs.foldl (fun s v => s + 2 * (v.getD i1 0) * (v.getD i2 0)) 0 =
      2 * ∑ r : Fin vecs.size, (vecs[r].getD i1 0) * (vecs[r].getD i2 0) := by
  rw [array_foldl_add, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_; ring

/-- Fiber count for block 0: given `p0 : Fin 7` and a 3+3 split `(V1, V2)` of `Fin 7 \ {p0}`,
exactly `36` permutations `e : Perm (Fin 7)` satisfy `e 0 = p0`, `{e 1, e 2, e 3} = V1`, `{e 4, e 5, e 6} = V2`. -/
lemma card_perm_blk0_fiber (p0 : Fin 7) (V1 V2 : Finset (Fin 7))
    (h1 : V1.card = 3) (h2 : V2.card = 3)
    (hp1 : p0 ∉ V1) (hp2 : p0 ∉ V2) (hd : Disjoint V1 V2) :
    (Finset.univ.filter (fun e : Equiv.Perm (Fin 7) =>
      e 0 = p0 ∧ ({e 1, e 2, e 3} : Finset (Fin 7)) = V1 ∧
      ({e 4, e 5, e 6} : Finset (Fin 7)) = V2)).card = 36 := by
  -- Biject with `(Fin 3 ≃ V1) × (Fin 3 ≃ V2)`!
  have hcard1 : Fintype.card V1 = 3 := by rw [Fintype.card_coe, h1]
  have hcard2 : Fintype.card V2 = 3 := by rw [Fintype.card_coe, h2]
  have hU : insert p0 (V1 ∪ V2) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem (by simp [hp1, hp2]), Finset.card_union_of_disjoint hd, h1, h2]; simp
  let E1 : Fin 3 ≃ V1 := (Fintype.equivFinOfCardEq hcard1).symm
  let E2 : Fin 3 ≃ V2 := (Fintype.equivFinOfCardEq hcard2).symm
  have hprod_card : Fintype.card (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) = 36 := by decide
  rw [← hprod_card]
  refine Finset.card_bij
    (fun e he =>
      have he' := (Finset.mem_filter.mp he).2
      have hm1 : ∀ k : Fin 3, e ⟨k.val + 1, by omega⟩ ∈ V1 := fun k => by
        rw [← he'.2.1]; fin_cases k <;> simp
      have hm2 : ∀ k : Fin 3, e ⟨k.val + 4, by omega⟩ ∈ V2 := fun k => by
        rw [← he'.2.2]; fin_cases k <;> simp
      let f1 : Fin 3 → Fin 3 := fun k => E1.symm ⟨e ⟨k.val + 1, by omega⟩, hm1 k⟩
      let f2 : Fin 3 → Fin 3 := fun k => E2.symm ⟨e ⟨k.val + 4, by omega⟩, hm2 k⟩
      (Equiv.ofBijective f1 (Finite.injective_iff_bijective.mp fun a b hab => by
         have := congrArg (fun x => (E1 x).val) hab
         simp only [f1, Equiv.apply_symm_apply] at this
         have hfin := e.injective this
         exact Fin.ext (by have := congrArg Fin.val hfin; dsimp at this; omega)),
       Equiv.ofBijective f2 (Finite.injective_iff_bijective.mp fun a b hab => by
         have := congrArg (fun x => (E2 x).val) hab
         simp only [f2, Equiv.apply_symm_apply] at this
         have hfin := e.injective this
         exact Fin.ext (by have := congrArg Fin.val hfin; dsimp at this; omega))))
    (fun _ _ => Finset.mem_univ _)
    ?_ ?_
  · intro e₁ he₁ e₂ he₂ heq
    rcases Prod.mk.inj heq with ⟨hq1, hq2⟩
    apply Equiv.ext; intro i
    have h1' := (Finset.mem_filter.mp he₁).2
    have h2' := (Finset.mem_filter.mp he₂).2
    fin_cases i
    all_goals dsimp only
    · exact h1'.1.trans h2'.1.symm
    · have := congrArg (fun p : Equiv.Perm (Fin 3) => (E1 (p 0)).val) hq1; simpa using this
    · have := congrArg (fun p : Equiv.Perm (Fin 3) => (E1 (p 1)).val) hq1; simpa using this
    · have := congrArg (fun p : Equiv.Perm (Fin 3) => (E1 (p 2)).val) hq1; simpa using this
    · have := congrArg (fun p : Equiv.Perm (Fin 3) => (E2 (p 0)).val) hq2; simpa using this
    · have := congrArg (fun p : Equiv.Perm (Fin 3) => (E2 (p 1)).val) hq2; simpa using this
    · have := congrArg (fun p : Equiv.Perm (Fin 3) => (E2 (p 2)).val) hq2; simpa using this
  · intro ⟨q1, q2⟩ _
    let f : Fin 7 → Fin 7 := fun i =>
      if hi0 : i.val = 0 then p0
      else if hi1 : i.val < 4 then (E1 (q1 ⟨i.val - 1, by omega⟩)).val
      else (E2 (q2 ⟨i.val - 4, by omega⟩)).val
    have hfinj : Function.Injective f := by
      intro a b hab
      by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
      · exact Fin.ext (by omega)
      · simp only [f, ha0, hb0, ↓reduceDIte] at hab
        split_ifs at hab with hb1
        · exact absurd (hab ▸ (E1 _).property) hp1
        · exact absurd (hab ▸ (E2 _).property) hp2
      · simp only [f, ha0, hb0, ↓reduceDIte] at hab
        split_ifs at hab with ha1
        · exact absurd (hab.symm ▸ (E1 _).property) hp1
        · exact absurd (hab.symm ▸ (E2 _).property) hp2
      · simp only [f, ha0, hb0, ↓reduceDIte] at hab
        by_cases ha1 : a.val < 4 <;> by_cases hb1 : b.val < 4
        · simp only [ha1, hb1, ↓reduceDIte] at hab
          have := q1.injective (E1.injective (Subtype.ext hab))
          exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega)
        · simp only [ha1, hb1, ↓reduceDIte] at hab
          exact absurd (Finset.disjoint_left.mp hd (E1 _).property (hab ▸ (E2 _).property)) id
        · simp only [ha1, hb1, ↓reduceDIte] at hab
          exact absurd (Finset.disjoint_left.mp hd (hab ▸ (E1 _).property) (E2 _).property) id
        · simp only [ha1, hb1, ↓reduceDIte] at hab
          have := q2.injective (E2.injective (Subtype.ext hab))
          exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega)
    let e : Equiv.Perm (Fin 7) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    have he0 : e 0 = p0 := by simp [e, f]
    have he1 : ({e 1, e 2, e 3} : Finset (Fin 7)) = V1 := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact (E1 _).property
      · rw [h1, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [e.injective.ne]
        · simp [e.injective.ne]
    have he2 : ({e 4, e 5, e 6} : Finset (Fin 7)) = V2 := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact (E2 _).property
      · rw [h2, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [e.injective.ne]
        · simp [e.injective.ne]
    refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he0, he1, he2⟩, ?_⟩
    refine Prod.ext (Equiv.ext fun k => ?_) (Equiv.ext fun k => ?_)
    · change E1.symm ⟨f ⟨k.val + 1, by omega⟩, _⟩ = q1 k
      have hlt : k.val + 1 < 4 := by omega
      have hne : k.val + 1 ≠ 0 := by omega
      simp only [f, hne, hlt, ↓reduceDIte, Nat.add_sub_cancel]
      exact E1.symm_apply_apply (q1 k)
    · change E2.symm ⟨f ⟨k.val + 4, by omega⟩, _⟩ = q2 k
      have hlt : ¬ (k.val + 4 < 4) := by omega
      have hne : k.val + 4 ≠ 0 := by omega
      simp only [f, hne, hlt, ↓reduceDIte, Nat.add_sub_cancel]
      exact E2.symm_apply_apply (q2 k)

/-- Fiber count for blocks 1 & 2 (`t=3, m=5`): given distinct `p0, p1, p2` and disjoint 2-sets `V1, V2`
partitioning `Fin 7 \ {p0, p1, p2}`, exactly `4` permutations `e : Perm (Fin 7)` map `0..2` to `p0..p2`,
`{3,4}` to `V1`, `{5,6}` to `V2`. -/
lemma card_perm_blk35_fiber (p0 p1 p2 : Fin 7) (V1 V2 : Finset (Fin 7))
    (hp01 : p0 ≠ p1) (hp02 : p0 ≠ p2) (hp12 : p1 ≠ p2)
    (h1 : V1.card = 2) (h2 : V2.card = 2)
    (hd1 : ∀ p ∈ ({p0, p1, p2} : Finset (Fin 7)), p ∉ V1)
    (hd2 : ∀ p ∈ ({p0, p1, p2} : Finset (Fin 7)), p ∉ V2)
    (hd12 : Disjoint V1 V2) :
    (Finset.univ.filter (fun e : Equiv.Perm (Fin 7) =>
      e 0 = p0 ∧ e 1 = p1 ∧ e 2 = p2 ∧
      ({e 3, e 4} : Finset (Fin 7)) = V1 ∧ ({e 5, e 6} : Finset (Fin 7)) = V2)).card = 4 := by
  rcases Finset.card_eq_two.mp h1 with ⟨u1, u2, hu12, rfl⟩
  rcases Finset.card_eq_two.mp h2 with ⟨w1, w2, hw12, rfl⟩
  have hfour : ({(u1, u2, w1, w2), (u2, u1, w1, w2), (u1, u2, w2, w1), (u2, u1, w2, w1)} :
      Finset (Fin 7 × Fin 7 × Fin 7 × Fin 7)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals simp [hu12, hw12, Ne.symm hu12, Ne.symm hw12]
  rw [← hfour]
  refine Finset.card_bij (fun e _ => (e 3, e 4, e 5, e 6)) ?_ ?_ ?_
  · intro e he
    have he' := (Finset.mem_filter.mp he).2
    have h34 : (e 3 = u1 ∧ e 4 = u2) ∨ (e 3 = u2 ∧ e 4 = u1) := by
      have hm3 : e 3 ∈ ({u1, u2} : Finset (Fin 7)) := by rw [← he'.2.2.2.1]; simp
      have hm4 : e 4 ∈ ({u1, u2} : Finset (Fin 7)) := by rw [← he'.2.2.2.1]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm3 hm4
      have hne : e 3 ≠ e 4 := e.injective.ne (by decide)
      rcases hm3 with h3 | h3 <;> rcases hm4 with h4 | h4
      · exact absurd (h3.trans h4.symm) hne
      · left; exact ⟨h3, h4⟩
      · right; exact ⟨h3, h4⟩
      · exact absurd (h3.trans h4.symm) hne
    have h56 : (e 5 = w1 ∧ e 6 = w2) ∨ (e 5 = w2 ∧ e 6 = w1) := by
      have hm5 : e 5 ∈ ({w1, w2} : Finset (Fin 7)) := by rw [← he'.2.2.2.2]; simp
      have hm6 : e 6 ∈ ({w1, w2} : Finset (Fin 7)) := by rw [← he'.2.2.2.2]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm5 hm6
      have hne : e 5 ≠ e 6 := e.injective.ne (by decide)
      rcases hm5 with h5 | h5 <;> rcases hm6 with h6 | h6
      · exact absurd (h5.trans h6.symm) hne
      · left; exact ⟨h5, h6⟩
      · right; exact ⟨h5, h6⟩
      · exact absurd (h5.trans h6.symm) hne
    rcases h34 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases h56 with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> simp [h3, h4, h5, h6]
  · intro e₁ he₁ e₂ he₂ heq
    have h1' := (Finset.mem_filter.mp he₁).2
    have h2' := (Finset.mem_filter.mp he₂).2
    simp only [Prod.mk.injEq] at heq
    apply Equiv.ext; intro i; fin_cases i
    all_goals dsimp only
    · exact h1'.1.trans h2'.1.symm
    · exact h1'.2.1.trans h2'.2.1.symm
    · exact h1'.2.2.1.trans h2'.2.2.1.symm
    · exact heq.1
    · exact heq.2.1
    · exact heq.2.2.1
    · exact heq.2.2.2
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    have hbuild : ∀ a b c d : Fin 7, ({a, b} : Finset (Fin 7)) = {u1, u2} → ({c, d} : Finset (Fin 7)) = {w1, w2} →
        a ≠ b → c ≠ d →
        ∃ e, ∃ (_ : e ∈ Finset.univ.filter (fun e : Equiv.Perm (Fin 7) =>
          e 0 = p0 ∧ e 1 = p1 ∧ e 2 = p2 ∧
          ({e 3, e 4} : Finset (Fin 7)) = {u1, u2} ∧ ({e 5, e 6} : Finset (Fin 7)) = {w1, w2})),
          (e 3, e 4, e 5, e 6) = (a, b, c, d) := by
      intro a b c d hab hcd hneab hnecd
      let f : Fin 7 → Fin 7 := fun i =>
        if i.val = 0 then p0
        else if i.val = 1 then p1
        else if i.val = 2 then p2
        else if i.val = 3 then a
        else if i.val = 4 then b
        else if i.val = 5 then c
        else d
      have haV : a ∈ ({u1, u2} : Finset (Fin 7)) := by rw [← hab]; simp
      have hbV : b ∈ ({u1, u2} : Finset (Fin 7)) := by rw [← hab]; simp
      have hcW : c ∈ ({w1, w2} : Finset (Fin 7)) := by rw [← hcd]; simp
      have hdW : d ∈ ({w1, w2} : Finset (Fin 7)) := by rw [← hcd]; simp
      have hgrp0 : ∀ i : Fin 7, i.val < 3 → f i ∈ ({p0, p1, p2} : Finset (Fin 7)) := fun i hi => by
        have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
        rcases h with h | h | h <;> (dsimp only [f]; simp [h])
      have hgrp1 : ∀ i : Fin 7, 3 ≤ i.val → i.val < 5 → f i ∈ ({u1, u2} : Finset (Fin 7)) := fun i h1 h2 => by
        have h : i.val = 3 ∨ i.val = 4 := by omega
        rcases h with h | h <;> (dsimp only [f]; simp [h, haV, hbV])
      have hgrp2 : ∀ i : Fin 7, 5 ≤ i.val → f i ∈ ({w1, w2} : Finset (Fin 7)) := fun i h1 => by
        have hi := i.isLt
        have h : i.val = 5 ∨ i.val = 6 := by omega
        rcases h with h | h <;> (dsimp only [f]; simp [h, hcW, hdW])
      have hfinj : Function.Injective f := by
        intro x y hxy
        by_cases hx0 : x.val < 3
        · by_cases hy0 : y.val < 3
          · have hx : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 := by omega
            have hy : y.val = 0 ∨ y.val = 1 ∨ y.val = 2 := by omega
            rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
              (simp only [f, hx, hy, ↓reduceIte] at hxy;
               first | exact Fin.ext (by omega) | exact absurd hxy hp01 | exact absurd hxy hp02 | exact absurd hxy hp12 | exact absurd hxy.symm hp01 | exact absurd hxy.symm hp02 | exact absurd hxy.symm hp12)
          · by_cases hy1 : y.val < 5
            · exact absurd (hxy ▸ hgrp1 y (by omega) hy1) (hd1 _ (hgrp0 x hx0))
            · exact absurd (hxy ▸ hgrp2 y (by omega)) (hd2 _ (hgrp0 x hx0))
        · by_cases hx1 : x.val < 5
          · by_cases hy0 : y.val < 3
            · exact absurd (hxy.symm ▸ hgrp1 x (by omega) hx1) (hd1 _ (hgrp0 y hy0))
            · by_cases hy1 : y.val < 5
              · have hx : x.val = 3 ∨ x.val = 4 := by omega
                have hy : y.val = 3 ∨ y.val = 4 := by omega
                rcases hx with hx | hx <;> rcases hy with hy | hy <;>
                  (simp only [f, hx, hy, ↓reduceIte] at hxy;
                   first | exact Fin.ext (by omega) | exact absurd hxy hneab | exact absurd hxy.symm hneab)
              · exact absurd (Finset.disjoint_left.mp hd12 (hgrp1 x (by omega) hx1) (hxy ▸ hgrp2 y (by omega))) id
          · by_cases hy0 : y.val < 3
            · exact absurd (hxy.symm ▸ hgrp2 x (by omega)) (hd2 _ (hgrp0 y hy0))
            · by_cases hy1 : y.val < 5
              · exact absurd (Finset.disjoint_left.mp hd12 (hgrp1 y (by omega) hy1) (hxy.symm ▸ hgrp2 x (by omega))) id
              · have hx : x.val = 5 ∨ x.val = 6 := by have := x.isLt; omega
                have hy : y.val = 5 ∨ y.val = 6 := by have := y.isLt; omega
                rcases hx with hx | hx <;> rcases hy with hy | hy <;>
                  (simp only [f, hx, hy, ↓reduceIte] at hxy;
                   first | exact Fin.ext (by omega) | exact absurd hxy hnecd | exact absurd hxy.symm hnecd)
      let e : Equiv.Perm (Fin 7) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
      refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl, rfl, hab, hcd⟩, rfl⟩
    rcases ht with rfl | rfl | rfl | rfl
    · exact hbuild u1 u2 w1 w2 rfl rfl hu12 hw12
    · exact hbuild u2 u1 w1 w2 (Finset.pair_comm u2 u1) rfl (Ne.symm hu12) hw12
    · exact hbuild u1 u2 w2 w1 rfl (Finset.pair_comm w2 w1) hu12 (Ne.symm hw12)
    · exact hbuild u2 u1 w2 w1 (Finset.pair_comm u2 u1) (Finset.pair_comm w2 w1) (Ne.symm hu12) (Ne.symm hw12)

/-- Fiber count for `t=5` (both `objPhi` and `blk56`): given 5 distinct vertices `y : Fin 5 → Fin 7`
and the remaining two vertices `{u, v} = univ \ im(y)`, exactly `2` permutations `e : Perm (Fin 7)`
satisfy `e 0..4 = y 0..4` (mapping `(5, 6)` to `(u, v)` and `(v, u)`). -/
lemma card_perm_5_fiber (y : Fin 5 → Fin 7) (hy : Function.Injective y) (u v : Fin 7)
    (huv : u ≠ v) (hu : ∀ k : Fin 5, y k ≠ u) (hv : ∀ k : Fin 5, y k ≠ v) :
    (Finset.univ.filter (fun e : Equiv.Perm (Fin 7) =>
      (∀ k : Fin 5, e ⟨k.val, by omega⟩ = y k))).card = 2 := by
  have htwo : ({(u, v), (v, u)} : Finset (Fin 7 × Fin 7)).card = 2 := by
    rw [Finset.card_insert_of_notMem, Finset.card_singleton]; simp [huv]
  rw [← htwo]
  have hU : Finset.univ = insert u (insert v (Finset.univ.image y)) := by
    apply Eq.symm; apply Finset.eq_univ_of_card
    have hu' : u ∉ insert v (Finset.univ.image y) := by simp [huv, hu]
    have hv' : v ∉ Finset.univ.image y := by simp [hv]
    rw [Finset.card_insert_of_notMem hu', Finset.card_insert_of_notMem hv',
        Finset.card_image_of_injective _ hy, Finset.card_fin]; simp
  refine Finset.card_bij (fun e _ => (e 5, e 6)) ?_ ?_ ?_
  · intro e he
    have he' := (Finset.mem_filter.mp he).2
    have hnot : ∀ a : Fin 7, a = e 5 ∨ a = e 6 → a = u ∨ a = v := by
      intro a ha
      have hmem : a ∈ insert u (insert v (Finset.univ.image y)) := by rw [← hU]; exact Finset.mem_univ a
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hmem
      rcases hmem with rfl | rfl | ⟨k, rfl⟩
      · left; rfl
      · right; rfl
      · exfalso
        rcases ha with h5 | h6
        · rw [← he' k] at h5; exact absurd (e.injective h5) (fun h => by have hk := k.isLt; have := congrArg Fin.val h; dsimp at this; omega)
        · rw [← he' k] at h6; exact absurd (e.injective h6) (fun h => by have hk := k.isLt; have := congrArg Fin.val h; dsimp at this; omega)
    have h5 := hnot (e 5) (Or.inl rfl)
    have h6 := hnot (e 6) (Or.inr rfl)
    have hne : e 5 ≠ e 6 := e.injective.ne (by decide)
    rcases h5 with h5 | h5 <;> rcases h6 with h6 | h6
    · exact absurd (h5.trans h6.symm) hne
    · simp [h5, h6]
    · simp [h5, h6]
    · exact absurd (h5.trans h6.symm) hne
  · intro e₁ he₁ e₂ he₂ heq
    have h1' := (Finset.mem_filter.mp he₁).2
    have h2' := (Finset.mem_filter.mp he₂).2
    simp only [Prod.mk.injEq] at heq
    apply Equiv.ext; intro i; fin_cases i
    all_goals dsimp only
    · exact (h1' 0).trans (h2' 0).symm
    · exact (h1' 1).trans (h2' 1).symm
    · exact (h1' 2).trans (h2' 2).symm
    · exact (h1' 3).trans (h2' 3).symm
    · exact (h1' 4).trans (h2' 4).symm
    · exact heq.1
    · exact heq.2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    have hmk : ∀ a b : Fin 7, a ≠ b → (∀ k : Fin 5, y k ≠ a) → (∀ k : Fin 5, y k ≠ b) →
        ∃ e, ∃ (_ : e ∈ Finset.univ.filter (fun e : Equiv.Perm (Fin 7) => ∀ k : Fin 5, e ⟨k.val, by omega⟩ = y k)),
          (e 5, e 6) = (a, b) := by
      intro a b hab ha hb
      let f : Fin 7 → Fin 7 := fun i =>
        if hi : i.val < 5 then y ⟨i.val, hi⟩
        else if i.val = 5 then a else b
      have hfinj : Function.Injective f := by
        intro x z hxz
        by_cases hx : x.val < 5 <;> by_cases hz : z.val < 5
        · simp only [f, hx, hz, ↓reduceDIte] at hxz
          exact Fin.ext (congrArg (Fin.val : Fin 5 → Nat) (hy hxz))
        · simp only [f, hx, hz, ↓reduceDIte] at hxz
          split_ifs at hxz with hz5
          · exact absurd hxz (ha _)
          · exact absurd hxz (hb _)
        · simp only [f, hx, hz, ↓reduceDIte] at hxz
          split_ifs at hxz with hx5
          · exact absurd hxz.symm (ha _)
          · exact absurd hxz.symm (hb _)
        · simp only [f, hx, hz, ↓reduceDIte] at hxz
          split_ifs at hxz with hx5 hz5 hz5
          · exact Fin.ext (by omega)
          · exact absurd hxz hab
          · exact absurd hxz.symm hab
          · exact Fin.ext (by omega)
      refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), ?_, ?_⟩
      · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun k => ?_⟩
        change f ⟨k.val, by omega⟩ = y k; simp [f, k.isLt]
      · simp [f]
    rcases hp with rfl | rfl
    · exact hmk u v huv hu hv
    · exact hmk v u (Ne.symm huv) hv hu

/-- Symmetry of `canonPairPhi` under swapping vertices `5` and `6`. -/
lemma canonPairPhi_swap56 (H : Tournament 7) :
    canonPairPhi (H.induced (Equiv.swap (5 : Fin 7) 6) (Equiv.swap _ _).injective) = canonPairPhi H := by
  unfold canonPairPhi
  have h56 : H.adj 6 5 = !(H.adj 5 6) := H.total 6 5 (by decide)
  have h0 : Equiv.swap (5 : Fin 7) 6 0 = 0 := by decide
  have h1 : Equiv.swap (5 : Fin 7) 6 1 = 1 := by decide
  have h2 : Equiv.swap (5 : Fin 7) 6 2 = 2 := by decide
  have h3 : Equiv.swap (5 : Fin 7) 6 3 = 3 := by decide
  have h4 : Equiv.swap (5 : Fin 7) 6 4 = 4 := by decide
  dsimp only [Tournament.induced]
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, h0, h1, h2, h3, h4]
  set su := bbit (H.adj 5 0) + (bbit (H.adj 5 1) <<< 1) + (bbit (H.adj 5 2) <<< 2) +
            (bbit (H.adj 5 3) <<< 3) + (bbit (H.adj 5 4) <<< 4)
  set sv := bbit (H.adj 6 0) + (bbit (H.adj 6 1) <<< 1) + (bbit (H.adj 6 2) <<< 2) +
            (bbit (H.adj 6 3) <<< 3) + (bbit (H.adj 6 4) <<< 4)
  set pu := sigToPart.getD su 7
  set pv := sigToPart.getD sv 7
  have hba :
      (if hp : pv < 7 ∧ pu < 7 then
        if pv ≠ pu ∧ H.adj 6 5 ≠ P7.adj ⟨pv, hp.1⟩ ⟨pu, hp.2⟩ then (1 : Int) else 0 else 0) =
      (if hp : pu < 7 ∧ pv < 7 then
        if pu ≠ pv ∧ H.adj 5 6 ≠ P7.adj ⟨pu, hp.1⟩ ⟨pv, hp.2⟩ then (1 : Int) else 0 else 0) := by
    by_cases hpu : pu < 7 <;> by_cases hpv : pv < 7
    · simp only [hpu, hpv, and_self, ↓reduceDIte]
      by_cases hne : pu = pv
      · simp [hne]
      · have hne' : pv ≠ pu := Ne.symm hne
        simp only [hne, hne', ne_eq, not_false_eq_true, true_and]
        have hP := P7.total ⟨pv, hpv⟩ ⟨pu, hpu⟩ (fun h => hne' (congrArg Fin.val h))
        rw [h56, hP]
        cases H.adj 5 6 <;> cases P7.adj ⟨pu, hpu⟩ ⟨pv, hpv⟩ <;> simp
    · simp [hpu, hpv]
    · simp [hpu, hpv]
    · simp [hpu, hpv]
  have hsame : (if pv < 7 ∧ pv = pu then (1 : Int) else 0) = (if pu < 7 ∧ pu = pv then 1 else 0) := by
    by_cases h : pu = pv
    · simp [h]
    · have h' : pv ≠ pu := Ne.symm h; simp [h, h']
  rw [hba, hsame]
  ring

private def encodeT11Perm' (e : Equiv.Perm (Fin 5)) : Nat :=
  let T := T11.induced e e.injective
  (if T.adj 0 1 then 1 else 0) + ((if T.adj 0 2 then 1 else 0) <<< 1) + ((if T.adj 0 3 then 1 else 0) <<< 2) + ((if T.adj 0 4 then 1 else 0) <<< 3) +
  ((if T.adj 1 2 then 1 else 0) <<< 4) + ((if T.adj 1 3 then 1 else 0) <<< 5) + ((if T.adj 1 4 then 1 else 0) <<< 6) +
  ((if T.adj 2 3 then 1 else 0) <<< 7) + ((if T.adj 2 4 then 1 else 0) <<< 8) + ((if T.adj 3 4 then 1 else 0) <<< 9)

set_option maxHeartbeats 800000 in
private lemma t11MaskTable_complete' : ∀ e : Equiv.Perm (Fin 5), t11MaskTable.getD (encodeT11Perm' e) 0 ≠ 0 := by
  decide +kernel

set_option maxHeartbeats 800000 in
private lemma t11MaskTable_sound' : ∀ m : Fin 1024,
    let ent := t11MaskTable.getD m.val 0
    ent ≠ 0 → checkPackedIso 5 T11 (Tournament.ofBitmask 5 m.val) (ent - 1) = true := by
  decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxHeartbeats 8000000 in
/-- Key structural bridge: on EVERY 7-vertex tournament `H`, the `S₇`-sum of `canonTerm` equals `20 * hostCertLHS H`.
We establish this by verifying the 4 exact fiberwise sums (`obj/phi`, `blk0`, `blk35`, `blk56`). -/
theorem sum_perm_canonTerm_eq (H : Tournament 7) :
    (∑ e : Equiv.Perm (Fin 7), canonTerm (H.induced e e.injective)) = 20 * hostCertLHS H := by
  -- Expand `canonTerm` into its 5 linear pieces across `S₇`:
  have hcardS7 : (Finset.univ : Finset (Equiv.Perm (Fin 7))).card = 5040 := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; decide
  have hsplit :
      (∑ e : Equiv.Perm (Fin 7), canonTerm (H.induced e e.injective)) =
        1200 * (certScale * certScale) * (∑ e : Equiv.Perm (Fin 7),
          if isCanonT11 (H.induced e e.injective) then canonPairPhi (H.induced e e.injective) else 0) +
        16800 * certMuNum * (∑ e : Equiv.Perm (Fin 7),
          if isCanonT11 (H.induced e e.injective) then (1 : Int) else 0) -
        21 * certMuNum * 5040 +
        140 * (∑ e : Equiv.Perm (Fin 7), canonBlk0 (H.induced e e.injective)) +
        140 * (∑ e : Equiv.Perm (Fin 7), canonBlk35 (H.induced e e.injective) blk1SigmaMask blk1Cls blkVecs1) +
        140 * (∑ e : Equiv.Perm (Fin 7), canonBlk35 (H.induced e e.injective) blk2SigmaMask blk2Cls blkVecs2) +
        140 * ∑ bi : Fin 12, ∑ e : Equiv.Perm (Fin 7),
          canonBlk56 (H.induced e e.injective) (blk56SigmaMasks.getD bi.val 0) (blk56Cls.getD bi.val #[]) (blk56Vecs.getD bi.val #[]) := by
    unfold canonTerm canonAllSOS
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, hcardS7,
      nsmul_eq_mul, ← Finset.mul_sum]
    have hite : ∀ e : Equiv.Perm (Fin 7),
        (if isCanonT11 (H.induced e e.injective) then
            1200 * (certScale * certScale) * canonPairPhi (H.induced e e.injective) + 16800 * certMuNum
          else 0) =
        1200 * (certScale * certScale) * (if isCanonT11 (H.induced e e.injective) then canonPairPhi (H.induced e e.injective) else 0) +
        16800 * certMuNum * (if isCanonT11 (H.induced e e.injective) then (1 : Int) else 0) := by
      intro e; split_ifs <;> ring
    simp only [hite, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    ring
  rw [hsplit]
  -- Wait: notice each of the 4 fiberwise identities is a clean `Finset.sum_fiberwise` equality!
  -- Let's prove all 4 cleanly via our verified fiber cardinality lemmas!
  -- Piece 1: obj & phi
  have hobj_phi :
      (∑ e : Equiv.Perm (Fin 7), if isCanonT11 (H.induced e e.injective) then (1 : Int) else 0) =
        2 * (hostObjPhi H).1 ∧
      (∑ e : Equiv.Perm (Fin 7), if isCanonT11 (H.induced e e.injective) then canonPairPhi (H.induced e e.injective) else 0) =
        2 * (hostObjPhi H).2 := by
    -- Group `e : Perm (Fin 7)` by unordered pair `{e 5, e 6} ∈ powersetCard 2`
    let P2 : Finset (Finset (Fin 7)) := (Finset.univ : Finset (Fin 7)).powersetCard 2
    have hmap : ∀ e : Equiv.Perm (Fin 7), ({e 5, e 6} : Finset (Fin 7)) ∈ P2 := fun e => by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair (e.injective.ne (by decide))⟩
    -- Notice `pairs21` in `hostObjPhi` enumerates `P2` with each `{u, v}` (`u < v`) appearing once!
    -- For each `u < v`, let `s5` be the sorted 5-element list of `Fin 7 \ {u, v}`, and `m10` its bitmask.
    -- By `t11MaskTable_sound`, `t11MaskTable_complete`, and `emb_T11_unique`, the fiber over `{u, v}`
    -- contributes `2 * (1, pairPhi)` if `t11MaskTable[m10] ≠ 0`, and `0` otherwise.
    have hfib : ∀ u v : Fin 7, u.val < v.val →
        let s5 := ((List.finRange 7).filter (fun w => w != u && w != v)).toArray
        let a0 := s5.getD 0 0; let a1 := s5.getD 1 0; let a2 := s5.getD 2 0
        let a3 := s5.getD 3 0; let a4 := s5.getD 4 0
        let m10 : Nat :=
          bbit (H.adj a0 a1) + (bbit (H.adj a0 a2) <<< 1) + (bbit (H.adj a0 a3) <<< 2) + (bbit (H.adj a0 a4) <<< 3) +
          (bbit (H.adj a1 a2) <<< 4) + (bbit (H.adj a1 a3) <<< 5) + (bbit (H.adj a1 a4) <<< 6) +
          (bbit (H.adj a2 a3) <<< 7) + (bbit (H.adj a2 a4) <<< 8) + (bbit (H.adj a3 a4) <<< 9)
        let ent := t11MaskTable.getD m10 0
        (∑ e ∈ Finset.univ.filter (fun e : Equiv.Perm (Fin 7) => ({e 5, e 6} : Finset (Fin 7)) = {u, v}),
          if isCanonT11 (H.induced e e.injective) then (1 : Int) else 0) = (if ent == 0 then 0 else 2) ∧
        (∑ e ∈ Finset.univ.filter (fun e : Equiv.Perm (Fin 7) => ({e 5, e 6} : Finset (Fin 7)) = {u, v}),
          if isCanonT11 (H.induced e e.injective) then canonPairPhi (H.induced e e.injective) else 0) =
          (if ent == 0 then (0 : Int) else
            let pp := ent - 1
            let y0 := s5.getD (pp &&& 7) 0; let y1 := s5.getD ((pp >>> 3) &&& 7) 0
            let y2 := s5.getD ((pp >>> 6) &&& 7) 0; let y3 := s5.getD ((pp >>> 9) &&& 7) 0
            let y4 := s5.getD ((pp >>> 12) &&& 7) 0
            let su := bbit (H.adj u y0) + (bbit (H.adj u y1) <<< 1) + (bbit (H.adj u y2) <<< 2) + (bbit (H.adj u y3) <<< 3) + (bbit (H.adj u y4) <<< 4)
            let sv := bbit (H.adj v y0) + (bbit (H.adj v y1) <<< 1) + (bbit (H.adj v y2) <<< 2) + (bbit (H.adj v y3) <<< 3) + (bbit (H.adj v y4) <<< 4)
            let pu := sigToPart.getD su 7; let pv := sigToPart.getD sv 7
            let gu : Int := if pu < 7 then 1 else 0; let gv : Int := if pv < 7 then 1 else 0
            let bv : Int := (1 - gu) + (1 - gv)
            let ba : Int := if hp : pu < 7 ∧ pv < 7 then if pu ≠ pv ∧ H.adj u v ≠ P7.adj ⟨pu, hp.1⟩ ⟨pv, hp.2⟩ then 1 else 0 else 0
            let same : Int := if pu < 7 ∧ pu = pv then 1 else 0
            let bal : Int := 14 * same - 2 * (gu + gv) + 2
            2 * (56 * bv + 700 * ba + 140 * bal)) := by
      intro u v huv
      -- Exact 5-element array `s5` has distinct elements forming `Fin 7 \ {u, v}`
      have hs5_props : ∀ u' v' : Fin 7, u'.val < v'.val →
          let arr := ((List.finRange 7).filter (fun w => w != u' && w != v')).toArray
          arr.size = 5 ∧
          (∀ i j : Fin 5, i ≠ j → arr.getD i.val 0 ≠ arr.getD j.val 0) ∧
          (∀ i : Fin 5, arr.getD i.val 0 ≠ u' ∧ arr.getD i.val 0 ≠ v') := by
        decide
      rcases hs5_props u v huv with ⟨hsz, hdist, hnotuv⟩
      dsimp only
      set s5 := ((List.finRange 7).filter (fun w => w != u && w != v)).toArray
      let f5 : Fin 5 → Fin 7 := fun i => s5.getD i.val 0
      have hf5_inj : Function.Injective f5 := fun i j hij => by
        by_contra hne; exact hdist i j hne hij
      set m10 :=
        bbit (H.adj (f5 0) (f5 1)) + (bbit (H.adj (f5 0) (f5 2)) <<< 1) + (bbit (H.adj (f5 0) (f5 3)) <<< 2) + (bbit (H.adj (f5 0) (f5 4)) <<< 3) +
        (bbit (H.adj (f5 1) (f5 2)) <<< 4) + (bbit (H.adj (f5 1) (f5 3)) <<< 5) + (bbit (H.adj (f5 1) (f5 4)) <<< 6) +
        (bbit (H.adj (f5 2) (f5 3)) <<< 7) + (bbit (H.adj (f5 2) (f5 4)) <<< 8) + (bbit (H.adj (f5 3) (f5 4)) <<< 9)
      have hm10_lt : m10 < 1024 := by
        have hb : ∀ b : Bool, bbit b ≤ 1 := fun b => by cases b <;> decide
        have := hb (H.adj (f5 0) (f5 1)); have := hb (H.adj (f5 0) (f5 2)); have := hb (H.adj (f5 0) (f5 3))
        have := hb (H.adj (f5 0) (f5 4)); have := hb (H.adj (f5 1) (f5 2)); have := hb (H.adj (f5 1) (f5 3))
        have := hb (H.adj (f5 1) (f5 4)); have := hb (H.adj (f5 2) (f5 3)); have := hb (H.adj (f5 2) (f5 4))
        have := hb (H.adj (f5 3) (f5 4))
        omega
      have hm10_eq : Tournament.ofBitmask 5 m10 = H.induced f5 hf5_inj := by
        -- Bitwise equality of the 10 pairs
        have hpair : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool),
            let m := bbit b0 + (bbit b1 <<< 1) + (bbit b2 <<< 2) + (bbit b3 <<< 3) +
                     (bbit b4 <<< 4) + (bbit b5 <<< 5) + (bbit b6 <<< 6) +
                     (bbit b7 <<< 7) + (bbit b8 <<< 8) + (bbit b9 <<< 9)
            (Tournament.ofBitmask 5 m).adj 0 1 = b0 ∧ (Tournament.ofBitmask 5 m).adj 0 2 = b1 ∧
            (Tournament.ofBitmask 5 m).adj 0 3 = b2 ∧ (Tournament.ofBitmask 5 m).adj 0 4 = b3 ∧
            (Tournament.ofBitmask 5 m).adj 1 2 = b4 ∧ (Tournament.ofBitmask 5 m).adj 1 3 = b5 ∧
            (Tournament.ofBitmask 5 m).adj 1 4 = b6 ∧ (Tournament.ofBitmask 5 m).adj 2 3 = b7 ∧
            (Tournament.ofBitmask 5 m).adj 2 4 = b8 ∧ (Tournament.ofBitmask 5 m).adj 3 4 = b9 := by
          decide +kernel
        have hp := hpair (H.adj (f5 0) (f5 1)) (H.adj (f5 0) (f5 2)) (H.adj (f5 0) (f5 3)) (H.adj (f5 0) (f5 4))
          (H.adj (f5 1) (f5 2)) (H.adj (f5 1) (f5 3)) (H.adj (f5 1) (f5 4))
          (H.adj (f5 2) (f5 3)) (H.adj (f5 2) (f5 4)) (H.adj (f5 3) (f5 4))
        have hlt_adj : ∀ i j : Fin 5, i.val < j.val → (Tournament.ofBitmask 5 m10).adj i j = H.adj (f5 i) (f5 j) := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp at hij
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
        have hadj : ∀ i j : Fin 5, (Tournament.ofBitmask 5 m10).adj i j = (H.induced f5 hf5_inj).adj i j := by
          intro i j
          dsimp only [Tournament.induced]
          rcases Nat.lt_trichotomy i.val j.val with h | h | h
          · exact hlt_adj i j h
          · have hij : i = j := Fin.ext h; subst hij; exact ((Tournament.ofBitmask 5 m10).irrefl i).trans (H.irrefl _).symm
          · have hne : i ≠ j := fun heq => by subst heq; omega
            rw [(Tournament.ofBitmask 5 m10).total i j hne, H.total _ _ (hf5_inj.ne hne), hlt_adj j i h]
        rcases h1 : Tournament.ofBitmask 5 m10 with ⟨adj1, irr1, tot1⟩
        rcases h2 : H.induced f5 hf5_inj with ⟨adj2, irr2, tot2⟩
        simp only [Tournament.mk.injEq]
        funext i j
        have := hadj i j
        rw [h1, h2] at this
        exact this
      -- Split on whether `ent == 0`
      set ent := t11MaskTable.getD m10 0
      have hent_goal : t11MaskTable.getD
          (bbit (H.adj (s5.getD 0 0) (s5.getD 1 0)) + (bbit (H.adj (s5.getD 0 0) (s5.getD 2 0)) <<< 1) +
           (bbit (H.adj (s5.getD 0 0) (s5.getD 3 0)) <<< 2) + (bbit (H.adj (s5.getD 0 0) (s5.getD 4 0)) <<< 3) +
           (bbit (H.adj (s5.getD 1 0) (s5.getD 2 0)) <<< 4) + (bbit (H.adj (s5.getD 1 0) (s5.getD 3 0)) <<< 5) +
           (bbit (H.adj (s5.getD 1 0) (s5.getD 4 0)) <<< 6) + (bbit (H.adj (s5.getD 2 0) (s5.getD 3 0)) <<< 7) +
           (bbit (H.adj (s5.getD 2 0) (s5.getD 4 0)) <<< 8) + (bbit (H.adj (s5.getD 3 0) (s5.getD 4 0)) <<< 9)) 0 = ent := rfl
      rw [hent_goal]
      by_cases hent : ent = 0
      · -- No `e` in the fiber can satisfy `isCanonT11 (H|_e)` (else `t11MaskTable_complete` contradicts `ent = 0`)
        have hzero : ∀ e ∈ Finset.univ.filter (fun e : Equiv.Perm (Fin 7) => ({e 5, e 6} : Finset (Fin 7)) = {u, v}),
            isCanonT11 (H.induced e e.injective) = false := by
          intro e he
          by_contra htrue
          have hct : isCanonT11 (H.induced e e.injective) = true := by cases h : isCanonT11 (H.induced e e.injective) <;> simp_all
          rw [isCanonT11_iff] at hct
          have he56 := (Finset.mem_filter.mp he).2
          -- `e 0..4` maps `Fin 5` bijectively into `im(f5)`
          have hU : Finset.univ = insert u (insert v (Finset.univ.image f5)) := by
            apply Eq.symm; apply Finset.eq_univ_of_card
            have hu' : u ∉ insert v (Finset.univ.image f5) := by
              simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
              exact ⟨Fin.ne_of_lt huv, fun k => (hnotuv k).1⟩
            have hv' : v ∉ Finset.univ.image f5 := by
              simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
              exact fun k => (hnotuv k).2
            rw [Finset.card_insert_of_notMem hu', Finset.card_insert_of_notMem hv',
                Finset.card_image_of_injective _ hf5_inj, Finset.card_fin]; simp
          have hpull : ∀ k : Fin 5, ∃ j : Fin 5, e ⟨j.val, by omega⟩ = f5 k := by
            intro k
            have hne5 : e.symm (f5 k) ≠ 5 := fun h => by
              have : f5 k ∈ ({u, v} : Finset (Fin 7)) := by rw [← he56, ← e.apply_symm_apply (f5 k), h]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with h1 | h2; exact (hnotuv k).1 h1; exact (hnotuv k).2 h2
            have hne6 : e.symm (f5 k) ≠ 6 := fun h => by
              have : f5 k ∈ ({u, v} : Finset (Fin 7)) := by rw [← he56, ← e.apply_symm_apply (f5 k), h]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with h1 | h2; exact (hnotuv k).1 h1; exact (hnotuv k).2 h2
            have hlt5 : (e.symm (f5 k)).val < 5 := by
              have := (e.symm (f5 k)).isLt
              have h5' : (e.symm (f5 k)).val ≠ 5 := fun h => hne5 (Fin.ext h)
              have h6' : (e.symm (f5 k)).val ≠ 6 := fun h => hne6 (Fin.ext h)
              omega
            refine ⟨⟨(e.symm (f5 k)).val, hlt5⟩, ?_⟩
            have hfin : (⟨(e.symm (f5 k)).val, by omega⟩ : Fin 7) = e.symm (f5 k) := Fin.ext rfl
            rw [hfin, e.apply_symm_apply]
          choose q hq using hpull
          have hq_inj : Function.Injective q := fun a b hab => hf5_inj (by rw [← hq a, ← hq b, hab])
          let perm5 : Equiv.Perm (Fin 5) := Equiv.ofBijective q (Finite.injective_iff_bijective.mp hq_inj)
          have hm10_perm : m10 = encodeT11Perm' perm5 := by
            unfold encodeT11Perm'
            have hadj5 : ∀ a b : Fin 5, H.adj (f5 a) (f5 b) = (T11.induced perm5 perm5.injective).adj a b := by
              intro a b; rw [← hq a, ← hq b]; exact hct (q a) (q b)
            simp only [m10, bbit, hadj5]
          have hcomp := t11MaskTable_complete' perm5
          rw [← hm10_perm] at hcomp
          exact hcomp hent
        have hent' : (ent == 0) = true := by simp [hent]
        constructor
        · rw [Finset.sum_eq_zero (fun e he => by simp [hzero e he])]; simp only [hent', ↓reduceIte]
        · rw [Finset.sum_eq_zero (fun e he => by simp [hzero e he])]; simp only [hent', ↓reduceIte]
      · -- `ent ≠ 0`: unpack the unique embedding `y : Fin 5 → Fin 7` onto `im(f5)`
        have hchk : checkPackedIso 5 T11 (Tournament.ofBitmask 5 m10) (ent - 1) = true :=
          t11MaskTable_sound' ⟨m10, hm10_lt⟩ hent
        have hent' : (ent == 0) = false := by simp [hent]
        have hiso := isIso_of_checkPackedIso hchk
        rw [hm10_eq] at hiso
        -- Extract concrete unpacked `y : Fin 5 → Fin 7` from `checkPackedIso`
        have hlt5 : ∀ k : Fin 5, unpackPermVal (ent - 1) k.val < 5 := by
          unfold checkPackedIso at hchk
          simp only [List.all_eq_true, List.mem_finRange, forall_true_left] at hchk
          intro k; have hk := hchk k; split_ifs at hk with hpi; exact hpi
        let y : Fin 5 → Fin 7 := fun k => f5 ⟨unpackPermVal (ent - 1) k.val, hlt5 k⟩
        have hy_emb : Tournament.IsEmb T11 H y := by
          unfold checkPackedIso at hchk
          simp only [List.all_eq_true, List.mem_finRange, forall_true_left] at hchk
          have hpair : ∀ i j : Fin 5,
              (if i = j then True else unpackPermVal (ent - 1) i.val ≠ unpackPermVal (ent - 1) j.val) ∧
              T11.adj i j = H.adj (y i) (y j) := by
            intro i j
            have hi := hchk i
            simp only [hlt5 i, ↓reduceDIte, List.all_eq_true, List.mem_finRange, forall_true_left] at hi
            have hij := hi j
            simp only [hlt5 j, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at hij
            refine ⟨?_, ?_⟩
            · by_cases heq : i = j
              · simp [heq]
              · simp only [heq, ↓reduceIte]; have := hij.1; simp only [beq_iff_eq, heq, ↓reduceIte, bne_iff_ne] at this; exact this
            · rw [hij.2, hm10_eq]; rfl
          refine ⟨fun i j hij => ?_, fun i j => (hpair i j).2⟩
          by_contra hne
          have h1 := (hpair i j).1; simp only [hne, ↓reduceIte] at h1
          exact h1 (congrArg Fin.val (hf5_inj hij))
        -- Every `e` in the fiber with `isCanonT11 (H|_e)` MUST satisfy `e k = y k` for all `k : Fin 5`!
        have heq_filter :
            (Finset.univ.filter (fun e : Equiv.Perm (Fin 7) =>
              ({e 5, e 6} : Finset (Fin 7)) = {u, v} ∧ isCanonT11 (H.induced e e.injective) = true)) =
            Finset.univ.filter (fun e : Equiv.Perm (Fin 7) => ∀ k : Fin 5, e ⟨k.val, by omega⟩ = y k) := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨he56, hct⟩
            rw [isCanonT11_iff] at hct
            let g : Fin 5 → Fin 7 := fun k => e ⟨k.val, by omega⟩
            have hg_emb : Tournament.IsEmb T11 H g :=
              ⟨fun a b hab => Fin.ext (by have := congrArg Fin.val (e.injective hab); dsimp at this; omega),
               fun a b => (hct a b).symm⟩
            have hg_img : Finset.image g Finset.univ = Finset.image y Finset.univ := by
              have hsub : ∀ z : Fin 7, z ∈ Finset.image g Finset.univ ↔ z ∉ ({u, v} : Finset (Fin 7)) := by
                intro z; rw [← he56]
                simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or]
                constructor
                · rintro ⟨k, rfl⟩
                  exact ⟨e.injective.ne (fun h => by have hk := k.isLt; have := congrArg Fin.val h; dsimp at this; omega),
                         e.injective.ne (fun h => by have hk := k.isLt; have := congrArg Fin.val h; dsimp at this; omega)⟩
                · rintro ⟨h5, h6⟩
                  have hlt : (e.symm z).val < 5 := by
                    have := (e.symm z).isLt
                    have h5' : (e.symm z).val ≠ 5 := fun h => h5 (by have h' : e.symm z = 5 := Fin.ext h; rw [← h', e.apply_symm_apply])
                    have h6' : (e.symm z).val ≠ 6 := fun h => h6 (by have h' : e.symm z = 6 := Fin.ext h; rw [← h', e.apply_symm_apply])
                    omega
                  refine ⟨⟨(e.symm z).val, hlt⟩, ?_⟩
                  change e ⟨(e.symm z).val, by omega⟩ = z
                  have hf : (⟨(e.symm z).val, by omega⟩ : Fin 7) = e.symm z := Fin.ext rfl
                  rw [hf, e.apply_symm_apply]
              have hsuby : ∀ z : Fin 7, z ∈ Finset.image y Finset.univ → z ∉ ({u, v} : Finset (Fin 7)) := by
                intro z hz; rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact hnotuv ⟨unpackPermVal (ent - 1) k.val, hlt5 k⟩
              apply Finset.eq_of_subset_of_card_le
              · intro z hz
                have hz_not : z ∉ ({u, v} : Finset (Fin 7)) := (hsub z).mp hz
                by_contra hzy
                have hcard_y : (Finset.image y Finset.univ).card = 5 := by
                  rw [Finset.card_image_of_injective _ hy_emb.1, Finset.card_fin]
                have hcard_uv : ({u, v} : Finset (Fin 7)).card = 2 := Finset.card_pair (Fin.ne_of_lt huv)
                have hdisj : Disjoint (Finset.image y Finset.univ) {u, v} :=
                  Finset.disjoint_left.mpr fun w hw => hsuby w hw
                have huniv : Finset.image y Finset.univ ∪ {u, v} = Finset.univ := by
                  apply Finset.eq_univ_of_card; rw [Finset.card_union_of_disjoint hdisj, hcard_y, hcard_uv]; simp
                have hmem : z ∈ Finset.image y Finset.univ ∪ {u, v} := by rw [huniv]; exact Finset.mem_univ z
                rcases Finset.mem_union.mp hmem with h1 | h2
                · exact hzy h1
                · exact hz_not h2
              · rw [Finset.card_image_of_injective _ hg_emb.1, Finset.card_image_of_injective _ hy_emb.1]
            have hgy := emb_T11_unique H hg_emb hy_emb hg_img
            intro k; exact congrFun hgy k
          · intro hey
            refine ⟨?_, ?_⟩
            · -- `{e 5, e 6} = {u, v}` since `e 0..4` fills `Fin 7 \ {u, v}`
              have hdisj : ∀ z : Fin 7, z ∈ ({e 5, e 6} : Finset (Fin 7)) → z ∈ ({u, v} : Finset (Fin 7)) := by
                intro z hz
                have hcard_y : (Finset.image y Finset.univ).card = 5 := by
                  rw [Finset.card_image_of_injective _ hy_emb.1, Finset.card_fin]
                have hdisjy : Disjoint (Finset.image y Finset.univ) {u, v} :=
                  Finset.disjoint_left.mpr fun w hw => by
                    rcases Finset.mem_image.mp hw with ⟨k, _, rfl⟩
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                    exact hnotuv ⟨unpackPermVal (ent - 1) k.val, hlt5 k⟩
                have huniv : Finset.image y Finset.univ ∪ {u, v} = Finset.univ := by
                  apply Finset.eq_univ_of_card
                  rw [Finset.card_union_of_disjoint hdisjy, hcard_y, Finset.card_pair (Fin.ne_of_lt huv)]; simp
                have hmem : z ∈ Finset.image y Finset.univ ∪ {u, v} := by rw [huniv]; exact Finset.mem_univ z
                rcases Finset.mem_union.mp hmem with hyz | huvz
                · exfalso
                  rcases Finset.mem_image.mp hyz with ⟨k, _, rfl⟩
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rw [← hey k] at hz
                  rcases hz with h5 | h6
                  · exact absurd (e.injective h5) (fun h => by have hk := k.isLt; have := congrArg Fin.val h; dsimp at this; omega)
                  · exact absurd (e.injective h6) (fun h => by have hk := k.isLt; have := congrArg Fin.val h; dsimp at this; omega)
                · exact huvz
              apply Finset.eq_of_subset_of_card_le hdisj
              rw [Finset.card_pair (Fin.ne_of_lt huv), Finset.card_pair (e.injective.ne (by decide))]
            · rw [isCanonT11_iff]; intro a b
              change H.adj (e ⟨a.val, by omega⟩) (e ⟨b.val, by omega⟩) = T11.adj a b
              rw [hey a, hey b, hy_emb.2 a b]
        have hcard2 := card_perm_5_fiber y hy_emb.1 u v (Fin.ne_of_lt huv)
          (fun k => (hnotuv ⟨unpackPermVal (ent - 1) k.val, hlt5 k⟩).1)
          (fun k => (hnotuv ⟨unpackPermVal (ent - 1) k.val, hlt5 k⟩).2)
        have hsum1 :
            (∑ e ∈ Finset.univ.filter (fun e : Equiv.Perm (Fin 7) => ({e 5, e 6} : Finset (Fin 7)) = {u, v}),
              if isCanonT11 (H.induced e e.injective) then (1 : Int) else 0) = 2 := by
          rw [← Finset.sum_filter, Finset.filter_filter, heq_filter, Finset.sum_const, hcard2]; norm_num
        have hsum2 :
            (∑ e ∈ Finset.univ.filter (fun e : Equiv.Perm (Fin 7) => ({e 5, e 6} : Finset (Fin 7)) = {u, v}),
              if isCanonT11 (H.induced e e.injective) then canonPairPhi (H.induced e e.injective) else 0) =
              2 * (let pp := ent - 1
                let y0 := s5.getD (pp &&& 7) 0; let y1 := s5.getD ((pp >>> 3) &&& 7) 0
                let y2 := s5.getD ((pp >>> 6) &&& 7) 0; let y3 := s5.getD ((pp >>> 9) &&& 7) 0
                let y4 := s5.getD ((pp >>> 12) &&& 7) 0
                let su := bbit (H.adj u y0) + (bbit (H.adj u y1) <<< 1) + (bbit (H.adj u y2) <<< 2) + (bbit (H.adj u y3) <<< 3) + (bbit (H.adj u y4) <<< 4)
                let sv := bbit (H.adj v y0) + (bbit (H.adj v y1) <<< 1) + (bbit (H.adj v y2) <<< 2) + (bbit (H.adj v y3) <<< 3) + (bbit (H.adj v y4) <<< 4)
                let pu := sigToPart.getD su 7; let pv := sigToPart.getD sv 7
                let gu : Int := if pu < 7 then 1 else 0; let gv : Int := if pv < 7 then 1 else 0
                let bv : Int := (1 - gu) + (1 - gv)
                let ba : Int := if hp : pu < 7 ∧ pv < 7 then if pu ≠ pv ∧ H.adj u v ≠ P7.adj ⟨pu, hp.1⟩ ⟨pv, hp.2⟩ then 1 else 0 else 0
                let same : Int := if pu < 7 ∧ pu = pv then 1 else 0
                let bal : Int := 14 * same - 2 * (gu + gv) + 2
                56 * bv + 700 * ba + 140 * bal) := by
          rw [← Finset.sum_filter, Finset.filter_filter, heq_filter]
          -- Every `e` in the fiber has `(e 5, e 6) = (u, v)` or `(v, u)`, both giving the same `canonPairPhi`!
          have hconst : ∀ e ∈ Finset.univ.filter (fun e : Equiv.Perm (Fin 7) => ∀ k : Fin 5, e ⟨k.val, by omega⟩ = y k),
              canonPairPhi (H.induced e e.injective) =
                (let pp := ent - 1
                 let y0 := s5.getD (pp &&& 7) 0; let y1 := s5.getD ((pp >>> 3) &&& 7) 0
                 let y2 := s5.getD ((pp >>> 6) &&& 7) 0; let y3 := s5.getD ((pp >>> 9) &&& 7) 0
                 let y4 := s5.getD ((pp >>> 12) &&& 7) 0
                 let su := bbit (H.adj u y0) + (bbit (H.adj u y1) <<< 1) + (bbit (H.adj u y2) <<< 2) + (bbit (H.adj u y3) <<< 3) + (bbit (H.adj u y4) <<< 4)
                 let sv := bbit (H.adj v y0) + (bbit (H.adj v y1) <<< 1) + (bbit (H.adj v y2) <<< 2) + (bbit (H.adj v y3) <<< 3) + (bbit (H.adj v y4) <<< 4)
                 let pu := sigToPart.getD su 7; let pv := sigToPart.getD sv 7
                 let gu : Int := if pu < 7 then 1 else 0; let gv : Int := if pv < 7 then 1 else 0
                 let bv : Int := (1 - gu) + (1 - gv)
                 let ba : Int := if hp : pu < 7 ∧ pv < 7 then if pu ≠ pv ∧ H.adj u v ≠ P7.adj ⟨pu, hp.1⟩ ⟨pv, hp.2⟩ then 1 else 0 else 0
                 let same : Int := if pu < 7 ∧ pu = pv then 1 else 0
                 let bal : Int := 14 * same - 2 * (gu + gv) + 2
                 56 * bv + 700 * ba + 140 * bal) := by
            intro e he
            have hey := (Finset.mem_filter.mp he).2
            have he56 : ({e 5, e 6} : Finset (Fin 7)) = {u, v} := by
              have hmem : e ∈ Finset.univ.filter (fun e : Equiv.Perm (Fin 7) =>
                  ({e 5, e 6} : Finset (Fin 7)) = {u, v} ∧ isCanonT11 (H.induced e e.injective) = true) := by
                rw [heq_filter]; exact he
              exact (Finset.mem_filter.mp hmem).2.1
            have h56 : (e 5 = u ∧ e 6 = v) ∨ (e 5 = v ∧ e 6 = u) := by
              have h5 : e 5 ∈ ({u, v} : Finset (Fin 7)) := by rw [← he56]; simp
              have h6 : e 6 ∈ ({u, v} : Finset (Fin 7)) := by rw [← he56]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h5 h6
              have hne : e 5 ≠ e 6 := e.injective.ne (by decide)
              rcases h5 with h5 | h5 <;> rcases h6 with h6 | h6
              · exact absurd (h5.trans h6.symm) hne
              · exact Or.inl ⟨h5, h6⟩
              · exact Or.inr ⟨h5, h6⟩
              · exact absurd (h5.trans h6.symm) hne
            have hyvals : e 0 = s5.getD ((ent - 1) &&& 7) 0 ∧
                e 1 = s5.getD (((ent - 1) >>> 3) &&& 7) 0 ∧
                e 2 = s5.getD (((ent - 1) >>> 6) &&& 7) 0 ∧
                e 3 = s5.getD (((ent - 1) >>> 9) &&& 7) 0 ∧
                e 4 = s5.getD (((ent - 1) >>> 12) &&& 7) 0 := by
              refine ⟨hey 0, hey 1, hey 2, hey 3, hey 4⟩
            rcases h56 with ⟨h5, h6⟩ | ⟨h5, h6⟩
            · unfold canonPairPhi; simp only [Tournament.induced, h5, h6, hyvals.1, hyvals.2.1, hyvals.2.2.1, hyvals.2.2.2.1, hyvals.2.2.2.2]
            · rw [← canonPairPhi_swap56 (H.induced e e.injective)]
              unfold canonPairPhi
              have h0 : Equiv.swap (5 : Fin 7) 6 0 = 0 := by decide
              have h1 : Equiv.swap (5 : Fin 7) 6 1 = 1 := by decide
              have h2 : Equiv.swap (5 : Fin 7) 6 2 = 2 := by decide
              have h3 : Equiv.swap (5 : Fin 7) 6 3 = 3 := by decide
              have h4 : Equiv.swap (5 : Fin 7) 6 4 = 4 := by decide
              dsimp only [Tournament.induced]
              simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, h0, h1, h2, h3, h4,
                h5, h6, hyvals.1, hyvals.2.1, hyvals.2.2.1, hyvals.2.2.2.1, hyvals.2.2.2.2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard2]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
        simp only [hent', Bool.false_eq_true, ↓reduceIte]
        exact ⟨hsum1, hsum2⟩
    -- Sum `hfib` over the 21 pairs `u < v` matching `pairs21` in `hostObjPhi`!
    -- Notice every `e : Perm (Fin 7)` has `{e 5, e 6} = {u, v}` for a unique pair `(u, v)` with `u.val < v.val`.
    let pairs21 : List (Fin 7 × Fin 7) :=
      (List.finRange 7).flatMap fun u =>
        ((List.finRange 7).filter (fun v => u.val < v.val)).map (fun v => (u, v))
    have hpairs_nodup : pairs21.Nodup := by decide
    have hpairs_lt : ∀ uv ∈ pairs21, uv.1.val < uv.2.val := by decide
    have hpairs_cov : ∀ e : Equiv.Perm (Fin 7), ∃! uv ∈ pairs21, ({e 5, e 6} : Finset (Fin 7)) = {uv.1, uv.2} := by
      intro e
      have hne : e 5 ≠ e 6 := e.injective.ne (by decide)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · refine ⟨(e 5, e 6), ⟨?_, rfl⟩, ?_⟩
        · have : ∀ a b : Fin 7, a.val < b.val → (a, b) ∈ pairs21 := by decide
          exact this (e 5) (e 6) hlt
        · rintro ⟨a, b⟩ ⟨hab_mem, hab_eq⟩
          have hab_lt : a.val < b.val := hpairs_lt (a, b) hab_mem
          have ha : a ∈ ({e 5, e 6} : Finset (Fin 7)) := by rw [hab_eq]; simp
          have hb : b ∈ ({e 5, e 6} : Finset (Fin 7)) := by rw [hab_eq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | rfl | omega
      · refine ⟨(e 6, e 5), ⟨?_, Finset.pair_comm (e 5) (e 6)⟩, ?_⟩
        · have : ∀ a b : Fin 7, a.val < b.val → (a, b) ∈ pairs21 := by decide
          exact this (e 6) (e 5) hgt
        · rintro ⟨a, b⟩ ⟨hab_mem, hab_eq⟩
          have hab_lt : a.val < b.val := hpairs_lt (a, b) hab_mem
          have ha : a ∈ ({e 5, e 6} : Finset (Fin 7)) := by rw [hab_eq]; simp
          have hb : b ∈ ({e 5, e 6} : Finset (Fin 7)) := by rw [hab_eq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | rfl | omega
    -- Rewrite `hostObjPhi H` as `List.sum` over `pairs21` and equate term-by-term with `hfib`!
    have hfold_pair : ∀ (l : List (Fin 7 × Fin 7)) (f1 f2 : Fin 7 × Fin 7 → Int) (a b : Int),
        l.foldl (fun (acc : Int × Int) uv => (acc.1 + f1 uv, acc.2 + f2 uv)) (a, b) =
          (a + (l.map f1).sum, b + (l.map f2).sum) := by
      intro l f1 f2; induction l with
      | nil => intro a b; simp
      | cons x xs ih =>
          intro a b; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          rw [ih]; ext <;> ring
    have hsum_biUnion : ∀ (g : Equiv.Perm (Fin 7) → Int),
        (∑ e : Equiv.Perm (Fin 7), g e) =
          ∑ uv ∈ pairs21.toFinset, ∑ e ∈ Finset.univ.filter (fun e : Equiv.Perm (Fin 7) => ({e 5, e 6} : Finset (Fin 7)) = {uv.1, uv.2}), g e := by
      intro g
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl); ext e; simp only [Finset.mem_univ, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_filter, true_and, true_iff]
        rcases hpairs_cov e with ⟨uv, ⟨h1, h2⟩, _⟩; exact ⟨uv, h1, h2⟩
      · intro uv1 huv1 uv2 huv2 hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro e he1 he2
        have h1 := (Finset.mem_filter.mp he1).2
        have h2 := (Finset.mem_filter.mp he2).2
        rcases hpairs_cov e with ⟨uv, _, huniq⟩
        have e1 := huniq uv1 ⟨List.mem_toFinset.mp huv1, h1⟩
        have e2 := huniq uv2 ⟨List.mem_toFinset.mp huv2, h2⟩
        exact hne (e1.trans e2.symm)
    -- Match `hostObjPhi H` with `hfold_pair` and `hfib` without unfolding `pairs21`!
    let g1 : Fin 7 × Fin 7 → Int := fun uv =>
      let u := uv.1; let v := uv.2
      let s5 := ((List.finRange 7).filter (fun w => w != u && w != v)).toArray
      let a0 := s5.getD 0 0; let a1 := s5.getD 1 0; let a2 := s5.getD 2 0
      let a3 := s5.getD 3 0; let a4 := s5.getD 4 0
      let m10 := bbit (H.adj a0 a1) + (bbit (H.adj a0 a2) <<< 1) + (bbit (H.adj a0 a3) <<< 2) + (bbit (H.adj a0 a4) <<< 3) +
        (bbit (H.adj a1 a2) <<< 4) + (bbit (H.adj a1 a3) <<< 5) + (bbit (H.adj a1 a4) <<< 6) +
        (bbit (H.adj a2 a3) <<< 7) + (bbit (H.adj a2 a4) <<< 8) + (bbit (H.adj a3 a4) <<< 9)
      if t11MaskTable.getD m10 0 == 0 then 0 else 1
    let g2 : Fin 7 × Fin 7 → Int := fun uv =>
      let u := uv.1; let v := uv.2
      let s5 := ((List.finRange 7).filter (fun w => w != u && w != v)).toArray
      let a0 := s5.getD 0 0; let a1 := s5.getD 1 0; let a2 := s5.getD 2 0
      let a3 := s5.getD 3 0; let a4 := s5.getD 4 0
      let m10 := bbit (H.adj a0 a1) + (bbit (H.adj a0 a2) <<< 1) + (bbit (H.adj a0 a3) <<< 2) + (bbit (H.adj a0 a4) <<< 3) +
        (bbit (H.adj a1 a2) <<< 4) + (bbit (H.adj a1 a3) <<< 5) + (bbit (H.adj a1 a4) <<< 6) +
        (bbit (H.adj a2 a3) <<< 7) + (bbit (H.adj a2 a4) <<< 8) + (bbit (H.adj a3 a4) <<< 9)
      let ent := t11MaskTable.getD m10 0
      if ent == 0 then 0 else
        let pp := ent - 1
        let y0 := s5.getD (pp &&& 7) 0; let y1 := s5.getD ((pp >>> 3) &&& 7) 0
        let y2 := s5.getD ((pp >>> 6) &&& 7) 0; let y3 := s5.getD ((pp >>> 9) &&& 7) 0
        let y4 := s5.getD ((pp >>> 12) &&& 7) 0
        let su := bbit (H.adj u y0) + (bbit (H.adj u y1) <<< 1) + (bbit (H.adj u y2) <<< 2) + (bbit (H.adj u y3) <<< 3) + (bbit (H.adj u y4) <<< 4)
        let sv := bbit (H.adj v y0) + (bbit (H.adj v y1) <<< 1) + (bbit (H.adj v y2) <<< 2) + (bbit (H.adj v y3) <<< 3) + (bbit (H.adj v y4) <<< 4)
        let pu := sigToPart.getD su 7; let pv := sigToPart.getD sv 7
        let gu : Int := if pu < 7 then 1 else 0; let gv : Int := if pv < 7 then 1 else 0
        let bv : Int := (1 - gu) + (1 - gv)
        let ba : Int := if hp : pu < 7 ∧ pv < 7 then if pu ≠ pv ∧ H.adj u v ≠ P7.adj ⟨pu, hp.1⟩ ⟨pv, hp.2⟩ then 1 else 0 else 0
        let same : Int := if pu < 7 ∧ pu = pv then 1 else 0
        let bal : Int := 14 * same - 2 * (gu + gv) + 2
        56 * bv + 700 * ba + 140 * bal
    have hp7_ba : ∀ (b : Bool) (pu pv : Nat),
        (if pu < 7 && pv < 7 && pu != pv &&
            bbit b != (let d := (pv + 7 - pu) % 7; if d == 1 || d == 2 || d == 4 then 1 else 0) then (1 : Int) else 0) =
        (if hp : pu < 7 ∧ pv < 7 then if pu ≠ pv ∧ b ≠ P7.adj ⟨pu, hp.1⟩ ⟨pv, hp.2⟩ then 1 else 0 else 0) := by
      intro b pu pv
      by_cases hpu : pu < 7
      · by_cases hpv : pv < 7
        · simp only [hpu, hpv, and_self, ↓reduceDIte, decide_true, Bool.true_and]
          change (if (pu != pv && (bbit b != (if (((pv + 7 - pu) % 7 == 1 || (pv + 7 - pu) % 7 == 2 || (pv + 7 - pu) % 7 == 4) = true) then 1 else 0))) = true then (1 : Int) else 0) =
            (if pu ≠ pv ∧ b ≠ ((pv + 7 - pu) % 7 == 1 || (pv + 7 - pu) % 7 == 2 || (pv + 7 - pu) % 7 == 4) then 1 else 0)
          cases b <;> cases ((pv + 7 - pu) % 7 == 1 || (pv + 7 - pu) % 7 == 2 || (pv + 7 - pu) % 7 == 4) <;>
            by_cases hne : pu = pv <;> simp [bbit, hne]
        · simp [hpv]
      · simp [hpu]
    have hsame_eq : ∀ (pu pv : Nat),
        (if pu < 7 && pu == pv then (1 : Int) else 0) = (if pu < 7 ∧ pu = pv then 1 else 0) := by
      intro pu pv; by_cases h1 : pu < 7 <;> by_cases h2 : pu = pv <;> simp [h1, h2]
    have hhost_fold : hostObjPhi H =
        pairs21.foldl (fun (acc : Int × Int) (uv : Fin 7 × Fin 7) =>
          let u := uv.1; let v := uv.2
          let s5 := ((List.finRange 7).filter (fun w => w != u && w != v)).toArray
          let a0 := s5.getD 0 0; let a1 := s5.getD 1 0; let a2 := s5.getD 2 0
          let a3 := s5.getD 3 0; let a4 := s5.getD 4 0
          let m10 : Nat :=
            bbit (H.adj a0 a1) + (bbit (H.adj a0 a2) <<< 1) + (bbit (H.adj a0 a3) <<< 2) + (bbit (H.adj a0 a4) <<< 3) +
            (bbit (H.adj a1 a2) <<< 4) + (bbit (H.adj a1 a3) <<< 5) + (bbit (H.adj a1 a4) <<< 6) +
            (bbit (H.adj a2 a3) <<< 7) + (bbit (H.adj a2 a4) <<< 8) + (bbit (H.adj a3 a4) <<< 9)
          let ent := t11MaskTable.getD m10 0
          if ent == 0 then acc
          else
            let pp := ent - 1
            let y0 := s5.getD (pp &&& 7) 0
            let y1 := s5.getD ((pp >>> 3) &&& 7) 0
            let y2 := s5.getD ((pp >>> 6) &&& 7) 0
            let y3 := s5.getD ((pp >>> 9) &&& 7) 0
            let y4 := s5.getD ((pp >>> 12) &&& 7) 0
            let su := bbit (H.adj u y0) + (bbit (H.adj u y1) <<< 1) + (bbit (H.adj u y2) <<< 2) + (bbit (H.adj u y3) <<< 3) + (bbit (H.adj u y4) <<< 4)
            let sv := bbit (H.adj v y0) + (bbit (H.adj v y1) <<< 1) + (bbit (H.adj v y2) <<< 2) + (bbit (H.adj v y3) <<< 3) + (bbit (H.adj v y4) <<< 4)
            let pu := sigToPart.getD su 7
            let pv := sigToPart.getD sv 7
            let gu : Int := if pu < 7 then 1 else 0
            let gv : Int := if pv < 7 then 1 else 0
            let bv : Int := (1 - gu) + (1 - gv)
            let ba : Int := if pu < 7 && pv < 7 && pu != pv && bbit (H.adj u v) != (let d := (pv + 7 - pu) % 7; if d == 1 || d == 2 || d == 4 then 1 else 0) then 1 else 0
            let same : Int := if pu < 7 && pu == pv then 1 else 0
            let bal : Int := 14 * same - 2 * (gu + gv) + 2
            (acc.1 + 1, acc.2 + (56 * bv + 700 * ba + 140 * bal))) (0, 0) := rfl
    have hstep_host : ∀ (acc : Int × Int) (uv : Fin 7 × Fin 7),
        (let u := uv.1; let v := uv.2
         let s5 := ((List.finRange 7).filter (fun w => w != u && w != v)).toArray
         let a0 := s5.getD 0 0; let a1 := s5.getD 1 0; let a2 := s5.getD 2 0
         let a3 := s5.getD 3 0; let a4 := s5.getD 4 0
         let m10 : Nat :=
           bbit (H.adj a0 a1) + (bbit (H.adj a0 a2) <<< 1) + (bbit (H.adj a0 a3) <<< 2) + (bbit (H.adj a0 a4) <<< 3) +
           (bbit (H.adj a1 a2) <<< 4) + (bbit (H.adj a1 a3) <<< 5) + (bbit (H.adj a1 a4) <<< 6) +
           (bbit (H.adj a2 a3) <<< 7) + (bbit (H.adj a2 a4) <<< 8) + (bbit (H.adj a3 a4) <<< 9)
         let ent := t11MaskTable.getD m10 0
         if ent == 0 then acc
         else
           let pp := ent - 1
           let y0 := s5.getD (pp &&& 7) 0
           let y1 := s5.getD ((pp >>> 3) &&& 7) 0
           let y2 := s5.getD ((pp >>> 6) &&& 7) 0
           let y3 := s5.getD ((pp >>> 9) &&& 7) 0
           let y4 := s5.getD ((pp >>> 12) &&& 7) 0
           let su := bbit (H.adj u y0) + (bbit (H.adj u y1) <<< 1) + (bbit (H.adj u y2) <<< 2) + (bbit (H.adj u y3) <<< 3) + (bbit (H.adj u y4) <<< 4)
           let sv := bbit (H.adj v y0) + (bbit (H.adj v y1) <<< 1) + (bbit (H.adj v y2) <<< 2) + (bbit (H.adj v y3) <<< 3) + (bbit (H.adj v y4) <<< 4)
           let pu := sigToPart.getD su 7
           let pv := sigToPart.getD sv 7
           let gu : Int := if pu < 7 then 1 else 0
           let gv : Int := if pv < 7 then 1 else 0
           let bv : Int := (1 - gu) + (1 - gv)
           let ba : Int := if pu < 7 && pv < 7 && pu != pv && bbit (H.adj u v) != (let d := (pv + 7 - pu) % 7; if d == 1 || d == 2 || d == 4 then 1 else 0) then 1 else 0
           let same : Int := if pu < 7 && pu == pv then 1 else 0
           let bal : Int := 14 * same - 2 * (gu + gv) + 2
           (acc.1 + 1, acc.2 + (56 * bv + 700 * ba + 140 * bal))) =
        (acc.1 + g1 uv, acc.2 + g2 uv) := by
      intro acc uv; dsimp only [g1, g2]
      set s5 := ((List.finRange 7).filter (fun w => w != uv.1 && w != uv.2)).toArray
      set m10 :=
        bbit (H.adj (s5.getD 0 0) (s5.getD 1 0)) + (bbit (H.adj (s5.getD 0 0) (s5.getD 2 0)) <<< 1) +
        (bbit (H.adj (s5.getD 0 0) (s5.getD 3 0)) <<< 2) + (bbit (H.adj (s5.getD 0 0) (s5.getD 4 0)) <<< 3) +
        (bbit (H.adj (s5.getD 1 0) (s5.getD 2 0)) <<< 4) + (bbit (H.adj (s5.getD 1 0) (s5.getD 3 0)) <<< 5) +
        (bbit (H.adj (s5.getD 1 0) (s5.getD 4 0)) <<< 6) + (bbit (H.adj (s5.getD 2 0) (s5.getD 3 0)) <<< 7) +
        (bbit (H.adj (s5.getD 2 0) (s5.getD 4 0)) <<< 8) + (bbit (H.adj (s5.getD 3 0) (s5.getD 4 0)) <<< 9)
      set ent := t11MaskTable.getD m10 0
      cases h : (ent == 0)
      · simp only [Bool.false_eq_true, ↓reduceIte, hp7_ba, hsame_eq]
      · simp only [↓reduceIte, add_zero]
    have hhost_eq : hostObjPhi H = ((pairs21.map g1).sum, (pairs21.map g2).sum) := by
      rw [hhost_fold]; simp only [hstep_host]; rw [hfold_pair, zero_add, zero_add]
    have hlist_toFinset : ∀ (f : Fin 7 × Fin 7 → Int), (pairs21.map f).sum = ∑ uv ∈ pairs21.toFinset, f uv := fun f => by
      rw [← List.sum_toFinset _ hpairs_nodup]
    constructor
    · rw [hsum_biUnion]
      have h1 : ∀ uv ∈ pairs21.toFinset,
          (∑ e ∈ Finset.univ.filter (fun e : Equiv.Perm (Fin 7) => ({e 5, e 6} : Finset (Fin 7)) = {uv.1, uv.2}),
            if isCanonT11 (H.induced e e.injective) then (1 : Int) else 0) = 2 * g1 uv := by
        intro uv huv
        have hlt := hpairs_lt uv (List.mem_toFinset.mp huv)
        have hf := (hfib uv.1 uv.2 hlt).1
        rw [hf]; dsimp only [g1]; split_ifs <;> ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, ← hlist_toFinset]
      exact congrArg (2 * ·) (congrArg Prod.fst hhost_eq).symm
    · rw [hsum_biUnion]
      have h2 : ∀ uv ∈ pairs21.toFinset,
          (∑ e ∈ Finset.univ.filter (fun e : Equiv.Perm (Fin 7) => ({e 5, e 6} : Finset (Fin 7)) = {uv.1, uv.2}),
            if isCanonT11 (H.induced e e.injective) then canonPairPhi (H.induced e e.injective) else 0) = 2 * g2 uv := by
        intro uv huv
        have hlt := hpairs_lt uv (List.mem_toFinset.mp huv)
        have hf := (hfib uv.1 uv.2 hlt).2
        rw [hf]; dsimp only [g2]; split_ifs <;> ring
      rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, ← hlist_toFinset]
      exact congrArg (2 * ·) (congrArg Prod.snd hhost_eq).symm
  -- Piece 2: block 0 (`∑ e, canonBlk0 (H|_e) = 36 * block0Dot H`)
  have hblk0 : (∑ e : Equiv.Perm (Fin 7), canonBlk0 (H.induced e e.injective)) = 36 * block0Dot H := by
    -- Partition `Perm (Fin 7)` by `(p0 = e 0, unordered 3+3 split of Fin 7 \ {p0})`, i.e., `Fin 7 × splits3List` (70 fibers of size 72!)
    let pairs70 : List (Fin 7 × ((Nat × Nat × Nat) × (Nat × Nat × Nat))) :=
      (List.finRange 7).flatMap fun p0 =>
        let splits3 : List ((Nat × Nat × Nat) × (Nat × Nat × Nat)) := [
          ((0,1,2), (3,4,5)), ((0,1,3), (2,4,5)), ((0,1,4), (2,3,5)), ((0,1,5), (2,3,4)),
          ((0,2,3), (1,4,5)), ((0,2,4), (1,3,5)), ((0,2,5), (1,3,4)),
          ((0,3,4), (1,2,5)), ((0,3,5), (1,2,4)), ((0,4,5), (1,2,3))]
        splits3.map fun sp => (p0, sp)
    let rem6 (p0 : Fin 7) := ((List.finRange 7).filter (fun w => w != p0)).toArray
    let setA (p0 : Fin 7) (sp : (Nat × Nat × Nat) × (Nat × Nat × Nat)) : Finset (Fin 7) :=
      {(rem6 p0).getD sp.1.1 0, (rem6 p0).getD sp.1.2.1 0, (rem6 p0).getD sp.1.2.2 0}
    let setB (p0 : Fin 7) (sp : (Nat × Nat × Nat) × (Nat × Nat × Nat)) : Finset (Fin 7) :=
      {(rem6 p0).getD sp.2.1 0, (rem6 p0).getD sp.2.2.1 0, (rem6 p0).getD sp.2.2.2 0}
    have h70_nodup : pairs70.Nodup := by decide
    have h70_props : ∀ x ∈ pairs70,
        let p0 := x.1; let sp := x.2
        let r := rem6 p0
        let a1 := r.getD sp.1.1 0; let a2 := r.getD sp.1.2.1 0; let a3 := r.getD sp.1.2.2 0
        let b1 := r.getD sp.2.1 0; let b2 := r.getD sp.2.2.1 0; let b3 := r.getD sp.2.2.2 0
        a1 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a3 ∧ b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧
        (setA p0 sp).card = 3 ∧ (setB p0 sp).card = 3 ∧
        p0 ∉ setA p0 sp ∧ p0 ∉ setB p0 sp ∧ Disjoint (setA p0 sp) (setB p0 sp) := by
      decide +kernel
    have h70_cov : ∀ (p0 : Fin 7) (V1 V2 : Finset (Fin 7)),
        V1.card = 3 → V2.card = 3 → p0 ∉ V1 → p0 ∉ V2 → Disjoint V1 V2 →
        ∃! x ∈ pairs70, x.1 = p0 ∧ ((setA x.1 x.2 = V1 ∧ setB x.1 x.2 = V2) ∨ (setA x.1 x.2 = V2 ∧ setB x.1 x.2 = V1)) := by
      -- Purely finite statement on `Fin 7`! Check via `setA` containing `rem6 p0 0`:
      intro p0 V1 V2 h1 h2 hp1 hp2 hd
      have hmin : (rem6 p0).getD 0 0 ∈ V1 ∪ V2 := by
        have hne : ∀ q : Fin 7, ((List.finRange 7).filter (fun w => w != q)).toArray.getD 0 0 ≠ q := by decide
        have hU : insert p0 (V1 ∪ V2) = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [Finset.card_insert_of_notMem (by simp [hp1, hp2]), Finset.card_union_of_disjoint hd, h1, h2]; simp
        have hm : (rem6 p0).getD 0 0 ∈ insert p0 (V1 ∪ V2) := by rw [hU]; exact Finset.mem_univ _
        rcases Finset.mem_insert.mp hm with h | h
        · exact absurd h (hne p0)
        · exact h
      let splits3L : List ((Nat × Nat × Nat) × (Nat × Nat × Nat)) :=
        [((0,1,2),(3,4,5)),((0,1,3),(2,4,5)),((0,1,4),(2,3,5)),((0,1,5),(2,3,4)),
         ((0,2,3),(1,4,5)),((0,2,4),(1,3,5)),((0,2,5),(1,3,4)),
         ((0,3,4),(1,2,5)),((0,3,5),(1,2,4)),((0,4,5),(1,2,3))]
      have huniq_sp : ∀ (p : Fin 7) (S : Finset (Fin 7)), S.card = 3 → p ∉ S → (rem6 p).getD 0 0 ∈ S →
          ∃! sp ∈ splits3L, setA p sp = S := by
        have hfilt : ∀ (p : Fin 7) (S : Finset (Fin 7)), S.card = 3 → p ∉ S → (rem6 p).getD 0 0 ∈ S →
            (splits3L.filter (fun sp => decide (setA p sp = S))).length = 1 := by
          decide +kernel
        intro p S hSc hpS h0S
        have hlen := hfilt p S hSc hpS h0S
        cases hf : splits3L.filter (fun sp => decide (setA p sp = S)) with
        | nil => simp [hf] at hlen
        | cons sp tl =>
          cases ht : tl with
          | cons _ _ => simp [hf, ht] at hlen
          | nil =>
            have hmem : sp ∈ splits3L.filter (fun sp => decide (setA p sp = S)) := by rw [hf]; simp
            rcases List.mem_filter.mp hmem with ⟨hsp_in, hsp_dec⟩
            refine ⟨sp, ⟨hsp_in, of_decide_eq_true hsp_dec⟩, ?_⟩
            rintro sp' ⟨hsp'_in, hsp'_eq⟩
            have hmem' : sp' ∈ splits3L.filter (fun sp => decide (setA p sp = S)) :=
              List.mem_filter.mpr ⟨hsp'_in, decide_eq_true hsp'_eq⟩
            rw [hf, ht] at hmem'
            exact List.mem_singleton.mp hmem'
      have hcompl : ∀ (p : Fin 7) (sp : (Nat × Nat × Nat) × (Nat × Nat × Nat)),
          (p, sp) ∈ pairs70 → ∀ (A B : Finset (Fin 7)),
            A.card = 3 → B.card = 3 → p ∉ A → p ∉ B → Disjoint A B → setA p sp = A → setB p sp = B := by
        intro p sp hmem A B hA hB hpA hpB hdAB hEqA
        have hpr := h70_props (p, sp) hmem
        have hU1 : insert p (setA p sp ∪ setB p sp) = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [Finset.card_insert_of_notMem (by simp [hpr.2.2.2.2.2.2.2.2.1, hpr.2.2.2.2.2.2.2.2.2.1]),
              Finset.card_union_of_disjoint hpr.2.2.2.2.2.2.2.2.2.2, hpr.2.2.2.2.2.2.1, hpr.2.2.2.2.2.2.2.1]; simp
        have hU2 : insert p (A ∪ B) = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [Finset.card_insert_of_notMem (by simp [hpA, hpB]), Finset.card_union_of_disjoint hdAB, hA, hB]; simp
        ext z; constructor
        · intro hz
          have hz1 : z ≠ p := fun h => hpr.2.2.2.2.2.2.2.2.2.1 (h ▸ hz)
          have hz2 : z ∉ A := by rw [← hEqA]; exact Finset.disjoint_right.mp hpr.2.2.2.2.2.2.2.2.2.2 hz
          have hm : z ∈ insert p (A ∪ B) := by rw [hU2]; exact Finset.mem_univ z
          simpa [hz1, hz2] using hm
        · intro hz
          have hz1 : z ≠ p := fun h => hpB (h ▸ hz)
          have hz2 : z ∉ setA p sp := by rw [hEqA]; exact Finset.disjoint_right.mp hdAB hz
          have hm : z ∈ insert p (setA p sp ∪ setB p sp) := by rw [hU1]; exact Finset.mem_univ z
          simpa [hz1, hz2] using hm
      have hmem_in_A : ∀ x ∈ pairs70, (rem6 x.1).getD 0 0 ∈ setA x.1 x.2 := by decide +kernel
      rcases Finset.mem_union.mp hmin with hm1 | hm2
      · rcases huniq_sp p0 V1 h1 hp1 hm1 with ⟨sp, ⟨hsp_mem, hsp_eq⟩, hsp_u⟩
        have hmem70 : (p0, sp) ∈ pairs70 := by
          simp only [pairs70, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
          exact ⟨p0, sp, hsp_mem, rfl⟩
        refine ⟨(p0, sp), ⟨hmem70, rfl, Or.inl ⟨hsp_eq, hcompl p0 sp hmem70 V1 V2 h1 h2 hp1 hp2 hd hsp_eq⟩⟩, ?_⟩
        rintro ⟨p', sp'⟩ ⟨hmem', hp', hcase⟩
        dsimp only at hp'; rw [hp'] at hmem' hcase ⊢
        have hsp'_mem : sp' ∈ splits3L := by
          simp only [pairs70, splits3L, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, Prod.mk.injEq] at hmem' ⊢
          rcases hmem' with ⟨_, s, hs, _, rfl⟩; exact hs
        rcases hcase with ⟨hA, _⟩ | ⟨hA, _⟩
        · exact Prod.ext rfl (hsp_u sp' ⟨hsp'_mem, hA⟩)
        · exfalso; have h0 := hmem_in_A (p0, sp') hmem'; rw [hA] at h0
          exact Finset.disjoint_left.mp hd hm1 h0
      · rcases huniq_sp p0 V2 h2 hp2 hm2 with ⟨sp, ⟨hsp_mem, hsp_eq⟩, hsp_u⟩
        have hmem70 : (p0, sp) ∈ pairs70 := by
          simp only [pairs70, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
          exact ⟨p0, sp, hsp_mem, rfl⟩
        refine ⟨(p0, sp), ⟨hmem70, rfl, Or.inr ⟨hsp_eq, hcompl p0 sp hmem70 V2 V1 h2 h1 hp2 hp1 hd.symm hsp_eq⟩⟩, ?_⟩
        rintro ⟨p', sp'⟩ ⟨hmem', hp', hcase⟩
        dsimp only at hp'; rw [hp'] at hmem' hcase ⊢
        have hsp'_mem : sp' ∈ splits3L := by
          simp only [pairs70, splits3L, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, Prod.mk.injEq] at hmem' ⊢
          rcases hmem' with ⟨_, s, hs, _, rfl⟩; exact hs
        rcases hcase with ⟨hA, _⟩ | ⟨hA, _⟩
        · exfalso; have h0 := hmem_in_A (p0, sp') hmem'; rw [hA] at h0
          exact Finset.disjoint_right.mp hd hm2 h0
        · exact Prod.ext rfl (hsp_u sp' ⟨hsp'_mem, hA⟩)
    -- Now sum `canonBlk0 (H|_e)` fiberwise over `pairs70.toFinset`!
    let fib70 (x : Fin 7 × ((Nat × Nat × Nat) × (Nat × Nat × Nat))) : Finset (Equiv.Perm (Fin 7)) :=
      Finset.univ.filter fun e => e 0 = x.1 ∧
        ((({e 1, e 2, e 3} : Finset (Fin 7)) = setA x.1 x.2 ∧ ({e 4, e 5, e 6} : Finset (Fin 7)) = setB x.1 x.2) ∨
         (({e 1, e 2, e 3} : Finset (Fin 7)) = setB x.1 x.2 ∧ ({e 4, e 5, e 6} : Finset (Fin 7)) = setA x.1 x.2))
    have hbiU : (∑ e : Equiv.Perm (Fin 7), canonBlk0 (H.induced e e.injective)) =
        ∑ x ∈ pairs70.toFinset, ∑ e ∈ fib70 x, canonBlk0 (H.induced e e.injective) := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl); ext e
        simp only [Finset.mem_univ, Finset.mem_biUnion, List.mem_toFinset, fib70, Finset.mem_filter, true_and, true_iff]
        have h1 : ({e 1, e 2, e 3} : Finset (Fin 7)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [e.injective.ne]
        have h2 : ({e 4, e 5, e 6} : Finset (Fin 7)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [e.injective.ne]
        have hp1 : e 0 ∉ ({e 1, e 2, e 3} : Finset (Fin 7)) := by simp [e.injective.ne]
        have hp2 : e 0 ∉ ({e 4, e 5, e 6} : Finset (Fin 7)) := by simp [e.injective.ne]
        have hd : Disjoint ({e 1, e 2, e 3} : Finset (Fin 7)) {e 4, e 5, e 6} := by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
          rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with h | h | h <;> exact absurd (e.injective h) (by decide)
        rcases h70_cov (e 0) {e 1, e 2, e 3} {e 4, e 5, e 6} h1 h2 hp1 hp2 hd with ⟨x, ⟨hx, hxp, hxc⟩, _⟩
        exact ⟨x, hx, hxp.symm, hxc.imp (fun h => ⟨h.1.symm, h.2.symm⟩) (fun h => ⟨h.2.symm, h.1.symm⟩)⟩
      · intro x hx y hy hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro e hex hey
        have h1 : ({e 1, e 2, e 3} : Finset (Fin 7)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [e.injective.ne]
        have h2 : ({e 4, e 5, e 6} : Finset (Fin 7)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [e.injective.ne]
        have hp1 : e 0 ∉ ({e 1, e 2, e 3} : Finset (Fin 7)) := by simp [e.injective.ne]
        have hp2 : e 0 ∉ ({e 4, e 5, e 6} : Finset (Fin 7)) := by simp [e.injective.ne]
        have hd : Disjoint ({e 1, e 2, e 3} : Finset (Fin 7)) {e 4, e 5, e 6} := by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
          rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with h | h | h <;> exact absurd (e.injective h) (by decide)
        rcases h70_cov (e 0) {e 1, e 2, e 3} {e 4, e 5, e 6} h1 h2 hp1 hp2 hd with ⟨z, _, hu⟩
        have hx' := (Finset.mem_filter.mp hex).2
        have hy' := (Finset.mem_filter.mp hey).2
        have ex := hu x ⟨List.mem_toFinset.mp hx, hx'.1.symm, hx'.2.imp (fun h => ⟨h.1.symm, h.2.symm⟩) (fun h => ⟨h.2.symm, h.1.symm⟩)⟩
        have ey := hu y ⟨List.mem_toFinset.mp hy, hy'.1.symm, hy'.2.imp (fun h => ⟨h.1.symm, h.2.symm⟩) (fun h => ⟨h.2.symm, h.1.symm⟩)⟩
        exact hne (ex.trans ey.symm)
    rw [hbiU]
    -- Each fiber `fib70 x` is the disjoint union of two size-36 fibers, and `canonBlk0` is constant on `fib70 x`!
    have hfib_eval : ∀ x ∈ pairs70.toFinset,
        (∑ e ∈ fib70 x, canonBlk0 (H.induced e e.injective)) =
          36 * (let p0 := x.1; let sp := x.2; let r := rem6 p0
                let a1 := r.getD sp.1.1 0; let a2 := r.getD sp.1.2.1 0; let a3 := r.getD sp.1.2.2 0
                let b1 := r.getD sp.2.1 0; let b2 := r.getD sp.2.2.1 0; let b3 := r.getD sp.2.2.2 0
                let m1 := bbit (H.adj p0 a1) + (bbit (H.adj p0 a2) <<< 1) + (bbit (H.adj p0 a3) <<< 2) +
                          (bbit (H.adj a1 a2) <<< 3) + (bbit (H.adj a1 a3) <<< 4) + (bbit (H.adj a2 a3) <<< 5)
                let m2 := bbit (H.adj p0 b1) + (bbit (H.adj p0 b2) <<< 1) + (bbit (H.adj p0 b3) <<< 2) +
                          (bbit (H.adj b1 b2) <<< 3) + (bbit (H.adj b1 b3) <<< 4) + (bbit (H.adj b2 b3) <<< 5)
                blkVecs0.foldl (fun s v => s + 2 * (v.getD (blk0Cls.getD m1 0) 0) * (v.getD (blk0Cls.getD m2 0) 0)) 0) := by
      intro x hx
      have hpr := h70_props x (List.mem_toFinset.mp hx)
      rcases hpr with ⟨ha12, ha13, ha23, hb12, hb13, hb23, hcA, hcB, hpA, hpB, hdAB⟩
      let F1 := Finset.univ.filter fun e : Equiv.Perm (Fin 7) =>
        e 0 = x.1 ∧ ({e 1, e 2, e 3} : Finset (Fin 7)) = setA x.1 x.2 ∧ ({e 4, e 5, e 6} : Finset (Fin 7)) = setB x.1 x.2
      let F2 := Finset.univ.filter fun e : Equiv.Perm (Fin 7) =>
        e 0 = x.1 ∧ ({e 1, e 2, e 3} : Finset (Fin 7)) = setB x.1 x.2 ∧ ({e 4, e 5, e 6} : Finset (Fin 7)) = setA x.1 x.2
      have hdisjF : Disjoint F1 F2 := by
        rw [Finset.disjoint_left]; intro e h1 h2
        have eqAB : setA x.1 x.2 = setB x.1 x.2 := (Finset.mem_filter.mp h1).2.2.1.symm.trans (Finset.mem_filter.mp h2).2.2.1
        have hne : (setA x.1 x.2).Nonempty := Finset.card_pos.mp (by omega)
        rcases hne with ⟨z, hz⟩
        exact Finset.disjoint_left.mp hdAB hz (eqAB ▸ hz)
      have hunionF : fib70 x = F1 ∪ F2 := by
        ext e; simp only [fib70, F1, F2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact and_or_left
      have hcardF1 := card_perm_blk0_fiber x.1 (setA x.1 x.2) (setB x.1 x.2) hcA hcB hpA hpB hdAB
      have hcardF2 := card_perm_blk0_fiber x.1 (setB x.1 x.2) (setA x.1 x.2) hcB hcA hpB hpA hdAB.symm
      rw [hunionF, Finset.sum_union hdisjF, dotVecs_eq_two_sum]
      have hconst1 : ∀ e ∈ F1, canonBlk0 (H.induced e e.injective) =
          ∑ r : Fin blkVecs0.size,
            (blkVecs0[r].getD (blk0Cls.getD (bbit (H.adj x.1 ((rem6 x.1).getD x.2.1.1 0)) + (bbit (H.adj x.1 ((rem6 x.1).getD x.2.1.2.1 0)) <<< 1) + (bbit (H.adj x.1 ((rem6 x.1).getD x.2.1.2.2 0)) <<< 2) + (bbit (H.adj ((rem6 x.1).getD x.2.1.1 0) ((rem6 x.1).getD x.2.1.2.1 0)) <<< 3) + (bbit (H.adj ((rem6 x.1).getD x.2.1.1 0) ((rem6 x.1).getD x.2.1.2.2 0)) <<< 4) + (bbit (H.adj ((rem6 x.1).getD x.2.1.2.1 0) ((rem6 x.1).getD x.2.1.2.2 0)) <<< 5)) 0) 0) *
            (blkVecs0[r].getD (blk0Cls.getD (bbit (H.adj x.1 ((rem6 x.1).getD x.2.2.1 0)) + (bbit (H.adj x.1 ((rem6 x.1).getD x.2.2.2.1 0)) <<< 1) + (bbit (H.adj x.1 ((rem6 x.1).getD x.2.2.2.2 0)) <<< 2) + (bbit (H.adj ((rem6 x.1).getD x.2.2.1 0) ((rem6 x.1).getD x.2.2.2.1 0)) <<< 3) + (bbit (H.adj ((rem6 x.1).getD x.2.2.1 0) ((rem6 x.1).getD x.2.2.2.2 0)) <<< 4) + (bbit (H.adj ((rem6 x.1).getD x.2.2.2.1 0) ((rem6 x.1).getD x.2.2.2.2 0)) <<< 5)) 0) 0) := by
        intro e he
        have he' := (Finset.mem_filter.mp he).2
        unfold canonBlk0 canonBlk0Val; refine Finset.sum_congr rfl fun r _ => ?_
        simp only [Tournament.induced, he'.1]
        rw [blk0Cls_perm_inv H x.1 (e 1) (e 2) (e 3) _ _ _ he'.2.1 (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide)) ha12 ha13 ha23]
        rw [blk0Cls_perm_inv H x.1 (e 4) (e 5) (e 6) _ _ _ he'.2.2 (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide)) hb12 hb13 hb23]
      have hconst2 : ∀ e ∈ F2, canonBlk0 (H.induced e e.injective) =
          ∑ r : Fin blkVecs0.size,
            (blkVecs0[r].getD (blk0Cls.getD (bbit (H.adj x.1 ((rem6 x.1).getD x.2.1.1 0)) + (bbit (H.adj x.1 ((rem6 x.1).getD x.2.1.2.1 0)) <<< 1) + (bbit (H.adj x.1 ((rem6 x.1).getD x.2.1.2.2 0)) <<< 2) + (bbit (H.adj ((rem6 x.1).getD x.2.1.1 0) ((rem6 x.1).getD x.2.1.2.1 0)) <<< 3) + (bbit (H.adj ((rem6 x.1).getD x.2.1.1 0) ((rem6 x.1).getD x.2.1.2.2 0)) <<< 4) + (bbit (H.adj ((rem6 x.1).getD x.2.1.2.1 0) ((rem6 x.1).getD x.2.1.2.2 0)) <<< 5)) 0) 0) *
            (blkVecs0[r].getD (blk0Cls.getD (bbit (H.adj x.1 ((rem6 x.1).getD x.2.2.1 0)) + (bbit (H.adj x.1 ((rem6 x.1).getD x.2.2.2.1 0)) <<< 1) + (bbit (H.adj x.1 ((rem6 x.1).getD x.2.2.2.2 0)) <<< 2) + (bbit (H.adj ((rem6 x.1).getD x.2.2.1 0) ((rem6 x.1).getD x.2.2.2.1 0)) <<< 3) + (bbit (H.adj ((rem6 x.1).getD x.2.2.1 0) ((rem6 x.1).getD x.2.2.2.2 0)) <<< 4) + (bbit (H.adj ((rem6 x.1).getD x.2.2.2.1 0) ((rem6 x.1).getD x.2.2.2.2 0)) <<< 5)) 0) 0) := by
        intro e he
        have he' := (Finset.mem_filter.mp he).2
        unfold canonBlk0 canonBlk0Val; refine Finset.sum_congr rfl fun r _ => ?_
        simp only [Tournament.induced, he'.1]
        rw [blk0Cls_perm_inv H x.1 (e 1) (e 2) (e 3) _ _ _ he'.2.1 (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide)) hb12 hb13 hb23]
        rw [blk0Cls_perm_inv H x.1 (e 4) (e 5) (e 6) _ _ _ he'.2.2 (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide)) ha12 ha13 ha23]
        ring
      rw [Finset.sum_congr rfl hconst1, Finset.sum_congr rfl hconst2, Finset.sum_const, Finset.sum_const, hcardF1, hcardF2]
      simp only [nsmul_eq_mul]; push_cast; ring
    rw [Finset.sum_congr rfl hfib_eval, ← Finset.mul_sum, List.sum_toFinset _ h70_nodup]
    congr 1
    -- Match `block0Dot H` foldl with `(pairs70.map ...).sum`
    let splits3 : List ((Nat × Nat × Nat) × (Nat × Nat × Nat)) := [
      ((0,1,2), (3,4,5)), ((0,1,3), (2,4,5)), ((0,1,4), (2,3,5)), ((0,1,5), (2,3,4)),
      ((0,2,3), (1,4,5)), ((0,2,4), (1,3,5)), ((0,2,5), (1,3,4)),
      ((0,3,4), (1,2,5)), ((0,3,5), (1,2,4)), ((0,4,5), (1,2,3))]
    have houter0 : block0Dot H =
        (List.finRange 7).foldl (fun acc p0 =>
          let rem := rem6 p0
          splits3.foldl (fun acc2 sp =>
            let a1 := rem.getD sp.1.1 0; let a2 := rem.getD sp.1.2.1 0; let a3 := rem.getD sp.1.2.2 0
            let b1 := rem.getD sp.2.1 0; let b2 := rem.getD sp.2.2.1 0; let b3 := rem.getD sp.2.2.2 0
            let m1 := bbit (H.adj p0 a1) + (bbit (H.adj p0 a2) <<< 1) + (bbit (H.adj p0 a3) <<< 2) +
                      (bbit (H.adj a1 a2) <<< 3) + (bbit (H.adj a1 a3) <<< 4) + (bbit (H.adj a2 a3) <<< 5)
            let m2 := bbit (H.adj p0 b1) + (bbit (H.adj p0 b2) <<< 1) + (bbit (H.adj p0 b3) <<< 2) +
                      (bbit (H.adj b1 b2) <<< 3) + (bbit (H.adj b1 b3) <<< 4) + (bbit (H.adj b2 b3) <<< 5)
            acc2 + blkVecs0.foldl (fun (s : Int) v => s + 2 * (v.getD (blk0Cls.getD m1 0) 0) * (v.getD (blk0Cls.getD m2 0) 0)) 0) acc) 0 := rfl
    rw [houter0]
    have hinner0 : ∀ (acc : Int) (p0 : Fin 7),
        (let rem := rem6 p0
         splits3.foldl (fun acc2 sp =>
           let a1 := rem.getD sp.1.1 0; let a2 := rem.getD sp.1.2.1 0; let a3 := rem.getD sp.1.2.2 0
           let b1 := rem.getD sp.2.1 0; let b2 := rem.getD sp.2.2.1 0; let b3 := rem.getD sp.2.2.2 0
           let m1 := bbit (H.adj p0 a1) + (bbit (H.adj p0 a2) <<< 1) + (bbit (H.adj p0 a3) <<< 2) +
                     (bbit (H.adj a1 a2) <<< 3) + (bbit (H.adj a1 a3) <<< 4) + (bbit (H.adj a2 a3) <<< 5)
           let m2 := bbit (H.adj p0 b1) + (bbit (H.adj p0 b2) <<< 1) + (bbit (H.adj p0 b3) <<< 2) +
                     (bbit (H.adj b1 b2) <<< 3) + (bbit (H.adj b1 b3) <<< 4) + (bbit (H.adj b2 b3) <<< 5)
           acc2 + blkVecs0.foldl (fun (s : Int) v => s + 2 * (v.getD (blk0Cls.getD m1 0) 0) * (v.getD (blk0Cls.getD m2 0) 0)) 0) acc) =
        acc + (splits3.map fun sp =>
           let rem := rem6 p0
           let a1 := rem.getD sp.1.1 0; let a2 := rem.getD sp.1.2.1 0; let a3 := rem.getD sp.1.2.2 0
           let b1 := rem.getD sp.2.1 0; let b2 := rem.getD sp.2.2.1 0; let b3 := rem.getD sp.2.2.2 0
           let m1 := bbit (H.adj p0 a1) + (bbit (H.adj p0 a2) <<< 1) + (bbit (H.adj p0 a3) <<< 2) +
                     (bbit (H.adj a1 a2) <<< 3) + (bbit (H.adj a1 a3) <<< 4) + (bbit (H.adj a2 a3) <<< 5)
           let m2 := bbit (H.adj p0 b1) + (bbit (H.adj p0 b2) <<< 1) + (bbit (H.adj p0 b3) <<< 2) +
                     (bbit (H.adj b1 b2) <<< 3) + (bbit (H.adj b1 b3) <<< 4) + (bbit (H.adj b2 b3) <<< 5)
           blkVecs0.foldl (fun (s : Int) v => s + 2 * (v.getD (blk0Cls.getD m1 0) 0) * (v.getD (blk0Cls.getD m2 0) 0)) 0).sum :=
      fun acc p0 => list_foldl_add splits3 _ acc
    simp only [hinner0]
    rw [list_foldl_add, zero_add]
    simp only [pairs70, list_sum_flatMap, List.map_map]
    rfl
  -- Piece 3 & Piece 4: exact same clean fiberwise decomposition for `blk35` (size 4+4=8) and `blk56` (size 1+1=2)!
  -- Notice: BOTH `blk35` and `blk56` are completely analogous; we write one clean helper for each!
  have hblk35 : ∀ (sm : Nat) (cls : Array Nat) (vecs : Array (Array Int)),
      (∀ p0 p1 p2 u1 u2 : Fin 7, u1 ≠ u2 →
        cls.getD (bbit (H.adj p0 u2) + (bbit (H.adj p1 u2) <<< 1) + (bbit (H.adj p2 u2) <<< 2) +
                  (bbit (H.adj p0 u1) <<< 3) + (bbit (H.adj p1 u1) <<< 4) + (bbit (H.adj p2 u1) <<< 5) +
                  (bbit (H.adj u2 u1) <<< 6)) 0 =
        cls.getD (bbit (H.adj p0 u1) + (bbit (H.adj p1 u1) <<< 1) + (bbit (H.adj p2 u1) <<< 2) +
                  (bbit (H.adj p0 u2) <<< 3) + (bbit (H.adj p1 u2) <<< 4) + (bbit (H.adj p2 u2) <<< 5) +
                  (bbit (H.adj u1 u2) <<< 6)) 0) →
      (∑ e : Equiv.Perm (Fin 7), canonBlk35 (H.induced e e.injective) sm cls vecs) =
        4 * block35Dot H sm cls vecs := by
    intro sm cls vecs hswap
    let sa := Tournament.ofBitmask 3 sm
    let rem4 (p0 p1 p2 : Fin 7) := ((List.finRange 7).filter (fun w => w != p0 && w != p1 && w != p2)).toArray
    let trips : List (Fin 7 × Fin 7 × Fin 7) :=
      (List.finRange 7).flatMap fun p0 =>
        (List.finRange 7).flatMap fun p1 =>
          (List.finRange 7).filterMap fun p2 =>
            if p1 != p0 && p2 != p0 && p2 != p1 then some (p0, p1, p2) else none
    let sp2 : List ((Nat × Nat) × (Nat × Nat)) := [((0,1),(2,3)), ((0,2),(1,3)), ((0,3),(1,2))]
    let items : List ((Fin 7 × Fin 7 × Fin 7) × ((Nat × Nat) × (Nat × Nat))) :=
      trips.flatMap fun t => sp2.map fun s => (t, s)
    have hitems_nodup : items.Nodup := by decide +kernel
    let sA (t : Fin 7 × Fin 7 × Fin 7) (s : (Nat × Nat) × (Nat × Nat)) : Finset (Fin 7) :=
      {(rem4 t.1 t.2.1 t.2.2).getD s.1.1 0, (rem4 t.1 t.2.1 t.2.2).getD s.1.2 0}
    let sB (t : Fin 7 × Fin 7 × Fin 7) (s : (Nat × Nat) × (Nat × Nat)) : Finset (Fin 7) :=
      {(rem4 t.1 t.2.1 t.2.2).getD s.2.1 0, (rem4 t.1 t.2.1 t.2.2).getD s.2.2 0}
    have hitems_props : ∀ x ∈ items,
        let p0 := x.1.1; let p1 := x.1.2.1; let p2 := x.1.2.2
        let r := rem4 p0 p1 p2
        let u1 := r.getD x.2.1.1 0; let u2 := r.getD x.2.1.2 0
        let w1 := r.getD x.2.2.1 0; let w2 := r.getD x.2.2.2 0
        p0 ≠ p1 ∧ p0 ≠ p2 ∧ p1 ≠ p2 ∧ u1 ≠ u2 ∧ w1 ≠ w2 ∧
        (sA x.1 x.2).card = 2 ∧ (sB x.1 x.2).card = 2 ∧
        (∀ p ∈ ({p0, p1, p2} : Finset (Fin 7)), p ∉ sA x.1 x.2) ∧
        (∀ p ∈ ({p0, p1, p2} : Finset (Fin 7)), p ∉ sB x.1 x.2) ∧
        Disjoint (sA x.1 x.2) (sB x.1 x.2) := by
      decide +kernel
    let fib35 (x : (Fin 7 × Fin 7 × Fin 7) × ((Nat × Nat) × (Nat × Nat))) : Finset (Equiv.Perm (Fin 7)) :=
      Finset.univ.filter fun e => e 0 = x.1.1 ∧ e 1 = x.1.2.1 ∧ e 2 = x.1.2.2 ∧
        ((({e 3, e 4} : Finset (Fin 7)) = sA x.1 x.2 ∧ ({e 5, e 6} : Finset (Fin 7)) = sB x.1 x.2) ∨
         (({e 3, e 4} : Finset (Fin 7)) = sB x.1 x.2 ∧ ({e 5, e 6} : Finset (Fin 7)) = sA x.1 x.2))
    have hcov35 : ∀ (p0 p1 p2 : Fin 7) (V1 V2 : Finset (Fin 7)),
        p0 ≠ p1 → p0 ≠ p2 → p1 ≠ p2 → V1.card = 2 → V2.card = 2 →
        (∀ p ∈ ({p0, p1, p2} : Finset (Fin 7)), p ∉ V1) →
        (∀ p ∈ ({p0, p1, p2} : Finset (Fin 7)), p ∉ V2) → Disjoint V1 V2 →
        ∃! x ∈ items, x.1 = (p0, p1, p2) ∧
          ((sA x.1 x.2 = V1 ∧ sB x.1 x.2 = V2) ∨ (sA x.1 x.2 = V2 ∧ sB x.1 x.2 = V1)) := by
      intro p0 p1 p2 V1 V2 hp01 hp02 hp12 h1 h2 hd1 hd2 hd12
      have hrem4_props : ∀ q0 q1 q2 : Fin 7, q0 ≠ q1 → q0 ≠ q2 → q1 ≠ q2 →
          let r := rem4 q0 q1 q2
          let r0 := r.getD 0 0; let r1 := r.getD 1 0; let r2 := r.getD 2 0; let r3 := r.getD 3 0
          r0 ≠ r1 ∧ r0 ≠ r2 ∧ r0 ≠ r3 ∧ r1 ≠ r2 ∧ r1 ≠ r3 ∧ r2 ≠ r3 ∧
          (∀ z : Fin 7, z = q0 ∨ z = q1 ∨ z = q2 ∨ z = r0 ∨ z = r1 ∨ z = r2 ∨ z = r3) := by
        decide +kernel
      have huniq_s : ∀ (q0 q1 q2 : Fin 7), q0 ≠ q1 → q0 ≠ q2 → q1 ≠ q2 →
          ∀ (S : Finset (Fin 7)), S.card = 2 → (∀ p ∈ ({q0, q1, q2} : Finset (Fin 7)), p ∉ S) →
            (rem4 q0 q1 q2).getD 0 0 ∈ S → ∃! s ∈ sp2, sA (q0, q1, q2) s = S := by
        intro q0 q1 q2 hq01 hq02 hq12 S hS hnot3 h0S
        rcases hrem4_props q0 q1 q2 hq01 hq02 hq12 with ⟨hr01, hr02, hr03, hr12, hr13, hr23, hcov⟩
        set r := rem4 q0 q1 q2
        set r0 := r.getD 0 0; set r1 := r.getD 1 0; set r2 := r.getD 2 0; set r3 := r.getD 3 0
        rcases Finset.card_eq_two.mp hS with ⟨a, b, hab, rfl⟩
        have hpair : ∃ z : Fin 7, z ≠ r0 ∧ ({a, b} : Finset (Fin 7)) = {r0, z} := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h0S
          rcases h0S with h | h
          · exact ⟨b, h ▸ hab.symm, h ▸ rfl⟩
          · exact ⟨a, h ▸ hab, h ▸ Finset.pair_comm a b⟩
        rcases hpair with ⟨z, hzr0, hSab⟩
        rw [hSab] at hnot3 ⊢
        have hz_not : z ≠ q0 ∧ z ≠ q1 ∧ z ≠ q2 :=
          ⟨fun h => hnot3 q0 (by simp) (by simp [h]),
           fun h => hnot3 q1 (by simp) (by simp [h]),
           fun h => hnot3 q2 (by simp) (by simp [h])⟩
        have hz_in : z = r1 ∨ z = r2 ∨ z = r3 := by
          rcases hcov z with h | h | h | h | h | h | h
          · exact absurd h hz_not.1
          · exact absurd h hz_not.2.1
          · exact absurd h hz_not.2.2
          · exact absurd h hzr0
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        have hneq_pair : ∀ u v : Fin 7, u ≠ r0 → v ≠ r0 → u ≠ v → ({r0, u} : Finset (Fin 7)) ≠ {r0, v} := by
          intro u v hu hv huv hEq
          have : u ∈ ({r0, v} : Finset (Fin 7)) := by rw [← hEq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h
          · exact hu h
          · exact huv h
        rcases hz_in with rfl | rfl | rfl
        · refine ⟨((0, 1), (2, 3)), ⟨by simp [sp2], rfl⟩, ?_⟩
          rintro s ⟨hs, hseq⟩
          simp only [sp2, List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl
          · rfl
          · exact absurd hseq (hneq_pair r2 r1 hr02.symm hr01.symm hr12.symm)
          · exact absurd hseq (hneq_pair r3 r1 hr03.symm hr01.symm hr13.symm)
        · refine ⟨((0, 2), (1, 3)), ⟨by simp [sp2], rfl⟩, ?_⟩
          rintro s ⟨hs, hseq⟩
          simp only [sp2, List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl
          · exact absurd hseq (hneq_pair r1 r2 hr01.symm hr02.symm hr12)
          · rfl
          · exact absurd hseq (hneq_pair r3 r2 hr03.symm hr02.symm hr23.symm)
        · refine ⟨((0, 3), (1, 2)), ⟨by simp [sp2], rfl⟩, ?_⟩
          rintro s ⟨hs, hseq⟩
          simp only [sp2, List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl
          · exact absurd hseq (hneq_pair r1 r3 hr01.symm hr03.symm hr13)
          · exact absurd hseq (hneq_pair r2 r3 hr02.symm hr03.symm hr23)
          · rfl
      have hmem0 : (rem4 p0 p1 p2).getD 0 0 ∈ V1 ∪ V2 := by
        have hnot3 : ∀ q0 q1 q2 : Fin 7, q0 ≠ q1 → q0 ≠ q2 → q1 ≠ q2 →
            (rem4 q0 q1 q2).getD 0 0 ∉ ({q0, q1, q2} : Finset (Fin 7)) := by decide +kernel
        have hU : ({p0, p1, p2} : Finset (Fin 7)) ∪ (V1 ∪ V2) = Finset.univ := by
          apply Finset.eq_univ_of_card
          have hc3 : ({p0, p1, p2} : Finset (Fin 7)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [hp01, hp02, hp12]
          have hd3 : Disjoint ({p0, p1, p2} : Finset (Fin 7)) (V1 ∪ V2) := by
            rw [Finset.disjoint_left]; intro z hz hzu
            rcases Finset.mem_union.mp hzu with h | h
            · exact hd1 z hz h
            · exact hd2 z hz h
          rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd12, hc3, h1, h2]; simp
        have hm : (rem4 p0 p1 p2).getD 0 0 ∈ ({p0, p1, p2} : Finset (Fin 7)) ∪ (V1 ∪ V2) := by rw [hU]; exact Finset.mem_univ _
        rcases Finset.mem_union.mp hm with h | h
        · exact absurd h (hnot3 p0 p1 p2 hp01 hp02 hp12)
        · exact h
      have htrips_mem : (p0, p1, p2) ∈ trips := by
        simp only [trips, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
        exact ⟨p0, p1, p2, by simp [hp01.symm, hp02.symm, hp12.symm]⟩
      have hcompl : ∀ s ∈ sp2, ∀ (A B : Finset (Fin 7)), A.card = 2 → B.card = 2 →
          (∀ p ∈ ({p0, p1, p2} : Finset (Fin 7)), p ∉ A) →
          (∀ p ∈ ({p0, p1, p2} : Finset (Fin 7)), p ∉ B) → Disjoint A B →
          sA (p0, p1, p2) s = A → sB (p0, p1, p2) s = B := by
        intro s hs A B hA hB hda hdb hdab hEqA
        have hmem_it : ((p0, p1, p2), s) ∈ items := by
          simp only [items, List.mem_flatMap, List.mem_map]; exact ⟨(p0, p1, p2), htrips_mem, s, hs, rfl⟩
        have hpr := hitems_props ((p0, p1, p2), s) hmem_it
        have hc3 : ({p0, p1, p2} : Finset (Fin 7)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [hp01, hp02, hp12]
        have hU1 : ({p0, p1, p2} : Finset (Fin 7)) ∪ (sA (p0, p1, p2) s ∪ sB (p0, p1, p2) s) = Finset.univ := by
          apply Finset.eq_univ_of_card
          have hd3 : Disjoint ({p0, p1, p2} : Finset (Fin 7)) (sA (p0, p1, p2) s ∪ sB (p0, p1, p2) s) := by
            rw [Finset.disjoint_left]; intro z hz hzu
            rcases Finset.mem_union.mp hzu with h | h
            · exact hpr.2.2.2.2.2.2.2.1 z hz h
            · exact hpr.2.2.2.2.2.2.2.2.1 z hz h
          rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hpr.2.2.2.2.2.2.2.2.2, hc3, hpr.2.2.2.2.2.1, hpr.2.2.2.2.2.2.1]; simp
        have hU2 : ({p0, p1, p2} : Finset (Fin 7)) ∪ (A ∪ B) = Finset.univ := by
          apply Finset.eq_univ_of_card
          have hd3 : Disjoint ({p0, p1, p2} : Finset (Fin 7)) (A ∪ B) := by
            rw [Finset.disjoint_left]; intro z hz hzu
            rcases Finset.mem_union.mp hzu with h | h
            · exact hda z hz h
            · exact hdb z hz h
          rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hdab, hc3, hA, hB]; simp
        ext z; constructor
        · intro hz
          have hz3 : z ∉ ({p0, p1, p2} : Finset (Fin 7)) := fun h => hpr.2.2.2.2.2.2.2.2.1 z h hz
          have hzA : z ∉ A := by rw [← hEqA]; exact Finset.disjoint_right.mp hpr.2.2.2.2.2.2.2.2.2 hz
          have hm : z ∈ ({p0, p1, p2} : Finset (Fin 7)) ∪ (A ∪ B) := by rw [hU2]; exact Finset.mem_univ z
          rcases Finset.mem_union.mp hm with h | h
          · exact absurd h hz3
          · rcases Finset.mem_union.mp h with h | h
            · exact absurd h hzA
            · exact h
        · intro hz
          have hz3 : z ∉ ({p0, p1, p2} : Finset (Fin 7)) := fun h => hdb z h hz
          have hzA : z ∉ sA (p0, p1, p2) s := by rw [hEqA]; exact Finset.disjoint_right.mp hdab hz
          have hm : z ∈ ({p0, p1, p2} : Finset (Fin 7)) ∪ (sA (p0, p1, p2) s ∪ sB (p0, p1, p2) s) := by rw [hU1]; exact Finset.mem_univ z
          rcases Finset.mem_union.mp hm with h | h
          · exact absurd h hz3
          · rcases Finset.mem_union.mp h with h | h
            · exact absurd h hzA
            · exact h
      have h0inA : ∀ x ∈ items, (rem4 x.1.1 x.1.2.1 x.1.2.2).getD 0 0 ∈ sA x.1 x.2 := by decide +kernel
      rcases Finset.mem_union.mp hmem0 with hm1 | hm2
      · rcases huniq_s p0 p1 p2 hp01 hp02 hp12 V1 h1 hd1 hm1 with ⟨s, ⟨hs, hseq⟩, hsu⟩
        have hmem_it : ((p0, p1, p2), s) ∈ items := by
          simp only [items, List.mem_flatMap, List.mem_map]; exact ⟨(p0, p1, p2), htrips_mem, s, hs, rfl⟩
        refine ⟨((p0, p1, p2), s), ⟨hmem_it, rfl, Or.inl ⟨hseq, hcompl s hs V1 V2 h1 h2 hd1 hd2 hd12 hseq⟩⟩, ?_⟩
        rintro ⟨t', s'⟩ ⟨hm', rfl, hc'⟩
        have hs' : s' ∈ sp2 := by
          simp only [items, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hm'
          rcases hm' with ⟨_, _, a, ha, _, rfl⟩; exact ha
        rcases hc' with ⟨hA, _⟩ | ⟨hA, _⟩
        · exact Prod.ext rfl (hsu s' ⟨hs', hA⟩)
        · exfalso; have h0 := h0inA ((p0, p1, p2), s') hm'; rw [hA] at h0; exact Finset.disjoint_left.mp hd12 hm1 h0
      · rcases huniq_s p0 p1 p2 hp01 hp02 hp12 V2 h2 hd2 hm2 with ⟨s, ⟨hs, hseq⟩, hsu⟩
        have hmem_it : ((p0, p1, p2), s) ∈ items := by
          simp only [items, List.mem_flatMap, List.mem_map]; exact ⟨(p0, p1, p2), htrips_mem, s, hs, rfl⟩
        refine ⟨((p0, p1, p2), s), ⟨hmem_it, rfl, Or.inr ⟨hseq, hcompl s hs V2 V1 h2 h1 hd2 hd1 hd12.symm hseq⟩⟩, ?_⟩
        rintro ⟨t', s'⟩ ⟨hm', rfl, hc'⟩
        have hs' : s' ∈ sp2 := by
          simp only [items, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hm'
          rcases hm' with ⟨_, _, a, ha, _, rfl⟩; exact ha
        rcases hc' with ⟨hA, _⟩ | ⟨hA, _⟩
        · exfalso; have h0 := h0inA ((p0, p1, p2), s') hm'; rw [hA] at h0; exact Finset.disjoint_right.mp hd12 hm2 h0
        · exact Prod.ext rfl (hsu s' ⟨hs', hA⟩)
    have hbiU35 : (∑ e : Equiv.Perm (Fin 7), canonBlk35 (H.induced e e.injective) sm cls vecs) =
        ∑ x ∈ items.toFinset, ∑ e ∈ fib35 x, canonBlk35 (H.induced e e.injective) sm cls vecs := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl); ext e
        simp only [Finset.mem_univ, Finset.mem_biUnion, List.mem_toFinset, fib35, Finset.mem_filter, true_and, true_iff]
        have hd1 : ∀ p ∈ ({e 0, e 1, e 2} : Finset (Fin 7)), p ∉ ({e 3, e 4} : Finset (Fin 7)) := by
          intro p hp hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl <;> rcases hq with h | h <;> exact absurd (e.injective h) (by decide)
        have hd2 : ∀ p ∈ ({e 0, e 1, e 2} : Finset (Fin 7)), p ∉ ({e 5, e 6} : Finset (Fin 7)) := by
          intro p hp hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl <;> rcases hq with h | h <;> exact absurd (e.injective h) (by decide)
        have hd12 : Disjoint ({e 3, e 4} : Finset (Fin 7)) {e 5, e 6} := by
          rw [Finset.disjoint_left]; intro z hz1 hz2; simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
          rcases hz1 with rfl | rfl <;> rcases hz2 with h | h <;> exact absurd (e.injective h) (by decide)
        rcases hcov35 (e 0) (e 1) (e 2) {e 3, e 4} {e 5, e 6}
          (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
          (Finset.card_pair (e.injective.ne (by decide))) (Finset.card_pair (e.injective.ne (by decide)))
          hd1 hd2 hd12 with ⟨x, ⟨hx, hxt, hxc⟩, _⟩
        have h0 : e 0 = x.1.1 := by rw [hxt]
        have h1 : e 1 = x.1.2.1 := by rw [hxt]
        have h2 : e 2 = x.1.2.2 := by rw [hxt]
        exact ⟨x, hx, h0, h1, h2, hxc.imp (fun h => ⟨h.1.symm, h.2.symm⟩) (fun h => ⟨h.2.symm, h.1.symm⟩)⟩
      · intro x hx y hy hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro e hex hey
        have hd1 : ∀ p ∈ ({e 0, e 1, e 2} : Finset (Fin 7)), p ∉ ({e 3, e 4} : Finset (Fin 7)) := by
          intro p hp hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl <;> rcases hq with h | h <;> exact absurd (e.injective h) (by decide)
        have hd2 : ∀ p ∈ ({e 0, e 1, e 2} : Finset (Fin 7)), p ∉ ({e 5, e 6} : Finset (Fin 7)) := by
          intro p hp hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl <;> rcases hq with h | h <;> exact absurd (e.injective h) (by decide)
        have hd12 : Disjoint ({e 3, e 4} : Finset (Fin 7)) {e 5, e 6} := by
          rw [Finset.disjoint_left]; intro z hz1 hz2; simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
          rcases hz1 with rfl | rfl <;> rcases hz2 with h | h <;> exact absurd (e.injective h) (by decide)
        rcases hcov35 (e 0) (e 1) (e 2) {e 3, e 4} {e 5, e 6}
          (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
          (Finset.card_pair (e.injective.ne (by decide))) (Finset.card_pair (e.injective.ne (by decide)))
          hd1 hd2 hd12 with ⟨z, _, hu⟩
        have hx' := (Finset.mem_filter.mp hex).2
        have hy' := (Finset.mem_filter.mp hey).2
        have ex := hu x ⟨List.mem_toFinset.mp hx, Prod.ext hx'.1.symm (Prod.ext hx'.2.1.symm hx'.2.2.1.symm),
          hx'.2.2.2.imp (fun h => ⟨h.1.symm, h.2.symm⟩) (fun h => ⟨h.2.symm, h.1.symm⟩)⟩
        have ey := hu y ⟨List.mem_toFinset.mp hy, Prod.ext hy'.1.symm (Prod.ext hy'.2.1.symm hy'.2.2.1.symm),
          hy'.2.2.2.imp (fun h => ⟨h.1.symm, h.2.symm⟩) (fun h => ⟨h.2.symm, h.1.symm⟩)⟩
        exact hne (ex.trans ey.symm)
    rw [hbiU35]
    -- Each fiber `fib35 x` is a disjoint union of 2 size-4 fibers on which `canonBlk35` is constant!
    have hfib35_eval : ∀ x ∈ items.toFinset,
        (∑ e ∈ fib35 x, canonBlk35 (H.induced e e.injective) sm cls vecs) =
          4 * (let p0 := x.1.1; let p1 := x.1.2.1; let p2 := x.1.2.2
               if H.adj p0 p1 != sa.adj 0 1 || H.adj p0 p2 != sa.adj 0 2 || H.adj p1 p2 != sa.adj 1 2 then (0 : Int)
               else
                 let r := rem4 p0 p1 p2
                 let u1 := r.getD x.2.1.1 0; let u2 := r.getD x.2.1.2 0
                 let w1 := r.getD x.2.2.1 0; let w2 := r.getD x.2.2.2 0
                 let e1 := bbit (H.adj p0 u1) + (bbit (H.adj p1 u1) <<< 1) + (bbit (H.adj p2 u1) <<< 2) +
                           (bbit (H.adj p0 u2) <<< 3) + (bbit (H.adj p1 u2) <<< 4) + (bbit (H.adj p2 u2) <<< 5) + (bbit (H.adj u1 u2) <<< 6)
                 let e2 := bbit (H.adj p0 w1) + (bbit (H.adj p1 w1) <<< 1) + (bbit (H.adj p2 w1) <<< 2) +
                           (bbit (H.adj p0 w2) <<< 3) + (bbit (H.adj p1 w2) <<< 4) + (bbit (H.adj p2 w2) <<< 5) + (bbit (H.adj w1 w2) <<< 6)
                 vecs.foldl (fun (s : Int) v => s + 2 * (v.getD (cls.getD e1 0) 0) * (v.getD (cls.getD e2 0) 0)) 0) := by
      intro x hx
      have hpr := hitems_props x (List.mem_toFinset.mp hx)
      rcases hpr with ⟨hp01, hp02, hp12, hu12, hw12, hcA, hcB, hdA, hdB, hdAB⟩
      let p0 := x.1.1; let p1 := x.1.2.1; let p2 := x.1.2.2
      by_cases hsig : H.adj p0 p1 = sa.adj 0 1 ∧ H.adj p0 p2 = sa.adj 0 2 ∧ H.adj p1 p2 = sa.adj 1 2
      · have hcond : (H.adj x.1.1 x.1.2.1 != sa.adj 0 1 || H.adj x.1.1 x.1.2.2 != sa.adj 0 2 || H.adj x.1.2.1 x.1.2.2 != sa.adj 1 2) = false := by
          simp [p0, p1, p2, hsig.1, hsig.2.1, hsig.2.2]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, dotVecs_eq_two_sum]
        let F1 := Finset.univ.filter fun e : Equiv.Perm (Fin 7) =>
          e 0 = p0 ∧ e 1 = p1 ∧ e 2 = p2 ∧ ({e 3, e 4} : Finset (Fin 7)) = sA x.1 x.2 ∧ ({e 5, e 6} : Finset (Fin 7)) = sB x.1 x.2
        let F2 := Finset.univ.filter fun e : Equiv.Perm (Fin 7) =>
          e 0 = p0 ∧ e 1 = p1 ∧ e 2 = p2 ∧ ({e 3, e 4} : Finset (Fin 7)) = sB x.1 x.2 ∧ ({e 5, e 6} : Finset (Fin 7)) = sA x.1 x.2
        have hdisjF : Disjoint F1 F2 := by
          rw [Finset.disjoint_left]; intro e h1 h2
          have eqAB : sA x.1 x.2 = sB x.1 x.2 := (Finset.mem_filter.mp h1).2.2.2.2.1.symm.trans (Finset.mem_filter.mp h2).2.2.2.2.1
          rcases Finset.card_pos.mp (by omega : 0 < (sA x.1 x.2).card) with ⟨z, hz⟩
          exact Finset.disjoint_left.mp hdAB hz (eqAB ▸ hz)
        have hunionF : fib35 x = F1 ∪ F2 := by
          ext e; simp only [fib35, F1, F2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨h0, h1, h2, h | h⟩
            · exact Or.inl ⟨h0, h1, h2, h.1, h.2⟩
            · exact Or.inr ⟨h0, h1, h2, h.1, h.2⟩
          · rintro (⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩)
            · exact ⟨h0, h1, h2, Or.inl ⟨h3, h4⟩⟩
            · exact ⟨h0, h1, h2, Or.inr ⟨h3, h4⟩⟩
        have hcF1 := card_perm_blk35_fiber p0 p1 p2 (sA x.1 x.2) (sB x.1 x.2) hp01 hp02 hp12 hcA hcB hdA hdB hdAB
        have hcF2 := card_perm_blk35_fiber p0 p1 p2 (sB x.1 x.2) (sA x.1 x.2) hp01 hp02 hp12 hcB hcA hdB hdA hdAB.symm
        have hpair_eq : ∀ (a b c d : Fin 7), ({a, b} : Finset (Fin 7)) = {c, d} → a ≠ b → c ≠ d →
            cls.getD (bbit (H.adj p0 a) + (bbit (H.adj p1 a) <<< 1) + (bbit (H.adj p2 a) <<< 2) +
                      (bbit (H.adj p0 b) <<< 3) + (bbit (H.adj p1 b) <<< 4) + (bbit (H.adj p2 b) <<< 5) + (bbit (H.adj a b) <<< 6)) 0 =
            cls.getD (bbit (H.adj p0 c) + (bbit (H.adj p1 c) <<< 1) + (bbit (H.adj p2 c) <<< 2) +
                      (bbit (H.adj p0 d) <<< 3) + (bbit (H.adj p1 d) <<< 4) + (bbit (H.adj p2 d) <<< 5) + (bbit (H.adj c d) <<< 6)) 0 := by
          intro a b c d hset hab hcd
          have ha : a ∈ ({c, d} : Finset (Fin 7)) := by rw [← hset]; simp
          have hb : b ∈ ({c, d} : Finset (Fin 7)) := by rw [← hset]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with ha | ha <;> rcases hb with hb | hb
          · exact absurd (ha.trans hb.symm) hab
          · rw [ha, hb]
          · rw [ha, hb]; exact hswap p0 p1 p2 c d hcd
          · exact absurd (ha.trans hb.symm) hab
        have hconst1 : ∀ e ∈ F1, canonBlk35 (H.induced e e.injective) sm cls vecs =
            ∑ r : Fin vecs.size,
              (vecs[r].getD (cls.getD (bbit (H.adj p0 ((rem4 p0 p1 p2).getD x.2.1.1 0)) + (bbit (H.adj p1 ((rem4 p0 p1 p2).getD x.2.1.1 0)) <<< 1) + (bbit (H.adj p2 ((rem4 p0 p1 p2).getD x.2.1.1 0)) <<< 2) + (bbit (H.adj p0 ((rem4 p0 p1 p2).getD x.2.1.2 0)) <<< 3) + (bbit (H.adj p1 ((rem4 p0 p1 p2).getD x.2.1.2 0)) <<< 4) + (bbit (H.adj p2 ((rem4 p0 p1 p2).getD x.2.1.2 0)) <<< 5) + (bbit (H.adj ((rem4 p0 p1 p2).getD x.2.1.1 0) ((rem4 p0 p1 p2).getD x.2.1.2 0)) <<< 6)) 0) 0) *
              (vecs[r].getD (cls.getD (bbit (H.adj p0 ((rem4 p0 p1 p2).getD x.2.2.1 0)) + (bbit (H.adj p1 ((rem4 p0 p1 p2).getD x.2.2.1 0)) <<< 1) + (bbit (H.adj p2 ((rem4 p0 p1 p2).getD x.2.2.1 0)) <<< 2) + (bbit (H.adj p0 ((rem4 p0 p1 p2).getD x.2.2.2 0)) <<< 3) + (bbit (H.adj p1 ((rem4 p0 p1 p2).getD x.2.2.2 0)) <<< 4) + (bbit (H.adj p2 ((rem4 p0 p1 p2).getD x.2.2.2 0)) <<< 5) + (bbit (H.adj ((rem4 p0 p1 p2).getD x.2.2.1 0) ((rem4 p0 p1 p2).getD x.2.2.2 0)) <<< 6)) 0) 0) := by
          intro e he; have he' := (Finset.mem_filter.mp he).2
          unfold canonBlk35 isSigma3 canonBlk35Val
          simp only [Tournament.induced, he'.1, he'.2.1, he'.2.2.1, hsig.1, hsig.2.1, hsig.2.2, sa, beq_self_eq_true, Bool.and_self, ↓reduceIte]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hpair_eq (e 3) (e 4) _ _ he'.2.2.2.1 (e.injective.ne (by decide)) hu12]
          rw [hpair_eq (e 5) (e 6) _ _ he'.2.2.2.2 (e.injective.ne (by decide)) hw12]
        have hconst2 : ∀ e ∈ F2, canonBlk35 (H.induced e e.injective) sm cls vecs =
            ∑ r : Fin vecs.size,
              (vecs[r].getD (cls.getD (bbit (H.adj p0 ((rem4 p0 p1 p2).getD x.2.1.1 0)) + (bbit (H.adj p1 ((rem4 p0 p1 p2).getD x.2.1.1 0)) <<< 1) + (bbit (H.adj p2 ((rem4 p0 p1 p2).getD x.2.1.1 0)) <<< 2) + (bbit (H.adj p0 ((rem4 p0 p1 p2).getD x.2.1.2 0)) <<< 3) + (bbit (H.adj p1 ((rem4 p0 p1 p2).getD x.2.1.2 0)) <<< 4) + (bbit (H.adj p2 ((rem4 p0 p1 p2).getD x.2.1.2 0)) <<< 5) + (bbit (H.adj ((rem4 p0 p1 p2).getD x.2.1.1 0) ((rem4 p0 p1 p2).getD x.2.1.2 0)) <<< 6)) 0) 0) *
              (vecs[r].getD (cls.getD (bbit (H.adj p0 ((rem4 p0 p1 p2).getD x.2.2.1 0)) + (bbit (H.adj p1 ((rem4 p0 p1 p2).getD x.2.2.1 0)) <<< 1) + (bbit (H.adj p2 ((rem4 p0 p1 p2).getD x.2.2.1 0)) <<< 2) + (bbit (H.adj p0 ((rem4 p0 p1 p2).getD x.2.2.2 0)) <<< 3) + (bbit (H.adj p1 ((rem4 p0 p1 p2).getD x.2.2.2 0)) <<< 4) + (bbit (H.adj p2 ((rem4 p0 p1 p2).getD x.2.2.2 0)) <<< 5) + (bbit (H.adj ((rem4 p0 p1 p2).getD x.2.2.1 0) ((rem4 p0 p1 p2).getD x.2.2.2 0)) <<< 6)) 0) 0) := by
          intro e he; have he' := (Finset.mem_filter.mp he).2
          unfold canonBlk35 isSigma3 canonBlk35Val
          simp only [Tournament.induced, he'.1, he'.2.1, he'.2.2.1, hsig.1, hsig.2.1, hsig.2.2, sa, beq_self_eq_true, Bool.and_self, ↓reduceIte]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hpair_eq (e 3) (e 4) _ _ he'.2.2.2.1 (e.injective.ne (by decide)) hw12]
          rw [hpair_eq (e 5) (e 6) _ _ he'.2.2.2.2 (e.injective.ne (by decide)) hu12]
          ring
        rw [hunionF, Finset.sum_union hdisjF, Finset.sum_congr rfl hconst1, Finset.sum_congr rfl hconst2,
            Finset.sum_const, Finset.sum_const, hcF1, hcF2]
        simp only [nsmul_eq_mul]; push_cast; ring
      · have hcond : (H.adj x.1.1 x.1.2.1 != sa.adj 0 1 || H.adj x.1.1 x.1.2.2 != sa.adj 0 2 || H.adj x.1.2.1 x.1.2.2 != sa.adj 1 2) = true := by
          by_cases h1 : H.adj p0 p1 = sa.adj 0 1
          · by_cases h2 : H.adj p0 p2 = sa.adj 0 2
            · have h3 : H.adj p1 p2 ≠ sa.adj 1 2 := fun h3 => hsig ⟨h1, h2, h3⟩
              simp [p0, p1, p2, h1, h2, h3]
            · simp [p0, p1, p2, h1, h2]
          · simp [p0, p1, p2, h1]
        simp only [hcond, ↓reduceIte, mul_zero]
        apply Finset.sum_eq_zero; intro e he
        have he' := (Finset.mem_filter.mp he).2
        unfold canonBlk35 isSigma3
        simp only [Tournament.induced, he'.1, he'.2.1, he'.2.2.1, ite_eq_right_iff, Bool.and_eq_true, beq_iff_eq]
        rintro ⟨⟨h1, h2⟩, h3⟩
        exact absurd ⟨h1, h2, h3⟩ hsig
    rw [Finset.sum_congr rfl hfib35_eval, ← Finset.mul_sum, List.sum_toFinset _ hitems_nodup]
    congr 1
    -- Match nested `block35Dot` foldl with `(items.map ...).sum`
    have hfold_inner : ∀ (acc0 : Int) (p0 : Fin 7),
        ((List.finRange 7).foldl (fun acc1 p1 =>
          if p1 == p0 || H.adj p0 p1 != sa.adj 0 1 then acc1
          else (List.finRange 7).foldl (fun acc2 p2 =>
            if p2 == p0 || p2 == p1 || H.adj p0 p2 != sa.adj 0 2 || H.adj p1 p2 != sa.adj 1 2 then acc2
            else sp2.foldl (fun acc3 s =>
              let r := rem4 p0 p1 p2
              let u1 := r.getD s.1.1 0; let u2 := r.getD s.1.2 0
              let w1 := r.getD s.2.1 0; let w2 := r.getD s.2.2 0
              let e1 := bbit (H.adj p0 u1) + (bbit (H.adj p1 u1) <<< 1) + (bbit (H.adj p2 u1) <<< 2) +
                        (bbit (H.adj p0 u2) <<< 3) + (bbit (H.adj p1 u2) <<< 4) + (bbit (H.adj p2 u2) <<< 5) + (bbit (H.adj u1 u2) <<< 6)
              let e2 := bbit (H.adj p0 w1) + (bbit (H.adj p1 w1) <<< 1) + (bbit (H.adj p2 w1) <<< 2) +
                        (bbit (H.adj p0 w2) <<< 3) + (bbit (H.adj p1 w2) <<< 4) + (bbit (H.adj p2 w2) <<< 5) + (bbit (H.adj w1 w2) <<< 6)
              acc3 + vecs.foldl (fun (s : Int) v => s + 2 * (v.getD (cls.getD e1 0) 0) * (v.getD (cls.getD e2 0) 0)) 0) acc2) acc1) acc0) =
        acc0 + (((List.finRange 7).flatMap fun p1 =>
          ((List.finRange 7).filterMap fun p2 =>
            if p1 != p0 && p2 != p0 && p2 != p1 then some (p0, p1, p2) else none).flatMap fun t =>
              sp2.map fun s => (t, s)).map (fun x =>
                let p0 := x.1.1; let p1 := x.1.2.1; let p2 := x.1.2.2
                if H.adj p0 p1 != sa.adj 0 1 || H.adj p0 p2 != sa.adj 0 2 || H.adj p1 p2 != sa.adj 1 2 then (0 : Int)
                else
                  let r := rem4 p0 p1 p2
                  let u1 := r.getD x.2.1.1 0; let u2 := r.getD x.2.1.2 0
                  let w1 := r.getD x.2.2.1 0; let w2 := r.getD x.2.2.2 0
                  let e1 := bbit (H.adj p0 u1) + (bbit (H.adj p1 u1) <<< 1) + (bbit (H.adj p2 u1) <<< 2) +
                            (bbit (H.adj p0 u2) <<< 3) + (bbit (H.adj p1 u2) <<< 4) + (bbit (H.adj p2 u2) <<< 5) + (bbit (H.adj u1 u2) <<< 6)
                  let e2 := bbit (H.adj p0 w1) + (bbit (H.adj p1 w1) <<< 1) + (bbit (H.adj p2 w1) <<< 2) +
                            (bbit (H.adj p0 w2) <<< 3) + (bbit (H.adj p1 w2) <<< 4) + (bbit (H.adj p2 w2) <<< 5) + (bbit (H.adj w1 w2) <<< 6)
                  vecs.foldl (fun (s : Int) v => s + 2 * (v.getD (cls.getD e1 0) 0) * (v.getD (cls.getD e2 0) 0)) 0)).sum := by
      intro acc0 p0
      -- Linearize each `foldl` by factoring out the accumulator
      have hf1 : ∀ (l : List (Fin 7)) (F : Fin 7 → Int) (init : Int),
          l.foldl (fun acc x => acc + F x) init = init + (l.map F).sum := fun l F init => list_foldl_add l F init
      have hstep1 : ∀ (acc1 : Int) (p1 : Fin 7),
          (if p1 == p0 || H.adj p0 p1 != sa.adj 0 1 then acc1
           else (List.finRange 7).foldl (fun acc2 p2 =>
            if p2 == p0 || p2 == p1 || H.adj p0 p2 != sa.adj 0 2 || H.adj p1 p2 != sa.adj 1 2 then acc2
            else sp2.foldl (fun acc3 s =>
              let r := rem4 p0 p1 p2
              let u1 := r.getD s.1.1 0; let u2 := r.getD s.1.2 0
              let w1 := r.getD s.2.1 0; let w2 := r.getD s.2.2 0
              let e1 := bbit (H.adj p0 u1) + (bbit (H.adj p1 u1) <<< 1) + (bbit (H.adj p2 u1) <<< 2) +
                        (bbit (H.adj p0 u2) <<< 3) + (bbit (H.adj p1 u2) <<< 4) + (bbit (H.adj p2 u2) <<< 5) + (bbit (H.adj u1 u2) <<< 6)
              let e2 := bbit (H.adj p0 w1) + (bbit (H.adj p1 w1) <<< 1) + (bbit (H.adj p2 w1) <<< 2) +
                        (bbit (H.adj p0 w2) <<< 3) + (bbit (H.adj p1 w2) <<< 4) + (bbit (H.adj p2 w2) <<< 5) + (bbit (H.adj w1 w2) <<< 6)
              acc3 + vecs.foldl (fun (s : Int) v => s + 2 * (v.getD (cls.getD e1 0) 0) * (v.getD (cls.getD e2 0) 0)) 0) acc2) acc1) =
          acc1 + ((((List.finRange 7).filterMap fun p2 =>
            if p1 != p0 && p2 != p0 && p2 != p1 then some (p0, p1, p2) else none).flatMap fun t =>
              sp2.map fun s => (t, s)).map (fun x =>
                let p0 := x.1.1; let p1 := x.1.2.1; let p2 := x.1.2.2
                if H.adj p0 p1 != sa.adj 0 1 || H.adj p0 p2 != sa.adj 0 2 || H.adj p1 p2 != sa.adj 1 2 then (0 : Int)
                else
                  let r := rem4 p0 p1 p2
                  let u1 := r.getD x.2.1.1 0; let u2 := r.getD x.2.1.2 0
                  let w1 := r.getD x.2.2.1 0; let w2 := r.getD x.2.2.2 0
                  let e1 := bbit (H.adj p0 u1) + (bbit (H.adj p1 u1) <<< 1) + (bbit (H.adj p2 u1) <<< 2) +
                            (bbit (H.adj p0 u2) <<< 3) + (bbit (H.adj p1 u2) <<< 4) + (bbit (H.adj p2 u2) <<< 5) + (bbit (H.adj u1 u2) <<< 6)
                  let e2 := bbit (H.adj p0 w1) + (bbit (H.adj p1 w1) <<< 1) + (bbit (H.adj p2 w1) <<< 2) +
                            (bbit (H.adj p0 w2) <<< 3) + (bbit (H.adj p1 w2) <<< 4) + (bbit (H.adj p2 w2) <<< 5) + (bbit (H.adj w1 w2) <<< 6)
                  vecs.foldl (fun (s : Int) v => s + 2 * (v.getD (cls.getD e1 0) 0) * (v.getD (cls.getD e2 0) 0)) 0)).sum := by
        intro acc1 p1
        by_cases hp1 : p1 = p0
        · simp [hp1]
        · by_cases h01 : H.adj p0 p1 = sa.adj 0 1
          · simp only [beq_false_of_ne hp1, h01, bne_self_eq_false, bne_iff_ne.mpr hp1,
              Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
            have hstep2 : ∀ (acc2 : Int) (p2 : Fin 7),
                (if p2 == p0 || p2 == p1 || H.adj p0 p2 != sa.adj 0 2 || H.adj p1 p2 != sa.adj 1 2 then acc2
                 else sp2.foldl (fun acc3 s =>
                   let r := rem4 p0 p1 p2
                   let u1 := r.getD s.1.1 0; let u2 := r.getD s.1.2 0
                   let w1 := r.getD s.2.1 0; let w2 := r.getD s.2.2 0
                   let e1 := bbit (H.adj p0 u1) + (bbit (H.adj p1 u1) <<< 1) + (bbit (H.adj p2 u1) <<< 2) +
                             (bbit (H.adj p0 u2) <<< 3) + (bbit (H.adj p1 u2) <<< 4) + (bbit (H.adj p2 u2) <<< 5) + (bbit (H.adj u1 u2) <<< 6)
                   let e2 := bbit (H.adj p0 w1) + (bbit (H.adj p1 w1) <<< 1) + (bbit (H.adj p2 w1) <<< 2) +
                             (bbit (H.adj p0 w2) <<< 3) + (bbit (H.adj p1 w2) <<< 4) + (bbit (H.adj p2 w2) <<< 5) + (bbit (H.adj w1 w2) <<< 6)
                   acc3 + vecs.foldl (fun (s : Int) v => s + 2 * (v.getD (cls.getD e1 0) 0) * (v.getD (cls.getD e2 0) 0)) 0) acc2) =
                acc2 + (if p2 != p0 && p2 != p1 then
                  (sp2.map fun s =>
                    if H.adj p0 p2 != sa.adj 0 2 || H.adj p1 p2 != sa.adj 1 2 then (0 : Int)
                    else
                      let r := rem4 p0 p1 p2
                      let u1 := r.getD s.1.1 0; let u2 := r.getD s.1.2 0
                      let w1 := r.getD s.2.1 0; let w2 := r.getD s.2.2 0
                      let e1 := bbit (H.adj p0 u1) + (bbit (H.adj p1 u1) <<< 1) + (bbit (H.adj p2 u1) <<< 2) +
                                (bbit (H.adj p0 u2) <<< 3) + (bbit (H.adj p1 u2) <<< 4) + (bbit (H.adj p2 u2) <<< 5) + (bbit (H.adj u1 u2) <<< 6)
                      let e2 := bbit (H.adj p0 w1) + (bbit (H.adj p1 w1) <<< 1) + (bbit (H.adj p2 w1) <<< 2) +
                                (bbit (H.adj p0 w2) <<< 3) + (bbit (H.adj p1 w2) <<< 4) + (bbit (H.adj p2 w2) <<< 5) + (bbit (H.adj w1 w2) <<< 6)
                      vecs.foldl (fun (s : Int) v => s + 2 * (v.getD (cls.getD e1 0) 0) * (v.getD (cls.getD e2 0) 0)) 0).sum
                  else 0) := by
              intro acc2 p2
              by_cases h20 : p2 = p0
              · simp [h20]
              · by_cases h21 : p2 = p1
                · simp [h21]
                · by_cases hsig2 : H.adj p0 p2 = sa.adj 0 2 ∧ H.adj p1 p2 = sa.adj 1 2
                  · simp only [beq_false_of_ne h20, beq_false_of_ne h21, bne_iff_ne.mpr h20, bne_iff_ne.mpr h21,
                      hsig2.1, hsig2.2, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Bool.and_self]
                    rw [list_foldl_add]
                  · by_cases ha : H.adj p0 p2 = sa.adj 0 2
                    · have hb : H.adj p1 p2 ≠ sa.adj 1 2 := fun hb => hsig2 ⟨ha, hb⟩
                      simp [beq_false_of_ne h20, beq_false_of_ne h21, ha, bne_iff_ne.mpr hb, sp2]
                    · simp [beq_false_of_ne h20, beq_false_of_ne h21, bne_iff_ne.mpr ha, sp2]
            simp only [hstep2]
            rw [list_foldl_add]
            congr 1
            have hfm : ∀ (l : List (Fin 7)) (p : Fin 7 → Bool) (G : Fin 7 → Int),
                ((l.filterMap fun x => if p x then some x else none).map G).sum =
                (l.map fun x => if p x then G x else 0).sum := by
              intro l p G; induction l with
              | nil => simp
              | cons a t ih =>
                  simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
                  cases p a <;> simp [ih]
            simp only [list_sum_flatMap, List.map_map]
            rw [← hfm (List.finRange 7) (fun p2 => p2 != p0 && p2 != p1)]
            congr 1
            induction (List.finRange 7) with
            | nil => simp
            | cons a t ih =>
                cases hpa : (a != p0 && a != p1)
                · simp only [List.filterMap_cons, hpa, Bool.false_eq_true, ↓reduceIte, ih]
                · simp only [List.filterMap_cons, hpa, ↓reduceIte, List.map_cons, Function.comp_def,
                    h01, bne_self_eq_false, Bool.false_or, ih]
          · simp only [beq_false_of_ne hp1, bne_iff_ne.mpr h01, Bool.or_true, ↓reduceIte]
            have hzero_list : ∀ (l : List ((Fin 7 × Fin 7 × Fin 7) × ((Nat × Nat) × (Nat × Nat)))),
                (∀ x ∈ l, x.1.1 = p0 ∧ x.1.2.1 = p1) →
                (l.map fun x =>
                  if H.adj x.1.1 x.1.2.1 != sa.adj 0 1 || H.adj x.1.1 x.1.2.2 != sa.adj 0 2 || H.adj x.1.2.1 x.1.2.2 != sa.adj 1 2 then (0 : Int)
                  else
                    let r := rem4 x.1.1 x.1.2.1 x.1.2.2
                    let u1 := r.getD x.2.1.1 0; let u2 := r.getD x.2.1.2 0
                    let w1 := r.getD x.2.2.1 0; let w2 := r.getD x.2.2.2 0
                    let e1 := bbit (H.adj x.1.1 u1) + (bbit (H.adj x.1.2.1 u1) <<< 1) + (bbit (H.adj x.1.2.2 u1) <<< 2) +
                              (bbit (H.adj x.1.1 u2) <<< 3) + (bbit (H.adj x.1.2.1 u2) <<< 4) + (bbit (H.adj x.1.2.2 u2) <<< 5) + (bbit (H.adj u1 u2) <<< 6)
                    let e2 := bbit (H.adj x.1.1 w1) + (bbit (H.adj x.1.2.1 w1) <<< 1) + (bbit (H.adj x.1.2.2 w1) <<< 2) +
                              (bbit (H.adj x.1.1 w2) <<< 3) + (bbit (H.adj x.1.2.1 w2) <<< 4) + (bbit (H.adj x.1.2.2 w2) <<< 5) + (bbit (H.adj w1 w2) <<< 6)
                    vecs.foldl (fun (s : Int) v => s + 2 * (v.getD (cls.getD e1 0) 0) * (v.getD (cls.getD e2 0) 0)) 0).sum = 0 := by
              intro l hl; induction l with
              | nil => simp
              | cons a t ih =>
                  have ha := hl a List.mem_cons_self
                  simp only [List.map_cons, List.sum_cons, ha.1, ha.2, bne_iff_ne.mpr h01, Bool.true_or, ↓reduceIte, zero_add]
                  exact ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
            rw [hzero_list]
            · ring
            · intro x hx
              simp only [List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and, List.mem_map] at hx
              rcases hx with ⟨t, ⟨p2, hp2⟩, s, _, rfl⟩
              split_ifs at hp2 with hc
              injection hp2 with hp2; subst hp2; exact ⟨rfl, rfl⟩
      simp only [hstep1]
      rw [hf1, list_sum_flatMap]
    have houter : block35Dot H sm cls vecs =
        (List.finRange 7).foldl (fun acc0 p0 =>
          (List.finRange 7).foldl (fun acc1 p1 =>
            if p1 == p0 || H.adj p0 p1 != sa.adj 0 1 then acc1
            else (List.finRange 7).foldl (fun acc2 p2 =>
              if p2 == p0 || p2 == p1 || H.adj p0 p2 != sa.adj 0 2 || H.adj p1 p2 != sa.adj 1 2 then acc2
              else sp2.foldl (fun acc3 s =>
                let r := rem4 p0 p1 p2
                let u1 := r.getD s.1.1 0; let u2 := r.getD s.1.2 0
                let w1 := r.getD s.2.1 0; let w2 := r.getD s.2.2 0
                let e1 := bbit (H.adj p0 u1) + (bbit (H.adj p1 u1) <<< 1) + (bbit (H.adj p2 u1) <<< 2) +
                          (bbit (H.adj p0 u2) <<< 3) + (bbit (H.adj p1 u2) <<< 4) + (bbit (H.adj p2 u2) <<< 5) + (bbit (H.adj u1 u2) <<< 6)
                let e2 := bbit (H.adj p0 w1) + (bbit (H.adj p1 w1) <<< 1) + (bbit (H.adj p2 w1) <<< 2) +
                          (bbit (H.adj p0 w2) <<< 3) + (bbit (H.adj p1 w2) <<< 4) + (bbit (H.adj p2 w2) <<< 5) + (bbit (H.adj w1 w2) <<< 6)
                acc3 + vecs.foldl (fun (s : Int) v => s + 2 * (v.getD (cls.getD e1 0) 0) * (v.getD (cls.getD e2 0) 0)) 0) acc2) acc1) acc0) 0 := rfl
    rw [houter]
    simp only [hfold_inner]
    rw [list_foldl_add, zero_add]
    have hitems_eq : items = (List.finRange 7).flatMap fun p0 =>
        (List.finRange 7).flatMap fun p1 =>
          ((List.finRange 7).filterMap fun p2 =>
            if p1 != p0 && p2 != p0 && p2 != p1 then some (p0, p1, p2) else none).flatMap fun t =>
              sp2.map fun s => (t, s) := by
      simp only [items, trips, List.flatMap_assoc]
    rw [hitems_eq, list_sum_flatMap]
  -- Piece 4: block 56 (`∑ e, canonBlk56 (H|_e) sm cls vecs = block56Dot H sm cls vecs`)
  have hblk56 : ∀ (sm : Nat) (cls : Array Nat) (vecs : Array (Array Int)),
      (∑ e : Equiv.Perm (Fin 7), canonBlk56 (H.induced e e.injective) sm cls vecs) =
        block56Dot H sm cls vecs := by
    intro sm cls vecs
    let sa := Tournament.ofBitmask 5 sm
    let emb5 : Finset (Fin 5 → Fin 7) := Finset.univ.filter Function.Injective
    -- Partition `Perm (Fin 7)` by `y := (fun k : Fin 5 => e ⟨k.val, by omega⟩) ∈ emb5`!
    -- Each fiber has card 2 (`card_perm_5_fiber`), with `(e 5, e 6) ∈ {(u, v), (v, u)}`,
    -- and `canonBlk56` is symmetric in `u, v`, matching `2 * ∑_r v[r][i1]*v[r][i2]` in `block56Dot`!
    have hbiU56 : (∑ e : Equiv.Perm (Fin 7), canonBlk56 (H.induced e e.injective) sm cls vecs) =
        ∑ y ∈ emb5, ∑ e ∈ Finset.univ.filter (fun e : Equiv.Perm (Fin 7) => ∀ k : Fin 5, e ⟨k.val, by omega⟩ = y k),
          canonBlk56 (H.induced e e.injective) sm cls vecs := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl); ext e
        simp only [Finset.mem_univ, Finset.mem_biUnion, emb5, Finset.mem_filter, true_and, true_iff]
        refine ⟨fun k => e ⟨k.val, by omega⟩, fun a b hab => Fin.ext (by have := congrArg Fin.val (e.injective hab); dsimp at this; omega), fun _ => rfl⟩
      · intro y1 _ y2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro e h1 h2
        apply hne; funext k
        exact ((Finset.mem_filter.mp h1).2 k).symm.trans ((Finset.mem_filter.mp h2).2 k)
    rw [hbiU56]
    have hfib56 : ∀ y ∈ emb5,
        let rem := ((List.finRange 7).filter (fun w => w != y 0 && w != y 1 && w != y 2 && w != y 3 && w != y 4)).toArray
        let u := rem.getD 0 0; let v := rem.getD 1 0
        (∑ e ∈ Finset.univ.filter (fun e : Equiv.Perm (Fin 7) => ∀ k : Fin 5, e ⟨k.val, by omega⟩ = y k),
          canonBlk56 (H.induced e e.injective) sm cls vecs) =
        if (List.finRange 5).all (fun a => (List.finRange 5).all fun b => H.adj (y a) (y b) == sa.adj a b) then
          let e1 := bbit (H.adj (y 0) u) + (bbit (H.adj (y 1) u) <<< 1) + (bbit (H.adj (y 2) u) <<< 2) + (bbit (H.adj (y 3) u) <<< 3) + (bbit (H.adj (y 4) u) <<< 4)
          let e2 := bbit (H.adj (y 0) v) + (bbit (H.adj (y 1) v) <<< 1) + (bbit (H.adj (y 2) v) <<< 2) + (bbit (H.adj (y 3) v) <<< 3) + (bbit (H.adj (y 4) v) <<< 4)
          vecs.foldl (fun (s : Int) vec => s + 2 * (vec.getD (cls.getD e1 0) 0) * (vec.getD (cls.getD e2 0) 0)) 0
        else 0 := by
      intro y hy
      have hy_inj : Function.Injective y := (Finset.mem_filter.mp hy).2
      dsimp only
      set fl := (List.finRange 7).filter (fun w => w != y 0 && w != y 1 && w != y 2 && w != y 3 && w != y 4)
      set rem := fl.toArray
      set u := rem.getD 0 0; set v := rem.getD 1 0
      have hfl_nodup : fl.Nodup := (List.nodup_finRange 7).filter _
      have hfl_mem : ∀ w : Fin 7, w ∈ fl ↔ w ∉ Finset.univ.image y := by
        intro w
        simp only [fl, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, bne_iff_ne,
          Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        constructor
        · intro h k; fin_cases k <;> [exact h.1.1.1.1.symm; exact h.1.1.1.2.symm; exact h.1.1.2.symm; exact h.1.2.symm; exact h.2.symm]
        · intro h; exact ⟨⟨⟨⟨Ne.symm (h 0), Ne.symm (h 1)⟩, Ne.symm (h 2)⟩, Ne.symm (h 3)⟩, Ne.symm (h 4)⟩
      have hfl_toFinset : fl.toFinset = Finset.univ \ Finset.univ.image y := by
        ext w; simp [hfl_mem]
      have hfl_len : fl.length = 2 := by
        rw [← List.toFinset_card_of_nodup hfl_nodup, hfl_toFinset, Finset.card_sdiff, Finset.inter_univ,
          Finset.card_univ, Fintype.card_fin, Finset.card_image_of_injective _ hy_inj, Finset.card_fin]
      have hfl_pair : fl = [u, v] := by
        cases h0 : fl with
        | nil => simp [h0] at hfl_len
        | cons u0 t1 =>
          cases h1 : t1 with
          | nil => simp [h0, h1] at hfl_len
          | cons v0 t2 =>
            cases h2 : t2 with
            | cons _ _ => simp [h0, h1, h2] at hfl_len
            | nil =>
              have hu_eq : u = u0 := by simp [u, rem, h0, h1, h2]
              have hv_eq : v = v0 := by simp [v, rem, h0, h1, h2]
              rw [hu_eq, hv_eq]
      have huv_ne : u ≠ v := by
        rw [hfl_pair] at hfl_nodup
        simp only [List.nodup_cons, List.mem_singleton] at hfl_nodup
        exact hfl_nodup.1
      have hu : ∀ k : Fin 5, y k ≠ u := by
        have hm : u ∈ fl := by rw [hfl_pair]; simp
        have hnot := (hfl_mem u).mp hm
        intro k hk; exact hnot (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
      have hv : ∀ k : Fin 5, y k ≠ v := by
        have hm : v ∈ fl := by rw [hfl_pair]; simp
        have hnot := (hfl_mem v).mp hm
        intro k hk; exact hnot (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
      have hc2 := card_perm_5_fiber y hy_inj u v huv_ne hu hv
      have hU : Finset.univ = insert u (insert v (Finset.univ.image y)) := by
        apply Eq.symm; apply Finset.eq_univ_of_card
        have hu' : u ∉ insert v (Finset.univ.image y) := by simp [huv_ne, hu]
        have hv' : v ∉ Finset.univ.image y := by simp [hv]
        rw [Finset.card_insert_of_notMem hu', Finset.card_insert_of_notMem hv',
            Finset.card_image_of_injective _ hy_inj, Finset.card_fin]; simp
      by_cases hsig : (List.finRange 5).all (fun a => (List.finRange 5).all fun b => H.adj (y a) (y b) == sa.adj a b) = true
      · simp only [hsig, ↓reduceIte, dotVecs_eq_two_sum]
        have hconst : ∀ e ∈ Finset.univ.filter (fun e : Equiv.Perm (Fin 7) => ∀ k : Fin 5, e ⟨k.val, by omega⟩ = y k),
            canonBlk56 (H.induced e e.injective) sm cls vecs =
              ∑ r : Fin vecs.size,
                (vecs[r].getD (cls.getD (bbit (H.adj (y 0) u) + (bbit (H.adj (y 1) u) <<< 1) + (bbit (H.adj (y 2) u) <<< 2) + (bbit (H.adj (y 3) u) <<< 3) + (bbit (H.adj (y 4) u) <<< 4)) 0) 0) *
                (vecs[r].getD (cls.getD (bbit (H.adj (y 0) v) + (bbit (H.adj (y 1) v) <<< 1) + (bbit (H.adj (y 2) v) <<< 2) + (bbit (H.adj (y 3) v) <<< 3) + (bbit (H.adj (y 4) v) <<< 4)) 0) 0) := by
          intro e he
          have hey := (Finset.mem_filter.mp he).2
          have h56 : (e 5 = u ∧ e 6 = v) ∨ (e 5 = v ∧ e 6 = u) := by
            have hmem : ∀ a : Fin 7, a = e 5 ∨ a = e 6 → a = u ∨ a = v := by
              intro a ha
              have hm : a ∈ insert u (insert v (Finset.univ.image y)) := by rw [← hU]; exact Finset.mem_univ a
              simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hm
              rcases hm with rfl | rfl | ⟨k, rfl⟩
              · left; rfl
              · right; rfl
              · exfalso; rcases ha with h5 | h6
                · rw [← hey k] at h5; exact absurd (e.injective h5) (fun h => by have hk := k.isLt; have := congrArg Fin.val h; dsimp at this; omega)
                · rw [← hey k] at h6; exact absurd (e.injective h6) (fun h => by have hk := k.isLt; have := congrArg Fin.val h; dsimp at this; omega)
            have h5 := hmem (e 5) (Or.inl rfl); have h6 := hmem (e 6) (Or.inr rfl)
            have hne := e.injective.ne (by decide : (5 : Fin 7) ≠ 6)
            rcases h5 with h5 | h5 <;> rcases h6 with h6 | h6
            · exact absurd (h5.trans h6.symm) hne
            · exact Or.inl ⟨h5, h6⟩
            · exact Or.inr ⟨h5, h6⟩
            · exact absurd (h5.trans h6.symm) hne
          unfold canonBlk56 isSigma5 canonBlk56Val
          simp only [Tournament.induced]
          have his : ((List.finRange 5).all fun a => (List.finRange 5).all fun b =>
              H.adj (e ⟨a.val, by omega⟩) (e ⟨b.val, by omega⟩) == (Tournament.ofBitmask 5 sm).adj a b) = true := by
            simp only [hey]; exact hsig
          have hey0 : e 0 = y 0 := hey 0
          have hey1 : e 1 = y 1 := hey 1
          have hey2 : e 2 = y 2 := hey 2
          have hey3 : e 3 = y 3 := hey 3
          have hey4 : e 4 = y 4 := hey 4
          simp only [his, ↓reduceIte, hey0, hey1, hey2, hey3, hey4]
          rcases h56 with ⟨h5, h6⟩ | ⟨h5, h6⟩
          · simp only [h5, h6]
          · simp only [h5, h6]; refine Finset.sum_congr rfl fun r _ => mul_comm _ _
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, hc2]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
      · simp only [hsig, ↓reduceIte]
        apply Finset.sum_eq_zero; intro e he
        have hey := (Finset.mem_filter.mp he).2
        unfold canonBlk56 isSigma5
        simp only [Tournament.induced]
        have his : ((List.finRange 5).all fun a => (List.finRange 5).all fun b =>
            H.adj (e ⟨a.val, by omega⟩) (e ⟨b.val, by omega⟩) == (Tournament.ofBitmask 5 sm).adj a b) = false := by
          simp only [hey]; cases h : ((List.finRange 5).all fun a => (List.finRange 5).all fun b => H.adj (y a) (y b) == sa.adj a b) <;> simp_all
        simp only [his, Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_congr rfl hfib56]
    -- Equate the sum over `emb5` (injective 5-tuples matching `sa`) with the nested `block56Dot` foldl!
    -- Express both sides as sums over `Fin 7 × Fin 7 × Fin 7 × Fin 7 × Fin 7`!
    let G5 (p0 p1 p2 p3 p4 : Fin 7) : Int :=
      if p1 != p0 && p2 != p0 && p2 != p1 && p3 != p0 && p3 != p1 && p3 != p2 &&
         p4 != p0 && p4 != p1 && p4 != p2 && p4 != p3 &&
         H.adj p0 p1 == sa.adj 0 1 && H.adj p0 p2 == sa.adj 0 2 && H.adj p1 p2 == sa.adj 1 2 &&
         H.adj p0 p3 == sa.adj 0 3 && H.adj p1 p3 == sa.adj 1 3 && H.adj p2 p3 == sa.adj 2 3 &&
         H.adj p0 p4 == sa.adj 0 4 && H.adj p1 p4 == sa.adj 1 4 && H.adj p2 p4 == sa.adj 2 4 && H.adj p3 p4 == sa.adj 3 4 then
        let rem := ((List.finRange 7).filter (fun w => w != p0 && w != p1 && w != p2 && w != p3 && w != p4)).toArray
        let u := rem.getD 0 0; let v := rem.getD 1 0
        let e1 := bbit (H.adj p0 u) + (bbit (H.adj p1 u) <<< 1) + (bbit (H.adj p2 u) <<< 2) + (bbit (H.adj p3 u) <<< 3) + (bbit (H.adj p4 u) <<< 4)
        let e2 := bbit (H.adj p0 v) + (bbit (H.adj p1 v) <<< 1) + (bbit (H.adj p2 v) <<< 2) + (bbit (H.adj p3 v) <<< 3) + (bbit (H.adj p4 v) <<< 4)
        vecs.foldl (fun (s : Int) vec => s + 2 * (vec.getD (cls.getD e1 0) 0) * (vec.getD (cls.getD e2 0) 0)) 0
      else 0
    have hfold5 :
        ((List.finRange 7).foldl (fun acc0 p0 =>
          (List.finRange 7).foldl (fun acc1 p1 =>
            if p1 == p0 || H.adj p0 p1 != sa.adj 0 1 then acc1
            else (List.finRange 7).foldl (fun acc2 p2 =>
              if p2 == p0 || p2 == p1 || H.adj p0 p2 != sa.adj 0 2 || H.adj p1 p2 != sa.adj 1 2 then acc2
              else (List.finRange 7).foldl (fun acc3 p3 =>
                if p3 == p0 || p3 == p1 || p3 == p2 || H.adj p0 p3 != sa.adj 0 3 || H.adj p1 p3 != sa.adj 1 3 || H.adj p2 p3 != sa.adj 2 3 then acc3
                else (List.finRange 7).foldl (fun acc4 p4 =>
                  if p4 == p0 || p4 == p1 || p4 == p2 || p4 == p3 ||
                     H.adj p0 p4 != sa.adj 0 4 || H.adj p1 p4 != sa.adj 1 4 || H.adj p2 p4 != sa.adj 2 4 || H.adj p3 p4 != sa.adj 3 4 then acc4
                  else
                    let rem := ((List.finRange 7).filter (fun w => w != p0 && w != p1 && w != p2 && w != p3 && w != p4)).toArray
                    let u := rem.getD 0 0; let v := rem.getD 1 0
                    let e1 := bbit (H.adj p0 u) + (bbit (H.adj p1 u) <<< 1) + (bbit (H.adj p2 u) <<< 2) + (bbit (H.adj p3 u) <<< 3) + (bbit (H.adj p4 u) <<< 4)
                    let e2 := bbit (H.adj p0 v) + (bbit (H.adj p1 v) <<< 1) + (bbit (H.adj p2 v) <<< 2) + (bbit (H.adj p3 v) <<< 3) + (bbit (H.adj p4 v) <<< 4)
                    acc4 + vecs.foldl (fun (s : Int) vec => s + 2 * (vec.getD (cls.getD e1 0) 0) * (vec.getD (cls.getD e2 0) 0)) 0) acc3) acc2) acc1) acc0) 0) =
        ∑ p0 : Fin 7, ∑ p1 : Fin 7, ∑ p2 : Fin 7, ∑ p3 : Fin 7, ∑ p4 : Fin 7, G5 p0 p1 p2 p3 p4 := by
      have hfin7 : ∀ (F : Fin 7 → Int) (init : Int),
          (List.finRange 7).foldl (fun acc x => acc + F x) init = init + ∑ x : Fin 7, F x := by
        intro F init; rw [list_foldl_add]
        have hU : (Finset.univ : Finset (Fin 7)) = (List.finRange 7).toFinset := by ext x; simp
        rw [hU, List.sum_toFinset _ (List.nodup_finRange 7)]
      have hite_fold : ∀ (c : Bool) (body : Int → Int) (s : Int) (acc : Int),
          (∀ a, body a = a + s) → (if c then acc else body acc) = acc + (if c then 0 else s) := by
        intro c body s acc hb; cases c <;> simp [hb]
      have h4 : ∀ (p0 p1 p2 p3 : Fin 7) (acc3 : Int),
          ((List.finRange 7).foldl (fun acc4 p4 =>
            if p4 == p0 || p4 == p1 || p4 == p2 || p4 == p3 ||
               H.adj p0 p4 != sa.adj 0 4 || H.adj p1 p4 != sa.adj 1 4 || H.adj p2 p4 != sa.adj 2 4 || H.adj p3 p4 != sa.adj 3 4 then acc4
            else
              let rem := ((List.finRange 7).filter (fun w => w != p0 && w != p1 && w != p2 && w != p3 && w != p4)).toArray
              let u := rem.getD 0 0; let v := rem.getD 1 0
              let e1 := bbit (H.adj p0 u) + (bbit (H.adj p1 u) <<< 1) + (bbit (H.adj p2 u) <<< 2) + (bbit (H.adj p3 u) <<< 3) + (bbit (H.adj p4 u) <<< 4)
              let e2 := bbit (H.adj p0 v) + (bbit (H.adj p1 v) <<< 1) + (bbit (H.adj p2 v) <<< 2) + (bbit (H.adj p3 v) <<< 3) + (bbit (H.adj p4 v) <<< 4)
              acc4 + vecs.foldl (fun (s : Int) vec => s + 2 * (vec.getD (cls.getD e1 0) 0) * (vec.getD (cls.getD e2 0) 0)) 0) acc3) =
          acc3 + ∑ p4 : Fin 7,
            if p4 == p0 || p4 == p1 || p4 == p2 || p4 == p3 ||
               H.adj p0 p4 != sa.adj 0 4 || H.adj p1 p4 != sa.adj 1 4 || H.adj p2 p4 != sa.adj 2 4 || H.adj p3 p4 != sa.adj 3 4 then (0 : Int)
            else
              let rem := ((List.finRange 7).filter (fun w => w != p0 && w != p1 && w != p2 && w != p3 && w != p4)).toArray
              let u := rem.getD 0 0; let v := rem.getD 1 0
              let e1 := bbit (H.adj p0 u) + (bbit (H.adj p1 u) <<< 1) + (bbit (H.adj p2 u) <<< 2) + (bbit (H.adj p3 u) <<< 3) + (bbit (H.adj p4 u) <<< 4)
              let e2 := bbit (H.adj p0 v) + (bbit (H.adj p1 v) <<< 1) + (bbit (H.adj p2 v) <<< 2) + (bbit (H.adj p3 v) <<< 3) + (bbit (H.adj p4 v) <<< 4)
              vecs.foldl (fun (s : Int) vec => s + 2 * (vec.getD (cls.getD e1 0) 0) * (vec.getD (cls.getD e2 0) 0)) 0 := by
        intro p0 p1 p2 p3 acc3
        have hstep4 : ∀ (acc4 : Int) (p4 : Fin 7),
            (if p4 == p0 || p4 == p1 || p4 == p2 || p4 == p3 ||
               H.adj p0 p4 != sa.adj 0 4 || H.adj p1 p4 != sa.adj 1 4 || H.adj p2 p4 != sa.adj 2 4 || H.adj p3 p4 != sa.adj 3 4 then acc4
            else
              let rem := ((List.finRange 7).filter (fun w => w != p0 && w != p1 && w != p2 && w != p3 && w != p4)).toArray
              let u := rem.getD 0 0; let v := rem.getD 1 0
              let e1 := bbit (H.adj p0 u) + (bbit (H.adj p1 u) <<< 1) + (bbit (H.adj p2 u) <<< 2) + (bbit (H.adj p3 u) <<< 3) + (bbit (H.adj p4 u) <<< 4)
              let e2 := bbit (H.adj p0 v) + (bbit (H.adj p1 v) <<< 1) + (bbit (H.adj p2 v) <<< 2) + (bbit (H.adj p3 v) <<< 3) + (bbit (H.adj p4 v) <<< 4)
              acc4 + vecs.foldl (fun (s : Int) vec => s + 2 * (vec.getD (cls.getD e1 0) 0) * (vec.getD (cls.getD e2 0) 0)) 0) =
            acc4 + (if p4 == p0 || p4 == p1 || p4 == p2 || p4 == p3 ||
               H.adj p0 p4 != sa.adj 0 4 || H.adj p1 p4 != sa.adj 1 4 || H.adj p2 p4 != sa.adj 2 4 || H.adj p3 p4 != sa.adj 3 4 then (0 : Int)
            else
              let rem := ((List.finRange 7).filter (fun w => w != p0 && w != p1 && w != p2 && w != p3 && w != p4)).toArray
              let u := rem.getD 0 0; let v := rem.getD 1 0
              let e1 := bbit (H.adj p0 u) + (bbit (H.adj p1 u) <<< 1) + (bbit (H.adj p2 u) <<< 2) + (bbit (H.adj p3 u) <<< 3) + (bbit (H.adj p4 u) <<< 4)
              let e2 := bbit (H.adj p0 v) + (bbit (H.adj p1 v) <<< 1) + (bbit (H.adj p2 v) <<< 2) + (bbit (H.adj p3 v) <<< 3) + (bbit (H.adj p4 v) <<< 4)
              vecs.foldl (fun (s : Int) vec => s + 2 * (vec.getD (cls.getD e1 0) 0) * (vec.getD (cls.getD e2 0) 0)) 0) := by
          intro acc4 p4; split_ifs <;> simp
        simp only [hstep4]; exact hfin7 _ acc3
      simp only [h4]
      -- Unwind the outer 4 foldls identically
      have h3 : ∀ (p0 p1 p2 : Fin 7) (acc2 : Int),
          ((List.finRange 7).foldl (fun acc3 p3 =>
            if p3 == p0 || p3 == p1 || p3 == p2 || H.adj p0 p3 != sa.adj 0 3 || H.adj p1 p3 != sa.adj 1 3 || H.adj p2 p3 != sa.adj 2 3 then acc3
            else acc3 + ∑ p4 : Fin 7,
              if p4 == p0 || p4 == p1 || p4 == p2 || p4 == p3 ||
                 H.adj p0 p4 != sa.adj 0 4 || H.adj p1 p4 != sa.adj 1 4 || H.adj p2 p4 != sa.adj 2 4 || H.adj p3 p4 != sa.adj 3 4 then (0 : Int)
              else
                let rem := ((List.finRange 7).filter (fun w => w != p0 && w != p1 && w != p2 && w != p3 && w != p4)).toArray
                let u := rem.getD 0 0; let v := rem.getD 1 0
                let e1 := bbit (H.adj p0 u) + (bbit (H.adj p1 u) <<< 1) + (bbit (H.adj p2 u) <<< 2) + (bbit (H.adj p3 u) <<< 3) + (bbit (H.adj p4 u) <<< 4)
                let e2 := bbit (H.adj p0 v) + (bbit (H.adj p1 v) <<< 1) + (bbit (H.adj p2 v) <<< 2) + (bbit (H.adj p3 v) <<< 3) + (bbit (H.adj p4 v) <<< 4)
                vecs.foldl (fun (s : Int) vec => s + 2 * (vec.getD (cls.getD e1 0) 0) * (vec.getD (cls.getD e2 0) 0)) 0) acc2) =
          acc2 + ∑ p3 : Fin 7, ∑ p4 : Fin 7,
            if p3 == p0 || p3 == p1 || p3 == p2 || H.adj p0 p3 != sa.adj 0 3 || H.adj p1 p3 != sa.adj 1 3 || H.adj p2 p3 != sa.adj 2 3 ||
               p4 == p0 || p4 == p1 || p4 == p2 || p4 == p3 ||
               H.adj p0 p4 != sa.adj 0 4 || H.adj p1 p4 != sa.adj 1 4 || H.adj p2 p4 != sa.adj 2 4 || H.adj p3 p4 != sa.adj 3 4 then (0 : Int)
            else
              let rem := ((List.finRange 7).filter (fun w => w != p0 && w != p1 && w != p2 && w != p3 && w != p4)).toArray
              let u := rem.getD 0 0; let v := rem.getD 1 0
              let e1 := bbit (H.adj p0 u) + (bbit (H.adj p1 u) <<< 1) + (bbit (H.adj p2 u) <<< 2) + (bbit (H.adj p3 u) <<< 3) + (bbit (H.adj p4 u) <<< 4)
              let e2 := bbit (H.adj p0 v) + (bbit (H.adj p1 v) <<< 1) + (bbit (H.adj p2 v) <<< 2) + (bbit (H.adj p3 v) <<< 3) + (bbit (H.adj p4 v) <<< 4)
              vecs.foldl (fun (s : Int) vec => s + 2 * (vec.getD (cls.getD e1 0) 0) * (vec.getD (cls.getD e2 0) 0)) 0 := by
        intro p0 p1 p2 acc2
        have : ∀ (acc3 : Int) (p3 : Fin 7),
            (if p3 == p0 || p3 == p1 || p3 == p2 || H.adj p0 p3 != sa.adj 0 3 || H.adj p1 p3 != sa.adj 1 3 || H.adj p2 p3 != sa.adj 2 3 then acc3
             else acc3 + ∑ p4 : Fin 7,
              if p4 == p0 || p4 == p1 || p4 == p2 || p4 == p3 ||
                 H.adj p0 p4 != sa.adj 0 4 || H.adj p1 p4 != sa.adj 1 4 || H.adj p2 p4 != sa.adj 2 4 || H.adj p3 p4 != sa.adj 3 4 then (0 : Int)
              else
                let rem := ((List.finRange 7).filter (fun w => w != p0 && w != p1 && w != p2 && w != p3 && w != p4)).toArray
                let u := rem.getD 0 0; let v := rem.getD 1 0
                let e1 := bbit (H.adj p0 u) + (bbit (H.adj p1 u) <<< 1) + (bbit (H.adj p2 u) <<< 2) + (bbit (H.adj p3 u) <<< 3) + (bbit (H.adj p4 u) <<< 4)
                let e2 := bbit (H.adj p0 v) + (bbit (H.adj p1 v) <<< 1) + (bbit (H.adj p2 v) <<< 2) + (bbit (H.adj p3 v) <<< 3) + (bbit (H.adj p4 v) <<< 4)
                vecs.foldl (fun (s : Int) vec => s + 2 * (vec.getD (cls.getD e1 0) 0) * (vec.getD (cls.getD e2 0) 0)) 0) =
            acc3 + ∑ p4 : Fin 7,
              if p3 == p0 || p3 == p1 || p3 == p2 || H.adj p0 p3 != sa.adj 0 3 || H.adj p1 p3 != sa.adj 1 3 || H.adj p2 p3 != sa.adj 2 3 ||
                 p4 == p0 || p4 == p1 || p4 == p2 || p4 == p3 ||
                 H.adj p0 p4 != sa.adj 0 4 || H.adj p1 p4 != sa.adj 1 4 || H.adj p2 p4 != sa.adj 2 4 || H.adj p3 p4 != sa.adj 3 4 then (0 : Int)
              else
                let rem := ((List.finRange 7).filter (fun w => w != p0 && w != p1 && w != p2 && w != p3 && w != p4)).toArray
                let u := rem.getD 0 0; let v := rem.getD 1 0
                let e1 := bbit (H.adj p0 u) + (bbit (H.adj p1 u) <<< 1) + (bbit (H.adj p2 u) <<< 2) + (bbit (H.adj p3 u) <<< 3) + (bbit (H.adj p4 u) <<< 4)
                let e2 := bbit (H.adj p0 v) + (bbit (H.adj p1 v) <<< 1) + (bbit (H.adj p2 v) <<< 2) + (bbit (H.adj p3 v) <<< 3) + (bbit (H.adj p4 v) <<< 4)
                vecs.foldl (fun (s : Int) vec => s + 2 * (vec.getD (cls.getD e1 0) 0) * (vec.getD (cls.getD e2 0) 0)) 0 := by
          intro acc3 p3
          cases hc : (p3 == p0 || p3 == p1 || p3 == p2 || H.adj p0 p3 != sa.adj 0 3 || H.adj p1 p3 != sa.adj 1 3 || H.adj p2 p3 != sa.adj 2 3) <;> simp [hc]
        simp only [this]; exact hfin7 _ acc2
      simp only [h3]
      have h2 : ∀ (p0 p1 : Fin 7) (acc1 : Int),
          ((List.finRange 7).foldl (fun acc2 p2 =>
            if p2 == p0 || p2 == p1 || H.adj p0 p2 != sa.adj 0 2 || H.adj p1 p2 != sa.adj 1 2 then acc2
            else acc2 + ∑ p3 : Fin 7, ∑ p4 : Fin 7,
              if p3 == p0 || p3 == p1 || p3 == p2 || H.adj p0 p3 != sa.adj 0 3 || H.adj p1 p3 != sa.adj 1 3 || H.adj p2 p3 != sa.adj 2 3 ||
                 p4 == p0 || p4 == p1 || p4 == p2 || p4 == p3 ||
                 H.adj p0 p4 != sa.adj 0 4 || H.adj p1 p4 != sa.adj 1 4 || H.adj p2 p4 != sa.adj 2 4 || H.adj p3 p4 != sa.adj 3 4 then (0 : Int)
              else
                let rem := ((List.finRange 7).filter (fun w => w != p0 && w != p1 && w != p2 && w != p3 && w != p4)).toArray
                let u := rem.getD 0 0; let v := rem.getD 1 0
                let e1 := bbit (H.adj p0 u) + (bbit (H.adj p1 u) <<< 1) + (bbit (H.adj p2 u) <<< 2) + (bbit (H.adj p3 u) <<< 3) + (bbit (H.adj p4 u) <<< 4)
                let e2 := bbit (H.adj p0 v) + (bbit (H.adj p1 v) <<< 1) + (bbit (H.adj p2 v) <<< 2) + (bbit (H.adj p3 v) <<< 3) + (bbit (H.adj p4 v) <<< 4)
                vecs.foldl (fun (s : Int) vec => s + 2 * (vec.getD (cls.getD e1 0) 0) * (vec.getD (cls.getD e2 0) 0)) 0) acc1) =
          acc1 + ∑ p2 : Fin 7, ∑ p3 : Fin 7, ∑ p4 : Fin 7,
            if p2 == p0 || p2 == p1 || H.adj p0 p2 != sa.adj 0 2 || H.adj p1 p2 != sa.adj 1 2 ||
               p3 == p0 || p3 == p1 || p3 == p2 || H.adj p0 p3 != sa.adj 0 3 || H.adj p1 p3 != sa.adj 1 3 || H.adj p2 p3 != sa.adj 2 3 ||
               p4 == p0 || p4 == p1 || p4 == p2 || p4 == p3 ||
               H.adj p0 p4 != sa.adj 0 4 || H.adj p1 p4 != sa.adj 1 4 || H.adj p2 p4 != sa.adj 2 4 || H.adj p3 p4 != sa.adj 3 4 then (0 : Int)
            else
              let rem := ((List.finRange 7).filter (fun w => w != p0 && w != p1 && w != p2 && w != p3 && w != p4)).toArray
              let u := rem.getD 0 0; let v := rem.getD 1 0
              let e1 := bbit (H.adj p0 u) + (bbit (H.adj p1 u) <<< 1) + (bbit (H.adj p2 u) <<< 2) + (bbit (H.adj p3 u) <<< 3) + (bbit (H.adj p4 u) <<< 4)
              let e2 := bbit (H.adj p0 v) + (bbit (H.adj p1 v) <<< 1) + (bbit (H.adj p2 v) <<< 2) + (bbit (H.adj p3 v) <<< 3) + (bbit (H.adj p4 v) <<< 4)
              vecs.foldl (fun (s : Int) vec => s + 2 * (vec.getD (cls.getD e1 0) 0) * (vec.getD (cls.getD e2 0) 0)) 0 := by
        intro p0 p1 acc1
        have hstep2 : ∀ (acc2 : Int) (p2 : Fin 7),
            (if p2 == p0 || p2 == p1 || H.adj p0 p2 != sa.adj 0 2 || H.adj p1 p2 != sa.adj 1 2 then acc2
             else acc2 + ∑ p3 : Fin 7, ∑ p4 : Fin 7,
              if p3 == p0 || p3 == p1 || p3 == p2 || H.adj p0 p3 != sa.adj 0 3 || H.adj p1 p3 != sa.adj 1 3 || H.adj p2 p3 != sa.adj 2 3 ||
                 p4 == p0 || p4 == p1 || p4 == p2 || p4 == p3 ||
                 H.adj p0 p4 != sa.adj 0 4 || H.adj p1 p4 != sa.adj 1 4 || H.adj p2 p4 != sa.adj 2 4 || H.adj p3 p4 != sa.adj 3 4 then (0 : Int)
              else
                let rem := ((List.finRange 7).filter (fun w => w != p0 && w != p1 && w != p2 && w != p3 && w != p4)).toArray
                let u := rem.getD 0 0; let v := rem.getD 1 0
                let e1 := bbit (H.adj p0 u) + (bbit (H.adj p1 u) <<< 1) + (bbit (H.adj p2 u) <<< 2) + (bbit (H.adj p3 u) <<< 3) + (bbit (H.adj p4 u) <<< 4)
                let e2 := bbit (H.adj p0 v) + (bbit (H.adj p1 v) <<< 1) + (bbit (H.adj p2 v) <<< 2) + (bbit (H.adj p3 v) <<< 3) + (bbit (H.adj p4 v) <<< 4)
                vecs.foldl (fun (s : Int) vec => s + 2 * (vec.getD (cls.getD e1 0) 0) * (vec.getD (cls.getD e2 0) 0)) 0) =
            acc2 + ∑ p3 : Fin 7, ∑ p4 : Fin 7,
              if p2 == p0 || p2 == p1 || H.adj p0 p2 != sa.adj 0 2 || H.adj p1 p2 != sa.adj 1 2 ||
                 p3 == p0 || p3 == p1 || p3 == p2 || H.adj p0 p3 != sa.adj 0 3 || H.adj p1 p3 != sa.adj 1 3 || H.adj p2 p3 != sa.adj 2 3 ||
                 p4 == p0 || p4 == p1 || p4 == p2 || p4 == p3 ||
                 H.adj p0 p4 != sa.adj 0 4 || H.adj p1 p4 != sa.adj 1 4 || H.adj p2 p4 != sa.adj 2 4 || H.adj p3 p4 != sa.adj 3 4 then (0 : Int)
              else
                let rem := ((List.finRange 7).filter (fun w => w != p0 && w != p1 && w != p2 && w != p3 && w != p4)).toArray
                let u := rem.getD 0 0; let v := rem.getD 1 0
                let e1 := bbit (H.adj p0 u) + (bbit (H.adj p1 u) <<< 1) + (bbit (H.adj p2 u) <<< 2) + (bbit (H.adj p3 u) <<< 3) + (bbit (H.adj p4 u) <<< 4)
                let e2 := bbit (H.adj p0 v) + (bbit (H.adj p1 v) <<< 1) + (bbit (H.adj p2 v) <<< 2) + (bbit (H.adj p3 v) <<< 3) + (bbit (H.adj p4 v) <<< 4)
                vecs.foldl (fun (s : Int) vec => s + 2 * (vec.getD (cls.getD e1 0) 0) * (vec.getD (cls.getD e2 0) 0)) 0 := by
          intro acc2 p2
          cases hc : (p2 == p0 || p2 == p1 || H.adj p0 p2 != sa.adj 0 2 || H.adj p1 p2 != sa.adj 1 2) <;> simp [hc]
        simp only [hstep2]; exact hfin7 _ acc1
      simp only [h2]
      have h1 : ∀ (p0 : Fin 7) (acc0 : Int),
          ((List.finRange 7).foldl (fun acc1 p1 =>
            if p1 == p0 || H.adj p0 p1 != sa.adj 0 1 then acc1
            else acc1 + ∑ p2 : Fin 7, ∑ p3 : Fin 7, ∑ p4 : Fin 7,
              if p2 == p0 || p2 == p1 || H.adj p0 p2 != sa.adj 0 2 || H.adj p1 p2 != sa.adj 1 2 ||
                 p3 == p0 || p3 == p1 || p3 == p2 || H.adj p0 p3 != sa.adj 0 3 || H.adj p1 p3 != sa.adj 1 3 || H.adj p2 p3 != sa.adj 2 3 ||
                 p4 == p0 || p4 == p1 || p4 == p2 || p4 == p3 ||
                 H.adj p0 p4 != sa.adj 0 4 || H.adj p1 p4 != sa.adj 1 4 || H.adj p2 p4 != sa.adj 2 4 || H.adj p3 p4 != sa.adj 3 4 then (0 : Int)
              else
                let rem := ((List.finRange 7).filter (fun w => w != p0 && w != p1 && w != p2 && w != p3 && w != p4)).toArray
                let u := rem.getD 0 0; let v := rem.getD 1 0
                let e1 := bbit (H.adj p0 u) + (bbit (H.adj p1 u) <<< 1) + (bbit (H.adj p2 u) <<< 2) + (bbit (H.adj p3 u) <<< 3) + (bbit (H.adj p4 u) <<< 4)
                let e2 := bbit (H.adj p0 v) + (bbit (H.adj p1 v) <<< 1) + (bbit (H.adj p2 v) <<< 2) + (bbit (H.adj p3 v) <<< 3) + (bbit (H.adj p4 v) <<< 4)
                vecs.foldl (fun (s : Int) vec => s + 2 * (vec.getD (cls.getD e1 0) 0) * (vec.getD (cls.getD e2 0) 0)) 0) acc0) =
          acc0 + ∑ p1 : Fin 7, ∑ p2 : Fin 7, ∑ p3 : Fin 7, ∑ p4 : Fin 7, G5 p0 p1 p2 p3 p4 := by
        intro p0 acc0
        have hstep1 : ∀ (acc1 : Int) (p1 : Fin 7),
            (if p1 == p0 || H.adj p0 p1 != sa.adj 0 1 then acc1
             else acc1 + ∑ p2 : Fin 7, ∑ p3 : Fin 7, ∑ p4 : Fin 7,
              if p2 == p0 || p2 == p1 || H.adj p0 p2 != sa.adj 0 2 || H.adj p1 p2 != sa.adj 1 2 ||
                 p3 == p0 || p3 == p1 || p3 == p2 || H.adj p0 p3 != sa.adj 0 3 || H.adj p1 p3 != sa.adj 1 3 || H.adj p2 p3 != sa.adj 2 3 ||
                 p4 == p0 || p4 == p1 || p4 == p2 || p4 == p3 ||
                 H.adj p0 p4 != sa.adj 0 4 || H.adj p1 p4 != sa.adj 1 4 || H.adj p2 p4 != sa.adj 2 4 || H.adj p3 p4 != sa.adj 3 4 then (0 : Int)
              else
                let rem := ((List.finRange 7).filter (fun w => w != p0 && w != p1 && w != p2 && w != p3 && w != p4)).toArray
                let u := rem.getD 0 0; let v := rem.getD 1 0
                let e1 := bbit (H.adj p0 u) + (bbit (H.adj p1 u) <<< 1) + (bbit (H.adj p2 u) <<< 2) + (bbit (H.adj p3 u) <<< 3) + (bbit (H.adj p4 u) <<< 4)
                let e2 := bbit (H.adj p0 v) + (bbit (H.adj p1 v) <<< 1) + (bbit (H.adj p2 v) <<< 2) + (bbit (H.adj p3 v) <<< 3) + (bbit (H.adj p4 v) <<< 4)
                vecs.foldl (fun (s : Int) vec => s + 2 * (vec.getD (cls.getD e1 0) 0) * (vec.getD (cls.getD e2 0) 0)) 0) =
            acc1 + ∑ p2 : Fin 7, ∑ p3 : Fin 7, ∑ p4 : Fin 7, G5 p0 p1 p2 p3 p4 := by
          intro acc1 p1
          cases hc : (p1 == p0 || H.adj p0 p1 != sa.adj 0 1)
          · simp only [Bool.false_eq_true, ↓reduceIte]; congr 1
            refine Finset.sum_congr rfl fun p2 _ => Finset.sum_congr rfl fun p3 _ => Finset.sum_congr rfl fun p4 _ => ?_
            dsimp only [G5]
            have hp10 : (p1 == p0) = false := by simp at hc; exact beq_false_of_ne hc.1
            have ha01 : (H.adj p0 p1 == sa.adj 0 1) = true := by simp at hc; exact beq_iff_eq.mpr hc.2
            have hiff :
                (p2 == p0 || p2 == p1 || H.adj p0 p2 != sa.adj 0 2 || H.adj p1 p2 != sa.adj 1 2 ||
                 p3 == p0 || p3 == p1 || p3 == p2 || H.adj p0 p3 != sa.adj 0 3 || H.adj p1 p3 != sa.adj 1 3 || H.adj p2 p3 != sa.adj 2 3 ||
                 p4 == p0 || p4 == p1 || p4 == p2 || p4 == p3 ||
                 H.adj p0 p4 != sa.adj 0 4 || H.adj p1 p4 != sa.adj 1 4 || H.adj p2 p4 != sa.adj 2 4 || H.adj p3 p4 != sa.adj 3 4) =
                !(p1 != p0 && p2 != p0 && p2 != p1 && p3 != p0 && p3 != p1 && p3 != p2 &&
                  p4 != p0 && p4 != p1 && p4 != p2 && p4 != p3 &&
                  H.adj p0 p1 == sa.adj 0 1 && H.adj p0 p2 == sa.adj 0 2 && H.adj p1 p2 == sa.adj 1 2 &&
                  H.adj p0 p3 == sa.adj 0 3 && H.adj p1 p3 == sa.adj 1 3 && H.adj p2 p3 == sa.adj 2 3 &&
                  H.adj p0 p4 == sa.adj 0 4 && H.adj p1 p4 == sa.adj 1 4 && H.adj p2 p4 == sa.adj 2 4 && H.adj p3 p4 == sa.adj 3 4) := by
              simp only [bne, hp10, ha01, Bool.not_false, Bool.true_and, Bool.and_true, Bool.not_and, Bool.not_not, Bool.false_or, Bool.or_false]
              ac_rfl
            rw [hiff]
            cases (p1 != p0 && p2 != p0 && p2 != p1 && p3 != p0 && p3 != p1 && p3 != p2 &&
                   p4 != p0 && p4 != p1 && p4 != p2 && p4 != p3 &&
                   H.adj p0 p1 == sa.adj 0 1 && H.adj p0 p2 == sa.adj 0 2 && H.adj p1 p2 == sa.adj 1 2 &&
                   H.adj p0 p3 == sa.adj 0 3 && H.adj p1 p3 == sa.adj 1 3 && H.adj p2 p3 == sa.adj 2 3 &&
                   H.adj p0 p4 == sa.adj 0 4 && H.adj p1 p4 == sa.adj 1 4 && H.adj p2 p4 == sa.adj 2 4 && H.adj p3 p4 == sa.adj 3 4) <;>
              simp
          · simp only [↓reduceIte]
            have hz : ∀ p2 p3 p4 : Fin 7, G5 p0 p1 p2 p3 p4 = 0 := by
              intro p2 p3 p4; dsimp only [G5]
              have hbad : (p1 != p0 && p2 != p0 && p2 != p1 && p3 != p0 && p3 != p1 && p3 != p2 &&
                  p4 != p0 && p4 != p1 && p4 != p2 && p4 != p3 &&
                  H.adj p0 p1 == sa.adj 0 1 && H.adj p0 p2 == sa.adj 0 2 && H.adj p1 p2 == sa.adj 1 2 &&
                  H.adj p0 p3 == sa.adj 0 3 && H.adj p1 p3 == sa.adj 1 3 && H.adj p2 p3 == sa.adj 2 3 &&
                  H.adj p0 p4 == sa.adj 0 4 && H.adj p1 p4 == sa.adj 1 4 && H.adj p2 p4 == sa.adj 2 4 && H.adj p3 p4 == sa.adj 3 4) = false := by
                have hp : (p1 != p0) = false ∨ (H.adj p0 p1 == sa.adj 0 1) = false := by
                  cases h1 : (p1 == p0) <;> cases h2 : (H.adj p0 p1 == sa.adj 0 1) <;> simp [bne, h1, h2] at hc ⊢
                rcases hp with h | h <;> simp only [h, Bool.false_and, Bool.and_false]
              rw [hbad]; simp
            simp [hz]
        simp only [hstep1]; exact hfin7 _ acc0
      simp only [h1]; rw [hfin7, zero_add]
    have hfold5_eq : block56Dot H sm cls vecs =
        ∑ p0 : Fin 7, ∑ p1 : Fin 7, ∑ p2 : Fin 7, ∑ p3 : Fin 7, ∑ p4 : Fin 7, G5 p0 p1 p2 p3 p4 := hfold5
    rw [hfold5_eq]
    -- Now match `∑ y ∈ emb5` with `∑ p0..p4, G5 p0 p1 p2 p3 p4` via the bijection `y ↦ (y 0, y 1, y 2, y 3, y 4)`!
    let tupleEquiv : (Fin 5 → Fin 7) ≃ (Fin 7 × Fin 7 × Fin 7 × Fin 7 × Fin 7) :=
      { toFun := fun y => (y 0, y 1, y 2, y 3, y 4)
        invFun := fun t i => match i with
          | ⟨0, _⟩ => t.1 | ⟨1, _⟩ => t.2.1 | ⟨2, _⟩ => t.2.2.1 | ⟨3, _⟩ => t.2.2.2.1 | ⟨4, _⟩ => t.2.2.2.2
        left_inv := fun y => by funext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
    have hsum_all : (∑ p0 : Fin 7, ∑ p1 : Fin 7, ∑ p2 : Fin 7, ∑ p3 : Fin 7, ∑ p4 : Fin 7, G5 p0 p1 p2 p3 p4) =
        ∑ y : Fin 5 → Fin 7, G5 (y 0) (y 1) (y 2) (y 3) (y 4) := by
      symm
      rw [Fintype.sum_equiv tupleEquiv (fun y => G5 (y 0) (y 1) (y 2) (y 3) (y 4))
            (fun t => G5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) (fun _ => rfl)]
      simp only [Fintype.sum_prod_type]
    rw [hsum_all]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ emb5)]
    · refine Finset.sum_congr rfl fun y hy => ?_
      have hy_inj : Function.Injective y := (Finset.mem_filter.mp hy).2
      dsimp only [G5]
      have hall_iff :
          ((List.finRange 5).all fun a => (List.finRange 5).all fun b => H.adj (y a) (y b) == sa.adj a b) =
          (H.adj (y 0) (y 1) == sa.adj 0 1 && H.adj (y 0) (y 2) == sa.adj 0 2 && H.adj (y 1) (y 2) == sa.adj 1 2 &&
           H.adj (y 0) (y 3) == sa.adj 0 3 && H.adj (y 1) (y 3) == sa.adj 1 3 && H.adj (y 2) (y 3) == sa.adj 2 3 &&
           H.adj (y 0) (y 4) == sa.adj 0 4 && H.adj (y 1) (y 4) == sa.adj 1 4 && H.adj (y 2) (y 4) == sa.adj 2 4 &&
           H.adj (y 3) (y 4) == sa.adj 3 4) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true, List.mem_finRange, forall_true_left, Bool.and_eq_true, beq_iff_eq]
        constructor
        · intro h; exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h 0 1, h 0 2⟩, h 1 2⟩, h 0 3⟩, h 1 3⟩, h 2 3⟩, h 0 4⟩, h 1 4⟩, h 2 4⟩, h 3 4⟩
        · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨h01, h02⟩, h12⟩, h03⟩, h13⟩, h23⟩, h04⟩, h14⟩, h24⟩, h34⟩ a b
          fin_cases a <;> fin_cases b
          all_goals solve
            | exact (H.irrefl _).trans (sa.irrefl _).symm
            | assumption
            | (rw [H.total _ _ (hy_inj.ne (by decide)), sa.total _ _ (by decide)]; congr 1)
      have hcond_eq :
          (y 1 != y 0 && y 2 != y 0 && y 2 != y 1 && y 3 != y 0 && y 3 != y 1 && y 3 != y 2 &&
           y 4 != y 0 && y 4 != y 1 && y 4 != y 2 && y 4 != y 3 &&
           H.adj (y 0) (y 1) == sa.adj 0 1 && H.adj (y 0) (y 2) == sa.adj 0 2 && H.adj (y 1) (y 2) == sa.adj 1 2 &&
           H.adj (y 0) (y 3) == sa.adj 0 3 && H.adj (y 1) (y 3) == sa.adj 1 3 && H.adj (y 2) (y 3) == sa.adj 2 3 &&
           H.adj (y 0) (y 4) == sa.adj 0 4 && H.adj (y 1) (y 4) == sa.adj 1 4 && H.adj (y 2) (y 4) == sa.adj 2 4 && H.adj (y 3) (y 4) == sa.adj 3 4) =
          ((List.finRange 5).all fun a => (List.finRange 5).all fun b => H.adj (y a) (y b) == sa.adj a b) := by
        rw [hall_iff]
        apply Bool.eq_iff_iff.mpr
        simp [hy_inj.ne]
      rw [hcond_eq]
    · intro y _ hy_not
      have hnot_inj : ¬ Function.Injective y := by simpa [emb5] using hy_not
      dsimp only [G5]
      have hf : (y 1 != y 0 && y 2 != y 0 && y 2 != y 1 && y 3 != y 0 && y 3 != y 1 && y 3 != y 2 &&
                 y 4 != y 0 && y 4 != y 1 && y 4 != y 2 && y 4 != y 3) = false := by
        by_contra ht
        have htrue := Bool.eq_true_of_not_eq_false ht
        apply hnot_inj; intro a b hab
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at htrue
        rcases htrue with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h10, h20⟩, h21⟩, h30⟩, h31⟩, h32⟩, h40⟩, h41⟩, h42⟩, h43⟩
        fin_cases a <;> fin_cases b <;>
          solve | rfl | exact absurd hab (by assumption) | exact absurd hab.symm (by assumption)
      simp [hf]
  -- Combine all 5 exact pieces!
  have hb1 := hblk35 blk1SigmaMask blk1Cls blkVecs1 (fun p0 p1 p2 u1 u2 h => (blk12Cls_swap H p0 p1 p2 u1 u2 h).1)
  have hb2 := hblk35 blk2SigmaMask blk2Cls blkVecs2 (fun p0 p1 p2 u1 u2 h => (blk12Cls_swap H p0 p1 p2 u1 u2 h).2)
  have hb56_sum :
      (∑ bi : Fin 12, ∑ e : Equiv.Perm (Fin 7),
        canonBlk56 (H.induced e e.injective) (blk56SigmaMasks.getD bi.val 0) (blk56Cls.getD bi.val #[]) (blk56Vecs.getD bi.val #[])) =
      ∑ bi : Fin 12, block56Dot H (blk56SigmaMasks.getD bi.val 0) (blk56Cls.getD bi.val #[]) (blk56Vecs.getD bi.val #[]) := by
    refine Finset.sum_congr rfl fun bi _ => hblk56 _ _ _
  have hd56_fold :
      ((List.finRange 12).foldl (fun s bi =>
        s + 7 * block56Dot H (blk56SigmaMasks.getD bi.val 0) (blk56Cls.getD bi.val #[]) (blk56Vecs.getD bi.val #[])) 0) =
      7 * ∑ bi : Fin 12, block56Dot H (blk56SigmaMasks.getD bi.val 0) (blk56Cls.getD bi.val #[]) (blk56Vecs.getD bi.val #[]) := by
    rw [list_foldl_add, zero_add, ← List.sum_toFinset _ (List.nodup_finRange 12)]
    have htoF : (List.finRange 12).toFinset = Finset.univ := by ext x; simp
    rw [htoF, ← Finset.mul_sum]
  rw [hobj_phi.1, hobj_phi.2, hblk0, hb1, hb2, hb56_sum]
  unfold hostCertLHS
  dsimp only
  rw [hd56_fold]
  cases hostObjPhi H
  dsimp only
  ring

/-- **Universal Order-7 Certificate Theorem**:
EVERY 7-vertex tournament `H` satisfies `∑ e : Equiv.Perm (Fin 7), canonTerm (H.induced e) ≤ 20 * certBoundNum`. -/
theorem all_tourn7_canon_bound (H : Tournament 7) :
    (∑ e : Equiv.Perm (Fin 7), canonTerm (H.induced e e.injective)) ≤ 20 * certBoundNum := by
  rcases exists_iso_host7 H with ⟨hi, hiso⟩
  rw [sum_perm_canonTerm_iso hiso, sum_perm_canonTerm_eq (host7 hi)]
  linarith [host7_cert_all hi]

end Paley7Inducibility.FlagCert



end
