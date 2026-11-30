import ROCore.PhaseTheorem
import Mathlib.Data.Real.Archimedean

namespace ROCore.PhaseTable
open Finset Universal
open scoped BigOperators

private theorem order_pos (n : ℕ) : 0 < singerOrder n := by
  unfold singerOrder
  omega

/-- All factors, including the base, are assembled into a single modulus. -/
private noncomputable def towerEquiv {I : Type*} [Fintype I] (n : ℕ)
    (idx : I → ℕ) (hi : Function.Injective idx) (hn : ∀ i, n < idx i) :
    ZMod (singerOrder n * ∏ i, singerOrder (idx i)) ≃+
      ZMod (singerOrder n) × ((i : I) → ZMod (singerOrder (idx i))) := by
  classical
  have hbase : (singerOrder n).Coprime (∏ i, singerOrder (idx i)) :=
    Nat.coprime_prod_right_iff.mpr fun i _ => singerOrder_coprime _ _ (hn i)
  have hp : Pairwise (fun i j => Nat.Coprime (singerOrder (idx i)) (singerOrder (idx j))) := by
    intro i j hij
    rcases lt_or_gt_of_ne (hi.ne hij) with h | h
    · exact singerOrder_coprime _ _ h
    · exact Nat.Coprime.symm (singerOrder_coprime _ _ h)
  exact ((ZMod.chineseRemainder hbase).trans
    (RingEquiv.prodCongr (RingEquiv.refl _) (ZMod.prodEquivPi _ hp))).toAddEquiv

/-- Instantiate every hypothesis of the per-phase count in the order base,
repetitions, private Singer orders. No bound on the final modulus is needed. -/
theorem exists_cyclic_law (η : ℚ) (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ (M : ℕ) (_ : NeZero M) (law : CyclicLaw M), ∀ t, (1-η)^3 ≤ law.ordered t := by
  classical
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / η)
  let N := singerOrder n
  letI : NeZero N := ⟨(order_pos n).ne'⟩
  let R := ZMod N
  have hbase : 1 ≤ η*(Fintype.card R : ℚ) := by
    have hN : n ≤ N := by
      have := fieldSize_gt_index n
      dsimp [N,singerOrder]
      omega
    rw [show Fintype.card R = N from ZMod.card N,mul_comm]
    apply (div_le_iff₀ hη).mp
    exact hn.le.trans (by exact_mod_cast hN)
  obtain ⟨k,hk⟩ := choose_repetitions (Fintype.card (Block R)) η hη
  let I := Index R k
  let L : ℚ := Fintype.card I
  have hL : 0 ≤ L := Nat.cast_nonneg _
  let δ := η/(L+1)
  have hden : 0 < L+1 := by linarith
  have hd : 0 < δ := div_pos hη hden
  have hd' : δ ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)
  have hc : L*δ ≤ η := by
    calc
      L*δ ≤ (L+1)*δ := mul_le_mul_of_nonneg_right (by linarith) hd.le
      _ = η := by dsimp [δ]; field_simp
  obtain ⟨a,ha⟩ := exists_nat_gt (1/δ)
  let code : I ↪ ℕ := (Fintype.equivFin I).toEmbedding.trans Fin.valEmbedding
  let idx := fun i : I => n + 10 + a + code i
  have hi : Function.Injective idx := fun _ _ he => code.injective (Nat.add_left_cancel he)
  have hn' (i : I) : n < idx i := by dsimp [idx]; omega
  let Q := fun i : I => singerOrder (idx i)
  let q := fun i : I => fieldSize (idx i)
  have hlarge (i : I) : 10 ≤ q i := by
    have := fieldSize_gt_index (idx i)
    dsimp only [idx, q] at this ⊢
    omega
  have hsize (i : I) : 1 ≤ δ*((q i:ℚ)+1) := by
    have hqa : a ≤ q i := by
      have := fieldSize_gt_index (idx i)
      dsimp only [idx,q] at this ⊢
      omega
    rw [mul_comm]
    apply (div_le_iff₀ hd).mp
    have hh : (a:ℚ) ≤ q i := by exact_mod_cast hqa
    linarith
  letI (i : I) : NeZero (Q i) := ⟨(order_pos (idx i)).ne'⟩
  obtain ⟨D,hD⟩ := choose_supports idx hlarge
  let rank : R ↪ ℕ := (Fintype.equivFin R).toEmbedding.trans Fin.valEmbedding
  have hdiag (b x y : R) (hx : x=b-x) (hy : y=b-y) : x=y := by
    apply diff_fixed_sum_injective (Nat.odd_iff.mpr (singerOrder_odd n)) b
    change x-(b-x) = y-(b-y)
    rw [←hx,←hy,sub_self,sub_self]
  let M := N * ∏ i, Q i
  letI : NeZero M := ⟨(Nat.mul_pos (order_pos n)
    (Finset.prod_pos (fun i _ => order_pos (idx i)))).ne'⟩
  refine ⟨M,inferInstance,?_⟩
  apply cyclicize (Q := Q) (towerEquiv n idx hi hn') D hD.nonempty rank
  exact full_density D q hD rank hη' hd.le hd' hc hsize hk hbase hdiag

/-- Theorem U: one cyclic iid law, one frozen graph, and a common independent
set for each target. The error can be any positive real number. -/
theorem universal_phase (ε : ℝ) (hε : 0 < ε) :
    ∃ (M : ℕ) (_ : NeZero M) (law : CyclicLaw M), ∀ t, 1-ε ≤ (law.ordered t : ℝ) := by
  obtain ⟨η,hη,hη'⟩ := exists_rat_btwn (lt_min (show (0:ℝ)<1 by norm_num)
    (show 0 < ε/3 by positivity))
  have hηq : (0:ℚ) < η := by exact_mod_cast hη
  have h1 : (η:ℝ) ≤ 1 := (lt_of_lt_of_le hη' (min_le_left ..)).le
  have hsmall := lt_of_lt_of_le hη' (min_le_right ..)
  obtain ⟨M,hM,law,hl⟩ := exists_cyclic_law η hηq (by exact_mod_cast h1)
  refine ⟨M,hM,law,fun t => ?_⟩
  have ht : (1-(η:ℝ))^3 ≤ (law.ordered t : ℝ) := by exact_mod_cast hl t
  have hrem := mul_nonneg (sq_nonneg (η:ℝ)) (show 0 ≤ 3-(η:ℝ) by linarith)
  nlinarith

#print axioms exists_cyclic_law
#print axioms universal_phase

/-- The oriented coefficient counts each edge at fixed sum once, from its
endpoint in the common independent set. -/
noncomputable def CyclicLaw.oriented {M : ℕ} [NeZero M] (law : CyclicLaw M)
    (t : ZMod M) : ℚ := by
  classical
  exact M * ∑ x, if law.edge x (t-x) ∧ law.select t x ∧ ¬ law.select t (t-x)
    then law.weight x * law.weight (t-x) else 0

theorem CyclicLaw.ordered_eq_twice {M : ℕ} [NeZero M] (law : CyclicLaw M)
    (t : ZMod M) : law.ordered t = 2*law.oriented t := by
  classical
  let f := fun x : ZMod M => if law.edge x (t-x) ∧ law.select t x ∧ ¬ law.select t (t-x)
    then law.weight x * law.weight (t-x) else 0
  have split (x : ZMod M) :
      (if law.edge x (t-x) ∧ (law.select t x ∨ law.select t (t-x))
      then law.weight x * law.weight (t-x) else 0) = f x + f (t-x) := by
    have hs : law.edge (t-x) x ↔ law.edge x (t-x) := ⟨law.symmetric _ _,law.symmetric _ _⟩
    by_cases he : law.edge x (t-x) <;> by_cases hx : law.select t x <;>
      by_cases hy : law.select t (t-x)
    all_goals first | exact (law.independent t x (t-x) hx hy he).elim |
      simp [f,sub_sub_cancel,hs,he,hx,hy,mul_comm]
  have swap : ∑ x, f (t-x) = ∑ x, f x := (Equiv.subLeft t).sum_comp f
  unfold CyclicLaw.ordered
  change (M:ℚ)*_ = 2*((M:ℚ)*∑ x, f x)
  simp_rw [split]
  rw [Finset.sum_add_distrib,swap]
  ring

theorem universal_oriented_phase (ε : ℝ) (hε : 0 < ε) :
    ∃ (M : ℕ) (_ : NeZero M) (law : CyclicLaw M), ∀ t,
      (1-ε)/2 ≤ (law.oriented t : ℝ) := by
  obtain ⟨M,hM,law,hl⟩ := universal_phase ε hε
  refine ⟨M,hM,law,fun t => ?_⟩
  have ht := hl t
  rw [law.ordered_eq_twice,Rat.cast_mul,Rat.cast_ofNat] at ht
  linarith

#print axioms CyclicLaw.ordered_eq_twice
#print axioms universal_oriented_phase
end ROCore.PhaseTable
