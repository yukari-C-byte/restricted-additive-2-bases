import ROCore.PhaseProduct
import Mathlib.Algebra.Order.Archimedean.Basic

namespace ROCore.PhaseTable
open Finset
open scoped BigOperators

variable {R : Type*} [Fintype R] [DecidableEq R] [AddCommGroup R] {k : ℕ}
variable {Q : Index R k → ℕ} [∀ i, NeZero (Q i)]

structure DataOK (q : Index R k → ℕ) (D : ∀ i, Finset (ZMod (Q i))) : Prop where
  size : ∀ i, 10 ≤ q i
  order_eq : ∀ i, Q i = (q i)^2+q i+1
  odd : ∀ i, Odd (Q i)
  card : ∀ i, (D i).card = q i+1
  diff : ∀ i (u : ZMod (Q i)), ∃ x ∈ D i, ∃ y ∈ D i, x-y=u

theorem DataOK.nonempty {q : Index R k → ℕ} {D : ∀ i, Finset (ZMod (Q i))} (h : DataOK q D)
    (i : Index R k) : (D i).Nonempty := by
  rw [← card_pos,h.card]; omega

/-- Per-base counting density, with explicit tolerances on coordinate dilution
and on the union over all frozen deletion blocks. -/
theorem relative_count (D : ∀ i, Finset (ZMod (Q i))) (q : Index R k → ℕ) (h : DataOK q D)
    {η δ : ℚ} (hη : η ≤ 1) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hcount : (Fintype.card (Index R k) : ℚ)*δ ≤ η)
    (hsize : ∀ i, 1 ≤ δ*((q i:ℚ)+1))
    (hblocks : 2*(Fintype.card (Block R):ℚ)*3^k ≤ η*5^k)
    {r s : R} (hrs : r ≠ s) (t : Priv Q) :
    (1-η)^2 * ((box D r).card : ℚ) * (box D s).card ≤
    (Fintype.card (Priv Q) : ℚ) * (retained D r s t).card := by
  classical
  let C : ℚ := (candidates D r s t).card
  let A : ℚ := (retained D r s t).card
  let dim : ℕ := Fintype.card (Index R k)
  let V : ℚ := ∏ i, ((q i : ℚ)+1)^2
  have hC : 0 ≤ C := Nat.cast_nonneg _
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have hV : 0 ≤ V := Finset.prod_nonneg (fun _ _ => sq_nonneg _)
  have hv (i : Index R k) : (1-δ)*((q i:ℚ)+1)^2 ≤ Q i := by
    rw [h.order_eq]; push_cast
    nlinarith [mul_le_mul_of_nonneg_right (hsize i) (show 0 ≤ (q i:ℚ)+1 by positivity)]
  have hvp := Finset.prod_le_prod (s := univ)
    (fun i _ => mul_nonneg (sub_nonneg.mpr hδ') (sq_nonneg ((q i:ℚ)+1))) (fun i _ => hv i)
  rw [Finset.prod_mul_distrib] at hvp
  have hVdim : (1-δ)^dim * V ≤ (Fintype.card (Priv Q) : ℚ) := by
    simpa [dim,V,Priv,Fintype.card_pi,ZMod.card] using hvp
  have hBern : 1-η ≤ (1-δ)^dim := by
    have hb := one_add_mul_le_pow (a := -δ) (by linarith) dim
    change (dim:ℚ)*δ ≤ η at hcount
    simpa [sub_eq_add_neg] using (show 1-η ≤ 1+dim*(-δ) by linarith).trans hb
  have hpr := (mul_le_mul_of_nonneg_right hBern hV).trans hVdim
  have hlocal (i : Index R k) := support_density D i (q i) (h.order_eq i) (h.card i)
    (h.diff i) hrs (t i)
  have hcprod := Finset.prod_le_prod' (s := univ) (fun i _ => hlocal i)
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib] at hcprod
  have hc : ((box D r).card:ℚ)*(box D s).card ≤ V*C := by
    dsimp [box,V,C,candidates]
    simp only [Fintype.card_piFinset]
    exact_mod_cast hcprod
  have hb := target_bound D q h.size h.order_eq h.odd h.card r s t
  have hb' : (5:ℚ)^k*C ≤ 5^k*A + (Fintype.card (Block R):ℚ)*(2*(3^k*C)) := by
    dsimp [C,A]; exact_mod_cast hb
  have hloss := mul_le_mul_of_nonneg_right hblocks hC
  have hret : (1-η)*C ≤ A := by
    apply le_of_mul_le_mul_left (a := (5:ℚ)^k) _ (by positivity)
    nlinarith only [hb', hloss]
  calc
    _ = (1-η)^2*(((box D r).card:ℚ)*(box D s).card) := by ring
    _ ≤ (1-η)^2*(V*C) := mul_le_mul_of_nonneg_left hc (sq_nonneg _)
    _ = ((1-η)*V)*((1-η)*C) := by ring
    _ ≤ _ := mul_le_mul hpr hret (mul_nonneg (sub_nonneg.mpr hη) hC) (Nat.cast_nonneg _)

/-- The target-mass contribution of one first base role for iid endpoints. -/
noncomputable def registered (D : ∀ i, Finset (ZMod (Q i))) (rank : R ↪ ℕ)
    (t x : Full Q) : ℚ := by
  classical
  exact if Adj D x (t-x) ∧ (Select D rank t x ∨ Select D rank t (t-x)) then
    mass D x * mass D (t-x) else 0

theorem registered_nonneg (D : ∀ i, Finset (ZMod (Q i))) (rank : R ↪ ℕ)
    (t x : Full Q) : 0 ≤ registered D rank t x := by
  classical
  unfold registered
  split_ifs <;> first | exact mul_nonneg (mass_nonneg ..) (mass_nonneg ..) | exact le_rfl

theorem retained_weight (D : ∀ i, Finset (ZMod (Q i))) (rank : R ↪ ℕ)
    (t : Full Q) (r : R) (hrs : r ≠ t.1-r) :
    ((retained D r (t.1-r) t.2).card:ℚ) *
      (((Fintype.card R : ℚ)⁻¹*((box D r).card:ℚ)⁻¹) *
       ((Fintype.card R : ℚ)⁻¹*((box D (t.1-r)).card:ℚ)⁻¹)) ≤
    ∑ x : Priv Q, registered D rank t (r,x) := by
  classical
  let S := retained D r (t.1-r) t.2
  have hit (x : Priv Q) (hx : x ∈ S) : registered D rank t (r,x) =
      ((Fintype.card R : ℚ)⁻¹*((box D r).card:ℚ)⁻¹) *
      ((Fintype.card R : ℚ)⁻¹*((box D (t.1-r)).card:ℚ)⁻¹) := by
    have ha : Adj D (r,x) (t.1-r,t.2-x) := retained_adj D hrs hx
    have hc : x ∈ candidates D r (t.1-r) t.2 := (mem_sdiff.mp hx).1
    have hm := (candidates_iff D r (t.1-r) t.2 x).mp hc
    have hh := retained_pair_hits D rank (x := (r,x)) (y := (t.1-r,t.2-x)) hm.1 hm.2 ha
    have he : (r,x) + ((t.1-r,t.2-x) : Full Q) = t := Prod.ext (add_sub_cancel _ _) (add_sub_cancel _ _)
    rw [he] at hh
    have ok : Adj D (r,x) (t-(r,x)) ∧ (Select D rank t (r,x) ∨ Select D rank t (t-(r,x))) :=
      ⟨ha,hh⟩
    simp [registered,ok,mass,hm.1,hm.2]
  calc
    _ = ∑ x ∈ S, registered D rank t (r,x) := by rw [Finset.sum_congr rfl hit]; simp [S]
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun _ => registered_nonneg ..)

#print axioms relative_count
#print axioms retained_weight


end ROCore.PhaseTable