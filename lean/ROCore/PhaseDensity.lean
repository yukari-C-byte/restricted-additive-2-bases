import ROCore.PhaseMass

namespace ROCore.PhaseTable
open Finset
open scoped BigOperators
variable {R : Type*} [Fintype R] [DecidableEq R] [AddCommGroup R] {k : ℕ}
variable {Q : Index R k → ℕ} [∀ i, NeZero (Q i)]
/-- Uniform lower bound for the actual ordered iid weight at each full sum.
The only base loss is the one possible solution of 2r=t. -/
theorem full_density (D : ∀ i, Finset (ZMod (Q i))) (q : Index R k → ℕ)
    (h : DataOK q D) (rank : R ↪ ℕ) {η δ : ℚ} (hη : η ≤ 1) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hcount : (Fintype.card (Index R k) : ℚ)*δ ≤ η) (hsize : ∀ i, 1 ≤ δ*((q i:ℚ)+1))
    (hblocks : 2*(Fintype.card (Block R):ℚ)*3^k ≤ η*5^k)
    (hbase : 1 ≤ η*(Fintype.card R : ℚ))
    (hdiag : ∀ b x y : R, x=b-x → y=b-y → x=y) (t : Full Q) :
    (1-η)^3 ≤ (Fintype.card (Full Q) : ℚ)*∑ x : Full Q, registered D rank t x := by
  classical
  let N : ℚ := Fintype.card R
  let V : ℚ := Fintype.card (Priv Q)
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hv : 0 < V := Nat.cast_pos.mpr Fintype.card_pos
  have hM : (Fintype.card (Full Q) : ℚ) = N*V := by simp [Full,N,V]
  let rows := univ.filter fun r : R => r ≠ t.1-r
  let cost := fun r : R => ∑ x : Priv Q, registered D rank t (r,x)
  have hrow (r : R) (hr : r ∈ rows) : (1-η)^2 ≤ N^2*V*cost r := by
    let B : ℚ := (box D r).card
    let B' : ℚ := (box D (t.1-r)).card
    have bpos : 0 < B := Nat.cast_pos.mpr (box_nonempty D h.nonempty r).card_pos
    have bpos' : 0 < B' := Nat.cast_pos.mpr (box_nonempty D h.nonempty (t.1-r)).card_pos
    have hneq := (mem_filter.mp hr).2
    have hc := relative_count D q h hη hδ hδ' hcount hsize hblocks hneq t.2
    have hw := retained_weight D rank t r hneq
    let A : ℚ := (retained D r (t.1-r) t.2).card
    change (1-η)^2*B*B' ≤ V*A at hc
    change A*((N⁻¹*B⁻¹)*(N⁻¹*B'⁻¹)) ≤ cost r at hw
    have hnz := hn.ne'
    have bb := bpos.ne'
    have bb' := bpos'.ne'
    calc
      (1-η)^2 = ((1-η)^2*B*B') * (B⁻¹*B'⁻¹) := by field_simp <;> ring
      _ ≤ (V*A) * (B⁻¹*B'⁻¹) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (N^2*V) * (A*((N⁻¹*B⁻¹)*(N⁻¹*B'⁻¹))) := by field_simp <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hw (by positivity)
  have hsum := Finset.sum_le_sum hrow
  rw [Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum] at hsum
  have hlarge : N-1 ≤ (rows.card:ℚ) := by
    have ht : (univ.filter fun r : R => r=t.1-r).card ≤ 1 := by
      apply card_le_one.mpr
      exact fun x hx y hy => hdiag t.1 x y (mem_filter.mp hx).2 (mem_filter.mp hy).2
    have hpart := filter_card_add_filter_neg_card_eq_card (s := (univ : Finset R)) (fun r : R => r=t.1-r)
    have hn' : Fintype.card R ≤ rows.card + 1 := by
      change _ + rows.card = _ at hpart
      rw [card_univ] at hpart
      omega
    have hh : N ≤ (rows.card:ℚ)+1 := by dsimp [N]; exact_mod_cast hn'
    linarith
  have h1 : N*(1-η) ≤ rows.card := by change 1 ≤ η*N at hbase; nlinarith only [hlarge,hbase]
  have he : ∑ x : Full Q, registered D rank t x = ∑ r, cost r := Fintype.sum_prod_type _
  rw [hM,he]
  have hR : ∑ r ∈ rows, cost r ≤ ∑ r, cost r :=
    sum_le_univ_sum_of_nonneg (fun r => Finset.sum_nonneg (fun _ _ => registered_nonneg ..))
  have hS := hsum.trans (mul_le_mul_of_nonneg_left hR (by positivity))
  apply le_of_mul_le_mul_left (a := N) _ hn
  nlinarith only [hS,mul_le_mul_of_nonneg_right h1 (sq_nonneg (1-η))]

#print axioms full_density
end ROCore.PhaseTable
