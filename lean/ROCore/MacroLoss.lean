import ROCore.PhysicalBoards

noncomputable section
namespace ROCore.Sampled.Layout

/-- Choose the block length and the smoothing ratio before fixing the
physical scale, and allow any further decrease of the loss tolerance. -/
theorem choose_geometry (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ U : ℕ, 0 < U ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ h J : ℕ, U ≤ h → U ≤ J →
      ∀ ρ : ℝ, ρ ≤ δ → 5/(h:ℝ) + 2/((J:ℝ)+1) + 9*ρ ≤ ζ := by
  obtain ⟨u,hu⟩ := exists_nat_gt (21/ζ)
  refine ⟨u+1,Nat.succ_pos _,ζ/27,by positivity,?_⟩
  intro h J hh hJ ρ hρ
  have H : (21:ℝ)/ζ < h := hu.trans_le (by exact_mod_cast Nat.le_of_succ_le hh)
  have L : (21:ℝ)/ζ < (J:ℝ)+1 := hu.trans_le (by exact_mod_cast (show u ≤ J+1 by omega))
  have ah : 0 < (h:ℝ) := by exact_mod_cast (show 0<h by omega)
  have aj : 0 < (J:ℝ)+1 := by positivity
  have a : 5/(h:ℝ) ≤ ζ/3 := (div_le_iff₀ ah).mpr (by nlinarith only [(div_lt_iff₀ hζ).mp H])
  have b : 2/((J:ℝ)+1) ≤ ζ/3 := (div_le_iff₀ aj).mpr (by nlinarith only [(div_lt_iff₀ hζ).mp L])
  linarith

variable {M N J h m k : ℕ} [NeZero M]

/-- Price the two physical layers in their original apertures. The hypothesis
on discarded blocks is shared between the two layers and the result applies
to either tag. The scale condition holds for all n ≥ J+1 when k=n². -/
theorem uniform_missing (hm : m=h*k) (hh : 0 < h) (hk : J+1 ≤ k)
    (hN : N+1=(m+k)*M) (hi : first k ≤ 2*m)
    (G : Finset (Bool × Band M (count m k J))) (keep : Finset G)
    (ρ ζ : ℝ) (hρ : 0 ≤ ρ) (tol : 5/(h:ℝ) + 2/((J:ℝ)+1) + 9*ρ ≤ ζ)
    (loss : ((J+1:ℕ):ℝ)*(Gᶜ.card+keepᶜ.card) ≤
      ρ*(J+1)*(Fintype.card (Bool × Band M (count m k J))+1) +
      ρ*(Fintype.card (Bool × Band M (count m k J)))*(J+1)) (tag : Bool) :
    let cap := fits hN (by omega : 0<k) hi (J := J)
    ((missing (first k) cap (retainedBands G keep tag)).card:ℝ) ≤ ζ*(N+M) := by
  intro cap
  classical
  let H := count m k J
  let T := (N+M:ℕ)
  let kept := retainedBands G keep tag
  have t : m*M ≤ T := by
    have pos := NeZero.pos M
    rw [Nat.add_mul] at hN
    dsimp [T]
    omega
  have dT : J+1 ≤ T := by
    apply hk.trans
    apply le_trans _ t
    rw [hm]
    have h' := Nat.mul_le_mul_right k hh
    have m' := Nat.mul_le_mul_left (h*k) (NeZero.pos M)
    simpa only [Nat.one_mul,Nat.mul_one] using
      (show 1*k ≤ h*k*M from h'.trans (by simpa using m'))
  have blocks : H*(J+1) ≤ 2*m := (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  have inner : (J+1)*(H*M) ≤ 2*T := by
    calc
      _ = (H*(J+1))*M := by ring
      _ ≤ (2*m)*M := Nat.mul_le_mul_right _ blocks
      _ ≤ _ := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ t
  have head : (H:ℝ)*M ≤ (2/((J:ℝ)+1))*T := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity)).mpr
    have r : ((J:ℝ)+1)*((H:ℝ)*M) ≤ 2*T := by exact_mod_cast inner
    linarith only [r]
  have boundary : ((4:ℝ)*k+J)*M ≤ (5/(h:ℝ))*T := by
    rw [div_mul_eq_mul_div]
    have hpos : 0 < (h:ℝ) := by exact_mod_cast hh
    apply (le_div_iff₀ hpos).mpr
    have b : (4*k+J)*M ≤ (5*k)*M := Nat.mul_le_mul_right M (by omega)
    have bound := Nat.mul_le_mul_right h b
    have s : ((5*k)*M)*h = 5*(m*M) := by rw [hm]; ring
    rw [s] at bound
    exact_mod_cast bound.trans (Nat.mul_le_mul_left 5 t)
  have failed := lost_bands G keep tag
  have lost : H*M-kept.card ≤ Gᶜ.card+keepᶜ.card := by
    simpa [kept,H,Band,Fintype.card_prod,ZMod.card] using failed
  have charge : ((H*M-kept.card:ℕ):ℝ)*J ≤ 9*ρ*T := by
    have smaller := Nat.mul_le_mul lost (Nat.le_succ J)
    have sr : ((H*M-kept.card:ℕ):ℝ)*J ≤ ((J:ℝ)+1)*(Gᶜ.card+keepᶜ.card) := by
      rw [mul_comm ((J:ℝ)+1)]
      exact_mod_cast smaller
    have card : Fintype.card (Bool × Band M H) = 2*(H*M) := by
      simp [Band,Fintype.card_prod,ZMod.card]
    change ((J+1:ℕ):ℝ)*_ ≤ ρ*(J+1)*(Fintype.card (Bool × Band M H)+1) +
      ρ*(Fintype.card (Bool × Band M H))*(J+1) at loss
    rw [card] at loss
    push_cast at loss
    have ir : ((J:ℝ)+1)*((H:ℝ)*M) ≤ 2*T := by exact_mod_cast inner
    have dr : (J:ℝ)+1 ≤ T := by exact_mod_cast dT
    have expanded := mul_le_mul_of_nonneg_left (show
      4*(((J:ℝ)+1)*((H:ℝ)*M)) + (J+1) ≤ 9*T by linarith only [ir,dr]) hρ
    linarith only [sr,loss,expanded]
  have available := missing_bound hN (by omega : 0<k) hi kept
  have nat_to_real : ((missing (first k) cap kept).card:ℝ) ≤
      ((4:ℝ)*k+J)*M + H*M + ((H*M-kept.card:ℕ):ℝ)*J := by exact_mod_cast available
  have last := mul_le_mul_of_nonneg_right tol (show (0:ℝ) ≤ T by positivity)
  change _ ≤ ζ*((N:ℝ)+M)
  rw [←Nat.cast_add]
  change _ ≤ ζ*(T:ℝ)
  linarith only [nat_to_real,boundary,head,charge,last]

#print axioms choose_geometry
#print axioms uniform_missing
end ROCore.Sampled.Layout
