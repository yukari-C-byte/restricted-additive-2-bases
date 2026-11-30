import ROCore.StockSeed
import ROCore.SeedCriterion

noncomputable section
namespace ROCore.Deployment
open Amplified Transfer

/-- Old-scale price. The additive constants absorb all micro failures and
the second amplification's fixed boundary contribution. -/
def coarsePrice (w v ε : ℝ) (a b q m M c e : ℕ) : ℝ :=
  ((w*(1+ε)*a + v*(1+ε)*b)/q +
    (3*w+v)*(Real.sqrt (max c e+3*M+2 : ℕ)+1))/Real.sqrt (m+M : ℕ)

def seedPrice {m M k : ℕ} (w v : ℝ) (s : CoarseSeed m M k) : ℝ :=
  let r := (max s.selfBad.length s.mixedBad.length + 3*M).sqrt + 1
  w*((s.outerRow.card+3*r : ℕ)/Real.sqrt (m+M : ℕ)) +
    v*((s.middleRow.card+r : ℕ)/Real.sqrt (m+M : ℕ))

/-- At the old scale one may fix a single buffer tolerance 1/(2m+1) and
choose the period larger than 3M. This eliminates all fine scales from the
price test for a realized stock. -/
theorem coarse_price_bound {m M k q a b c e : ℕ} (hq : 0<q)
    {w v ε : ℝ} (hw : 0≤w) (hv : 0≤v)
    {T : ℕ} (hT : 3*M<T) (s : CoarseSeed (width m T M) M k)
    (ca : (q:ℝ)*s.outerRow.card ≤ a*((1+ε)*Real.sqrt T))
    (cb : (q:ℝ)*s.middleRow.card ≤ b*((1+ε)*Real.sqrt T))
    (za : (s.selfBad.length:ℝ) ≤ ((c+3*M:ℕ):ℝ)*T + ((2*m+1:ℕ):ℝ)*((1/((2*m+1:ℕ):ℝ))*T))
    (zb : (s.mixedBad.length:ℝ) ≤ ((e+3*M:ℕ):ℝ)*T + ((2*m+1:ℕ):ℝ)*((1/((2*m+1:ℕ):ℝ))*T)) :
    seedPrice w v s ≤ coarsePrice w v ε a b q m M c e := by
  let G := max s.selfBad.length s.mixedBad.length + 3*M
  let H := max c e + 3*M + 2
  have Tpos : 0<T := by omega
  have rtpos : 0<Real.sqrt T := Real.sqrt_pos.2 (by exact_mod_cast Tpos)
  have tail : ((2*m+1:ℕ):ℝ)*((1/((2*m+1:ℕ):ℝ))*T) = T := by
    field_simp
  rw [tail] at za zb
  have bounds (x y : ℕ) (hy : y ≤ max c e)
      (bound : (x:ℝ) ≤ ((y+3*M:ℕ):ℝ)*T+T) : x+3*M ≤ H*T := by
    have hn : x ≤ (y+3*M)*T+T := by exact_mod_cast bound
    dsimp only [H]
    calc _ ≤ (y+3*M)*T+T+T := Nat.add_le_add hn hT.le
         _ = (y+3*M+2)*T := by ring
         _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have gh : G ≤ H*T := by
    dsimp [G]
    have left := bounds _ _ (le_max_left _ _) za
    have right := bounds _ _ (le_max_right _ _) zb
    omega
  have sqrtG : (G.sqrt:ℝ) ≤ Real.sqrt H * Real.sqrt T := by
    rw [←Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (show G.sqrt^2 ≤ H*T by simpa [pow_two] using (Nat.sqrt_le G).trans gh)
  have rone : (1:ℝ) ≤ Real.sqrt T := by
    simpa using Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ T by omega) : (1:ℝ)≤T)
  have fine : (G.sqrt:ℝ)+1 ≤ (Real.sqrt H+1)*Real.sqrt T := by linarith
  have rowprice (N x : ℕ) (h : (q:ℝ)*N ≤ x*((1+ε)*Real.sqrt T)) :
      (N:ℝ) ≤ ((1+ε)*x/q)*Real.sqrt T := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by exact_mod_cast hq : (0:ℝ)<q)]
    linarith only [h]
  have total : w*((s.outerRow.card:ℝ)+3*(G.sqrt+1:ℝ)) +
      v*((s.middleRow.card:ℝ)+(G.sqrt+1:ℝ)) ≤
      ((w*(1+ε)*a+v*(1+ε)*b)/q+(3*w+v)*(Real.sqrt H+1))*Real.sqrt T := by
    have ha := mul_le_mul_of_nonneg_left (rowprice _ _ ca) hw
    have hb := mul_le_mul_of_nonneg_left (rowprice _ _ cb) hv
    have hz := mul_le_mul_of_nonneg_left fine (by positivity : 0 ≤ 3*w+v)
    simp only [div_eq_mul_inv] at ha hb ⊢
    linarith only [ha,hb,hz]
  have width_eq : width m T M + M = T*(m+M) := by
    dsimp [width]
    calc _ = T*m + M*((T-1)+1) := by ring
         _ = _ := by rw [show T-1+1=T by omega]; ring
  unfold seedPrice coarsePrice
  change w*((s.outerRow.card+3*(G.sqrt+1):ℕ)/Real.sqrt (width m T M+M:ℕ)) +
    v*((s.middleRow.card+(G.sqrt+1):ℕ)/Real.sqrt (width m T M+M:ℕ)) ≤
      ((w*(1+ε)*a+v*(1+ε)*b)/q+(3*w+v)*(Real.sqrt H+1))/Real.sqrt (m+M:ℕ)
  rw [width_eq,Nat.cast_mul,Real.sqrt_mul (by positivity),mul_div_assoc',mul_div_assoc',←add_div]
  rw [mul_comm (Real.sqrt T),←div_div,div_right_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (div_le_iff₀ rtpos).mpr
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using total

#print axioms coarse_price_bound
end ROCore.Deployment
