import ROCore.FactorialTransfer
import ROCore.Targets

noncomputable section
namespace ROCore.Transfer
open RO Finset Filter Topology

/-- Group sizes p*r turn the per-bad-address price p²/k into a square-root loss. -/
private theorem bad_cost {G g p r : ℕ} (hg : g ≤ G) (hr : G ≤ r*r) (hp : 0<p) :
    g*(p*p/(p*r)+2) ≤ r*p + 2*G := by
  rw [Nat.mul_div_mul_left _ _ hp, Nat.mul_add]
  have h := Nat.mul_le_mul_right (p/r) (hg.trans hr)
  rw [Nat.mul_assoc] at h
  have h' := Nat.mul_le_mul_left r (Nat.mul_div_le p r)

  omega

private theorem cast_sqrt_le (n : ℕ) : (n.sqrt:ℝ) ≤ Real.sqrt n := by
  apply (Real.le_sqrt (by positivity) (by positivity)).2
  exact_mod_cast Nat.sqrt_le' n

/-- Uniformly in the last seed index, dividing the remainder repair and all
fixed seed costs by sqrt N leaves only the leading price A/sqrt(m+l). -/
private theorem envelope {b : ℕ} (hb : 0<b) (l d A c : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ p x : ℕ, b*(p*p) ≤ N+l →
      x ≤ A*p+c+4*((b*(2*d*(N+l).sqrt+d*d)).sqrt+1) →
      (x:ℝ)/Real.sqrt N ≤ A/Real.sqrt b+ε := by
  let u := fun N : ℕ => (N:ℝ)⁻¹
  have hu : Tendsto u atTop (𝓝 0) := tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  let v := fun N : ℕ => Real.sqrt (u N)
  let a := fun N : ℕ => Real.sqrt (1+(l:ℝ)*u N)
  have hv : Tendsto v atTop (𝓝 0) := by simpa [v] using hu.sqrt
  have ha : Tendsto a atTop (𝓝 1) := by
    simpa [a] using ((tendsto_const_nhds (x := (1:ℝ))).add (hu.const_mul (l:ℝ))).sqrt
  let f := fun N : ℕ => (A:ℝ)/Real.sqrt b*a N + c*v N +
    4*(Real.sqrt ((b:ℝ)*(2*d*(a N*v N)+d*d*u N))+v N)
  have hf : Tendsto f atTop (𝓝 ((A:ℝ)/Real.sqrt b)) := by
    have h := (((ha.const_mul ((A:ℝ)/Real.sqrt b)).add (hv.const_mul (c:ℝ))).add
      ((((((ha.mul hv).const_mul (2*(d:ℝ))).add (hu.const_mul ((d:ℝ)*d))).const_mul
        (b:ℝ)).sqrt.add hv).const_mul 4))
    simpa [f] using h
  filter_upwards [eventually_ge_atTop 1, hf.eventually_lt_const (lt_add_of_pos_right _ hε)] with N hN hsmall
  intro p x hp hx
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hroot := Real.sqrt_pos.mpr hn
  have hbn : (0:ℝ)<b := by exact_mod_cast hb
  have e₁ : a N = Real.sqrt ((N:ℝ)+l)/Real.sqrt N := by
    rw [← Real.sqrt_div (by positivity)]
    change Real.sqrt (1+(l:ℝ)*(N:ℝ)⁻¹) = _
    congr 1; field_simp <;> ring
  have e₂ : v N = (Real.sqrt N)⁻¹ := Real.sqrt_inv _
  have ep : (p:ℝ) ≤ Real.sqrt ((N:ℝ)+l)/Real.sqrt b := by
    apply (le_div_iff₀ (Real.sqrt_pos.mpr hbn)).2
    have h := Real.sqrt_le_sqrt (show (b:ℝ)*(p*p) ≤ (N:ℝ)+l by exact_mod_cast hp)
    simpa [Real.sqrt_mul hbn.le, Real.sqrt_mul_self (show (0:ℝ) ≤ p by positivity),mul_comm] using h
  have hs : (↑(N+l).sqrt:ℝ) ≤ Real.sqrt ((N:ℝ)+l) := by exact_mod_cast cast_sqrt_le (N+l)
  have es : ((b*(2*d*(N+l).sqrt+d*d)).sqrt:ℝ) ≤
      Real.sqrt ((b:ℝ)*(2*d*Real.sqrt ((N:ℝ)+l)+d*d)) := by
    apply (cast_sqrt_le _).trans
    apply Real.sqrt_le_sqrt
    push_cast
    gcongr
  have hx' : (x:ℝ) ≤ A*(Real.sqrt ((N:ℝ)+l)/Real.sqrt b)+c+
      4*(Real.sqrt ((b:ℝ)*(2*d*Real.sqrt ((N:ℝ)+l)+d*d))+1) := by
    have h := (Nat.cast_le (α := ℝ)).2 hx
    push_cast at h
    exact h.trans (by gcongr)
  apply le_trans (div_le_div_of_nonneg_right hx' hroot.le)
  apply le_trans (le_of_eq ?_) hsmall.le
  dsimp only [f]
  rw [e₁,e₂]
  have eq : (b:ℝ)*(2*d*((Real.sqrt ((N:ℝ)+l)/Real.sqrt N)*(Real.sqrt N)⁻¹)+d*d*u N) =
      (b*(2*d*Real.sqrt ((N:ℝ)+l)+d*d))/(N:ℝ) := by
    dsimp [u]
    field_simp [hn.ne',hroot.ne']

  rw [eq,Real.sqrt_div (by positivity)]
  ring

theorem normalized_seed {m l K : ℕ} (hl : 0<l) (s : CoarseSeed m l K)
    {ε : ℝ} (hε : 0<ε) :
    let G := max s.selfBad.length s.mixedBad.length + 3*l
    let r := G.sqrt+1
    ∀ᶠ n : ℕ in atTop, ∃ B C, PairOK n B C ∧
      (B.card:ℝ)/Real.sqrt n ≤ (s.outerRow.card+3*r:ℕ)/Real.sqrt (m+l:ℕ) + ε ∧
      (C.card:ℝ)/Real.sqrt n ≤ (s.middleRow.card+r:ℕ)/Real.sqrt (m+l:ℕ) + ε := by
  let G := max s.selfBad.length s.mixedBad.length + 3*l
  let r := G.sqrt+1
  have hr : G ≤ r*r := (Nat.lt_succ_sqrt G).le
  let d := K.factorial*l
  let p := digitWidth K l
  have pp (j : ℕ) : 0 < p j := by dsimp [p,digitWidth]; omega
  have hp (j : ℕ) : p 0+j*d=p j := by dsimp [p,digitWidth,d]; ring
  have hm : 0<m+l := by omega
  filter_upwards [eventually_ge_atTop (familyWidth m l (p 0) d 0),
    envelope hm l d (s.outerRow.card+3*r) (s.outerRow.card*K.factorial+2*G) hε,
    envelope hm l d (s.middleRow.card+r) (s.middleRow.card*K.factorial+2*G) hε]
    with N start out mid
  obtain ⟨j,B,C,lo,_,ok,hB,hC⟩ := factorial_all_widths hl s (fun j => p j*r)
    (fun j => Nat.mul_pos (pp j) (Nat.succ_pos _)) N start
  let P := p j
  have eq : familyWidth m l (p 0) d j + l = (m+l)*(P*P) := by
    have hpos : 0<P*P := Nat.mul_pos (pp j) (pp j)
    unfold familyWidth liftedWidth
    rw [hp]
    change P*P*m+l*(P*P-1)+l = _
    calc _ = P*P*m+l*(P*P-1+1) := by ring
         _ = _ := by rw [show P*P-1+1=P*P by omega]; ring
  have bound : (m+l)*(P*P) ≤ N+l := eq ▸ Nat.add_le_add_right lo l
  have b₁ := bad_cost (Nat.add_le_add_right (Nat.le_max_left s.selfBad.length s.mixedBad.length) (3*l)) hr (pp j)
  have b₂ := bad_cost (Nat.add_le_add_right (Nat.le_max_right s.selfBad.length s.mixedBad.length) (3*l)) hr (pp j)
  refine ⟨B,C,ok,out P _ bound (hB.trans ?_),mid P _ bound (hC.trans ?_)⟩
  · apply Nat.add_le_add_right
    dsimp only
    calc _ ≤ s.outerRow.card*(P+K.factorial)+2*(P*r)+(r*P+2*G) := Nat.add_le_add_left b₁ _
         _ = _ := by ring
  · apply Nat.add_le_add_right
    dsimp only
    calc _ ≤ s.middleRow.card*(P+K.factorial)+(r*P+2*G) := Nat.add_le_add_left b₂ _
         _ = _ := by ring

#print axioms normalized_seed
end ROCore.Transfer
