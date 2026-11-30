import ROCore.BlockStock
import ROCore.EconomicalBuffers

noncomputable section
namespace ROCore.Deployment
open RO0001.Matching RO0001.Recovery RO Finset Buffers BufferResponse PrivateCoordinates
open TagWords TagFibers Amplified Transfer

/-- Integer amplification from the two sets of retained registered blocks. Both
rows use the same vertex fibers, stride, modulus and excluded micro-residues. -/
theorem seed_of_stocks {K D V : Type} {p k n f q M m colors : ℕ} [NeZero p]
    (S : Slots K D V) (short : D → Set V) (long : V ↪ Fin k) (top : V → Option (Fin k))
    (hk : 0<k) (hM : 0<M) (cop : p.Coprime M)
    (loc : D ⊕ D ↪ Fin n) (H : V → AddSubgroup (Labels p n f))
    (price : ∀ v, (q*Nat.card (H v))^2=p^(f*n))
    (select : ∀ d (a b : Fin f → ZMod p), ∃ t : Option K, ∀ l r, Eligible S d t l r →
      ∀ ψ : Labels p n f, ψ (loc (.inl d))=a → ψ (loc (.inr d))=b →
      ∃ x∈H l, ∃ y∈H r, x+y=ψ)
    (site : V → ℤ) (A B : Finset V) (label : V → ℕ)
    (outer : ∀ l ∈ A, site l ∈ J m ∧ 0 < label l ∧ label l ≤ colors)
    (middle : ∀ l ∈ B, site l ∈ J m)
    (C E : Finset ℤ)
    (stockA : ∀ s ∈ J (2*m), s ∉ C → Stock S short top site M s
      (fun l r => l ∈ A ∧ r ∈ A ∧ label l ≠ label r))
    (stockB : ∀ s ∈ J (2*m), s ∉ E → Stock S short top site M s
      (fun l r => (l ∈ A ∧ r ∈ B) ∨ (r ∈ A ∧ l ∈ B)))
    (minT : ℕ) {δ ε : ℝ} (hδ : 0<δ) (hε : 0<ε) :
    ∃ T : ℕ, minT < T ∧ T.Coprime M ∧ ∃ seed : CoarseSeed (width m T M) M colors,
      (q:ℝ)*seed.outerRow.card ≤ A.card*((1+ε)*Real.sqrt T) ∧
      (q:ℝ)*seed.middleRow.card ≤ B.card*((1+ε)*Real.sqrt T) ∧
      (seed.selfBad.length:ℝ) ≤ ((C.card+3*M:ℕ):ℝ)*T + ((2*m+1:ℕ):ℝ)*(δ*T) ∧
      (seed.mixedBad.length:ℝ) ≤ ((E.card+3*M:ℕ):ℝ)*T + ((2*m+1:ℕ):ℝ)*(δ*T) := by
  classical
  obtain ⟨P,hP,hcop,W,hbad,cheap⟩ := economical_buffers n f k M minT hk hM cop hδ hε
  let T := period p P (n*f)
  have hp : 0<P := Nat.zero_lt_of_lt hP
  have hPT : P ≤ T := Nat.le_mul_of_pos_right _ (pow_pos (Nat.mul_pos (NeZero.pos p) hp) _)
  have hT : 0<T := hp.trans_le hPT
  let U := fun v j => row W (digitType (f := f) loc short long top v j)
  let F := fun v => fiber P (H v) (U v)
  let Z := MicroAddresses.excluded (n*f) p P (bad W)
  have bounds v u (hu : u ∈ F v) : 0≤u ∧ u<T := by
    apply fiber_range P (H v) (U v) _ u hu
    intro j z hz
    change z ∈ row W (digitType (f := f) loc short long top v j) at hz
    cases hh : digitType (f := f) loc short long top v j with
    | none => exact W.middle_bounds _ (by simpa only [hh,BufferResponse.row] using hz)
    | some i => exact W.bounds i _ (by simpa only [hh,BufferResponse.row] using hz)
  let a : Row m T V := ⟨A,site,F,(fun v hv => (outer v hv).1),(fun v _ => bounds v)⟩
  let b : Row m T V := ⟨B,site,F,middle,(fun v _ => bounds v)⟩
  have both {Q : V → V → Prop} {s r} (st : Stock S short top site M s Q)
      (hr : r ∈ Ico (0:ℤ) T) (hz : r ∉ Z) :
      ∃ l t, Q l t ∧ ∀ e : Bool,
      (∃ c : Bool, site l+site t=s-M*bit c ∧ ∃ u∈F l, ∃ v∈F t, u+v+bit e=r+T*bit c) ∧
      (∃ c : Bool, site t+site l=s-M*bit c ∧ ∃ u∈F t, ∃ v∈F l, u+v+bit e=r+T*bit c) := by
    obtain ⟨l,t,h,c,hs,hc⟩ := st.realizes loc H select W hp long hr hz
    refine ⟨l,t,h,fun e => ?_⟩
    obtain ⟨u,hu,v,hv,he⟩ := hc e
    exact ⟨⟨c,hs,u,hu,v,hv,he⟩,⟨c,by rwa [add_comm],v,hv,u,hu,by rwa [add_comm v u]⟩⟩
  obtain ⟨seed,ca,cb,za,zb⟩ := make_seed hT hM hcop a b label (fun v hv => (outer v hv).2)
    C E (fun _ => Z) (fun _ => Z) (by
      intro s hs hC r hr hZ
      obtain ⟨l,t,⟨hl,ht,hne⟩,ans⟩ := both (stockA s hs hC) hr hZ
      rcases lt_or_gt_of_ne hne with hlt|hgt
      · exact ⟨label l,label t,(outer _ hl).2.1,hlt,(outer _ ht).2.2,
          fun e => ⟨t,ht,l,hl,rfl,rfl,(ans e).2⟩⟩
      · exact ⟨label t,label l,(outer _ ht).2.1,hgt,(outer _ hl).2.2,
          fun e => ⟨l,hl,t,ht,rfl,rfl,(ans e).1⟩⟩) (by
      intro s hs hE r hr hZ
      obtain ⟨l,t,h,ans⟩ := both (stockB s hs hE) hr hZ
      rcases h with ⟨hl,ht⟩|⟨ht,hl⟩
      · exact ⟨l,hl,t,ht,(ans false).1⟩
      · exact ⟨t,ht,l,hl,(ans false).2⟩)
  have rowcost (X : Finset V) (c : ℕ) (bound : c ≤ ∑ v ∈ X, (F v).card) :
      (q:ℝ)*c ≤ X.card*((1+ε)*Real.sqrt T) := by
    have cast := (Nat.cast_le (α := ℝ)).2 bound
    push_cast at cast
    calc _ ≤ (q:ℝ) * ∑ v ∈ X, ((F v).card:ℝ) := mul_le_mul_of_nonneg_left cast (by positivity)
         _ = ∑ v ∈ X, (q:ℝ)*(F v).card := mul_sum ..
         _ ≤ ∑ _v ∈ X, (1+ε)*Real.sqrt T := sum_le_sum fun v _ => cheap q (H v) (price v) _
         _ = _ := by simp
  have badcost (X : Finset ℤ) (g : ℕ) (bound : g ≤ (X.card+3*M)*T+∑ _s ∈ J (2*m), Z.card) :
      (g:ℝ) ≤ ((X.card+3*M:ℕ):ℝ)*T + ((2*m+1:ℕ):ℝ)*(δ*T) := by
    have num : (J (2*m)).card = 2*m+1 := by simp [J,Int.card_Icc]; omega
    have h : g ≤ (X.card+3*M)*T + (2*m+1)*Z.card := by simpa [num] using bound
    have hb := (Nat.cast_le (α := ℝ)).2 h
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at hb ⊢
    apply hb.trans
    gcongr
  exact ⟨T,hP.trans_le hPT,hcop,seed,rowcost _ _ ca,rowcost _ _ cb,badcost _ _ za,badcost _ _ zb⟩

#print axioms seed_of_stocks
end ROCore.Deployment
