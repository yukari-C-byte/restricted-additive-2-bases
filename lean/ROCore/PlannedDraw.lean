import ROCore.SamplingPlan
import ROCore.SamplingBudget
import ROCore.PrunedBoards

noncomputable section
namespace ROCore.Sampled
open PhaseTable PhaseSampling Candidates Registered RO0001 SlotStages
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.propDecidable
variable {M : ℕ} [NeZero M]

/-- All the data of one priced draw and its common table. -/
def Drawn {N J q m k : ℕ} {law : CyclicLaw M} (K : Type) [Fintype K]
    (hK : Nat.card K = q^2) {I : Type} [Fintype I] (hN : N+1=(m+k)*M)
    (boards : I → Board M N J q law) (outer middle ρ : ℝ) : Prop :=
  ∃ ω : Site M (m+k) → Bool,
    ((realized (rowTest false) ω).card:ℝ) < outer ∧
    ((realized (rowTest true) ω).card:ℝ) < middle ∧
    let G := goodBoards hN ω boards
    let B := fun i : G => (boards i).block hN ω hK (Finset.mem_filter.mp i.property).2
    ∃ x : Outcome (2*N+1), ∃ keep : Finset G,
      (J:ℝ)*(Gᶜ.card + (keepᶜ.card:ℝ)) ≤
        ρ*J*(Fintype.card I+1)+ρ*Fintype.card I*J ∧
      Nonempty (∀ i : keep, Registration (B i) x)

/-- From any feasible pair choose actual prime-field slots, then for every
sufficiently large aperture obtain both row costs and the common registered
tables on any family of interior boards carrying those slots. -/
theorem planned_draw {μ ν : FM} (hf : Feasible μ ν) (law : CyclicLaw M)
    (c α : ℝ≥0) (hc : 1 ≤ c) (ha : 1 < α)
    (amp : ∀ t, 1 ≤ c^2*law.orientedNN t*2) (B D : ZMod M → FM)
    (splitRow : ∀ r, B r = scaleFM (c*weightNN law r) μ ∧ D r = scaleFM (c/M) ν)
    (hB : ∀ r, Supported (B r).toMeasure) (hD : ∀ r, Supported (D r).toMeasure)
    (massB : (∑ r, (B r).toMeasure) = c • μ.toMeasure)
    (massD : (∑ r, (D r).toMeasure) = c • ν.toMeasure)
    (h J : ℕ) (hh : 0 < h) (ρ β : ℝ) (hρ : 0 < ρ) (hβ : 0 < β) :
    ∃ (q : ℕ) (_ : Fact q.Prime), q.Coprime M ∧
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra (ZMod q) K)
      (hK : Nat.card K=q^2) (slots : Bool × ZMod M → ZMod M → ℕ)
      (floor : Bool × ZMod M → ZMod M → ℝ),
      (∀ z, ∑ r, slots z r=q^2+1) ∧
      (∀ z r, 0 < slots z r → z.1=false → allowed law z.2 r) ∧
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ N : ℕ, ∀ hN : N+1=(h*n^2+n^2)*M,
      ∀ (I : Type) [Fintype I] (boards : I → Board M N J q law),
        (∀ i, (boards i).slots = slots ((boards i).tag,(boards i).phase)) →
        (∀ i, (boards i).floorMean = floor ((boards i).tag,(boards i).phase)) →
        (∀ i a, 2*((n^2:ℕ):ℤ)-2 ≤ (boards i).coarse a ∧
          (boards i).coarse a ≤ 2*((h*n^2:ℕ):ℤ)-1) →
        let l : ℝ := (amplitude α q h M : ℝ)*n*c
        Drawn K hK hN boards (l*μ.mass+β*n) (l*ν.mass+β*n) ρ := by
  classical
  obtain ⟨coin,pc,r₀,prune⟩ := pruned_boards M J ρ hρ
  let τ := ρ/(4*(((J:ℝ)*M)+1))
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have share : (J:ℝ)*M*τ ≤ ρ/4 := by
    have eq : τ*(4*((J:ℝ)*M+1)) = ρ := div_mul_cancel₀ _ (by positivity)
    linarith only [eq,hτ]
  obtain ⟨σ,e,he,Q,plan⟩ := sampling_plan hf law c α hc ha amp B D splitRow hB hD h hh τ hτ r₀
  obtain ⟨q,hprime,hq,cop,K,field,fintype,algebra,hK⟩ := prime_quadratic M Q (NeZero.pos M)
  obtain ⟨slots,total,active,C,hC,n₁,ready⟩ := plan q hq
  let floor := fun z : Bool × ZMod M => meanFloor law c σ q z.1 z.2
  let A := amplitude α q h M
  obtain ⟨n₂,budget⟩ := sampling_budget (M := M) (J := J) A c μ ν β ρ τ e C hβ hρ hτ.le share
  refine ⟨q,hprime,cop,K,field,fintype,algebra,hK,slots,floor,total,
    fun z r hz => (active z r hz.ne').2.1,n₁+n₂+1,?_⟩
  intro n hn N hN I _ boards qs fs interior
  have hn' : 0 < n := by omega
  have hk := pow_pos hn' 2
  have eq : (2*N+1)+1=2*M*(h*n^2+n^2) := by
    rw [mul_comm (2*M), ←mul_assoc, mul_comm (h*n^2+n^2) 2, mul_assoc, ←hN]
    omega
  have lower : n^2 ≤ (2*N+1)+1 := by
    rw [eq]
    exact (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (by have := NeZero.pos M; positivity))
  obtain ⟨valid,cap,load⟩ := ready n (by omega)
  have properties i r (hr : (boards i).slots r ≠ 0) :=
    active ((boards i).tag,(boards i).phase) r ((qs i) ▸ hr)
  have Hbudget := budget n (by omega) _ lower I (fun i => (boards i).toBlockQuota)
    (fun i r hr => (fs i).symm ▸ (properties i r hr).2.2.2.2)
  let R := ρ*((Fintype.card I:ℝ)+1)
  obtain ⟨ω,oa,ob,bad⟩ := shared_blocks (fun i => (boards i).toBlockQuota)
    (flagSite hN).symm.toEmbedding hk (A*n) c B D μ ν valid hB hD massB massD
    (β*n) (β*n) R e C (by positivity) (by positivity) (by dsimp [R]; positivity) he hC
    (fun j => cap _ eq _) (fun i r hr => by
      have H := properties i r hr
      dsimp only
      rw [fs i, qs i]
      refine ⟨?_,H.2.2.1,H.2.2.2.1,fun a => load _ _ _ (interior i a).1 (interior i a).2⟩
      cases ht : (boards i).tag
      · exact Or.inr (distinct_ends (H.2.1 ht))
      · exact Or.inl rfl) Hbudget
  have big i r : (boards i).slots r = 0 ∨ r₀ ≤ (boards i).slots r := by
    by_cases hz : (boards i).slots r = 0
    · exact Or.inl hz
    · rw [qs i]; exact Or.inr (properties i r hz).1
  obtain ⟨x,keep,bound,reg⟩ := prune hN ω boards hK 0 le_rfl big
  refine ⟨ω,by simpa only [NNReal.coe_mul,NNReal.coe_natCast,A] using oa,
    by simpa only [NNReal.coe_mul,NNReal.coe_natCast,A] using ob,x,keep,?_,reg⟩
  simp only [zero_mul,zero_add] at bound
  have hbad := mul_le_mul_of_nonneg_left bad.le (Nat.cast_nonneg (α := ℝ) J)
  dsimp only [R] at hbad
  linarith only [bound,hbad]

#print axioms planned_draw
end ROCore.Sampled
