import ROCore.HallParameters
import ROCore.SampledRegistration

noncomputable section
namespace ROCore.Sampled
open Classical MeasureTheory Registered Candidates PhaseTable PhaseSampling RO0001 SlotStages

variable {M J N q m k : ℕ} [NeZero M] {law : CyclicLaw M} {I K : Type}
    [Fintype I] [Fintype K]

theorem Board.addr_injective (b : Board M N J q law) : Function.Injective b.addr := by
  intro i j eq
  have h := (b.addr_val i).symm.trans ((congrArg (fun v : Address (2*N+1) => (v.val:ℤ)) eq).trans
    (b.addr_val j))
  change 2*((M:ℤ)*b.coarse i + b.phase.val)+b.tag.toNat =
    2*((M:ℤ)*b.coarse j + b.phase.val)+b.tag.toNat at h
  apply b.coarse_inj
  apply mul_left_cancel₀ (show (M:ℤ) ≠ 0 by exact_mod_cast NeZero.ne M)
  omega

/-- Uniform loss after pruning. Once the block length and phase modulus are
fixed, the coin and threshold precede the sample, width, and all boards.
The same retained tables pay at most ε per possible flagged deletion and
per supplied target, in addition to blocks that failed the physical draw. -/
theorem pruned_boards (M J : ℕ) [NeZero M] (ε : ℝ) (he : 0 < ε) :
    ∃ coin : Measure Bool, IsProbabilityMeasure coin ∧ ∃ R : ℕ,
    ∀ {I K : Type} [Fintype I] [Fintype K] {N q m k : ℕ} {law : CyclicLaw M} (hN : N+1=(m+k)*M)
      (ω : Site M (m+k) → Bool) (boards : I → Board M N J q law)
      (hK : Nat.card K = q^2) (price : ℝ), 0 ≤ price →
      (∀ i c, (boards i).slots c = 0 ∨ R ≤ (boards i).slots c) →
      let G := goodBoards hN ω boards
      let B := fun i : G => (boards i).block hN ω hK (Finset.mem_filter.mp i.property).2
      ∃ x : Outcome (2*N+1), ∃ keep : Finset G,
        J*(Gᶜ.card:ℝ) + (price*(removed x).card + J*(keepᶜ.card:ℝ)) ≤
          J*(badCount (fun i => (boards i).bad (flagSite hN).symm.toEmbedding) ω:ℝ) +
          (price*((2*(2*N+1)+1 : ℕ)*ε) + Fintype.card I*(J*ε)) ∧
        Nonempty (∀ i : keep, Registration (B i) x) := by
  obtain ⟨μ,prob,_,rate,R,H⟩ := hall_parameters (ZMod M) J ε he
  letI := prob
  refine ⟨μ,prob,R,?_⟩
  intro I K _ _ N q m k law hN ω boards hK price hp large G B
  obtain ⟨x,keep,cost,tab⟩ := register_sample hN ω boards hK μ price hp
  refine ⟨x,keep,?_,tab⟩
  have count (i : I) : (Finset.univ.image (boards i).addr).card = J := by
    simp [Finset.card_image_of_injective _ (boards i).addr_injective]
  simp only [count,Finset.sum_const,nsmul_eq_mul] at cost
  rw [mul_comm (keepᶜ.card:ℝ) J] at cost
  apply cost.trans
  apply add_le_add_left
  apply add_le_add
  · gcongr
  · calc
      _ ≤ ∑ _i : G, (J:ℝ)*ε := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (H _ (large i) J le_rfl) (Nat.cast_nonneg J)
      _ ≤ _ := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg J) he.le)
        exact_mod_cast Fintype.card_le_of_injective _ (Subtype.val_injective (p := fun i => i ∈ G))

#print axioms Board.addr_injective
#print axioms pruned_boards
end ROCore.Sampled
