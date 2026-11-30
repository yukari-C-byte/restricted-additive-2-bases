import ROCore.SampledBlocks
import ROCore.SampledCandidates
import ROCore.RegisteredRoles

noncomputable section
namespace ROCore.Sampled
open Candidates PhaseSampling PhaseTable Registered RO0001 SlotStages MeasureTheory Set
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {M N J m k : ℕ} [NeZero M] {K : Type} [Fintype K]

/-- A block's actual two-row addresses and the exact common color quotas. -/
structure Board (M N J q : ℕ) [NeZero M] (law : CyclicLaw M) extends BlockQuota M J where
  addr : Fin J → Address (2*N+1)
  addr_val : ∀ i, ((addr i).val:ℤ) = toBlockQuota.target i
  coarse_inj : Function.Injective coarse
  outer : ∀ c, 0 < slots c → tag = false → allowed law phase c
  total : ∑ c, slots c = q^2+1

variable {q : ℕ} {law : CyclicLaw M} (hN : N+1=(m+k)*M)
    (ω : Site M (m+k) → Bool) (b : Board M N J q law)

def Board.Good := ω ∉ b.bad (flagSite hN).symm.toEmbedding

private theorem Board.candidates (h : b.Good hN ω) :
    ∃ F : Family (Choices (ZMod M) J b.slots) b.target
        (fun _ => ({true} : Set Bool)) (ω ∘ (flagSite hN).symm),
      ∀ c i j, let z : Choices (ZMod M) J b.slots := ⟨c,i,j⟩
        F.target z = i ∧
        (((flagSite hN).symm (F.pt z false)).1 = false ∧
         ((flagSite hN).symm (F.pt z false)).2.1 = c) ∧
        (((flagSite hN).symm (F.pt z true)).1 = b.tag ∧
         ((flagSite hN).symm (F.pt z true)).2.1 = b.phase-c) := by
  apply sampled_family hN law ω b.tag b.phase b.coarse b.coarse_inj b.slots b.outer
  intro c i
  by_contra! short
  exact h (Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨c,short⟩⟩))

def Board.block (hK : Nat.card K = q^2) (h : b.Good hN ω) :
    CandidateBlock K (ZMod M) (fun _ => ({true} : Set Bool)) (ω ∘ (flagSite hN).symm) :=
  let F := (b.candidates hN ω h).choose
  { len := J
    quota := b.slots
    addr := b.addr
    E := Choices (ZMod M) J b.slots
    family := { F with sum_eq := fun z => (F.sum_eq z).trans (b.addr_val _).symm }
    pick := Function.Embedding.refl _
    atTarget := fun c i j => ((b.candidates hN ω h).choose_spec c i j).1
    clean := by
      rw [show (fun i => ((b.addr i).val:ℤ)) = b.target from funext b.addr_val]
      exact fun hn => h (Or.inl (fun clean => clean hn))
    slots := quotaSlots q b.slots hK b.total }

theorem Board.marked (hK : Nat.card K = q^2) (h : b.Good hN ω) :
    Marked (b.block hN ω hK h) b.tag b.phase :=
  fun c i j => ((b.candidates hN ω h).choose_spec c i j).2

/-- The registered permutation changes the particular sampled edge, but its
left color, right color, row tags, and occupied bits are fixed as required. -/
theorem Board.registered_ends (hK : Nat.card K = q^2) (h : b.Good hN ω)
    {x : Outcome (2*N+1)} (reg : Registration (b.block hN ω hK h) x) (i : Fin J) (s : Option K) :
    let v := fun side => (flagSite hN).symm (reg.point (i,s,side))
    let c := ((quotaSlots q b.slots hK b.total) s).1
    (v false).1 = false ∧ (v false).2.1 = c ∧ (v true).1 = b.tag ∧
    (v true).2.1 = b.phase-c ∧ ω (v false) = true ∧ ω (v true) = true := by
  let B := b.block hN ω hK h
  let z := B.pick ⟨(B.slots s).1,i,(reg.assign _ i) (B.slots s).2⟩
  have hh := (b.candidates hN ω h).choose_spec (B.slots s).1 i ((reg.assign _ i) (B.slots s).2)
  exact ⟨hh.2.1.1,hh.2.1.2,hh.2.2.1,hh.2.2.2,B.family.live z false,B.family.live z true⟩

/-- Removing the row bit gives the old integer sum in the original aperture. -/
theorem Board.physical_sum (hK : Nat.card K = q^2) (h : b.Good hN ω)
    {x : Outcome (2*N+1)} (reg : Registration (b.block hN ω hK h) x) (i : Fin J) (s : Option K) :
    let v := fun side => (flagSite hN).symm (reg.point (i,s,side))
    site (v false).2.2.val (v false).2.1 + site (v true).2.2.val (v true).2.1 =
      site (b.coarse i) b.phase := by
  intro v
  change oldSite hN _ + oldSite hN _ = _
  rw [reg.old_sum (b.marked hN ω hK h)]
  change ((b.addr i).val:ℤ)/2 = _
  rw [b.addr_val]
  change (2*site (b.coarse i) b.phase + b.tag.toNat)/2 = _
  cases b.tag <;> simp <;> omega

variable {I : Type} [Fintype I]

def goodBoards (boards : I → Board M N J q law) : Finset I :=
  Finset.univ.filter fun i => (boards i).Good hN ω

theorem bad_boards_card (boards : I → Board M N J q law) :
    (goodBoards hN ω boards)ᶜ.card =
      badCount (fun i => (boards i).bad (flagSite hN).symm.toEmbedding) ω := by
  classical
  unfold badCount
  congr 1
  ext i
  simp [goodBoards, Board.Good]

/-- Events with a collision or a quota shortfall pay at most J targets
each. All other boards go through the same physical deletion outcome. -/
def SampleTables (boards : I → Board M N J q law) (hK : Nat.card K = q^2)
    (coin : Measure Bool) (price : ℝ) : Prop :=
    let G := goodBoards hN ω boards
    let B := fun i : G => (boards i).block hN ω hK (Finset.mem_filter.mp i.property).2
    let T := fun i : G => Finset.univ.image (boards i).addr
    ∃ x : Outcome (2*N+1), ∃ keep : Finset G,
      J*(Gᶜ.card:ℝ) + (price*(removed x).card + ∑ i ∈ keepᶜ, ((T i).card:ℝ)) ≤
        J*(badCount (fun i => (boards i).bad (flagSite hN).symm.toEmbedding) ω:ℝ) +
        (price*((2*(2*N+1)+1 : ℕ)*coin.real {true}) + ∑ i : G, ((T i).card:ℝ)*
          ((T i).card*coin.real {true} + ∑ j : Fin (Fintype.card (ZMod M × Fin J)),
            let ch := (Fintype.equivFin (ZMod M × Fin J)).symm j
            SlotHall.bound (1-coin.real {true}^(4*ch.2.val)) ((boards i).slots ch.1))) ∧
      Nonempty (∀ i : keep, Registration (B i) x)

theorem register_sample (boards : I → Board M N J q law) (hK : Nat.card K = q^2)
    (coin : Measure Bool) [IsProbabilityMeasure coin] (price : ℝ) (hp : 0 ≤ price) :
    SampleTables hN ω boards hK coin price := by
  classical
  unfold SampleTables
  intro G B T
  obtain ⟨x,keep,cost,ok⟩ := register B coin price hp
  refine ⟨x,keep,?_,ok⟩
  rw [bad_boards_card]
  apply add_le_add_left
  convert cost using 1 <;> congr! 6

/-- A single sample realizes both priced physical rows and every certified
registration on its retained boards, with the full target-loss bound. -/
theorem shared_tables (boards : I → Board M N J q law) (hK : Nat.card K = q^2)
    (coin : Measure Bool) [IsProbabilityMeasure coin] (price : ℝ) (hp : 0 ≤ price)
    (hk : 0 < k) (L c : ℝ≥0) (B D : ZMod M → FM) (μ ν : FM)
    (valid : ∀ j, prob (m := m) (k := k) L B D j ≤ 1)
    (hB : ∀ r, Supported (B r).toMeasure) (hD : ∀ r, Supported (D r).toMeasure)
    (massB : (∑ r, (B r).toMeasure) = c • μ.toMeasure)
    (massD : (∑ r, (D r).toMeasure) = c • ν.toMeasure)
    (d f R e C : ℝ) (hd : 0 < d) (hf : 0 < f) (hR : 0 < R) (he : 0 < e) (hC : 0 ≤ C)
    (cap : ∀ j, (prob L B D ((flagSite hN).symm j)).toReal ≤ C / Real.sqrt (((2*N+1:ℕ):ℝ)+1))
    (supply : ∀ i r, (boards i).slots r ≠ 0 →
      let b := boards i
      (b.tag = true ∨ r ≠ b.phase-r) ∧ 0 < b.floorMean r ∧
      (b.slots r : ℝ) ≤ (1-e)*b.floorMean r ∧ ∀ a,
      b.floorMean r ≤ (load m k L B (if b.tag then D else B) b.phase r (b.coarse a)).toReal)
    (budget : (↑(L*c):ℝ)*μ.mass/d^2 + (↑(L*c):ℝ)*ν.mass/f^2 +
      (∑ i, (boards i).error e C (2*N+1))/R < 1) :
    ∃ ω : Site M (m+k) → Bool,
      ((realized (rowTest false) ω).card : ℝ) < (↑(L*c):ℝ)*μ.mass+d ∧
      ((realized (rowTest true) ω).card : ℝ) < (↑(L*c):ℝ)*ν.mass+f ∧
      (badCount (fun i => (boards i).bad (flagSite hN).symm.toEmbedding) ω : ℝ) < R ∧
      SampleTables hN ω boards hK coin price := by
  obtain ⟨x,hl,hr,hbad⟩ := shared_blocks (fun i => (boards i).toBlockQuota)
    (flagSite hN).symm.toEmbedding hk L c B D μ ν valid hB hD massB massD
    d f R e C hd hf hR he hC cap supply budget
  exact ⟨x,hl,hr,hbad,register_sample hN x boards hK coin price hp⟩

#print axioms Board.block
#print axioms Board.marked
#print axioms Board.registered_ends
#print axioms Board.physical_sum
#print axioms bad_boards_card
#print axioms register_sample
#print axioms shared_tables
end ROCore.Sampled
