import ROCore.RegisteredEntries
import ROCore.PrivateCoordinates

noncomputable section
namespace ROCore.Registered
open Candidates RO0001 SlotStages Matching PrivateCoordinates MeasureTheory Classical

/-- Number the finite-field slots by the exact color quotas. -/
def quotaSlots {C K : Type} [Fintype C] [Fintype K] (q : ℕ) (r : C → ℕ)
    (hK : Nat.card K = q^2) (hr : ∑ c, r c = q^2+1) :
    Option K ≃ Σ c, Fin (r c) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_option, Fintype.card_sigma,
    ← Nat.card_eq_fintype_card (α := K),hK]; simpa only [Fintype.card_fin] using hr.symm)

variable {N : ℕ} {A K C : Type} {on : Fin (N+1) → Set A} {ω : Fin (N+1) → A}

/-- One block after the sample and collision checks. Each index retains its
actual edge, ordered endpoints, address and color class. -/
structure CandidateBlock (K C : Type) (on : Fin (N+1) → Set A) (ω : Fin (N+1) → A) where
  len : ℕ
  quota : C → ℕ
  addr : Fin len → Address N
  E : Type
  family : Family E (fun i => ((addr i).val:ℤ)) on ω
  pick : Choices C len quota ↪ E
  atTarget : ∀ c i j, family.target (pick ⟨c,i,j⟩) = i
  clean : Clean (fun i => ((addr i).val:ℤ)) on ω
  slots : Option K ≃ Σ c, Fin (quota c)

structure Registration (b : CandidateBlock K C on ω) (x : Outcome N) where
  assign : ∀ c, Assignment b.len (b.quota c)
  consistent : ∀ c, Consistent (rowOf b.family (classPick b.pick c)) b.len (assign c) x
  retained : ∀ i, x (b.addr i) = false

variable {b : CandidateBlock K C on ω} {x : Outcome N}

def Registration.point (h : Registration b x) : Entry K b.len ↪ Fin (N+1) :=
  entries b.family b.clean b.pick b.slots h.assign

/-- The color of the selected candidate depends on the slot alone. In
particular, both adjacent addresses use the same color and orientation rule. -/
theorem Registration.point_eq (h : Registration b x) (i : Fin b.len) (s : Option K) (u : Bool) :
    h.point (i,s,u) = b.family.pt
      (b.pick ⟨(b.slots s).1,i,(h.assign _ i) (b.slots s).2⟩) u := rfl

theorem Registration.point_sum (h : Registration b x) (i : Fin b.len) (s : Option K) :
    (h.point (i,s,false)).val + (h.point (i,s,true)).val = (b.addr i).val := by
  exact_mod_cast entries_sum b.family b.clean b.pick b.atTarget b.slots h.assign i s

variable {B : Type} [Fintype B]

/-- Produce all retained tables with one deletion outcome, keeping the
weighted target loss and deletion price from the Hall estimate. -/
theorem register [Fintype C] (blocks : B → CandidateBlock K C on ω) (coin : Measure Bool)
    [IsProbabilityMeasure coin] (price : ℝ) (hp : 0 ≤ price) :
    let T := fun b => Finset.univ.image (blocks b).addr
    ∃ x : Outcome N, ∃ keep : Finset B,
      price*(removed x).card + (∑ b ∈ keepᶜ, ((T b).card:ℝ)) ≤
        price*((2*N+1 : ℕ)*coin.real {true}) + ∑ b, ((T b).card:ℝ)*
        ((T b).card*coin.real {true} + ∑ i : Fin (Fintype.card (C × Fin (blocks b).len)),
          let ch := (Fintype.equivFin (C × Fin (blocks b).len)).symm i
          SlotHall.bound (1-coin.real {true}^(4*ch.2.val)) ((blocks b).quota ch.1)) ∧
      Nonempty (∀ b : keep, Registration (blocks b) x) := by
  classical
  obtain ⟨x,keep,hcost,hkeep⟩ := actual_registration
    (fun b => (blocks b).len) (fun b => (blocks b).quota) (fun b => (blocks b).addr)
    (fun b => (blocks b).E) (fun b => (blocks b).family) (fun b => (blocks b).pick)
    (fun b => (blocks b).clean) coin price hp
  exact ⟨x,keep,hcost,⟨fun b => ⟨(hkeep b b.property).2.choose,
    (hkeep b b.property).2.choose_spec,(hkeep b b.property).1⟩⟩⟩

variable {D : Type} (blocks : D → CandidateBlock K C on ω)
    (table : ∀ d, Registration (blocks d) x)

def registeredSlots : Slots K D (Fin (N+1)) :=
  labels (fun d => (blocks d).len) (fun d => (table d).point)

theorem registered_eligible
    (separate : ∀ d e, d ≠ e → ∀ i j, (blocks d).addr i ≠ (blocks e).addr j)
    (d : D) (i : Fin (blocks d).len) (s : Option K) :
    Eligible (registeredSlots blocks table) d s
      ((table d).point (i,s,false)) ((table d).point (i,s,true)) := by
  let X : Set ℕ := {v | ∃ a : Address N, a.val = v ∧ x a = true}
  apply labels_eligible _ _ (fun d i => ((blocks d).addr i).val) X
  · exact fun d e h i j eq => separate d e h i j (Fin.ext eq)
  · intro d i
    rintro ⟨a,ha,hx⟩
    rw [Fin.ext ha,(table d).retained] at hx
    contradiction
  · exact fun d i s => (table d).point_sum i s
  · intro d i j hij s u v
    exact ⟨_,rfl,entries_cross _ (blocks d).clean _ _ x _ (table d).consistent i j hij s u v⟩

/-- A single priced subgroup per physical vertex works in every retained
block. The slot chosen from the two private digits serves every registered
address, even when the remaining requested digits depend on that address. -/
theorem registered_coordinates [Field K] [Finite K] [Finite D]
    (separate : ∀ d e, d ≠ e → ∀ i j, (blocks d).addr i ≠ (blocks e).addr j)
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] (q : ℕ) (hq : Nat.card K = q^2) :
    ∃ n f : ℕ, ∃ loc : D ⊕ D ↪ Fin n, ∃ H : Fin (N+1) → AddSubgroup (Labels p n f),
      (∀ v, (q*Nat.card (H v))^2 = p^(f*n)) ∧
      ∀ d (a b : Fin f → ZMod p), ∃ s : Option K, ∀ i : Fin (blocks d).len,
        ∀ ψ : Labels p n f, ψ (loc (.inl d)) = a → ψ (loc (.inr d)) = b →
          ∃ z ∈ H ((table d).point (i,s,false)), ∃ w ∈ H ((table d).point (i,s,true)), z+w=ψ := by
  obtain ⟨n,f,loc,H,cost,chooseSlot⟩ := coordinate_slots p q hq (registeredSlots blocks table)
  refine ⟨n,f,loc,H,cost,?_⟩
  intro d a b
  obtain ⟨s,hs⟩ := chooseSlot d a b
  exact ⟨s,fun i => hs _ _ (registered_eligible blocks table separate d i s)⟩

#print axioms quotaSlots
#print axioms Registration.point_eq
#print axioms Registration.point_sum
#print axioms register
#print axioms registered_eligible
#print axioms registered_coordinates
end ROCore.Registered
