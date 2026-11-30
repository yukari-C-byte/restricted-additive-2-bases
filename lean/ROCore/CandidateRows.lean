import ROCore.CandidateGeometry
import ROCore.RegisteredStages
import Mathlib.Data.Prod.Lex

noncomputable section
namespace ROCore.Candidates
open Registered RO0001 SlotStages Set
variable {N J r : ℕ} {A E : Type*} {addr : Fin J → ℤ}
    {on : Fin (N+1) → Set A} {ω : Fin (N+1) → A}

def Family.reindex (F : Family E addr on ω) {I : Type*} (i : I ↪ E) : Family I addr on ω where
  target k := F.target (i k)
  pt k := F.pt (i k)
  sum_eq k := F.sum_eq (i k)
  live k := F.live (i k)
  nonloop k := F.nonloop (i k)
  unique := F.unique.comp i.injective

def rowOf (F : Family E addr on ω) (i : Fin J × Fin r ↪ E) : Row N J r :=
  fun a s => F.pt (i (a,s))

private def asPair (z : Query J r) : Pair (Fin J ×ₗ Fin r) :=
  ⟨toLex (z.lo,z.lslot),toLex (z.hi,z.hslot),Prod.Lex.toLex_lt_toLex.mpr (Or.inl z.before),
    z.lside,z.hside⟩

theorem query_injective (F : Family E addr on ω) (clean : Clean addr on ω) (i : Fin J × Fin r ↪ E) :
    Function.Injective (fun z : Query J r => z.addr (rowOf F i)) := by
  let G := F.reindex ((toLex : Fin J × Fin r ≃ _).symm.toEmbedding.trans i)
  intro z w he
  have h : (asPair z).sum G = (asPair w).sum G := by
    have hnat := congrArg Fin.val he
    dsimp [Query.addr,rowOf] at hnat
    change (_:ℤ)+_ = _+_
    exact_mod_cast hnat
  have eq := cross_injective G clean h
  apply Query.ext
  · exact congrArg (fun t => (ofLex t.lo).1) eq
  · exact congrArg (fun t => (ofLex t.hi).1) eq
  · exact congrArg (fun t => (ofLex t.lo).2) eq
  · exact congrArg (fun t => (ofLex t.hi).2) eq
  · exact congrArg Pair.lside eq
  · exact congrArg Pair.hside eq

abbrev Choices (C : Type*) (J : ℕ) (r : C → ℕ) := Σ c, Fin J × Fin (r c)

def classPick {C : Type*} {r : C → ℕ} (i : Choices C J r ↪ E) (c : C) :
    Fin J × Fin (r c) ↪ E :=
  ⟨fun a => i ⟨c,a⟩,fun _ _ he => eq_of_heq (Sigma.mk.inj (i.injective he)).2⟩

open MeasureTheory Classical

/-- The actual occupied candidate lists, the globally retained targets and
the successful physical same-slot assignments share one deletion outcome. -/
theorem actual_registration {B C : Type*} [Fintype B] [Fintype C]
    (len : B → ℕ) (r : B → C → ℕ) (targets : ∀ b, Fin (len b) → Address N)
    (E : B → Type*) (F : ∀ b, Family (E b) (fun a => ((targets b a).val:ℤ)) on ω)
    (pick : ∀ b, Choices C (len b) (r b) ↪ E b)
    (clean : ∀ b, Clean (fun a => ((targets b a).val:ℤ)) on ω)
    (coin : Measure Bool) [IsProbabilityMeasure coin] (price : ℝ) (hp : 0 ≤ price) :
    let R := fun b c => rowOf (F b) (classPick (pick b) c)
    let T := fun b => Finset.univ.image (targets b)
    ∃ x : Outcome N, ∃ keep : Finset B,
      price*(removed x).card + (∑ b ∈ keepᶜ, ((T b).card:ℝ)) ≤
        price*((2*N+1 : ℕ)*coin.real {true}) + ∑ b, ((T b).card:ℝ)*
        ((T b).card*coin.real {true} + ∑ i : Fin (Fintype.card (C × Fin (len b))),
          let ch := (Fintype.equivFin (C × Fin (len b))).symm i
          SlotHall.bound (1-coin.real {true}^(4*ch.2.val)) (r b ch.1)) ∧
      ∀ b ∈ keep, (∀ a, x (targets b a) = false) ∧
        ∃ f : ∀ c, Assignment (len b) (r b c), ∀ c, Consistent (R b c) (len b) (f c) x := by
  classical
  intro R T
  let hi := fun b c => query_injective (F b) (clean b) (classPick (pick b) c)
  let S := fun b => familyStages (len b) (r b) (R b) (hi b)
  obtain ⟨x,hcost,hkeep⟩ := registered_blocks len r R hi T coin price hp
  let keep := Finset.univ.filter fun b => x ∉ lost (T b) (S b)
  have eq : (∑ b ∈ keepᶜ, ((T b).card:ℝ)) =
      ∑ b, if x ∈ lost (T b) (S b) then ((T b).card:ℝ) else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext b
    simp [keep]
  refine ⟨x,keep,?_,?_⟩
  · rw [eq]
    exact hcost
  · intro b hb
    obtain ⟨hT,hf⟩ := hkeep b (Finset.mem_filter.mp hb).2
    exact ⟨fun a => hT _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)),hf⟩

#print axioms query_injective
#print axioms actual_registration
end ROCore.Candidates
