import ROCore.CandidateDraw

noncomputable section
namespace ROCore.Candidates
open Sampled PhaseSampling

variable {M W N : ℕ} [NeZero M]

/-- The low bit distinguishes the two independently sampled physical rows. -/
def flagPoint (tag : Bool) (x : Fin (N+1)) : Fin ((2*N+1)+1) :=
  ⟨2*x.val + tag.toNat, by have h := x.isLt; cases tag <;> simp <;> omega⟩

def flagPair : Bool × Fin (N+1) ≃ Fin ((2*N+1)+1) where
  toFun j := flagPoint j.1 j.2
  invFun i := (decide (i.val % 2 = 1), ⟨i.val / 2, by have h := i.isLt; omega⟩)
  left_inv := by
    rintro ⟨b,x⟩
    cases b <;> apply Prod.ext <;> first | (apply Fin.ext; change _ / 2 = x.val; simp [flagPoint] <;> omega) | (simp [flagPoint, Nat.mul_comm] <;> omega)
  right_inv i := by
    apply Fin.ext
    by_cases h : i.val % 2 = 1 <;> simp [flagPoint,h] <;> omega

def flagSite (hN : N+1 = W*M) : Site M W ≃ Fin ((2*N+1)+1) :=
  ((Equiv.refl Bool).prodCongr (physicalEquiv hN)).trans flagPair

theorem flagSite_val (hN : N+1 = W*M) (j : Site M W) :
    ((flagSite hN j).val:ℤ) = 2*site j.2.2.val j.2.1 + j.1.toNat := by
  change ((2*(physicalEquiv hN j.2).val + j.1.toNat:ℕ):ℤ) = _
  push_cast
  rw [physical_value]

#print axioms flagPair
#print axioms flagSite
#print axioms flagSite_val
end ROCore.Candidates
