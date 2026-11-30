import Mathlib.Algebra.Ring.Hom.Basic
import Mathlib.Tactic.Ring.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finiteness

/-! The rank-one perturbations in the single-block construction of MC16.5.
The scalar laws are written over the inclusion of the two fields, so the
identities also apply before a particular finite field model is chosen. -/

namespace RO0001.Discount

variable {K E : Type*} [Field K] [Field E] (ι : K →+* E)

/-- A K-valued linear functional on E, with scalar multiplication by the
embedded copy of K written as ordinary field multiplication. -/
structure Form where
  add : E →+ K
  scalar : ∀ (x : E) (k : K), add (x * ι k) = add x * k

instance : CoeFun (Form ι) (fun _ => E → K) := ⟨fun f => f.add⟩

private theorem form_shear (f g h : Form ι) (u v : E) (hu : h u = 0) (hv : h v = 0)
    (x : E) : h (x - u * ι (f x) + v * ι (g x)) = h x := by

  rw [map_add, map_sub, h.scalar, h.scalar]
  change h.add u = 0 at hu
  change h.add v = 0 at hv
  rw [hu,hv]
  simp

def op (f : Form ι) (slope t w : E) (x : E) : E :=
  slope * x + t * (x - w * ι (f x))

/-- The shifted graph of the modified operator meets the base graph only
at c = 0, along the K-line through w. This is the private-block comparison. -/
theorem own_block {slope t w x : E} (ht : t ≠ 0) (f : Form ι) (hw : f w = 1) (c : K) :
    op ι f slope t w x + t*w*ι c = slope*x ↔ c = 0 ∧ ∃ k : K, x = w * ι k := by
  constructor
  · intro h
    have hmul : t * (x - w*ι (f x) + w*ι c) = 0 := by
      calc
        _ = (op ι f slope t w x + t*w*ι c) - slope*x := by unfold op; ring1
        _ = 0 := by rw [h,sub_self]
    have hz := (mul_eq_zero.mp hmul).resolve_left ht
    have he := congrArg f.add hz
    rw [map_add, map_sub, f.scalar, f.scalar, map_zero] at he
    change f.add w = 1 at hw
    change f.add x - f.add w * f.add x + f.add w * c = 0 at he
    simp [hw] at he
    refine ⟨he,f x,?_⟩
    simpa [he,sub_eq_zero] using hz
  · rintro ⟨rfl,k,rfl⟩
    change f.add w = 1 at hw
    change slope*(w*ι k) + t * ((w*ι k) - w * ι (f.add (w*ι k))) + t*w*ι 0 = _
    rw [f.scalar,hw]
    simp

/-- Sufficient annihilator constraints imply actual bijectivity of the
difference of the two off-group operators. We construct the inverse action
explicitly. This argument also applies to infinite ground fields. -/
theorem different_groups (f g : Form ι) (s₁ t₁ w₁ s₂ t₂ w₂ : E)
    (hd : s₁-s₂+t₁-t₂ ≠ 0)
    (hf₁ : f ((s₁-s₂+t₁-t₂)⁻¹*(t₁*w₁)) = 0)
    (hf₂ : f ((s₁-s₂+t₁-t₂)⁻¹*(t₂*w₂)) = 0)
    (hg₁ : g ((s₁-s₂+t₁-t₂)⁻¹*(t₁*w₁)) = 0)
    (hg₂ : g ((s₁-s₂+t₁-t₂)⁻¹*(t₂*w₂)) = 0) :
    Function.Bijective (fun x => op ι f s₁ t₁ w₁ x - op ι g s₂ t₂ w₂ x) := by
  let d := s₁-s₂+t₁-t₂
  let u := d⁻¹*(t₁*w₁)
  let v := d⁻¹*(t₂*w₂)
  let S := fun x => x - u*ι (f x) + v*ι (g x)
  let R := fun x => x - v*ι (g x) + u*ι (f x)
  have du : d*u = t₁*w₁ := by change d * (d⁻¹ * _) = _; rw [← mul_assoc,mul_inv_cancel₀ hd,one_mul]
  have dv : d*v = t₂*w₂ := by change d * (d⁻¹ * _) = _; rw [← mul_assoc,mul_inv_cancel₀ hd,one_mul]
  have eqn (x : E) : op ι f s₁ t₁ w₁ x - op ι g s₂ t₂ w₂ x = d*S x := by
    calc
      _ = d*x - (t₁*w₁)*ι (f x) + (t₂*w₂)*ι (g x) := by unfold op d; ring1
      _ = _ := by dsimp [S]; rw [← du,← dv]; ring1
  have RS (x : E) : R (S x) = x := by
    change S x - v*ι (g (S x)) + u*ι (f (S x)) = _
    rw [form_shear ι f g g u v hg₁ hg₂,form_shear ι f g f u v hf₁ hf₂]
    dsimp [S]; ring1
  have SR (x : E) : S (R x) = x := by
    change R x - u*ι (f (R x)) + v*ι (g (R x)) = _
    rw [form_shear ι g f f v u hf₂ hf₁,form_shear ι g f g v u hg₂ hg₁]
    dsimp [R]; ring1
  constructor
  · intro x y hxy
    change op ι f s₁ t₁ w₁ x - op ι g s₂ t₂ w₂ x =
      op ι f s₁ t₁ w₁ y - op ι g s₂ t₂ w₂ y at hxy
    rw [eqn,eqn] at hxy
    have he := congrArg R (mul_left_cancel₀ hd hxy)
    simpa only [RS] using he
  · intro y
    refine ⟨R (d⁻¹*y), ?_⟩
    change op ι f s₁ t₁ w₁ _ - op ι g s₂ t₂ w₂ _ = y
    rw [eqn,SR,← mul_assoc,mul_inv_cancel₀ hd,one_mul]

section Dual

variable {W : Type*} [AddCommGroup W] [Module K W]

/-- Direction none represents (0,1), some k represents (1,k), in the
plane with basis A,B. -/
def lineVector (A B : W) : Option K → W
  | none => B
  | some k => A + k • B

/-- The same annihilator U(x)^⊥ is used for every occurrence of vertex x.
The edge-intersection calculation is the sole geometric input. -/
theorem dual_cover {Vertex Block : Type*}
    (U : Vertex → Submodule K W) (left right : Block → Option K → Vertex)
    (A B : Block → W)
    (inter : ∀ b s, U (left b s) ⊓ U (right b s) ≤
      Submodule.span K {lineVector (A b) (B b) s})
    (b : Block) (ψ : Module.Dual K W) :
    ∃ s, ∃ p ∈ (U (left b s)).dualAnnihilator,
         ∃ q ∈ (U (right b s)).dualAnnihilator, p+q = ψ := by
  obtain ⟨s,hs⟩ : ∃ s : Option K, ψ (lineVector (A b) (B b) s) = 0 := by
    by_cases hz : ψ (B b) = 0
    · exact ⟨none,hz⟩
    · refine ⟨some (-ψ (A b) * (ψ (B b))⁻¹),?_⟩
      simp [lineVector,map_smul,smul_eq_mul,mul_assoc,inv_mul_cancel₀ hz]
  refine ⟨s,Submodule.mem_sup.mp ?_⟩
  rw [← Subspace.dualAnnihilator_inf_eq]
  apply (Submodule.mem_dualAnnihilator ψ).mpr
  have hker : Submodule.span K {lineVector (A b) (B b) s} ≤ LinearMap.ker ψ := by
    apply Submodule.span_le.mpr
    simpa [Set.singleton_subset_iff] using hs
  exact fun x hx => hker (inter b s hx)

/-- Exact square form of |P| = √|Wᵛ|/q. -/
theorem dual_price [FiniteDimensional K W] [Finite K] (m q : ℕ) (hq : Nat.card K = q^2)
    (hw : Module.finrank K W = 2*m+1) (U : Submodule K W)
    (hu : Module.finrank K U = m+1) :
    (q * Nat.card U.dualAnnihilator)^2 = Nat.card (Module.Dual K W) := by
  have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  have hP : Module.finrank K U.dualAnnihilator = m := by omega
  rw [Module.natCard_eq_pow_finrank (K := K) (V := U.dualAnnihilator),Module.natCard_eq_pow_finrank (K := K) (V := Module.Dual K W),
    hP,Subspace.dual_finrank_eq,hw,hq,mul_pow]
  rw [pow_succ (q^2) (2*m), Nat.mul_comm 2 m, pow_mul]
  ring1

end Dual
end RO0001.Discount

#print axioms RO0001.Discount.own_block
#print axioms RO0001.Discount.different_groups
#print axioms RO0001.Discount.dual_cover
#print axioms RO0001.Discount.dual_price


