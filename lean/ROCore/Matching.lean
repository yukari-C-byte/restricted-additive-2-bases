import ROCore.Operators
import ROCore.Blocks
import ROCore.MatchingSlopes

namespace RO0001.Matching
open RO0001 RO0001.Discount RO0001.Operators RO0001.MatchingSlopes

/-- A vertex has one slot and one operator mode in each block. The right
summand allows an unmatched vertex to have its own slope. -/
structure Slots (K D V : Type*) where
  group : D → V → Option K ⊕ V
  high : D → V → Bool

def Eligible {K D V : Type*} (S : Slots K D V) (d : D) (s : Option K) (l r : V) : Prop :=
  S.group d l = .inl s ∧ S.group d r = .inl s ∧
  S.high d l = false ∧ S.high d r = true ∧ ∀ e ≠ d, S.group e l ≠ S.group e r

private def linearOp {K E : Type*} [Field K] [Field E] [Algebra K E]
    (f : Form (algebraMap K E)) (s t w : E) : E →ₗ[K] E where
  toFun := op (algebraMap K E) f s t w
  map_add' x y := by
    change s*(x+y)+t*(x+y-w*algebraMap K E (f.add (x+y))) = _
    rw [map_add,map_add]
    unfold op
    ring1
  map_smul' k x := by
    simp only [Algebra.smul_def,op, RingHom.id_apply]
    rw [mul_comm (algebraMap K E k) x,f.scalar,map_mul]
    ring1

private theorem planes_independent {K E D : Type*} [Field K] [Field E] [Algebra K E]
    [Fintype D] [DecidableEq D] (θ : E) :
    LinearIndependent K (Sum.elim
      (fun d : D => Blocks.privateVector (K := K) d θ (1:E))
      (fun d : D => Blocks.privateVector (K := K) d (1:E) (0:E))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g h
  let Xd (d : D) : Blocks.Ambient K E D →ₗ[K] E :=
    (LinearMap.proj d).comp (LinearMap.fst _ _ _)
  let Yd (d : D) : Blocks.Ambient K E D →ₗ[K] E :=
    (LinearMap.proj d).comp ((LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _))
  have ha (d : D) : g (.inl d) = 0 := by
    have he := congrArg (Yd d) h
    rw [map_sum,map_zero,Fintype.sum_sum_type] at he
    simpa [Yd,Blocks.privateVector,Pi.single_apply,Finset.smul_sum,
      apply_ite,Algebra.smul_def] using he
  intro j
  cases j with
  | inl d => exact ha d
  | inr d =>
    have he := congrArg (Xd d) h
    rw [map_sum,map_zero,Fintype.sum_sum_type] at he
    simpa [Xd,ha,Blocks.privateVector,Pi.single_apply,apply_ite,Algebra.smul_def] using he

/-- The joint family of private basis vectors is linearly independent. Every
eligible alternative realizes every target functional that kills its slot
line. Only the two private evaluations are needed to select the slot. -/
theorem private_slots {K D V : Type u} [Field K] [Finite K] [Finite D] [Finite V]
    (q : ℕ) (hq : Nat.card K = q^2) (S : Slots K D V) :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module K W) (_ : FiniteDimensional K W)
      (P : V → Submodule K (Module.Dual K W)) (A B : D → W),
      (∀ v, (q * Nat.card (P v))^2 = Nat.card (Module.Dual K W)) ∧
      LinearIndependent K (Sum.elim A B) ∧
      ∀ d s l r, Eligible S d s l r → ∀ ψ : Module.Dual K W,
        ψ (lineVector (A d) (B d) s) = 0 →
        ∃ x ∈ P l, ∃ y ∈ P r, x+y=ψ := by
  classical
  letI := Fintype.ofFinite K
  letI := Fintype.ofFinite D
  letI := Fintype.ofFinite V
  obtain ⟨L,_,_,ι,θ,slope,hsep,hpos,hline⟩ := slope_field K V
  letI := ι.toAlgebra
  let width : Option K ⊕ V → L := Sum.elim (w ι θ) (fun _ => 1)
  have hwidth (g) : width g ≠ 0 := by cases g with
    | inl k => exact hpos k
    | inr v => exact one_ne_zero
  obtain ⟨E,_,_,_,t,f,_,own,offgroup⟩ := block_operators (K := K) slope width hsep hwidth
  let κ := (algebraMap L E).comp ι
  letI : Algebra K E := κ.toAlgebra
  letI : Module.Finite K E := Module.Finite.of_finite
  let s := fun g => algebraMap L E (slope g)
  let u := fun g => algebraMap L E (width g)
  let T := fun v d => linearOp (K := K) (f (S.group d v)) (s (S.group d v))
      (if S.high d v then t else 0) (u (S.group d v))
  let a := fun v d => if S.high d v then t * u (S.group d v) else 0
  let U := fun v => LinearMap.range (Blocks.graph T a v)
  let W := Blocks.Ambient K E D
  refine ⟨W,inferInstance,inferInstance,inferInstance,fun v => (U v).dualAnnihilator,
    fun d => Blocks.privateVector d (algebraMap L E θ) (1:E),
    fun d => Blocks.privateVector d (1:E) (0:E),
    fun v => dual_price _ q hq Blocks.ambient_finrank _ (Blocks.graph_finrank T a v),
    planes_independent _,?_⟩
  intro d k l r good ψ kill
  let A := Blocks.privateVector (K := K) d (algebraMap L E θ) (1:E)
  let B := Blocks.privateVector (K := K) d (1:E) (0:E)
  have hvec (k : Option K) :
      Blocks.privateVector (K := K) d (u (.inl k)) (algebraMap L E (z k)) = lineVector A B k := by
    cases k with
    | none => simp [u,width,w,z,lineVector,B]
    | some k =>
      apply Prod.ext
      · ext e
        by_cases he : e=d
        · subst e; simp [A,B,Blocks.privateVector,u,width,w,lineVector,Algebra.smul_def,κ] <;> rfl
        · simp [A,B,Blocks.privateVector,u,width,w,lineVector,Pi.single_eq_of_ne he]
      · apply Prod.ext
        · ext e
          by_cases he : e=d
          · subst e; simp [A,B,Blocks.privateVector,z,lineVector]
          · simp [A,B,Blocks.privateVector,z,lineVector,Pi.single_eq_of_ne he]
        · simp [A,B,Blocks.privateVector,lineVector]
  have inter : U l ⊓ U r ≤ Submodule.span K {lineVector A B k} := by
    obtain ⟨hl,hr,hlo,hhi,foreign⟩ := good
    rw [← hvec]
    apply Blocks.intersection T a
    · intro x c h
      have H : op κ (f (.inl k)) (s (.inl k)) t (u (.inl k)) x +
          t*u (.inl k)*κ c = s (.inl k)*x := by
        simpa [T,a,linearOp,hl,hr,hlo,hhi,op,Algebra.smul_def,κ,mul_comm] using h.symm
      obtain ⟨hc,p,hp⟩ := (own (.inl k) x c).mp H
      exact ⟨hc,p,by simpa [Algebra.smul_def,κ,mul_comm] using hp⟩
    · change T l d _ = _
      simpa [T,linearOp,hl,hlo,op,s,u,width,← map_mul] using congrArg (algebraMap L E) (hline k)
    · intro e he x hx
      have inj := (offgroup _ _ (foreign e he) (S.high e l) (S.high e r)).1
      apply inj
      change (T l e) x - (T r e) x = (T l e) 0 - (T r e) 0
      simp [hx]
  apply Submodule.mem_sup.mp
  rw [← Subspace.dualAnnihilator_inf_eq]
  apply (Submodule.mem_dualAnnihilator ψ).mpr
  have hk : Submodule.span K {lineVector A B k} ≤ LinearMap.ker ψ :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr kill)
  exact fun x hx => hk (inter hx)

/-- Even with multiple interchangeable edges in a slot, one label subgroup
per vertex serves every block and every permitted choice of backup edges. -/
theorem compatible_slots {K D V : Type u} [Field K] [Finite K] [Finite D] [Finite V]
    (q : ℕ) (hq : Nat.card K = q^2) (S : Slots K D V) :
    ∃ (A : Type u) (_ : AddCommGroup A) (_ : Finite A) (P : V → AddSubgroup A),
      (∀ v, (q * Nat.card (P v))^2 = Nat.card A) ∧
      ∀ d (l r : Option K → V), (∀ s, Eligible S d s (l s) (r s)) →
        ∀ ψ : A, ∃ s, ∃ p ∈ P (l s), ∃ y ∈ P (r s), p+y=ψ := by
  obtain ⟨W,_,_,_,P,A,B,price,_,cover⟩ := private_slots q hq S
  letI : Finite (Module.Dual K W) := Module.finite_of_finite K
  refine ⟨Module.Dual K W,inferInstance,inferInstance,fun v => (P v).toAddSubgroup,
    price,?_⟩
  intro d l r good ψ
  by_cases hz : ψ (B d) = 0
  · exact ⟨none,cover d _ _ _ (good none) ψ hz⟩
  · let k := -ψ (A d) * (ψ (B d))⁻¹
    refine ⟨some k,cover d _ _ _ (good _) ψ ?_⟩
    simp [k,lineVector,smul_eq_mul,mul_assoc,inv_mul_cancel₀ hz]

end RO0001.Matching
#print axioms RO0001.Matching.compatible_slots
#print axioms RO0001.Matching.private_slots
