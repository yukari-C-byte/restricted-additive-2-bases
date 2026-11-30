import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Tactic.Ring.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Clearing all N12 denominators using one common parameter. A row
(w,d) denotes X*w/d(X). All denominator constant terms are nonzero. -/
namespace RO0001.Specialization
open Polynomial

variable {K E : Type*} [Field K] [Field E]

abbrev Row (K : Type*) [Field K] := K × Polynomial K

noncomputable def denominator : List (Row K) → Polynomial K
  | [] => 1
  | (_,d) :: l => d * denominator l

noncomputable def numerator : List (Row K) → Polynomial K
  | [] => 0
  | (w,d) :: l => X * C w * denominator l + d * numerator l

noncomputable def obstruction (target : K) (l : List (Row K)) : Polynomial K :=
  C target * denominator l - numerator l

noncomputable def value (φ : K →+* E) (t : E) : List (Row K) → E
  | [] => 0
  | (w,d) :: l => t * φ w / d.eval₂ φ t + value φ t l

theorem denominator_at_zero (l : List (Row K)) (hl : ∀ r ∈ l, r.2.eval 0 ≠ 0) :
    (denominator l).eval 0 ≠ 0 := by
  induction l with
  | nil => simp [denominator]
  | cons r l ih =>
    rcases r with ⟨w,d⟩
    exact (by
      simpa [denominator,eval_mul] using mul_ne_zero
        (hl (w,d) List.mem_cons_self) (ih (fun e he => hl e (List.mem_cons_of_mem _ he))))

theorem numerator_at_zero (l : List (Row K)) : (numerator l).eval 0 = 0 := by
  induction l with
  | nil => simp [numerator]
  | cons r l ih => rcases r with ⟨w,d⟩; simp [numerator,eval_add,eval_mul,ih]

theorem obstruction_at_zero (target : K) (h : target ≠ 0) (l : List (Row K))
    (hl : ∀ r ∈ l, r.2.eval 0 ≠ 0) : (obstruction target l).eval 0 ≠ 0 := by
  simpa [obstruction,eval_mul,numerator_at_zero] using
    mul_ne_zero h (denominator_at_zero l hl)

theorem numerator_specializes (φ : K →+* E) (t : E) (l : List (Row K))
    (hl : ∀ r ∈ l, r.2.eval₂ φ t ≠ 0) :
    (numerator l).eval₂ φ t = (denominator l).eval₂ φ t * value φ t l := by
  induction l with
  | nil => simp [numerator,denominator,value]
  | cons r l ih =>
    rcases r with ⟨w,d⟩
    have hd := hl (w,d) List.mem_cons_self
    change d.eval₂ φ t ≠ 0 at hd
    simp only [numerator,denominator,value,eval₂_mul,eval₂_add,eval₂_X,eval₂_C,
      ih (fun e he => hl e (List.mem_cons_of_mem _ he)),mul_add]
    rw [div_eq_mul_inv]
    calc
      _ = (denominator l).eval₂ φ t * (t * φ w) +
          (d.eval₂ φ t * (denominator l).eval₂ φ t) * value φ t l := by ring1
      _ = _ := by
        conv_lhs => lhs; rw [← one_mul (t * φ w), ← mul_inv_cancel₀ hd]
        ring1

theorem value_ne_of_obstruction (φ : K →+* E) (target : K) (t : E) (l : List (Row K))
    (hl : ∀ r ∈ l, r.2.eval₂ φ t ≠ 0)
    (avoid : (obstruction target l).eval₂ φ t ≠ 0) :
    value φ t l ≠ φ target := by
  intro h
  apply avoid
  simp [obstruction,eval₂_sub,eval₂_mul,numerator_specializes φ t l hl,h,mul_comm]

/-- A simultaneous avoidance certificate for any finite collection of
nonzero tests. The factor X also forces the chosen parameter to be nonzero. -/
noncomputable def certificate (ps : List (Polynomial K)) : Polynomial K := X * ps.prod

theorem certificate_ne_zero (ps : List (Polynomial K))
    (h : ∀ p ∈ ps, p.eval 0 ≠ 0) : certificate ps ≠ 0 := by
  apply mul_ne_zero X_ne_zero
  induction ps with
  | nil => simp
  | cons p ps ih =>
    apply mul_ne_zero _ (ih (fun r hr => h r (List.mem_cons_of_mem p hr)))
    intro he
    exact h p List.mem_cons_self (by simp [he])

theorem certificate_sound (φ : K →+* E) (t : E) (ps : List (Polynomial K))
    (hc : (certificate ps).eval₂ φ t ≠ 0) :
    t ≠ 0 ∧ ∀ p ∈ ps, p.eval₂ φ t ≠ 0 := by
  simp only [certificate,eval₂_mul,eval₂_X,mul_ne_zero_iff] at hc
  refine ⟨hc.1,?_⟩
  have hp := hc.2
  clear hc
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.prod_cons,eval₂_mul,mul_ne_zero_iff] at hp
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hp.1
    · exact ih hp.2 r hr

/-- A finite field extension and one nonzero parameter simultaneously avoid
a finite family of tests. Adjoin a root of an irreducible factor of
1+X*certificate. No search through field elements or coefficient bounds. -/
theorem finite_parameter {K : Type u} [Field K] [Finite K]
    (ps : List (Polynomial K)) (h : ∀ p ∈ ps, p.eval 0 ≠ 0) :
    ∃ (E : Type u) (_ : Field E) (_ : Finite E) (φ : K →+* E) (t : E),
      t ≠ 0 ∧ ∀ p ∈ ps, p.eval₂ φ t ≠ 0 := by
  classical
  let P := certificate ps
  let Q := X * P + C 1
  have hd : 0 < Q.natDegree := by
    dsimp only [Q]; rw [natDegree_add_C, natDegree_X_mul (certificate_ne_zero ps h)]; omega
  obtain ⟨q,hq,hdiv⟩ := Q.exists_irreducible_of_natDegree_pos hd
  letI : Fact (Irreducible q) := ⟨hq⟩
  let E := AdjoinRoot q
  letI : Finite E := Finite.of_equiv (Fin q.natDegree → K)
    (AdjoinRoot.powerBasisAux hq.ne_zero).equivFun.toEquiv.symm
  refine ⟨E,inferInstance,inferInstance,AdjoinRoot.of q,AdjoinRoot.root q,?_⟩
  apply certificate_sound
  intro hz
  have hmk : AdjoinRoot.mk q P = 0 := by
    rw [← AdjoinRoot.aeval_eq, aeval_def, AdjoinRoot.algebraMap_eq]
    exact hz
  have hQ := (AdjoinRoot.mk_eq_zero (f := q)).mpr hdiv
  simp [Q,hmk] at hQ

/-- The whole finite array of rational sums can use a single parameter
and a single extension. Index types may include all coefficient functions
on each finite list of required vectors. -/
theorem simultaneous_separation {K : Type u} [Field K] [Finite K]
    {B : Type*} [Fintype B] (w : B → K) (rows : B → List (Row K))
    (hw : ∀ b, w b ≠ 0) (hd : ∀ b r, r ∈ rows b → r.2.eval 0 ≠ 0) :
    ∃ (E : Type u) (_ : Field E) (_ : Finite E) (φ : K →+* E) (t : E),
      t ≠ 0 ∧ ∀ b, (∀ r ∈ rows b, r.2.eval₂ φ t ≠ 0) ∧
        value φ t (rows b) ≠ φ (w b) := by
  classical
  let tests := fun b => obstruction (w b) (rows b) :: (rows b).map Prod.snd
  let ps := (Finset.univ : Finset B).toList.flatMap tests
  have hps (p : Polynomial K) : p ∈ ps ↔ ∃ b, p ∈ tests b := by
    simp [ps]
  have ht : ∀ p ∈ ps, p.eval 0 ≠ 0 := by
    intro p hp
    obtain ⟨b,hb⟩ := (hps p).mp hp
    rcases List.mem_cons.mp hb with rfl | hb
    · exact obstruction_at_zero _ (hw b) _ (hd b)
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
      exact hd b r hr
  obtain ⟨E,_,_,φ,t,ht₀,he⟩ := finite_parameter ps ht
  refine ⟨E,inferInstance,inferInstance,φ,t,ht₀,fun b => ?_⟩
  have hh : ∀ r ∈ rows b, r.2.eval₂ φ t ≠ 0 := by
    intro r hr
    exact he _ ((hps _).mpr ⟨b,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r,hr,rfl⟩)⟩)
  exact ⟨hh,value_ne_of_obstruction _ _ _ _ hh
    (he _ ((hps _).mpr ⟨b,List.mem_cons_self⟩))⟩
private theorem value_map {I : Type*} (l : List I) (φ : K →+* E) (t : E)
    (v : I → K) (d : I → Polynomial K) :
    value φ t (l.map (fun i => (v i,d i))) =
      (l.map (fun i => t * φ (v i) / (d i).eval₂ φ t)).sum := by
  induction l with
  | nil => simp [value]
  | cons a l ih => simp [value,ih]

/-- A finite extension, a single parameter and all the normalized forms.
This is stronger than individual non-membership, since the normalization
works over the entire coefficient field containing the slopes. -/
theorem normalized_forms {K : Type u} [Field K] [Finite K]
    {B I : Type*} [Fintype B] [Fintype I]
    (w : B → K) (v : B → I → K) (d : B → I → Polynomial K)
    (hw : ∀ b, w b ≠ 0) (hd : ∀ b i, (d b i).eval 0 ≠ 0) :
    ∃ (E : Type u) (_ : Field E) (_ : Finite E) (_ : Algebra K E)
      (t : E) (f : B → E →ₗ[K] K), t ≠ 0 ∧ ∀ b,
        f b (algebraMap K E (w b)) = 1 ∧ ∀ i,
          (d b i).aeval t ≠ 0 ∧ f b (t * algebraMap K E (v b i) / (d b i).aeval t) = 0 := by
  classical
  letI := Fintype.ofFinite K
  let rows := fun (a : B × (I → K)) =>
    (Finset.univ : Finset I).toList.map (fun i => (a.2 i * v a.1 i,d a.1 i))
  have den (a : B × (I → K)) (r : Row K) (hr : r ∈ rows a) : r.2.eval 0 ≠ 0 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact hd a.1 i
  obtain ⟨E,_,_,φ,t,ht,sep⟩ := simultaneous_separation
    (fun (a : B × (I → K)) => w a.1) rows (fun a => hw a.1) den
  letI := φ.toAlgebra
  let z := fun b i => t * φ (v b i) / (d b i).eval₂ φ t
  let W := fun b => Submodule.span K (Set.range (z b))
  have outside (b : B) : φ (w b) ∉ W b := by
    intro hin
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hin
    apply (sep (b,c)).2
    dsimp [rows]
    rw [value_map, Finset.sum_map_toList]
    convert hc using 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_mul,Algebra.smul_def,RingHom.algebraMap_toAlgebra,z,div_eq_mul_inv]
    ring1
  have get (b : B) : ∃ f : E →ₗ[K] K, f (φ (w b)) = 1 ∧ ∀ i, f (z b i) = 0 := by
    obtain ⟨g,hg,hmap⟩ := (W b).exists_dual_map_eq_bot_of_nmem (outside b) inferInstance
    refine ⟨(g (φ (w b)))⁻¹ • g,by simp [hg],fun i => ?_⟩
    have hi : g (z b i) ∈ (W b).map g :=
      ⟨z b i,Submodule.subset_span ⟨i,rfl⟩,rfl⟩
    rw [hmap] at hi
    change g (z b i) = 0 at hi
    simp [hi]
  choose f hf hg using get
  refine ⟨E,inferInstance,inferInstance,inferInstance,t,f,ht,fun b => ⟨hf b,fun i => ⟨?_,hg b i⟩⟩⟩
  apply (sep (b,0)).1 (0 * v b i,d b i)
  apply List.mem_map.mpr
  exact ⟨i,by simp,rfl⟩
end RO0001.Specialization

#print axioms RO0001.Specialization.obstruction_at_zero
#print axioms RO0001.Specialization.value_ne_of_obstruction
#print axioms RO0001.Specialization.certificate_ne_zero
#print axioms RO0001.Specialization.certificate_sound
#print axioms RO0001.Specialization.finite_parameter
#print axioms RO0001.Specialization.simultaneous_separation
#print axioms RO0001.Specialization.normalized_forms
