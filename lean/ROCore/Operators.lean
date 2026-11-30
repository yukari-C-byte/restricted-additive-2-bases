import ROCore.Discount
import ROCore.Specialization

/-! A common specialization and the scalar projection give simultaneous
MC16.5 operators for any finite list of distinct slopes. -/
namespace RO0001.Operators
open Polynomial RO0001.Discount RO0001.Specialization

private theorem projection {K L : Type*} [Field K] [Field L] [Algebra K L] :
    ∃ h : L →ₗ[K] K, h 1 = 1 := by
  have h1 : (1 : L) ∉ (⊥ : Submodule K L) := by simp
  obtain ⟨h,hn,_⟩ := (⊥ : Submodule K L).exists_dual_map_eq_bot_of_nmem h1 inferInstance
  exact ⟨(h 1)⁻¹ • h, by simp [hn]⟩

def compositeForm {K L E : Type*} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra L E] (h : L →ₗ[K] K) (g : E →ₗ[L] L) :
    Form ((algebraMap L E).comp (algebraMap K L)) where
  add := h.toAddMonoidHom.comp g.toAddMonoidHom
  scalar x k := by
    change h (g (x * algebraMap L E (algebraMap K L k))) = h (g x) * k
    rw [mul_comm x, ← Algebra.smul_def, map_smul,smul_eq_mul,
      ← Algebra.smul_def, map_smul,smul_eq_mul,mul_comm]

/-- The inequalities and annihilation conditions are simultaneously obtained,
for all groups, over one common finite coefficient extension. The second
denominator is oriented from the modified group toward the base group. -/
theorem choose_operators {K : Type*} {L : Type u} [Field K] [Field L] [Finite L] [Algebra K L]
    {G : Type*} [Fintype G] (slope w : G → L) (distinct : Function.Injective slope)
    (hw : ∀ g, w g ≠ 0) :
    ∃ (E : Type u) (_ : Field E) (_ : Finite E) (_ : Algebra L E) (t : E)
      (f : G → Form ((algebraMap L E).comp (algebraMap K L))),
      t ≠ 0 ∧ (∀ i, f i (algebraMap L E (w i)) = 1) ∧ ∀ i j, i ≠ j →
        let d := algebraMap L E (slope i) - algebraMap L E (slope j)
        d ≠ 0 ∧ d+t ≠ 0 ∧ ∀ a b, f a (d⁻¹*(t*algebraMap L E (w b))) = 0 ∧
          f a ((d+t)⁻¹*(t*algebraMap L E (w b))) = 0 := by
  classical
  let P := {p : G × G // p.1 ≠ p.2}
  let I := P × Bool × G
  let den := fun (i : I) =>
    C (slope i.1.1.1 - slope i.1.1.2) + (if i.2.1 then X else 0)
  have hden (i : I) : (den i).eval 0 ≠ 0 := by
    have h := sub_ne_zero.mpr (distinct.ne i.1.2)
    cases hb : i.2.1 <;> simpa [den,hb] using h
  obtain ⟨E,_,_,_,t,g,ht,hg⟩ := normalized_forms w
    (fun (_ : G) (i : I) => w i.2.2) (fun _ => den) hw (fun _ => hden)
  obtain ⟨h,h1⟩ := projection (K := K) (L := L)
  refine ⟨E,inferInstance,inferInstance,inferInstance,t,
    fun i => compositeForm h (g i),ht,?_,?_⟩
  · intro i
    change h (g i (algebraMap L E (w i))) = 1
    rw [(hg i).1,h1]
  · intro i j hij
    dsimp only
    let p : P := ⟨(i,j),hij⟩
    let d := algebraMap L E (slope i) - algebraMap L E (slope j)
    have eval0 (b : G) : (den (p,false,b)).aeval t = d := by simp [den,p,d]
    have eval1 (b : G) : (den (p,true,b)).aeval t = d+t := by simp [den,p,d]
    refine ⟨by simpa only [eval0] using ((hg i).2 (p,false,i)).1,by simpa only [eval1] using ((hg i).2 (p,true,i)).1,?_⟩
    intro a b
    have h0 := ((hg a).2 (p,false,b)).2
    have h₁ := ((hg a).2 (p,true,b)).2
    rw [eval0] at h0
    rw [eval1] at h₁
    constructor
    · change h (g a (d⁻¹*(t*algebraMap L E (w b)))) = 0
      rw [mul_comm d⁻¹,← div_eq_mul_inv,h0,map_zero]
    · change h (g a ((d+t)⁻¹*(t*algebraMap L E (w b)))) = 0
      rw [mul_comm (d+t)⁻¹,← div_eq_mul_inv,h₁,map_zero]

private theorem op_zero {K E : Type*} [Field K] [Field E] {ι : K →+* E}
    (f : Form ι) (s t w : E) : op ι f s t w 0 = 0 := by
  change s*0 + t*(0 - w*ι (f.add 0)) = 0
  simp

/-- The ordinary and modified modes of distinct groups have bijective
operator difference. This includes the mixed case in either orientation. -/
theorem mode_comparison {K E G : Type*} [Field K] [Field E] (ι : K →+* E)
    (f : G → Form ι) (s w : G → E) (t : E)
    (cert : ∀ i j, i ≠ j →
      let d := s i - s j
      d ≠ 0 ∧ d+t ≠ 0 ∧ ∀ a b, f a (d⁻¹*(t*w b)) = 0 ∧
        f a ((d+t)⁻¹*(t*w b)) = 0)
    (i j : G) (ne : i ≠ j) (u v : Bool) :
    Function.Bijective (fun x => op ι (f i) (s i) (if u then t else 0) (w i) x -
      op ι (f j) (s j) (if v then t else 0) (w j) x) := by
  have zero (b : G) : f b 0 = 0 := (f b).add.map_zero
  have mixed (a b : G) (hne : a ≠ b) :
      Function.Bijective (fun x => op ι (f a) (s a) t (w a) x - op ι (f b) (s b) 0 (w b) x) := by
    apply different_groups
    · simpa using (cert a b hne).2.1
    · simpa using ((cert a b hne).2.2 a a).2
    · simp [zero]
    · simpa using ((cert a b hne).2.2 b a).2
    · simp [zero]
  cases u <;> cases v
  · apply different_groups <;> simp [zero,(cert i j ne).1]
  · have h := mixed j i ne.symm
    change Function.Bijective (fun x => op ι (f i) (s i) 0 (w i) x - op ι (f j) (s j) t (w j) x)
    convert (Equiv.neg E).bijective.comp h using 1
    ext x
    simp
  · exact mixed i j ne
  · apply different_groups
    · simpa using (cert i j ne).1
    · simpa using ((cert i j ne).2.2 i i).1
    · simpa using ((cert i j ne).2.2 i j).1
    · simpa using ((cert i j ne).2.2 j i).1
    · simpa using ((cert i j ne).2.2 j j).1

/-- All graph-comparison certificates for the block construction follow
simultaneously from the distinct slopes. The same f is used in both
comparisons, allowing arbitrary vertex reuse across the eventual blocks. -/
theorem block_operators {K : Type*} {L : Type u} [Field K] [Field L] [Finite L] [Algebra K L]
    {G : Type*} [Fintype G] (slope w : G → L) (distinct : Function.Injective slope)
    (hw : ∀ g, w g ≠ 0) :
    ∃ (E : Type u) (_ : Field E) (_ : Finite E) (_ : Algebra L E) (t : E)
      (f : G → Form ((algebraMap L E).comp (algebraMap K L))),
      let ι := (algebraMap L E).comp (algebraMap K L)
      let s := fun i => algebraMap L E (slope i)
      let v := fun i => algebraMap L E (w i)
      t ≠ 0 ∧
      (∀ i x c, op ι (f i) (s i) t (v i) x + t*v i*ι c = s i*x ↔
          c = 0 ∧ ∃ k : K, x = v i * ι k) ∧
      ∀ i j, i ≠ j → ∀ u v' : Bool, Function.Bijective
        (fun x => op ι (f i) (s i) (if u then t else 0) (v i) x -
          op ι (f j) (s j) (if v' then t else 0) (v j) x) := by
  obtain ⟨E,_,_,_,t,f,ht,hw,cert⟩ := choose_operators (K := K) slope w distinct hw
  exact ⟨E,inferInstance,inferInstance,inferInstance,t,f,ht,
    fun i _ c => own_block _ ht _ (hw i) c,
    fun i j ne u v => mode_comparison _ f _ _ t cert i j ne u v⟩
end RO0001.Operators
#print axioms RO0001.Operators.choose_operators
#print axioms RO0001.Operators.block_operators
