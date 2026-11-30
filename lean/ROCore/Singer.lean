import Mathlib.Tactic.Ring
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.AdjoinRoot

/-! Uniqueness of the projective differences in the Singer construction. -/
namespace ROCore.Singer

open Polynomial
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The q+1 projective points of the span of 1 and θ have normalized
representatives 1 and θ−a. -/
noncomputable def form : Option K → K[X]
  | none => 1
  | some a => X - C a

private theorem monic_form (a : Option K) : (form a).Monic := by
  cases a with
  | none => exact monic_one
  | some a => exact monic_X_sub_C _

private theorem deg_form (a : Option K) : (form a).natDegree ≤ 1 := by
  cases a <;> simp [form,natDegree_X_sub_C]

private theorem eval_form_zero (x : K) (c : Option K) :
    (form c).eval x = 0 ↔ some x = c := by
  cases c <;> simp [form,sub_eq_zero]

private theorem form_inj : Function.Injective (form (K := K)) := by
  intro a b h
  cases a with
  | some a => exact (eval_form_zero a b).mp (by rw [← h]; simp [form])
  | none =>
    cases b with
    | none => rfl
    | some b =>
      have := congrArg natDegree h
      simp [form,natDegree_X_sub_C] at this

private theorem first_factor (a b c d : Option K) (h : form a*form b = form c*form d) :
    a = c ∨ a = d := by
  cases a with
  | some a =>
    have hh := congrArg (eval a) h
    have hz : (form c).eval a * (form d).eval a = 0 := by simpa [form] using hh.symm
    exact (mul_eq_zero.mp hz).imp (eval_form_zero a c).mp (eval_form_zero a d).mp
  | none =>
    cases c with
    | none => exact Or.inl rfl
    | some c =>
      cases d with
      | none => exact Or.inr rfl
      | some d =>
        have hh := congrArg natDegree h
        have hd := deg_form b
        simp only [form,one_mul,natDegree_mul (monic_X_sub_C c).ne_zero
          (monic_X_sub_C d).ne_zero,natDegree_X_sub_C] at hh
        change (form b).natDegree = 1+1 at hh; omega

private theorem deg_product (a b : Option K) : (form a * form b).natDegree ≤ 2 :=
  natDegree_mul_le.trans (Nat.add_le_add (deg_form a) (deg_form b))

/-- Distinct projective endpoints cannot give the same proportional ratio
twice. Cross multiplication is done in the extension; θ's degree forces a
polynomial identity, then monicity removes the scalar. -/
theorem ratio_unique (θ : L) (hθ : 3 ≤ (minpoly K θ).natDegree) {a b c d : Option K}
    (hab : a ≠ b) (scale : K)
    (he : (aeval θ) (form a) * (aeval θ) (form d) =
      algebraMap K L scale * ((aeval θ) (form c) * (aeval θ) (form b))) :
    a = c ∧ b = d := by
  let P := form a * form d
  let Q := form c * form b
  have hx : aeval θ (P - C scale * Q) = 0 := by simp [P,Q,he]
  have id : P = C scale * Q := by
    by_contra hn
    have hm := natDegree_le_of_dvd (minpoly.dvd K θ hx) (sub_ne_zero.mpr hn)
    have hd : (P - C scale * Q).natDegree ≤ 2 :=
      (natDegree_sub_le _ _).trans (max_le (deg_product a d) ((natDegree_C_mul_le _ _).trans (deg_product c b)))
    omega
  have hP := (monic_form a).mul (monic_form d)
  have hQ := (monic_form c).mul (monic_form b)
  have hscale : scale = 1 := by
    have := congrArg leadingCoeff id
    simpa [P,Q,leadingCoeff_mul,hP.leadingCoeff,hQ.leadingCoeff,(monic_form _).leadingCoeff] using this.symm
  have eq : form a * form d = form c * form b := by simpa [P,Q,hscale] using id
  obtain hac | hfalse := first_factor _ _ _ _ eq
  · subst c
    exact ⟨rfl,(form_inj (mul_left_cancel₀ (monic_form a).ne_zero eq)).symm⟩
  · exact (hab hfalse).elim

#print axioms ratio_unique


section Cubic

/-- The two inputs 0 and 1 already have the same image under x ↦ x³−x.
Over a finite field a missing value supplies an irreducible monic cubic. -/
theorem exists_cubic (K : Type*) [Field K] [Finite K] :
    ∃ f : K[X], f.Monic ∧ f.natDegree = 3 ∧ Irreducible f := by
  let g : K → K := fun x => x^3-x
  have hn : ¬Function.Surjective g := by
    intro h
    exact zero_ne_one ((Finite.injective_iff_surjective.mpr h) (show g 0 = g 1 by simp [g]))
  obtain ⟨c,hc⟩ := Classical.not_forall.mp hn
  let P : K[X] := X^3 - X
  have hX : (X : K[X]).natDegree < (X^3 : K[X]).natDegree := by simp
  have hd : P.natDegree = 3 := by simp [P,natDegree_sub_eq_left_of_natDegree_lt hX]
  have hC : (C c).natDegree < P.natDegree := by simp [hd]
  have hm : P.Monic := (monic_X_pow 3).sub_of_left (degree_lt_degree hX)
  refine ⟨P-C c, hm.sub_of_left (degree_lt_degree hC), (natDegree_sub_eq_left_of_natDegree_lt hC).trans hd, ?_⟩
  apply irreducible_of_degree_le_three_of_not_isRoot
  · simp [natDegree_sub_eq_left_of_natDegree_lt hC,hd]
  · intro x hx
    apply hc
    refine ⟨x, ?_⟩
    simpa [g,P,IsRoot,sub_eq_zero] using hx

end Cubic

variable (K L) in
def scalarUnits : Kˣ →* Lˣ := Units.map (algebraMap K L).toMonoidHom

abbrev Projective (K L : Type*) [Field K] [Field L] [Algebra K L] :=
  Lˣ ⧸ (scalarUnits K L).range

private theorem form_value_ne (θ : L) (hθ : 3 ≤ (minpoly K θ).natDegree) (a : Option K) :
    aeval θ (form a) ≠ 0 := by
  intro h
  have := natDegree_le_of_dvd (minpoly.dvd K θ h) (monic_form a).ne_zero
  have := deg_form a
  omega

noncomputable def unitPoint (θ : L) (hθ : 3 ≤ (minpoly K θ).natDegree) (a : Option K) : Lˣ :=
  Units.mk0 _ (form_value_ne θ hθ a)

noncomputable def point (θ : L) (hθ : 3 ≤ (minpoly K θ).natDegree) (a : Option K) : Projective K L :=
  (unitPoint θ hθ a : Projective K L)

theorem projective_ratio_unique (θ : L) (hθ : 3 ≤ (minpoly K θ).natDegree) {a b c d : Option K}
    (hab : a ≠ b) (hr : point θ hθ a / point θ hθ b = point θ hθ c / point θ hθ d) :
    a = c ∧ b = d := by
  have eq : (↑(unitPoint θ hθ a * unitPoint θ hθ d) : Projective K L) =
      ↑(unitPoint θ hθ c * unitPoint θ hθ b) := by
    simpa only [QuotientGroup.mk_mul] using ((div_eq_div_iff_mul_eq_mul (a := point θ hθ a) (b := point θ hθ b) (c := point θ hθ c) (d := point θ hθ d)).mp hr)
  obtain ⟨z,hz⟩ := QuotientGroup.eq_iff_div_mem.mp eq
  have hz' := congrArg Units.val (eq_div_iff_mul_eq'.mp hz)
  exact ratio_unique θ hθ hab z hz'.symm

theorem point_injective (θ : L) (hθ : 3 ≤ (minpoly K θ).natDegree) :
    Function.Injective (point θ hθ) := by
  intro a b he
  by_contra hn
  exact hn (projective_ratio_unique θ hθ (c := b) (d := b) hn (by rw [he])).1

#print axioms exists_cubic
#print axioms projective_ratio_unique
#print axioms point_injective


/-- Count the scalar orbits in the unit group of a cubic extension. -/
theorem projective_card [Finite K] [Finite L] (hL : Nat.card L = (Nat.card K)^3) :
    Nat.card (Projective K L) = (Nat.card K)^2 + Nat.card K + 1 := by
  classical
  have hinj : Function.Injective (scalarUnits K L) := by
    intro x y h
    exact Units.ext ((algebraMap K L).injective (congrArg Units.val h))
  have hr : Nat.card (scalarUnits K L).range = Nat.card Kˣ :=
    (Nat.card_congr (Equiv.ofInjective _ hinj)).symm
  have hq := Subgroup.card_eq_card_quotient_mul_card_subgroup (scalarUnits K L).range
  rw [hr] at hq
  have hsmall := Nat.card_eq_card_units_add_one (α := K)
  have hlarge := Nat.card_eq_card_units_add_one (α := L)
  have he : Nat.card (Projective K L) * Nat.card Kˣ + 1 = (Nat.card Kˣ + 1)^3 := by
    rw [← hsmall, ← hL,hlarge,hq]
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := Kˣ))
  rw [hsmall]
  have hp : ((Nat.card Kˣ + 1)^2 + (Nat.card Kˣ + 1) + 1)*Nat.card Kˣ+1 = (Nat.card Kˣ + 1)^3 := by ring
  omega

section ExactPacking
open Finset
/-- A Sidon packing with the right order and support size covers all
nonzero differences. The diagonal is excluded throughout the cardinal
comparison. -/
theorem difference_set_of_packing {I G : Type*} [Fintype I] [Fintype G] [AddGroup G]
    (f : I → G) (hf : Function.Injective f)
    (hs : ∀ {a b c d}, a ≠ b → f a - f b = f c - f d → a = c ∧ b = d)
    (hc : Fintype.card G - 1 = Fintype.card I * Fintype.card I - Fintype.card I) :
    ∃ D : Finset G, D.card = Fintype.card I ∧ ∀ z : G, z ≠ 0 →
      ∃! p : G × G, p.1 ∈ D ∧ p.2 ∈ D ∧ p.1-p.2=z := by
  classical
  let D := univ.image f
  refine ⟨D, (card_image_of_injective univ hf).trans card_univ, ?_⟩
  let pairs := (univ : Finset I).offDiag
  let delta := fun p : I × I => f p.1 - f p.2
  have hi : Set.InjOn delta pairs := by
    intro a ha b _ he
    obtain ⟨hp,hq⟩ := hs (mem_offDiag.mp ha).2.2 he
    exact Prod.ext hp hq
  have hsub : pairs.image delta ⊆ univ.erase (0 : G) := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    exact fun he => (mem_offDiag.mp hp).2.2 (hf (sub_eq_zero.mp he))
  have himage : pairs.image delta = univ.erase (0 : G) := by
    apply eq_of_subset_of_card_le hsub
    rw [card_image_iff.mpr hi,card_erase_of_mem (mem_univ _),card_univ,hc]
    simp [pairs,offDiag_card]
  intro z hz
  obtain ⟨p,hp,hpz⟩ := mem_image.mp (himage.symm ▸ mem_erase.mpr ⟨hz, mem_univ z⟩)
  refine ⟨(f p.1,f p.2), ⟨mem_image_of_mem _ (mem_univ _),mem_image_of_mem _ (mem_univ _),hpz⟩, ?_⟩
  rintro ⟨u,v⟩ ⟨hu,hv,hz'⟩
  obtain ⟨a,_,rfl⟩ := mem_image.mp hu
  obtain ⟨b,_,rfl⟩ := mem_image.mp hv
  obtain ⟨h1,h2⟩ := hs (mem_offDiag.mp hp).2.2 (hpz.trans hz'.symm)
  exact Prod.ext (congrArg f h1.symm) (congrArg f h2.symm)

end ExactPacking

#print axioms difference_set_of_packing
#print axioms projective_card

/-- A cyclic difference set in the exact modulus required by theorem U. -/
def HasSingerSet (q n : ℕ) : Prop :=
  ∃ D : Finset (ZMod n), D.card = q+1 ∧ ∀ z : ZMod n, z ≠ 0 →
    ∃! p : ZMod n × ZMod n, p.1 ∈ D ∧ p.2 ∈ D ∧ p.1-p.2=z

theorem singer_of_field (K : Type*) [Field K] [Fintype K] :
    HasSingerSet (Fintype.card K) ((Fintype.card K)^2 + Fintype.card K + 1) := by
  classical
  obtain ⟨f,hm,hd,hi⟩ := exists_cubic K
  letI : Fact (Irreducible f) := ⟨hi⟩
  let L := AdjoinRoot f
  let θ : L := AdjoinRoot.root f
  let pb := AdjoinRoot.powerBasis hm.ne_zero
  haveI : Finite L := Finite.of_injective _ pb.basis.equivFun.injective
  letI : Fintype L := Fintype.ofFinite L
  have hdim : Module.finrank K L = 3 := pb.finrank.trans hd
  have hL : Nat.card L = (Nat.card K)^3 := by
    simpa only [Nat.card_eq_fintype_card,hdim] using (Module.card_eq_pow_finrank (K := K) (V := L))
  have hθ : 3 ≤ (minpoly K θ).natDegree := by
    change 3 ≤ (minpoly K (AdjoinRoot.root f)).natDegree
    simp [AdjoinRoot.minpoly_root hm.ne_zero,hm.leadingCoeff,hd]
  let G := Projective K L
  have hG : Nat.card G = (Fintype.card K)^2 + Fintype.card K + 1 := by
    simpa only [Nat.card_eq_fintype_card (α := K)] using projective_card hL
  haveI : NeZero (Nat.card G) := ⟨by omega⟩
  have hcyc : IsCyclic G := isCyclic_of_surjective (QuotientGroup.mk' (scalarUnits K L).range)
    QuotientGroup.mk_surjective
  let e := (zmodCyclicMulEquiv hcyc).symm
  let label := fun a : Option K => (e (point θ hθ a)).toAdd
  have hlabel : Function.Injective label := by
    intro a b h
    exact point_injective θ hθ (e.injective h)
  have hrat {a b c d : Option K} (hn : a ≠ b)
      (h : label a - label b = label c - label d) : a=c ∧ b=d := by
    apply projective_ratio_unique θ hθ hn
    apply e.injective
    rw [_root_.map_div,_root_.map_div]
    exact h
  have hcount : Fintype.card (ZMod (Nat.card G)) - 1 =
      Fintype.card (Option K) * Fintype.card (Option K) - Fintype.card (Option K) := by
    rw [ZMod.card,hG,Fintype.card_option]
    simp [Nat.add_mul,Nat.mul_add,pow_two]
  have h := difference_set_of_packing label hlabel hrat hcount
  have result : HasSingerSet (Fintype.card K) (Nat.card G) := by
    simpa only [HasSingerSet,Fintype.card_option] using h
  rwa [hG] at result

theorem singer_prime_power (p r : ℕ) [Fact p.Prime] (hr : r ≠ 0) :
    HasSingerSet (p^r) ((p^r)^2 + p^r + 1) := by
  let K := GaloisField p r
  letI : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K = p^r := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p r hr
  simpa only [hc] using singer_of_field K

#print axioms singer_of_field
#print axioms singer_prime_power

end ROCore.Singer
