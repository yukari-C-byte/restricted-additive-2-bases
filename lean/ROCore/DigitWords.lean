import ROCore.Recovery
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
namespace ROCore.DigitWords
open Finset RO0001.Recovery

def word {a b : ℕ} (L R : Fin a → Set ℤ) (v : Fin a → Fin b) : List Digit :=
  List.ofFn fun i => ⟨b,(v i).val,L i,R i⟩

private theorem place_value {a b : ℕ} (L R : Fin a → Set ℤ) (v : Fin a → Fin b) :
    targetValue (word L R v) = (finFunctionFinEquiv v).val ∧
    period (word L R v) = (b:ℤ)^a := by
  induction a with
  | zero => simp [word,targetValue,period,finFunctionFinEquiv_apply]
  | succ a ih =>
    obtain ⟨ht,hp⟩ := ih (L ∘ Fin.succ) (R ∘ Fin.succ) (v ∘ Fin.succ)
    simp only [word,List.ofFn_succ,targetValue,period]
    simp only [word,Function.comp_apply] at ht hp
    rw [ht,hp]
    constructor
    · simp only [finFunctionFinEquiv_apply, Fin.sum_univ_succ, Fin.val_zero, pow_zero,
        mul_one, Fin.val_succ, Nat.cast_add]
      simp only [finFunctionFinEquiv_apply, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow,
        Function.comp_apply, pow_succ, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    · ring

/-- Only the distinguished positions of this color pair need a positive
density of reset digits. All positions must permit both incoming carries. -/
theorem few_unsynchronized {a b : ℕ} (L R : Fin a → Set ℤ)
    (lb : ∀ i x, x ∈ L i → 0 ≤ x ∧ x < b) (rb : ∀ i y, y ∈ R i → 0 ≤ y ∧ y < b)
    (cover : ∀ i (t : ℤ), ∃ x ∈ L i, ∃ y ∈ R i, (x+y)%b=t%b)
    (S : Finset (Fin a)) (good : Fin a → Finset (Fin b))
    (size : ∀ i ∈ S, b ≤ 32*(good i).card)
    (reset : ∀ i ∈ S, ∀ u ∈ good i, ∃ o, ∀ c, Step ⟨b,↑(u:Fin b).val,L i,R i⟩ c o) :
    ∃ bad : Finset (Fin (b^a)), 32^S.card*bad.card ≤ 31^S.card*b^a ∧
      ∀ t ∉ bad, let ds := word L R (finFunctionFinEquiv.symm t)
        ∃ out, ∀ c, ∃ x ∈ digits Digit.left ds, ∃ y ∈ digits Digit.right ds,
          x+y+bit c = (t.val:ℤ)+(b:ℤ)^a*bit out := by
  classical
  let D := fun i => if i ∈ S then (good i)ᶜ else univ
  let E := Fintype.piFinset D
  let bad := E.map finFunctionFinEquiv.toEmbedding
  have factor (n : ℕ) : (∏ i : Fin a, if i ∈ S then n else 1) = n^S.card := by
    rw [Finset.prod_ite]; simp
  have row (i : Fin a) : (if i∈S then 32 else 1)*(D i).card ≤
      (if i∈S then 31 else 1)*b := by
    by_cases h : i∈S
    · simp only [D,h,if_true,card_compl,Fintype.card_fin]
      have hs := size i h
      have hc := (good i).card_le_univ
      simp at hc
      omega
    · simp [D,h]
  refine ⟨bad,?_,?_⟩
  · have hh := Finset.prod_le_prod' (s := univ) (fun i _ => row i)
    rw [prod_mul_distrib, prod_mul_distrib, factor, factor] at hh
    simpa only [bad,card_map,E,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin] using hh
  · intro t hbad
    let v := finFunctionFinEquiv.symm t
    have exc : v ∉ E := fun hv => hbad (mem_map.mpr ⟨v,hv,finFunctionFinEquiv.apply_symm_apply t⟩)
    have hit : ∃ i ∈ S, v i ∈ good i := by
      by_contra! hn
      apply exc
      apply Fintype.mem_piFinset.mpr
      intro i
      by_cases hi : i∈S <;> simp [D,hi,hn]
    obtain ⟨i,hi,ui⟩ := hit
    obtain ⟨o,ho⟩ := reset i hi (v i) ui
    obtain ⟨out, hout⟩ := synchronizing_digit (word L R v) (by
      intro e he c
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp he
      exact step_of_modular_cover _ ⟨Int.natCast_nonneg _, by change ((v j).val:ℤ) < (b:ℤ); exact_mod_cast (v j).isLt⟩
        (lb j) (rb j) (cover j) c)
      ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,o,ho⟩
    obtain ⟨ht,hp⟩ := place_value L R v
    refine ⟨out,fun c => ?_⟩
    simpa only [Realizes,ht,hp,v, Equiv.apply_symm_apply] using hout c

theorem enough_positions {ε : ℝ} (hε : 0 < ε) : ∃ s : ℕ, (31/32 : ℝ)^s < ε :=
  exists_pow_lt_of_lt_one hε (by norm_num)

#print axioms few_unsynchronized
#print axioms enough_positions
end ROCore.DigitWords
