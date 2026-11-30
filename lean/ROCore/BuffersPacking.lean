import ROCore.DigitWords
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace ROCore.Buffers
open Finset RO0001.Recovery

/-- All integer values of words whose letters come from the indicated rows.
Digit zero is least significant. -/
def pack (b : ℕ) : {a : ℕ} → (Fin a → Finset ℤ) → Finset ℤ
  | 0, _ => {0}
  | a+1, L => ((L 0) ×ˢ pack b (L ∘ Fin.succ)).image (fun t => t.1 + b*t.2)

theorem pack_card {b a C : ℕ} (L : Fin a → Finset ℤ) (hc : ∀ i, (L i).card ≤ C) :
    (pack b L).card ≤ C^a := by
  induction a with
  | zero => simp [pack]
  | succ a ih =>
    apply card_image_le.trans
    rw [card_product,pow_succ']
    exact Nat.mul_le_mul (hc _) (ih (L ∘ Fin.succ) (fun i => hc _))

theorem pack_range {b a : ℕ} (hb : 0 < b) (L : Fin a → Finset ℤ)
    (legal : ∀ i x, x ∈ L i → 0 ≤ x ∧ x < b) :
    ∀ x ∈ pack b L, 0 ≤ x ∧ x < (b:ℤ)^a := by
  induction a with
  | zero => simp [pack]
  | succ a ih =>
    intro x hx
    obtain ⟨⟨u,v⟩,hm,rfl⟩ := mem_image.mp hx
    obtain ⟨hu,hv⟩ := mem_product.mp hm
    obtain ⟨h₁,h₂⟩ := legal _ _ hu
    obtain ⟨h₃,h₄⟩ := ih (L ∘ Fin.succ) (fun i => legal _) _ hv
    change 0 ≤ u+b*v ∧ u+b*v < (b:ℤ)^(a+1)
    rw [pow_succ']
    constructor
    · positivity
    · have := mul_le_mul_of_nonneg_left (show v+1 ≤ (b:ℤ)^a by omega) (Int.natCast_nonneg b)
      linarith

private theorem pack_digits {a b : ℕ} (L R : Fin a → Finset ℤ) (v : Fin a → Fin b) :
    let ds := DigitWords.word (fun i => L i) (fun i => R i) v
    digits Digit.left ds = ↑(pack b L) ∧ digits Digit.right ds = ↑(pack b R) := by
  induction a with
  | zero => simp [DigitWords.word, digits, pack]
  | succ a ih =>
    obtain ⟨hl,hr⟩ := ih (L ∘ Fin.succ) (R ∘ Fin.succ) (v ∘ Fin.succ)
    simp only [DigitWords.word,Function.comp_apply] at hl hr
    constructor <;> ext x <;>
      simp [DigitWords.word,List.ofFn_succ,digits,pack,hl,hr,Function.comp_def,
        Prod.exists, and_assoc,eq_comm]

theorem pack_few_bad {a b s : ℕ} (L R : Fin a → Finset ℤ)
    (lb : ∀ i x, x ∈ L i → 0 ≤ x ∧ x < b) (rb : ∀ i y, y ∈ R i → 0 ≤ y ∧ y < b)
    (cover : ∀ i (t : ℤ), ∃ x ∈ L i, ∃ y ∈ R i, (x+y)%b=t%b)
    (S : Finset (Fin a)) (hs : S.card=s) (good : Fin a → Finset (Fin b))
    (size : ∀ i ∈ S, b ≤ 32*(good i).card)
    (reset : ∀ i ∈ S, ∀ u ∈ good i, ∃ o, ∀ c, Step ⟨b,↑(u:Fin b).val,L i,R i⟩ c o) :
    ∃ bad : Finset (Fin (b^a)), 32^s*bad.card ≤ 31^s*b^a ∧
      ∀ t ∉ bad, ∃ out, ∀ c, ∃ x ∈ pack b L, ∃ y ∈ pack b R,
        x+y+bit c = (t.val:ℤ)+(b:ℤ)^a*bit out := by
  obtain ⟨bad,hb,ht⟩ := DigitWords.few_unsynchronized _ _ lb rb cover S good size reset
  refine ⟨bad,hs ▸ hb,?_⟩
  intro t h
  obtain ⟨o,ho⟩ := ht t h
  have H := pack_digits L R (finFunctionFinEquiv.symm t)
  refine ⟨o,fun c => ?_⟩
  obtain ⟨x,hx,y,hy,he⟩ := ho c
  refine ⟨x,?_,y,?_,he⟩
  · change x ∈ (↑(pack b L) : Set ℤ)
    rw [← H.1]
    exact hx
  · change y ∈ (↑(pack b R) : Set ℤ)
    rw [← H.2]
    exact hy

theorem pack_mixed {a b : ℕ} (hb : 0 < b) (L R : Fin a → Finset ℤ)
    (full : ∀ i (r : ℕ), r < b → ∃ x ∈ L i, ∃ y ∈ R i, x+y = r) :
    ∀ r : ℕ, r < b^a → ∃ x ∈ pack b L, ∃ y ∈ pack b R, x+y=r := by
  induction a with
  | zero =>
    intro r hr
    have : r = 0 := by simpa using hr
    simp [this,pack]
  | succ a ih =>
    intro r hr
    obtain ⟨u,hu,v,hv,he⟩ := full 0 _ (Nat.mod_lt r hb)
    obtain ⟨x,hx,y,hy,ht⟩ := ih (L ∘ Fin.succ) (R ∘ Fin.succ) (fun i => full _) (r/b)
      ((Nat.div_lt_iff_lt_mul hb).mpr (by simpa only [pow_succ] using hr))
    have hx' : (u,x) ∈ L 0 ×ˢ pack b (L ∘ Fin.succ) := mem_product.mpr ⟨hu,hx⟩
    have hy' : (v,y) ∈ R 0 ×ˢ pack b (R ∘ Fin.succ) := mem_product.mpr ⟨hv,hy⟩
    refine ⟨_,mem_image_of_mem _ hx',_,mem_image_of_mem _ hy',?_⟩
    have hdiv : ((r%b : ℕ):ℤ) + (b:ℤ)*(r/b : ℕ) = (r:ℤ) := by exact_mod_cast Nat.mod_add_div r b
    change (u + b*x)+(v+b*y) = _
    linear_combination he + b*ht + hdiv

#print axioms pack_few_bad
#print axioms pack_mixed
end ROCore.Buffers
