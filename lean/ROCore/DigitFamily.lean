import ROCore.Cyclic
import ROCore.DigitShift

noncomputable section
namespace RO0001.DigitFamily
open Finset Classical

def p (k h : ℕ) := 1 + k.factorial*h
abbrev modulus (k h : ℕ) := p k h * p k h

instance (k h : ℕ) : NeZero (modulus k h) := ⟨by unfold modulus p; positivity⟩

def color (k h i : ℕ) : Finset (ZMod (modulus k h)) :=
  (ROCore.Cyclic.long (p k h) (k.factorial : ℤ) (-(i : ℤ)*h)).image
    (fun u : ℤ => (u : ZMod (modulus k h)))

def shifted {b : ℕ} (A : Finset (ZMod b)) (z : ZMod b) := insert 0 (A.image (fun u => u+z))

theorem shifted_color_card (k h i : ℕ) (z : ZMod (modulus k h)) :
    (shifted (color k h i) z).card ≤ p k h + k.factorial + 1 := by
  apply (card_insert_le ..).trans
  apply Nat.add_le_add_right _ 1
  apply card_image_le.trans
  apply card_image_le.trans
  simpa using ROCore.Cyclic.long_card_le (p := (p k h : ℤ)) (D := (k.factorial : ℤ))
    (a := -(i : ℤ)*h)

private theorem decompose {k h n : ℕ} (hn : n < modulus k h) :
    ∃ r < p k h, ∃ t < p k h, n = r + p k h*t := by
  have hp : 0 < p k h := by unfold p; omega
  exact ⟨_, Nat.mod_lt _ hp, _, (Nat.div_lt_iff_lt_mul hp).mpr hn, (Nat.mod_add_div ..).symm⟩

theorem pair_cover (k h i j : ℕ) (hh : 1 < h) (hij : j < i) (hik : i ≤ k)
    (tgt : ZMod (modulus k h)) :
    ∃ x ∈ color k h i, ∃ y ∈ color k h j, x+y=tgt := by
  obtain ⟨r,hr,t,_,he⟩ := decompose (k := k) (h := h) (ZMod.val_lt tgt)
  obtain ⟨u,hu,v,hv,hs⟩ := ROCore.Cyclic.factorial_pair k i j hij hik h r t
    (by exact_mod_cast hh) ⟨by positivity, by exact_mod_cast hr⟩
  refine ⟨(u : ZMod (modulus k h)),mem_image_of_mem _ ?_,
    (v : ZMod (modulus k h)),mem_image_of_mem _ ?_,?_⟩
  · simpa [p] using hu
  · simpa [p] using hv
  · have hcert : u+v ≡ (tgt.val : ℤ) [ZMOD (modulus k h : ℕ)] := by
      simpa [he,p,modulus] using hs
    simpa using (ZMod.intCast_eq_intCast_iff _ _ _).mpr hcert

theorem shifted_pair_cover (k h i j : ℕ) (hh : 1 < h) (hij : j < i) (hik : i ≤ k)
    (z w t : ZMod (modulus k h)) :
    ∃ x ∈ shifted (color k h i) z, ∃ y ∈ shifted (color k h j) w, x+y=t := by
  obtain ⟨u,hu,v,hv,he⟩ := pair_cover k h i j hh hij hik (t-z-w)
  refine ⟨_,mem_insert_of_mem (mem_image_of_mem _ hu),_,mem_insert_of_mem (mem_image_of_mem _ hv),?_⟩
  linear_combination he

theorem mixed_shift (k h i : ℕ) (hh : 1 < h) (hi : 0 < i) (hik : i ≤ k)
    (z : ZMod (modulus k h)) (r : ℕ) (hr : r < modulus k h) :
    ∃ a ∈ shifted (color k h i) z, ∃ v < p k h + k.factorial, a.val + v = r := by
  let tgt := (r : ZMod (modulus k h))-z
  obtain ⟨l,hl,t,ht,he⟩ := decompose (k := k) (h := h) (ZMod.val_lt tgt)
  obtain ⟨u,hu,v,hv,hs⟩ := ROCore.Cyclic.factorial_short k i hi hik h l t
    (by exact_mod_cast hh) ⟨by positivity,by exact_mod_cast hl⟩ ⟨by positivity,by exact_mod_cast ht⟩
  obtain ⟨hv0,hv'⟩ := mem_Ico.mp hv
  have hvnat : (v.toNat : ℤ) = v := Int.toNat_of_nonneg hv0
  have hvlen : v.toNat < p k h + k.factorial := by
    exact_mod_cast (show (v.toNat : ℤ) < (p k h + k.factorial : ℕ) by simpa [hvnat,p] using hv')
  have up : (u : ZMod (modulus k h)) ∈ color k h i := mem_image_of_mem _ (by simpa [p] using hu)
  by_cases sm : v.toNat ≤ r
  · have hs' : u+v = (tgt.val : ℤ) := by simpa [he,p] using hs
    have eq : (u : ZMod (modulus k h)) + v = tgt := by
      simpa using congrArg (fun x : ℤ => (x : ZMod (modulus k h))) hs'
    have eq' : (u : ZMod (modulus k h)) + z = (r : ZMod (modulus k h)) - v.toNat := by
      have hcv : (v.toNat : ZMod (modulus k h)) = (v : ZMod (modulus k h)) := by
        simpa only [Int.cast_natCast] using congrArg (fun x : ℤ => (x : ZMod (modulus k h))) hvnat
      rw [hcv]
      dsimp only [tgt] at eq
      linear_combination eq
    refine ⟨_,mem_insert_of_mem (mem_image_of_mem _ up),_,hvlen,?_⟩
    have vl := ZMod.val_natCast_of_lt (show v.toNat < modulus k h by omega)
    have rl := ZMod.val_natCast_of_lt hr
    rw [eq',ZMod.val_sub (by rw [vl,rl]; exact sm),rl,vl]
    omega
  · exact ⟨0,mem_insert_self ..,r,by omega,by simp⟩

theorem pair_shift_digits (k h i j : ℕ) (hh : 1 < h) (hij : j < i) (hik : i ≤ k)
    (hb : 8 ≤ modulus k h) :
    ∃ z : ZMod (modulus k h), ∃ D : Finset ℕ, modulus k h ≤ 32*D.card ∧
      ∀ r ∈ D, 0 < r ∧ r < modulus k h ∧ ∀ t ∈ ({r,r-1} : Finset ℕ),
        ∃ a ∈ shifted (color k h i) z, ∃ b ∈ shifted (color k h j) (-z), a.val+b.val=t := by
  obtain ⟨z,D,hd,hs⟩ := DigitShift.exists_shift hb _ _ (pair_cover k h i j hh hij hik)
  refine ⟨z,D,hd,?_⟩
  intro r hr
  obtain ⟨h0,hb',g,g'⟩ := hs r hr
  refine ⟨h0,hb',?_⟩
  intro t ht
  have f : DigitShift.Actual (color k h i) (color k h j) z t := by
    rcases mem_insert.mp ht with rfl | ht
    · exact g
    · exact (mem_singleton.mp ht) ▸ g'
  obtain ⟨u,hu,v,hv,e⟩ := f
  exact ⟨_,mem_insert_of_mem (mem_image_of_mem _ hu),_,mem_insert_of_mem (mem_image_of_mem _ hv),
    by simpa [sub_eq_add_neg] using e⟩

#print axioms shifted_color_card
#print axioms shifted_pair_cover
#print axioms mixed_shift
#print axioms pair_shift_digits
end RO0001.DigitFamily
