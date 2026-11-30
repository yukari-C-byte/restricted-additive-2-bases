import ROCore.BuffersPacking
import ROCore.DigitFamily

noncomputable section
namespace ROCore.Buffers
open Finset RO0001.DigitFamily RO0001.Recovery Classical

structure System (k P : ℕ) where
  outer : Fin k → Finset ℤ
  middle : Finset ℤ
  bounds : ∀ i x, x ∈ outer i → 0 ≤ x ∧ x < P
  middle_bounds : ∀ x ∈ middle, 0 ≤ x ∧ x < P
  bad : Fin k → Fin k → Finset (Fin P)
  sync : ∀ i j, j < i → ∀ t ∉ bad i j, ∃ out : Bool, ∀ c : Bool,
    ∃ x ∈ outer i, ∃ y ∈ outer j, x+y+bit c = (t.val:ℤ) + P*bit out
  mixed : ∀ i (t : ℕ), t < P → ∃ x ∈ outer i, ∃ y ∈ middle, x+y=t

abbrev length (k s : ℕ) := s*(k*k)

private def schedule (k s : ℕ) : Fin s × (Fin k × Fin k) ≃ Fin (length k s) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

private def asInt {b : ℕ} (A : Finset (ZMod b)) := A.image (fun x => (x.val : ℤ))

/-- The exact estimates before choosing the repetitions and the base. -/
theorem scheduled (k h s : ℕ) (hh : 1 < h) (hb : 8 ≤ modulus k h) :
    ∃ W : System k ((modulus k h)^(length k s)),
      (∀ i, (W.outer i).card ≤ (p k h+k.factorial+1)^(length k s)) ∧
      W.middle.card ≤ (p k h+k.factorial+1)^(length k s) ∧
      ∀ i j, j < i → 32^s*(W.bad i j).card ≤ 31^s*(modulus k h)^(length k s) := by
  classical
  let b := modulus k h
  let a := length k s
  have pair (i j : Fin k) : ∃ z : ZMod b, ∃ D : Finset ℕ, j < i →
      b ≤ 32*D.card ∧ ∀ r ∈ D, 0 < r ∧ r < b ∧ ∀ t ∈ ({r,r-1} : Finset ℕ),
      ∃ x ∈ shifted (color k h (i.val+1)) z, ∃ y ∈ shifted (color k h (j.val+1)) (-z),
        x.val+y.val=t := by
    by_cases e : j < i
    · obtain ⟨z,D,H⟩ := pair_shift_digits k h (i.val+1) (j.val+1) hh
        (Nat.succ_lt_succ e) i.isLt hb
      exact ⟨z,D,fun _ => H⟩
    · exact ⟨0,∅,fun h => (e h).elim⟩
  choose shift D hD using pair
  let E := schedule k s
  let tag := fun (n : Fin a) => (E.symm n).2
  let rotation := fun (i : Fin k) (n : Fin a) =>
    if i = (tag n).1 then shift (tag n).1 (tag n).2 else
    if i = (tag n).2 then -shift (tag n).1 (tag n).2 else 0
  let row := fun (i : Fin k) (n : Fin a) =>
    asInt (shifted (color k h (i.val+1)) (rotation i n))
  let m := p k h+k.factorial
  let mid := fun (_ : Fin a) => Ico (0:ℤ) m
  have hm : m ≤ b := by
    have h₁ : k.factorial ≤ k.factorial*h := Nat.le_mul_of_pos_right _ (by omega)
    have h₂ : 2 ≤ p k h := by have := k.factorial_pos; dsimp [p]; omega
    change p k h+k.factorial ≤ p k h*p k h
    have h₃ : k.factorial ≤ p k h := by dsimp [p]; omega
    nlinarith only [Nat.mul_le_mul_left (p k h) h₂,h₃]
  have rb (i n x) (hx : x ∈ row i n) : 0 ≤ x ∧ x < b := by
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact ⟨Int.natCast_nonneg _,by exact_mod_cast ZMod.val_lt u⟩
  have mb (n y) (hy : y ∈ mid n) : 0 ≤ y ∧ y < b :=
    ⟨(mem_Ico.mp hy).1,((mem_Ico.mp hy).2).trans_le (by exact_mod_cast hm)⟩
  have oc (i) : (pack b (row i)).card ≤ (m+1)^a :=
    pack_card _ (fun n => card_image_le.trans (shifted_color_card k h _ _))
  have mc : (pack b mid).card ≤ (m+1)^a := pack_card _ (fun n => by simp [mid, Int.card_Ico])
  have mix (i) : ∀ t : ℕ, t < b^a → ∃ x ∈ pack b (row i), ∃ y ∈ pack b mid, x+y=t := by
    apply pack_mixed (by omega)
    intro n r hr
    obtain ⟨u,hu,v,hv,he⟩ := mixed_shift k h _ hh (Nat.succ_pos i.val) i.isLt _ r hr
    exact ⟨_,mem_image_of_mem _ hu,v,mem_Ico.mpr ⟨by positivity,by exact_mod_cast hv⟩,
      by exact_mod_cast he⟩
  have handle (i j : Fin k) (hij : j < i) : ∃ bad : Finset (Fin (b^a)),
      32^s*bad.card ≤ 31^s*b^a ∧ ∀ t ∉ bad, ∃ out, ∀ c,
        ∃ x ∈ pack b (row i), ∃ y ∈ pack b (row j), x+y+bit c=(t.val:ℤ)+(b:ℤ)^a*bit out := by
    let emb : Fin s ↪ Fin a := ⟨fun l => E (l,(i,j)), fun x y e => congrArg Prod.fst (E.injective e)⟩
    let S := univ.map emb
    let G := univ.filter (fun u : Fin b => u.val ∈ D i j)
    have hG : (D i j).card ≤ G.card := by
      apply card_le_card_of_injOn (fun t => (⟨t%b,Nat.mod_lt _ (by omega)⟩ : Fin b))
      · intro t ht
        simpa [G,Nat.mod_eq_of_lt ((hD i j hij).2 _ ht).2.1] using ht
      · intro x hx y hy e
        have h := congrArg Fin.val e
        simpa [Nat.mod_eq_of_lt ((hD i j hij).2 _ hx).2.1,
          Nat.mod_eq_of_lt ((hD i j hij).2 _ hy).2.1] using h
    apply pack_few_bad (row i) (row j) (rb i) (rb j) _ S (by simp [S]) (fun _ => G)
      (fun _ _ => ((hD i j hij).1).trans (Nat.mul_le_mul_left 32 hG))
    · intro n hn u hu
      obtain ⟨l,_,rfl⟩ := mem_map.mp hn
      have he : tag (emb l) = (i,j) := by simp [tag,emb]
      have hrot₁ : rotation i (emb l) = shift i j := by simp [rotation,he]
      have hrot₂ : rotation j (emb l) = -shift i j := by simp [rotation,he,hij.ne]
      obtain ⟨hpos,_,H⟩ := (hD i j hij).2 _ (mem_filter.mp hu).2
      have rep (t : ℕ) (ht : t ∈ ({u.val,u.val-1} : Finset ℕ)) :
          ∃ x ∈ row i (emb l), ∃ y ∈ row j (emb l), x+y=(t:ℤ) := by
        obtain ⟨x,hx,y,hy,eq⟩ := H t ht
        simp only [row,hrot₁,hrot₂]
        exact ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,by exact_mod_cast eq⟩
      refine ⟨false,fun c => ?_⟩
      cases c with
      | false => simpa [Step,bit] using rep u.val (by simp)
      | true =>
        obtain ⟨x,hx,y,hy,hv⟩ := rep (u.val-1) (by simp)
        exact ⟨x,hx,y,hy,by simp [bit,hv]; omega⟩
    · intro n t
      obtain ⟨u,hu,v,hv,he⟩ := shifted_pair_cover k h (i.val+1) (j.val+1) hh
        (Nat.succ_lt_succ hij) i.isLt (rotation i n) (rotation j n) t
      refine ⟨_,mem_image_of_mem _ hu,_,mem_image_of_mem _ hv,?_⟩
      apply (ZMod.intCast_eq_intCast_iff' _ _ b).mp
      simpa using he
  let bad := fun i j => if e : j < i then (handle i j e).choose else ∅
  have hs (i j) (e : j < i) := (handle i j e).choose_spec
  let W : System k (b^a) := {
    outer := fun i => pack b (row i)
    middle := pack b mid
    bounds := fun i => by simpa using pack_range (by omega : 0 < b) (row i) (rb i)
    middle_bounds := by simpa using pack_range (by omega : 0 < b) mid mb
    bad := bad
    sync := fun i j e => by simpa [bad,e] using (hs i j e).2
    mixed := mix
  }
  exact ⟨W,oc,mc,fun i j e => by simpa [W,bad,e] using (hs i j e).1⟩

#print axioms scheduled
end ROCore.Buffers
