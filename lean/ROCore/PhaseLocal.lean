import ROCore.PhaseTable
import ROCore.Singer
import Mathlib.Data.Fintype.BigOperators

namespace ROCore.PhaseTable
open Finset
open scoped BigOperators

/-- For a fixed sum the second endpoint is forced. -/
def fiber {A : Type*} [AddCommGroup A] [DecidableEq A] (S T : Finset A) (u : A) :=
  S.filter (fun x => u-x ∈ T)

theorem fiber_full_right {A : Type*} [AddCommGroup A] [DecidableEq A] [Fintype A]
    (S : Finset A) (u : A) : fiber S univ u = S := by simp [fiber]

theorem fiber_full_left {A : Type*} [AddCommGroup A] [DecidableEq A] [Fintype A]
    (T : Finset A) (u : A) : (fiber univ T u).card = T.card := by
  classical
  have he : fiber univ T u = T.image (u-·) := by
    ext x
    simp only [fiber,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro h; exact ⟨u-x,h,by abel⟩
    · rintro ⟨z,hz,rfl⟩; simpa using hz
  rw [he,card_image_of_injective _ (fun _ _ h => sub_right_injective h)]

/-- Local integer denominator inequality covering all support types, including
both long endpoints. Multiplication over coordinates gives an unconditioned
lower bound at every specified complete sum. -/
theorem support_density {R : Type*} [Fintype R] [DecidableEq R] {k : ℕ}
    {Q : Index R k → ℕ} [∀ i, NeZero (Q i)] (D : ∀ i, Finset (ZMod (Q i)))
    (i : Index R k) (q : ℕ) (hQ : Q i = q^2+q+1) (hd : (D i).card = q+1)
    (hdiff : ∀ t : ZMod (Q i), ∃ x ∈ D i, ∃ y ∈ D i, x-y=t)
    {r s : R} (hrs : r ≠ s) (u : ZMod (Q i)) :
    (support D r i).card * (support D s i).card ≤
      (q+1)^2 * (fiber (support D r i) (support D s i) u).card := by
  classical
  have hq : Q i ≤ (q+1)^2 := by rw [hQ]; nlinarith
  have hneg : ((D i).image Neg.neg).card = q+1 :=
    (card_image_of_injective _ neg_injective).trans hd
  have hrl : (fiber (D i) ((D i).image Neg.neg) u).Nonempty := by
    obtain ⟨x,hx,y,hy,h⟩ := hdiff u
    exact ⟨x,mem_filter.mpr ⟨hx,mem_image.mpr ⟨y,hy,by rw [← h]; abel⟩⟩⟩
  have hlr : (fiber ((D i).image Neg.neg) (D i) u).Nonempty := by
    obtain ⟨x,hx,y,hy,h⟩ := hdiff u
    exact ⟨-y,mem_filter.mpr ⟨mem_image_of_mem _ hy,by rw [← h]; simpa using hx⟩⟩
  have hA : (q+1)*(q+1) ≤ (q+1)^2*(fiber (D i) ((D i).image Neg.neg) u).card := by
    rw [← pow_two]; exact (Nat.le_mul_of_pos_right _ hrl.card_pos)
  have hB : (q+1)*(q+1) ≤ (q+1)^2*(fiber ((D i).image Neg.neg) (D i) u).card := by
    rw [← pow_two]; exact (Nat.le_mul_of_pos_right _ hlr.card_pos)
  have h0 : ∀ n, Q i * n ≤ (q+1)^2 * n := fun _ => Nat.mul_le_mul_right _ hq
  have h1 : ∀ n, n * Q i ≤ (q+1)^2 * n := fun _ => (Nat.mul_comm ..).trans_le (h0 _)
  by_cases r1 : r = i.1.val.1.2
  · have h : s ≠ i.1.val.1.2 := fun e => hrs (r1.trans e.symm)
    by_cases s2 : s = i.1.val.2.2
    · simpa only [support,if_pos r1,if_neg h,if_pos s2,hd,hneg] using hA
    · simpa only [support,if_pos r1,if_neg h,if_neg s2,fiber_full_right,card_univ,ZMod.card,hd]
        using h1 (q+1)
  by_cases r2 : r = i.1.val.2.2
  · have h : s ≠ i.1.val.2.2 := fun e => hrs (r2.trans e.symm)
    by_cases s1 : s = i.1.val.1.2
    · simpa only [support,if_neg r1,if_pos r2,if_pos s1,hd,hneg] using hB
    · simpa only [support,if_neg r1,if_pos r2,if_neg s1,if_neg h,fiber_full_right,card_univ,
        ZMod.card,hneg] using h1 (q+1)
  have he : support D r i = univ := by simp [support,r1,r2]
  rw [he,fiber_full_left,card_univ,ZMod.card]
  exact h0 _

/-- At fixed sum u the map x ↦ x−(u−x) is injective in odd order. -/
theorem diff_fixed_sum_injective {n : ℕ} (hn : Odd n) (u : ZMod n) :
    Function.Injective (fun x : ZMod n => x-(u-x)) := by
  have hunit : IsUnit (2 : ZMod n) := by
    simpa using (ZMod.isUnit_iff_coprime 2 n).mpr hn.coprime_two_left
  intro x y he
  apply hunit.mul_left_cancel
  simpa [sub_sub_eq_add_sub,two_mul] using congrArg (·+u) he

/-- The actual masking subset of first endpoints has relative size at most
3/5 at every fixed local sum. -/
theorem active_card {R : Type*} {k : ℕ} {Q : Index R k → ℕ}
    (D : ∀ i, Finset (ZMod (Q i))) (i : Index R k) (q : ℕ) (hq : 10 ≤ q)
    (hQ : Q i = q^2+q+1) (ho : Odd (Q i)) (hd : (D i).card = q+1)
    [NeZero (Q i)] (u : ZMod (Q i)) :
    letI := Classical.propDecidable
    5*(univ.filter (fun x => Mask D i x (u-x))).card ≤ 3*(Q i) := by
  classical
  let A := univ.filter fun x => Mask D i x (u-x)
  let T := ((D i ×ˢ D i).image (fun p => p.1+p.2))
  let δ := fun x : ZMod (Q i) => x-(u-x)
  have hs : A.image δ ⊆ T.image Neg.neg := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨d,hd,e,he,hh⟩ := (mem_filter.mp hx).2
    exact mem_image.mpr ⟨d+e,mem_image.mpr ⟨(d,e),mem_product.mpr ⟨hd,he⟩,rfl⟩,hh.symm⟩
  have hcard := card_le_card hs
  rw [card_image_of_injective _ (diff_fixed_sum_injective ho u),
    card_image_of_injective _ neg_injective] at hcard
  apply (Nat.mul_le_mul_left 5 hcard).trans
  calc 5*T.card ≤ 3*(q^2+q+1) := ROCore.Universal.three_fifths_mask q hq (D i) hd
       _ = _ := congrArg (3*·) hQ.symm

#print axioms support_density
#print axioms active_card

end ROCore.PhaseTable
