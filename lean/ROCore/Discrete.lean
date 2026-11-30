import Heights
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Cast.Order.Ring

namespace ROCore

open Finset RO

/-- All ordered pairs of rows in the physical interval that cover both target sums. -/
noncomputable def feasiblePairs (n : ℕ) : Finset (Finset ℤ × Finset ℤ) := by
  classical
  exact ((J n).powerset ×ˢ (J n).powerset).filter (fun p => PairOK n p.1 p.2)

theorem mem_feasiblePairs {n : ℕ} {b c : Finset ℤ} :
    (b,c) ∈ feasiblePairs n ↔ PairOK n b c := by
  classical
  simp only [feasiblePairs, mem_filter, mem_product, mem_powerset]
  exact ⟨And.right, fun h => ⟨⟨h.1,h.2.1⟩,h⟩⟩

variable {R : Type*} [Semiring R] [LinearOrder R]

def rowCost (w v : R) (p : Finset ℤ × Finset ℤ) : R :=
  w * p.1.card + v * p.2.card

private theorem costs_nonempty (w v : R) (n : ℕ) :
    ((feasiblePairs n).image (rowCost w v)).Nonempty :=
  ⟨_,mem_image_of_mem _ (mem_feasiblePairs.mpr (full_pair n))⟩

/-- At real weights this is the original weighted row-pair minimum. -/
noncomputable def F (w v : R) (n : ℕ) : R :=
  ((feasiblePairs n).image (rowCost w v)).min' (costs_nonempty w v n)

theorem F_attained (w v : R) (n : ℕ) :
    ∃ b c, PairOK n b c ∧ w * b.card + v * c.card = F w v n := by
  obtain ⟨⟨b,c⟩,hp,he⟩ := mem_image.mp (min'_mem _ (costs_nonempty w v n))
  exact ⟨b,c,mem_feasiblePairs.mp hp,he⟩

theorem F_le_cost (w v : R) {n : ℕ} {b c : Finset ℤ} (h : PairOK n b c) :
    F w v n ≤ w * b.card + v * c.card :=
  min'_le _ _ (mem_image_of_mem (rowCost w v) (mem_feasiblePairs.mpr h))

/-- Target height 4, hence three physical rows. -/
noncomputable abbrev K4 (n : ℕ) : ℕ := planarMin n

/-- Target height 6, hence four physical rows. The second argument of kMin is a half-height. -/
noncomputable abbrev K6 (n : ℕ) : ℕ := Height.kMin n 3

private theorem nat_value_eq_F [IsStrictOrderedRing R] (n a d k : ℕ)
    (has : ∃ b c, PairOK n b c ∧ a*b.card + d*c.card ≤ k)
    (least : ∀ b c, PairOK n b c → k ≤ a*b.card + d*c.card) :
    (k : R) = F (a : R) (d : R) n := by
  apply le_antisymm
  · obtain ⟨b,c,h,he⟩ := F_attained (a : R) (d : R) n
    rw [← he]
    exact_mod_cast least b c h
  · obtain ⟨b,c,h,hk⟩ := has
    apply (F_le_cost (a : R) (d : R) h).trans
    exact_mod_cast hk

/-- N01, for every natural half-width, including zero. -/
theorem height4_eq_F [IsStrictOrderedRing R] (n : ℕ) : (K4 n : R) = F 2 1 n := by
  classical
  suffices e : (K4 n : R) = F ((2 : ℕ) : R) ((1 : ℕ) : R) n by
    simpa only [Nat.cast_ofNat, Nat.cast_one] using e
  apply nat_value_eq_F (R := R) n 2 1 (K4 n)
  · simpa using (budget_equiv n _).mp (planarMin_spec n)
  · intro b c h
    unfold K4 planarMin
    apply Nat.find_min'
    apply (budget_equiv n _).mpr
    exact ⟨b,c,h,by simp⟩

/-- N02, for every natural half-width, including zero. -/
theorem height6_eq_F [IsStrictOrderedRing R] (n : ℕ) : (K6 n : R) = F 2 2 n := by
  classical
  apply nat_value_eq_F n 2 2 (K6 n)
  · have hk : Height.Budget n 3 (K6 n) := by
      unfold K6 Height.kMin
      exact Nat.find_spec _
    simpa only [Nat.mul_add] using (Height.budget6 n _).mp hk
  · intro b c h
    unfold K6 Height.kMin
    apply Nat.find_min'
    apply (Height.budget6 n _).mpr
    exact ⟨b,c,h,by rw [Nat.mul_add]⟩

#print axioms F_attained
#print axioms F_le_cost
#print axioms height4_eq_F
#print axioms height6_eq_F

end ROCore
