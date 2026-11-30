import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

noncomputable section
namespace RO0001.DigitShift
open Finset Classical

/-- Canonical representatives of two oppositely shifted colors add in ℕ. -/
def Actual {b : ℕ} (A B : Finset (ZMod b)) (z : ZMod b) (r : ℕ) : Prop :=
  ∃ x ∈ A, ∃ y ∈ B, (x+z).val + (y-z).val = r

private theorem actual_count {b : ℕ} [NeZero b] (A B : Finset (ZMod b))
    (cover : ∀ t, ∃ x ∈ A, ∃ y ∈ B, x+y=t)
    (r : ℕ) (hr : r < b) :
    r+1 ≤ (univ.filter (fun z => Actual A B z r)).card := by
  classical
  obtain ⟨x,hx,y,hy,he⟩ := cover (r : ZMod b)
  rw [← card_range (r+1)]
  apply card_le_card_of_injOn (fun u : ℕ => (u : ZMod b) - x)
  · intro u hu
    have hu' := mem_range.mp hu
    have hval := ZMod.val_natCast_of_lt (show u < b by omega)
    have hsub : y - ((u : ZMod b) - x) = (r : ZMod b) - u := by rw [← he]; ring
    refine mem_filter.mpr ⟨mem_univ _,x,hx,y,hy,?_⟩
    have hle : (u : ZMod b).val ≤ (r : ZMod b).val := by
      rw [hval, ZMod.val_natCast_of_lt hr]
      omega
    rw [hsub, add_sub_cancel, ZMod.val_sub hle, hval, ZMod.val_natCast_of_lt hr]
    omega
  · intro u hu v hv e
    have h := congrArg ZMod.val (sub_left_inj.mp e)
    rw [ZMod.val_natCast_of_lt (show u < b by have := mem_range.mp hu; omega),
      ZMod.val_natCast_of_lt (show v < b by have := mem_range.mp hv; omega)] at h
    exact h

/-- A single shift works at both consecutive targets for a positive fraction
of the digits. Every target in the returned set is a positive canonical digit. -/
theorem exists_shift {b : ℕ} [NeZero b] (hb : 8 ≤ b) (A B : Finset (ZMod b))
    (cover : ∀ t, ∃ x ∈ A, ∃ y ∈ B, x+y=t) :
    ∃ z : ZMod b, ∃ D : Finset ℕ, b ≤ 32*D.card ∧
      ∀ r ∈ D, 0 < r ∧ r < b ∧ Actual A B z r ∧ Actual A B z (r-1) := by
  classical
  let R := Ico (b-b/4) b
  let good := fun (z : ZMod b) (r : ℕ) => Actual A B z r ∧ Actual A B z (r-1)
  let rows := fun r => univ.filter (fun z => good z r)
  let cols := fun z => R.filter (good z)
  have row r (hr : r ∈ R) : b ≤ 2*(rows r).card := by
    obtain ⟨lo,hi⟩ := mem_Ico.mp hr
    let s := univ.filter (fun z => Actual A B z r)
    let t := univ.filter (fun z => Actual A B z (r-1))
    have eq : rows r = s ∩ t := by ext z; simp [rows,s,t,good]
    have hs : r+1 ≤ s.card := actual_count _ _ cover r hi
    have ht : (r-1)+1 ≤ t.card := actual_count _ _ cover _ (by omega)
    have hc := card_union_add_card_inter s t
    have hu : (s ∪ t).card ≤ b := by simpa [ZMod.card] using (s ∪ t).card_le_univ
    rw [eq]
    omega
  obtain ⟨z,_,hz⟩ := exists_max_image (univ : Finset (ZMod b)) (fun t => (cols t).card) univ_nonempty
  have double : (∑ r ∈ R, (rows r).card) = ∑ t, (cols t).card := by
    simp only [rows,cols,Finset.card_filter]
    rw [sum_comm]
  have cap : R.card * b ≤ (2*(cols z).card) * b := calc
    R.card * b = ∑ _r ∈ R, b := by simp
    _ ≤ ∑ r ∈ R, 2*(rows r).card := sum_le_sum fun r hr => row r hr
    _ = 2 * ∑ t, (cols t).card := by rw [← Finset.mul_sum,double]
    _ ≤ 2 * ∑ _t : ZMod b, (cols z).card := Nat.mul_le_mul_left 2 (sum_le_sum hz)
    _ = _ := by simp [ZMod.card]; ring
  have hcap : R.card ≤ 2*(cols z).card := Nat.le_of_mul_le_mul_right cap (by omega)
  have hR : R.card = b - (b-b/4) := Nat.card_Ico ..
  refine ⟨z,cols z, by omega,?_⟩
  intro r hr
  obtain ⟨hr,hg⟩ := mem_filter.mp hr
  obtain ⟨lo,hi⟩ := mem_Ico.mp hr
  exact ⟨by omega,hi,hg⟩

#print axioms exists_shift
end RO0001.DigitShift
