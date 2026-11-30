import ROCore.Buffers
import ROCore.TagFibers

noncomputable section
namespace ROCore.BufferResponse
open Finset RO0001.Recovery ROCore.Buffers

/-- none denotes the common short type. -/
def row {k P : ℕ} (W : System k P) : Option (Fin k) → Finset ℤ
  | none => W.middle
  | some i => W.outer i

def bad {k P : ℕ} (W : System k P) : Finset (Fin P) := by
  classical exact (univ.filter fun t : Fin P => t.val = 0) ∪
    (univ : Finset (Fin k × Fin k)).biUnion (fun ij => if ij.2 < ij.1 then W.bad ij.1 ij.2 else ∅)

theorem bad_size {k P : ℕ} (W : System k P) (η : ℝ) (hη : 0 ≤ η)
    (hb : ∀ i j, j < i → ((W.bad i j).card:ℝ) ≤ η*P) :
    ((bad W).card:ℝ) ≤ 1+(k:ℝ)^2*η*P := by
  classical
  let Z := univ.filter fun t : Fin P => t.val=0
  have hz : Z.card≤1 := Finset.card_le_one.mpr (fun a ha b h => Fin.ext ((mem_filter.mp ha).2.trans (mem_filter.mp h).2.symm))
  let D := fun ij : Fin k × Fin k => if ij.2 < ij.1 then W.bad ij.1 ij.2 else ∅
  have bound : (bad W).card ≤ Z.card + ∑ ij, (D ij).card :=
    (card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _)
  have hs : (∑ ij, ((D ij).card:ℝ)) ≤ ∑ _ij : Fin k × Fin k, η*(P:ℝ) := by
    apply sum_le_sum
    intro ij _
    by_cases h : ij.2 < ij.1
    · simpa [D,h] using hb _ _ h
    · simp [D,h,mul_nonneg hη (Nat.cast_nonneg P)]
  have hh := (Nat.cast_le (α := ℝ)).2 bound
  push_cast at hh
  simp at hs
  nlinarith [show (Z.card:ℝ)≤1 by exact_mod_cast hz]

/-- At a good digit each unordered pair of distinct types has an output
fixed before the edge witness or incoming carry is known. Every short/long
pair outputs zero. -/
theorem response {k P : ℕ} (W : System k P) (t : Fin P) (ht : t ∉ bad W) :
    ∃ out : Option (Fin k) → Option (Fin k) → Bool,
      (∀ i, out none (some i) = false ∧ out (some i) none = false) ∧
      ∀ i j, i ≠ j → ∀ c, ∃ a ∈ row W i, ∃ b ∈ row W j,
        a+b+bit c = (t.val:ℤ)+(P:ℤ)*bit (out i j) := by
  classical
  have good {i j : Fin k} (h : j < i) : t∉W.bad i j := by
    intro e
    apply ht
    exact mem_union_right _ (mem_biUnion.mpr ⟨(i,j),mem_univ _,by simpa [h] using e⟩)
  have nz : 0 < t.val := by
    by_contra! hn
    exact ht (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,Nat.eq_zero_of_le_zero hn⟩))
  let v := fun i j : Fin k => if h : j < i then (W.sync i j h t (good h)).choose else false
  let out : Option (Fin k) → Option (Fin k) → Bool := fun i j => match i,j with
    | some a,some b => v (max a b) (min a b)
    | _,_ => false
  have mx (i : Fin k) (c : Bool) : ∃ a∈W.outer i, ∃ b∈W.middle,
      a+b+bit c=(t.val:ℤ) := by
    cases c with
    | false => simpa [bit] using W.mixed i t.val t.isLt
    | true =>
      obtain ⟨a,ha,b,hb,h⟩ := W.mixed i (t.val-1) (by omega)
      exact ⟨a,ha,b,hb,by simp [bit]; omega⟩
  refine ⟨out,fun _ => ⟨rfl,rfl⟩,?_⟩
  rintro (_|i) (_|j) ne c
  · exact (ne rfl).elim
  · obtain ⟨a,ha,b,hb,h⟩ := mx j c
    exact ⟨b,hb,a,ha,by simpa [out,bit,add_comm b a] using h⟩
  · simpa [row,out,bit] using mx i c
  · by_cases h : j < i
    · simpa only [row,out,max_eq_left h.le,min_eq_right h.le,v,dif_pos h] using (W.sync i j h t (good h)).choose_spec c
    · have h' : i < j := lt_of_le_of_ne (le_of_not_gt h) (fun e => ne (congrArg some e))
      obtain ⟨b,hb,a,ha,e⟩ := (W.sync j i h' t (good h')).choose_spec c
      exact ⟨a,ha,b,hb,by simpa only [out,max_eq_right h'.le,min_eq_left h'.le,v,dif_pos h',add_comm a b] using e⟩

#print axioms bad_size
#print axioms response
end ROCore.BufferResponse
