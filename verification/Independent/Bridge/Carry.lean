import SPEC
import ROCore.Buffers
import ROCore.BufferResponse

/-! Translate the original buffer system into the frozen statement of Lemma 5.3. -/
set_option autoImplicit false

namespace Comparison
open RO0001.Digits ROCore.BufferResponse

namespace Carry

/-- Restriction from one extra long type keeps the case k = 0 in the statement. -/
def extend {k : ℕ} : Kind k → Kind (k + 1)
  | none => none
  | some i => some i.castSucc

theorem extend_injective {k : ℕ} : Function.Injective (@extend k) := by
  intro i j h
  cases i with
  | none => cases j <;> simp_all [extend]
  | some i =>
    cases j with
    | none => cases h
    | some j =>
      have hs : i.castSucc = j.castSucc := Option.some.inj h
      exact congrArg some (Fin.ext (congrArg (@Fin.val (k + 1)) hs))

/-- Choose the Boolean output before converting either possible integer input. -/
theorem common_output {k P : ℕ} (W : ROCore.Buffers.System (k + 1) P)
    (t : Fin P) (ht : t ∉ bad W) (i j : Kind k) (hne : i ≠ j) :
    ∃ c : ℤ, bit c ∧ ((i = none ∨ j = none) → c = 0) ∧
      works P (row W (extend i)) (row W (extend j)) t.val c := by
  obtain ⟨out, short, hr⟩ := response W t ht
  have hne' : extend i ≠ extend j := fun h => hne (extend_injective h)
  refine ⟨RO0001.Recovery.bit (out (extend i) (extend j)), ?_, ?_, ?_⟩
  · cases out (extend i) (extend j) <;> simp [bit, RO0001.Recovery.bit]
  · rintro (rfl | rfl)
    · cases j with
      | none => exact (hne rfl).elim
      | some j => exact congrArg RO0001.Recovery.bit (short j.castSucc).1
    · cases i with
      | none => exact (hne rfl).elim
      | some i => exact congrArg RO0001.Recovery.bit (short i.castSucc).2
  · intro e he
    obtain ⟨b, rfl⟩ : ∃ b : Bool, RO0001.Recovery.bit b = e := by
      rcases he with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hr _ _ hne' b
    exact ⟨x, hx, y, hy, by omega⟩

/-- Convert all the bad residues together, using their canonical integer values. -/
theorem transport {k P : ℕ} {ξ : ℝ} (W : ROCore.Buffers.System (k + 1) P)
    (ho : ∀ i, ((W.outer i).card : ℝ) ≤ (1 + ξ) * Real.sqrt P)
    (hm : (W.middle.card : ℝ) ≤ (1 + ξ) * Real.sqrt P)
    (hb : ((bad W).card : ℝ) ≤ ξ * P) :
    Family53 k P ξ (fun i => row W (extend i))
      ((bad W).image fun t => (t.val : ℤ)) := by
  constructor
  · intro i x hx
    apply mem_window.mpr
    cases i with
    | none => exact W.middle_bounds x hx
    | some i => exact W.bounds i.castSucc x hx
  · intro i
    cases i with
    | none => exact hm
    | some i => exact ho i.castSucc
  · intro v hv
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hv
    exact mem_window.mpr ⟨Int.natCast_nonneg _, by exact_mod_cast t.isLt⟩
  · exact (Nat.cast_le (α := ℝ) |>.2 Finset.card_image_le).trans hb
  · intro v hv hgood i j hne
    obtain ⟨hlo, hhi⟩ := mem_window.mp hv
    let t : Fin P := ⟨v.toNat, by omega⟩
    have he : (t.val : ℤ) = v := Int.toNat_of_nonneg hlo
    have ht : t ∉ bad W := fun h => hgood (Finset.mem_image.mpr ⟨t, h, he⟩)
    simpa only [he] using common_output W t ht i j hne

end Carry

/-- A single global exceptional set is paid for by splitting the error budget
between the digit zero and the union of pairwise exceptions. -/
theorem carry53 : RO0001.Lemma53 := by
  intro k M hM ξ hξ N
  let K := k + 1
  have hk : 0 < K := Nat.succ_pos k
  have hkR : (0 : ℝ) < K := by exact_mod_cast hk
  let η := (ξ / 2) / (K : ℝ) ^ 2
  have hη : 0 < η := div_pos (by positivity) (by positivity)
  obtain ⟨H, hH⟩ := exists_nat_gt (2 / ξ)
  obtain ⟨P, hP, hcop, W, ho, hm, hpairs⟩ :=
    ROCore.Buffers.exists_buffers K M (max N H) hk hM η ξ hη hξ
  have hHP : H < P := (le_max_right N H).trans_lt hP
  have hlarge : 2 < (P : ℝ) * ξ :=
    (div_lt_iff₀ hξ).mp (hH.trans (by exact_mod_cast hHP : (H : ℝ) < P))
  have hb := bad_size W η hη.le (fun i j h => (hpairs i j h).le)
  have coeff : (K : ℝ) ^ 2 * η = ξ / 2 := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ (by positivity)
  rw [coeff] at hb
  have hbad : ((bad W).card : ℝ) ≤ ξ * P := by linarith only [hb, hlarge]
  exact ⟨P, (le_max_left N H).trans_lt hP, hcop, _, _,
    Carry.transport (k := k) W ho hm hbad⟩

end Comparison
