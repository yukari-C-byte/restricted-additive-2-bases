import SPEC
import ROCore.Cyclic

/-! Lemma 5.2. Count the *actual* two images in Cyclic.long, without padding. -/
set_option autoImplicit false
namespace Comparison
open RO0001 RO0001.Digits ROCore.Cyclic Finset

private theorem low_digit (p a e x : ℤ) (hx : 0 ≤ x ∧ x < p) :
    point p a x e % p = x := by
  unfold point
  rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hx.1 hx.2]

theorem long_exact (p D a : ℤ) (hp : 1 < p) (hle : D ≤ p) :
    (long p D a).card = p.toNat + D.toNat := by
  have inject (e l : ℤ) (hl : 0 ≤ l) :
      Set.InjOn (fun x => point p a x e) ↑(Ico l p) := by
    intro x hx y hy he
    have h := congrArg (fun z => z % p) he
    have h₁ := mem_Ico.mp hx
    have h₂ := mem_Ico.mp hy
    exact (low_digit p a e x ⟨hl.trans h₁.1,h₁.2⟩).symm.trans
      (h.trans (low_digit p a e y ⟨hl.trans h₂.1,h₂.2⟩))
  have hd : Disjoint ((Ico 0 p).image fun x => point p a x 0)
      ((Ico (p-D) p).image fun x => point p a x (-1)) := by
    rw [Finset.disjoint_left]
    intro z hz hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,e⟩ := mem_image.mp hw
    have hy' := mem_Ico.mp hy
    have hyx : y = x :=
      (low_digit p a (-1) y ⟨by omega,hy'.2⟩).symm.trans
        ((congrArg (fun n => n % p) e).trans (low_digit p a 0 x (mem_Ico.mp hx)))
    subst y
    unfold point at e
    have h : a*x + (-1) ≡ a*x + 0 [ZMOD p] :=
      mul_left_cancel₀ (by omega : p ≠ 0) (add_left_cancel e)
    have hu : p ∣ (1 : ℤ) := by simpa using Int.modEq_iff_dvd.mp h
    have := Int.le_of_dvd (by decide : (0:ℤ) < 1) hu
    omega
  unfold long
  rw [card_union_of_disjoint hd,card_image_of_injOn (inject 0 0 le_rfl),
    card_image_of_injOn (inject (-1) (p-D) (by omega)), Int.card_Ico, Int.card_Ico]
  omega

private theorem split_window {p : ℕ} (hp : 0 < p) {z : ℤ} (hz : z ∈ window (p^2)) :
    ∃ r t : ℤ, (0 ≤ r ∧ r < p) ∧ (0 ≤ t ∧ t < p) ∧ z = r + (p:ℤ)*t := by
  obtain ⟨h0,h1⟩ := mem_window.mp hz
  rw [Nat.cast_pow,sq] at h1
  have hpos : (0:ℤ) < p := by omega
  exact ⟨z%p,z/p,⟨Int.emod_nonneg _ hpos.ne',Int.emod_lt_of_pos _ hpos⟩,
    ⟨Int.ediv_nonneg h0 hpos.le,(Int.ediv_lt_iff_lt_mul hpos).mpr h1⟩,
    (Int.emod_add_ediv _ _).symm⟩

/-- Use index i+1, including the empty family, and the very same short interval. -/
theorem digits52Construction : RO0001.Lemma52Construction := by
  intro k
  let D := (k+1).factorial
  have hD : 0 < D := Nat.factorial_pos _
  refine ⟨D+2, by omega, ?_⟩
  intro p hp hc
  change Nat.ModEq D p 1 at hc
  obtain ⟨h,he⟩ := Int.modEq_iff_add_fac.mp (Int.natCast_modEq_iff.mpr hc.symm)
  rw [Nat.cast_one] at he
  have hh : 1 < h := by
    by_contra! hle
    have := mul_le_mul_of_nonneg_left hle (by omega : (0:ℤ) ≤ D)
    rw [mul_one] at this
    omega
  let F := fun i : Fin k => long p D (-((i.val+1 : ℕ):ℤ)*h)
  have pair (i j : Fin k) (hji : j < i) : coversMod (p^2) (F i) (F j) := by
    intro z hz
    obtain ⟨r,t,hr,_,rfl⟩ := split_window (by omega) hz
    have H := factorial_pair (k+1) (i.val+1) (j.val+1)
      (Nat.succ_lt_succ hji) (by omega) h r t hh (by rw [← show (p:ℤ) = 1 + ((k+1).factorial:ℤ)*h from he]; exact hr)
    dsimp only at H
    change (p:ℤ) = 1 + ((k+1).factorial:ℤ)*h at he
    rw [← he] at H
    rw [Nat.cast_pow,sq]
    exact H
  refine ⟨F, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x hx
    apply mem_window.mpr
    rw [Nat.cast_pow,sq]
    exact long_in_aperture (by omega : (0:ℤ) < p) (by omega : (D:ℤ) ≤ p) hx
  · intro x hx
    have h := mem_window.mp hx
    apply mem_window.mpr
    have hpp : p + D ≤ p^2 := by nlinarith
    omega
  · refine ⟨0,((p+D:ℕ):ℤ)-1,?_⟩
    ext x
    rw [mem_window,mem_Icc]
    omega
  · intro i
    unfold F
    rw [long_exact _ _ _ (by omega) (by omega)]
    simp [D]
  · rw [window,Int.card_Ico,sub_zero,Int.toNat_natCast]
  · intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · intro z hz
      obtain ⟨a,ha,b,hb,hs⟩ := pair j i hlt z hz
      exact ⟨b,hb,a,ha,by rw [add_comm]; exact hs⟩
    · exact pair i j hgt
  · intro i z hz
    obtain ⟨r,t,hr,ht,rfl⟩ := split_window (by omega) hz
    change (p:ℤ) = 1 + ((k+1).factorial:ℤ)*h at he
    have H := factorial_short (k+1) (i.val+1) (by omega) (by omega) h r t hh
      (by rw [← he]; exact hr) (by rw [← he]; exact ht)
    dsimp only at H
    rw [← he] at H
    change ∃ u ∈ F i, ∃ v ∈ window (p+D), u+v = r+(p:ℤ)*t
    rw [window, Nat.cast_add]
    exact H

theorem digits52 : RO0001.Lemma52 := construction_to_52 digits52Construction

end Comparison
