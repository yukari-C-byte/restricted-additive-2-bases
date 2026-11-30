import Model
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace ROCore.Cyclic

open Finset

def point (p a x e : ℤ) : ℤ := x + p * ((a*x+e)%p)

def long (p D a : ℤ) : Finset ℤ :=
  (Ico 0 p).image (fun x => point p a x 0) ∪ (Ico (p-D) p).image (fun x => point p a x (-1))

private theorem main_mem {p D a x : ℤ} (hx : 0 ≤ x ∧ x < p) :
    point p a x 0 ∈ long p D a :=
  mem_union_left _ (mem_image_of_mem _ (mem_Ico.mpr hx))

private theorem extra_mem {p D a x : ℤ} (hx : p-D ≤ x ∧ x < p) :
    point p a x (-1) ∈ long p D a :=
  mem_union_right _ (mem_image_of_mem _ (mem_Ico.mpr hx))

theorem long_card_le {p D a : ℤ} :
    (long p D a).card ≤ p.toNat + D.toNat := by
  apply (card_union_le ..).trans
  apply Nat.add_le_add
  · apply card_image_le.trans
    simp [Int.card_Ico]
  · apply card_image_le.trans
    simp [Int.card_Ico]

theorem long_in_aperture {p D a x : ℤ} (hp : 0 < p) (hD : D ≤ p) (hx : x ∈ long p D a) :
    0 ≤ x ∧ x < p*p := by
  have bound (y e : ℤ) (hy : 0 ≤ y ∧ y < p) : 0 ≤ point p a y e ∧ point p a y e < p*p := by
    have h0 := Int.emod_nonneg (a*y+e) (ne_of_gt hp)
    have h1 := Int.emod_lt_of_pos (a*y+e) hp
    unfold point
    constructor
    · exact add_nonneg hy.1 (mul_nonneg hp.le h0)
    · nlinarith only [mul_le_mul_of_nonneg_left (show (a*y+e)%p ≤ p-1 by omega) hp.le, hy.2]
  rcases mem_union.mp hx with h | h
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact bound _ _ (mem_Ico.mp hy)
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨h0,h1⟩ := mem_Ico.mp hy
    exact bound _ _ ⟨by omega,h1⟩

private theorem pack {p a b x y e c r t : ℤ} (low : x+y=r+p*c)
    (hi : (a-b)*x+b*r+(e+c) ≡ t [ZMOD p]) :
    point p a x 0 + point p b y e ≡ r+p*t [ZMOD p*p] := by
  have hh : (a*x+0)%p + (b*y+e)%p + c ≡ t [ZMOD p] := by
    calc
      _ ≡ (a*x+0) + (b*y+e) + c [ZMOD p] :=
        ((Int.mod_modEq ..).add (Int.mod_modEq ..)).add_right _
      _ = ((a-b)*x+b*r+(e+c)) + p*(b*c) := by
        have eq : y = r+p*c-x := by omega
        rw [eq]
        ring
      _ ≡ t [ZMOD p] := Int.modEq_add_fac _ hi
  calc
    _ = r + p*((a*x+0)%p + (b*y+e)%p + c) := by
      unfold point
      linear_combination low
    _ ≡ r+p*t [ZMOD p*p] := hh.mul_left'.add_left _

/-- Pairwise construction for any two slopes with a positive inverse difference d ≤ D. -/
theorem pair_covers {p D a b d : ℤ} (hD : D < p) (hd : 0 < d) (hdD : d ≤ D)
    (inv : (a-b)*d ≡ 1 [ZMOD p]) (r t : ℤ) (hr : 0 ≤ r ∧ r < p) :
    ∃ u ∈ long p D a, ∃ v ∈ long p D b, u+v ≡ r+p*t [ZMOD p*p] := by
  have hp : 0 < p := by omega
  let x := (d*(t-b*r))%p
  have hx : 0 ≤ x ∧ x < p := ⟨Int.emod_nonneg _ (ne_of_gt hp),Int.emod_lt_of_pos _ hp⟩
  have init : (a-b)*x+b*r ≡ t [ZMOD p] := by
    calc
      _ ≡ (a-b)*(d*(t-b*r))+b*r [ZMOD p] :=
        ((Int.mod_modEq ..).mul_left _).add_right _
      _ = (a-b)*d*(t-b*r)+b*r := by ring
      _ ≡ 1*(t-b*r)+b*r [ZMOD p] := (inv.mul_right _).add_right _
      _ = t := by ring
  by_cases zero : x ≤ r
  · refine ⟨_,main_mem hx,_,main_mem (x := r-x) ⟨by omega,by omega⟩,?_⟩
    apply pack (c := 0) (by ring)
    simpa using init
  · by_cases border : 0 ≤ x-d ∧ x-d ≤ r
    · refine ⟨_,main_mem hx,_,extra_mem (x := r-x+p) ⟨by omega,by omega⟩,?_⟩
      apply pack (c := 1) (by ring)
      simpa using init
    · let z := if 0 ≤ x-d then x-d else x-d+p
      have hz : 0 ≤ z ∧ z < p ∧ r < z := by dsimp [z]; split <;> omega
      have modz : z ≡ x-d [ZMOD p] := by
        dsimp [z]
        split
        · rfl
        · exact Int.add_modEq_right
      have shift : (a-b)*z+b*r+(0+1) ≡ t [ZMOD p] := by
        calc
          _ ≡ (a-b)*(x-d)+b*r+(0+1) [ZMOD p] :=
            ((modz.mul_left _).add_right _).add_right _
          _ = ((a-b)*x+b*r) - ((a-b)*d) + 1 := by ring
          _ ≡ t-1+1 [ZMOD p] := (init.sub inv).add_right _
          _ = t := by ring
      refine ⟨_,main_mem ⟨hz.1,hz.2.1⟩,_,main_mem (x := r-z+p) ⟨by omega,by omega⟩,?_⟩
      exact pack (c := 1) (by ring) shift

/-- Choose p = 1+D*h.  Then slope i is -i*h, with inverse difference D/(i-j). -/
theorem numbered_pair {D h i j d : ℤ} (hD : 0 < D) (hh : 1 < h) (hij : j < i)
    (hd : 0 < d) (factor : (i-j)*d = D) (r t : ℤ)
    (hr : 0 ≤ r ∧ r < 1+D*h) :
    let p := 1+D*h
    ∃ u ∈ long p D (-i*h), ∃ v ∈ long p D (-j*h), u+v ≡ r+p*t [ZMOD p*p] := by
  dsimp only
  have hdD : d ≤ D := by nlinarith only [factor,mul_nonneg (show 0 ≤ i-j-1 by omega) hd.le]
  have hdP : D < 1+D*h := by nlinarith only [mul_nonneg hD.le (show 0 ≤ h-1 by omega)]
  apply pair_covers hdP hd hdD _ r t hr
  apply Int.modEq_iff_dvd.mpr
  refine ⟨1,?_⟩
  linear_combination h*factor

/-- All indices 0 ≤ j < i ≤ k carry the same factorial D and the same p. -/
theorem factorial_pair (k i j : ℕ) (hij : j < i) (hik : i ≤ k) (h r t : ℤ)
    (hh : 1 < h) (hr : 0 ≤ r ∧ r < 1+(k.factorial : ℤ)*h) :
    let D : ℤ := k.factorial
    let p := 1+D*h
    ∃ u ∈ long p D (-(i:ℤ)*h), ∃ v ∈ long p D (-(j:ℤ)*h), u+v ≡ r+p*t [ZMOD p*p] := by
  obtain ⟨d,hd⟩ := Nat.dvd_factorial (show 0 < i-j by omega) (show i-j ≤ k by omega)
  have hD := k.factorial_pos
  have hd0 : 0 < d := by
    by_contra! hn
    have z : d = 0 := by omega
    simp [z] at hd
    omega
  apply numbered_pair (d := d) (by exact_mod_cast hD) hh (by exact_mod_cast hij)
    (by exact_mod_cast hd0) _ r t hr
  have he : (↑(i-j : ℕ) : ℤ)*(d:ℤ) = k.factorial := by exact_mod_cast hd.symm
  simpa only [Nat.cast_sub hij.le] using he

/-- Integer, unwrapped long-short coverage with one common short interval. -/
theorem long_short {p D a d : ℤ} (hp : 0 < p) (hd : 0 < d) (hdD : d ≤ D)
    (inv : a*d ≡ 1 [ZMOD p]) (r t : ℤ) (hr : 0 ≤ r ∧ r < p) (ht : 0 ≤ t ∧ t < p) :
    ∃ u ∈ long p D a, ∃ v ∈ Ico 0 (p+D), u+v = r+p*t := by
  let low := fun y : ℤ => (d*y)%p
  have bounds (y : ℤ) : 0 ≤ low y ∧ low y < p :=
    ⟨Int.emod_nonneg _ (ne_of_gt hp),Int.emod_lt_of_pos _ hp⟩
  have main (y : ℤ) (hy : 0 ≤ y ∧ y < p) : low y + p*y ∈ long p D a := by
    have heav : a * low y + 0 ≡ y [ZMOD p] := by
      rw [add_zero]
      calc
        _ ≡ a*(d*y) [ZMOD p] := (Int.mod_modEq ..).mul_left _
        _ = (a*d)*y := by ring
        _ ≡ 1*y [ZMOD p] := inv.mul_right _
        _ = y := one_mul _
    have eq := heav.eq.trans (Int.emod_eq_of_lt hy.1 hy.2)
    have hm := main_mem (D := D) (a := a) (bounds y)
    simpa only [point, eq] using hm
  by_cases fits : low t ≤ r
  · exact ⟨_,main t ht,r-low t,mem_Ico.mpr ⟨by omega,by have := (bounds t).1; omega⟩,by ring⟩
  · have tpos : 0 < t := by
      by_contra! bad
      have z : t = 0 := by omega
      simp [z,low] at fits
      omega
    have prev := bounds (t-1)
    have plus : low t ≤ low (t-1)+d := by
      by_cases ltP : low (t-1)+d < p
      · have step : low (t-1)+d ≡ d*t [ZMOD p] := by
          calc
            _ ≡ d*(t-1)+d [ZMOD p] := (Int.mod_modEq ..).add_right _
            _ = d*t := by ring
        exact le_of_eq (step.eq.symm.trans (Int.emod_eq_of_lt (by omega) ltP))
      · have := (bounds t).2
        omega
    refine ⟨_,main (t-1) ⟨by omega,by omega⟩,p+r-low (t-1),mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
    ring

/-- Every nonzero index ≤ k has access to the same short interval. -/
theorem factorial_short (k i : ℕ) (hi : 0 < i) (hik : i ≤ k) (h r t : ℤ)
    (hh : 1 < h) (hr : 0 ≤ r ∧ r < 1+(k.factorial : ℤ)*h)
    (ht : 0 ≤ t ∧ t < 1+(k.factorial : ℤ)*h) :
    let D : ℤ := k.factorial
    let p := 1+D*h
    ∃ u ∈ long p D (-(i:ℤ)*h), ∃ v ∈ Ico 0 (p+D), u+v = r+p*t := by
  obtain ⟨d,hd⟩ := Nat.dvd_factorial hi hik
  have hD := k.factorial_pos
  have hdi : 0 < d := by
    by_contra! hn
    have z : d = 0 := by omega
    simp [z] at hd
    omega
  have f : (i:ℤ)*d = k.factorial := by exact_mod_cast hd.symm
  have hdD : d ≤ k.factorial := by
    calc
      d = 1*d := (one_mul _).symm
      _ ≤ i*d := Nat.mul_le_mul_right _ hi
      _ = _ := hd.symm
  apply long_short (d := d) (lt_of_le_of_lt hr.1 hr.2) (by exact_mod_cast hdi)
    (by exact_mod_cast hdD) _ r t hr ht
  apply Int.modEq_iff_dvd.mpr
  refine ⟨1,?_⟩
  linear_combination h*f

#print axioms factorial_pair
#print axioms long_short
#print axioms factorial_short
#print axioms long_in_aperture
#print axioms long_card_le
#print axioms numbered_pair

end ROCore.Cyclic
