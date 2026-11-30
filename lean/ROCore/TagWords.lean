import ROCore.PrivateCoordinates
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
namespace ROCore.TagWords
open RO0001.Recovery Finset

def period (p P a : ℕ) : ℕ := P*(p*P)^a

/-- Lower buffer first, then a prime digit; one final buffer sits above all prime digits. -/
def pack (p P : ℕ) : {a : ℕ} → (Fin a → ℤ) → (Fin (a+1) → ℤ) → ℤ
  | 0, _, u => u 0
  | _+1, x, u => u 0 + P*x 0 + (p:ℤ)*P*pack p P (x ∘ Fin.succ) (u ∘ Fin.succ)

theorem pack_range {a p P : ℕ} (x : Fin a → ℤ) (u : Fin (a+1) → ℤ)
    (hx : ∀ j, 0 ≤ x j ∧ x j < p) (hu : ∀ j, 0 ≤ u j ∧ u j < P) :
    0 ≤ pack p P x u ∧ pack p P x u < period p P a := by
  induction a with
  | zero => simpa [pack,period] using hu 0
  | succ a ih =>
    have ht := ih (x ∘ Fin.succ) (u ∘ Fin.succ) (fun j => hx j.succ) (fun j => hu j.succ)
    have base : 0 ≤ (p:ℤ)*P := by positivity
    have hlow := mul_nonneg base ht.1
    have hup := mul_le_mul_of_nonneg_left (show pack p P (x ∘ Fin.succ) (u ∘ Fin.succ) ≤
        (period p P a:ℤ)-1 by omega) base
    have hdig := mul_le_mul_of_nonneg_left (show x 0 ≤ (p:ℤ)-1 by have := hx 0; omega)
      (show (0:ℤ) ≤ P by positivity)
    have e : (period p P (a+1):ℤ) = (p:ℤ)*P*period p P a := by simp [period,pow_succ]; ring
    rw [e]
    simp only [pack]
    constructor
    · exact add_nonneg (add_nonneg (hu 0).1 (mul_nonneg (by positivity) (hx 0).1)) hlow
    · nlinarith only [hup,hdig,(hu 0).2]

private theorem digit_carry {p : ℕ} [NeZero p] (x y t : ZMod p) (c : Bool)
    (h : x+y+(bit c : ℤ)=t) : ∃ d : Bool,
    (x.val:ℤ)+y.val+bit c = t.val+(p:ℤ)*bit d := by
  have hv := congrArg ZMod.val h
  have e : (x.val+y.val+(if c then 1 else 0))%p = t.val := by
    cases c <;> simpa [bit,ZMod.val_add,ZMod.val_one_eq_one_mod,Nat.add_mod_mod,Nat.mod_add_mod] using hv
  have hp := NeZero.pos p
  have h₁ := x.val_lt
  have h₂ := y.val_lt
  let z := x.val+y.val+(if c then 1 else 0)
  have hz : z < 2*p := by dsimp [z]; split <;> omega
  change z%p = t.val at e
  have eq := Nat.mod_add_div z p
  have hc : z / p < 2 := (Nat.div_lt_iff_lt_mul hp).2 hz
  have bridge : (z:ℤ) = (x.val:ℤ)+y.val+bit c := by cases c <;> simp [z,bit]
  have hcases : z/p=0 ∨ z/p=1 := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ hc)
  rcases hcases with h0 | h1
  · simp only [h0,e,mul_zero,add_zero] at eq
    refine ⟨false,?_⟩
    rw [← bridge]
    simpa only [bit,Bool.false_eq_true,if_false,mul_zero,add_zero] using
      (show (z:ℤ)=t.val by exact_mod_cast eq.symm)
  · simp only [h1,e,mul_one] at eq
    refine ⟨true,?_⟩
    rw [← bridge]
    simpa only [bit,if_true,mul_one] using
      (show (z:ℤ)=(t.val:ℤ)+p by exact_mod_cast eq.symm)
/-- Once the prime labels are fixed, each buffer can accept the carry
produced by the preceding label addition. Its own output was fixed earlier. -/
theorem pack_realizes {a p P : ℕ} [NeZero p] (x y t : Fin a → ZMod p)
    (L R : Fin (a+1) → Finset ℤ) (u : Fin (a+1) → ℤ) (out : Fin (a+1) → Bool)
    (buf : ∀ j c, ∃ l ∈ L j, ∃ r ∈ R j, l+r+bit c = u j+(P:ℤ)*bit (out j))
    (tags : ∀ j, x j+y j+(bit (out j.castSucc):ℤ)=t j) (incoming : Bool) :
    ∃ l : Fin (a+1) → ℤ, ∃ r : Fin (a+1) → ℤ,
      (∀ j, l j ∈ L j ∧ r j ∈ R j) ∧
      pack p P (fun j => (x j).val) l + pack p P (fun j => (y j).val) r + bit incoming =
        pack p P (fun j => (t j).val) u + (period p P a:ℤ)*bit (out (Fin.last a)) := by
  induction a generalizing incoming with
  | zero =>
    obtain ⟨l,hl,r,hr,h⟩ := buf 0 incoming
    exact ⟨fun _ => l,fun _ => r,fun j => by fin_cases j; exact ⟨hl,hr⟩,by simpa [pack,period] using h⟩
  | succ a ih =>
    obtain ⟨l,hl,r,hr,h⟩ := buf 0 incoming
    obtain ⟨c,hc⟩ := digit_carry (x 0) (y 0) (t 0) (out 0) (tags 0)
    obtain ⟨ls,rs,mem,tail⟩ := ih (x ∘ Fin.succ) (y ∘ Fin.succ) (t ∘ Fin.succ)
      (L ∘ Fin.succ) (R ∘ Fin.succ) (u ∘ Fin.succ) (out ∘ Fin.succ)
      (fun j => buf j.succ) (fun j => tags j.succ) c
    refine ⟨Fin.cons l ls, Fin.cons r rs,Fin.cases ⟨hl,hr⟩ (fun j => mem j),?_⟩
    simp only [pack,Fin.cons_zero,Function.comp_def,Fin.cons_succ]
    dsimp only [Function.comp_def] at tail
    have e : (period p P (a+1):ℤ) = (p:ℤ)*P*period p P a := by simp [period,pow_succ]; ring
    rw [e]
    change _ = _ + _ * bit (out (Fin.last a).succ)
    linear_combination h + (P:ℤ)*hc + (p:ℤ)*P*tail

#print axioms pack_range
#print axioms pack_realizes
end ROCore.TagWords
