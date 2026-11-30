import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic

namespace ROCore.CrossCollisions

/-- Order the two edge indices to name each unordered pair of endpoints once.
The Boolean selects x or s-x on its edge. -/
@[ext] structure Cross (k : ℕ) where
  i : Fin k
  j : Fin k
  sorted : i < j
  first : Bool
  second : Bool

def endpoint (b : Bool) (s x : ℤ) := if b then x else s-x
def sign (b : Bool) : ℤ := if b then 1 else -1

def Cross.value {k : ℕ} (p : Cross k) (s x : Fin k → ℤ) : ℤ :=
  endpoint p.first (s p.i) (x p.i) + endpoint p.second (s p.j) (x p.j)

def Cross.coeff {k : ℕ} (p : Cross k) (u : Fin k) : ℤ :=
  if u = p.i then sign p.first else if u = p.j then sign p.second else 0

private theorem sign_ne (b : Bool) : sign b ≠ 0 := by cases b <;> decide
private theorem sign_inj : Function.Injective sign := by decide

private theorem coeff_support {k : ℕ} (p : Cross k) (u : Fin k) :
    p.coeff u ≠ 0 ↔ u=p.i ∨ u=p.j := by
  by_cases hi : u=p.i <;> by_cases hj : u=p.j <;> simp [Cross.coeff,hi,hj,sign_ne,p.sorted.ne']

theorem coeff_inj {k : ℕ} : Function.Injective (@Cross.coeff k) := by
  intro p q h
  have perm (u : Fin k) : (u=p.i ∨ u=p.j) ↔ (u=q.i ∨ u=q.j) := by
    rw [←coeff_support,←coeff_support,h]
  have h1 := (perm p.i).mp (Or.inl rfl)
  have h2 := (perm p.j).mp (Or.inr rfl)
  have ps := p.sorted
  have qs := q.sorted
  have hi : p.i=q.i := by rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> omega
  have hj : p.j=q.j := by rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> omega
  apply Cross.ext hi hj
  · apply sign_inj
    simpa [Cross.coeff,hi] using congrFun h p.i
  · apply sign_inj
    simpa [Cross.coeff,hi,hj,qs.ne'] using congrFun h p.j

private theorem endpoint_sub (b : Bool) (s x y : ℤ) :
    endpoint b s x - endpoint b s y = sign b*(x-y) := by
  cases b <;> simp [endpoint,sign] <;> omega

private theorem value_change {k : ℕ} (p : Cross k) (s x y : Fin k → ℤ) (u : Fin k)
    (h : ∀ v, v ≠ u → x v = y v) :
    p.value s x - p.value s y = p.coeff u*(x u-y u) := by
  have hij := p.sorted.ne
  unfold Cross.value
  rw [add_sub_add_comm,endpoint_sub,endpoint_sub]
  by_cases hi : u=p.i
  · subst u
    simp [Cross.coeff,h p.j hij.symm]
  by_cases hj : u=p.j
  · subst u
    simp [Cross.coeff,hi,h p.i hij]
  · simp [Cross.coeff,hi,hj,h p.i (Ne.symm hi),h p.j (Ne.symm hj)]

abbrev Positions (k n : ℕ) := Fin k → Fin (n+1)

def coords {k n : ℕ} (x : Positions k n) (i : Fin k) : ℤ := (x i).val

/-- Drop one coordinate. If its remaining choices are unique on an event,
there are at most (n+1)^(k-1) configurations in the whole aperture. -/
private theorem projection_bound {k n : ℕ} (P : Positions k n → Prop) [DecidablePred P]
    (u : Fin k) (one : ∀ x y, P x → P y → (∀ v, v ≠ u → x v = y v) → x u = y u) :
    (Finset.univ.filter P).card ≤ (n+1)^(k-1) := by
  let drop := fun (x : {x // P x}) (v : {v : Fin k // v ≠ u}) => x.val v
  have hinj : Function.Injective drop := by
    intro x y he
    have hoff (v) (hv : v ≠ u) : x.val v = y.val v := congrFun he ⟨v,hv⟩
    apply Subtype.ext
    funext v
    by_cases h : v=u
    · subst v
      exact one _ _ x.property y.property hoff
    · exact hoff v h
  have hh := Fintype.card_le_of_injective drop hinj
  rw [Fintype.card_subtype P,Fintype.card_fun,Fintype.card_fin,Fintype.card_subtype_compl,
    Fintype.card_subtype_eq,Fintype.card_fin] at hh
  exact hh

theorem fixed_collision_count {k n : ℕ} (p : Cross k) (s : Fin k → ℤ) (t : ℤ) :
    (Finset.univ.filter (fun x : Positions k n => p.value s (coords x) = t)).card ≤
      (n+1)^(k-1) := by
  apply projection_bound _ p.i
  intro x y hx hy hoff
  have hd := value_change p s (coords x) (coords y) p.i
    (fun v hv => congrArg (fun z : Fin (n+1) => (z.val : ℤ)) (hoff v hv))
  rw [hx,hy,sub_self] at hd
  have hn := (coeff_support p p.i).mpr (Or.inl rfl)
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_left hn)
  dsimp only [coords] at he
  exact Fin.ext (by exact_mod_cast he)

theorem cross_collision_count {k n : ℕ} (p q : Cross k) (hpq : p ≠ q) (s : Fin k → ℤ) :
    (Finset.univ.filter (fun x : Positions k n =>
      p.value s (coords x) = q.value s (coords x))).card ≤ (n+1)^(k-1) := by
  classical
  obtain ⟨u, hu⟩ : ∃ u, p.coeff u ≠ q.coeff u := by
    by_contra! h
    exact hpq (coeff_inj (funext h))
  apply projection_bound _ u
  intro x y hx hy hoff
  have changes (r : Cross k) := value_change r s (coords x) (coords y) u
    (fun v hv => congrArg (fun z : Fin (n+1) => (z.val : ℤ)) (hoff v hv))
  have h1 := changes p
  rw [hx,hy,changes q] at h1
  by_contra hne
  have hz : coords x u ≠ coords y u := by
    intro he
    dsimp only [coords] at he
    exact hne (Fin.ext (by exact_mod_cast he))
  exact hu (mul_right_cancel₀ (sub_ne_zero.mpr hz) h1.symm)

#print axioms coeff_inj
#print axioms fixed_collision_count
#print axioms cross_collision_count

/-- The two chosen endpoints coincide for at most one value of the first
edge coordinate, uniformly in all the prescribed target sums. -/
theorem shared_endpoint_count {k n : ℕ} (p : Cross k) (s : Fin k → ℤ) :
    (Finset.univ.filter (fun x : Positions k n =>
      endpoint p.first (s p.i) (coords x p.i) =
      endpoint p.second (s p.j) (coords x p.j))).card ≤ (n+1)^(k-1) := by
  apply projection_bound _ p.i
  intro x y hx hy hoff
  have hj : coords x p.j = coords y p.j := congrArg
    (fun z : Fin (n+1) => (z.val:ℤ)) (hoff p.j p.sorted.ne')
  rw [hj,←hy] at hx
  have hh := endpoint_sub p.first (s p.i) (coords x p.i) (coords y p.i)
  rw [hx,sub_self] at hh
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left (sign_ne p.first))
  dsimp only [coords] at he
  exact Fin.ext (by exact_mod_cast he)

#print axioms shared_endpoint_count
end ROCore.CrossCollisions
