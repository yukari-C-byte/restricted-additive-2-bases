import ROCore.PhaseDensity
import Mathlib.Data.Nat.GCD.BigOperators

namespace ROCore.PhaseTable
open Finset Universal
open scoped BigOperators

/-- Pick the Singer supports for a finite family, with zero difference supplied
by a diagonal pair. -/
theorem choose_supports {R : Type*} {k : ℕ} (idx : Index R k → ℕ)
    (hlarge : ∀ i, 10 ≤ fieldSize (idx i)) :
    ∃ D : ∀ i, Finset (ZMod (singerOrder (idx i))), DataOK (fun i => fieldSize (idx i)) D := by
  classical
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hs (i : Index R k) := Singer.singer_prime_power 3 (3^idx i) (pow_ne_zero _ (by decide))
  choose D hd huniq using hs
  refine ⟨D, ⟨hlarge,fun _ => rfl,fun i => Nat.odd_iff.mpr (singerOrder_odd _),hd,?_⟩⟩
  intro i t
  by_cases ht : t=0
  · have hh := hd i
    have hpos : 0 < (D i).card := by rw [hh]; exact Nat.succ_pos _
    obtain ⟨x,hx⟩ := card_pos.mp hpos
    exact ⟨x,hx,x,hx,by simp [ht]⟩
  · obtain ⟨⟨x,y⟩,hp,_⟩ := huniq i t ht
    exact ⟨x,hp.1,y,hp.2.1,hp.2.2⟩

theorem choose_repetitions (F : ℕ) (η : ℚ) (hη : 0 < η) :
    ∃ k : ℕ, 2*(F:ℚ)*3^k ≤ η*5^k := by
  have hb : 0 < (2*(F:ℚ)+1) := by positivity
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (div_pos hη hb) (by norm_num : (3/5:ℚ)<1)
  rw [div_pow,div_lt_div_iff₀ (by positivity) hb] at hk
  exact ⟨k,by nlinarith only [hk, (show 0 ≤ (3:ℚ)^k by positivity)]⟩

/-- All data on a genuine cyclic group; mass is a probability on refined
roles identified with phases. Given the first endpoint x and target t,
the second independent endpoint has phase t−x. -/
structure CyclicLaw (M : ℕ) [NeZero M] where
  weight : ZMod M → ℚ
  nonnegative : ∀ x, 0 ≤ weight x
  normalized : ∑ x, weight x = 1
  edge : ZMod M → ZMod M → Prop
  symmetric : ∀ x y, edge x y → edge y x
  irreflexive : ∀ x, ¬ edge x x
  select : ZMod M → ZMod M → Prop
  independent : ∀ t x y, select t x → select t y → ¬ edge x y

noncomputable def CyclicLaw.ordered {M : ℕ} [NeZero M] (law : CyclicLaw M) (t : ZMod M) : ℚ := by
  classical
  exact M * ∑ x, if law.edge x (t-x) ∧ (law.select t x ∨ law.select t (t-x))
    then law.weight x * law.weight (t-x) else 0

theorem cyclicize {R : Type*} [Fintype R] [DecidableEq R] [AddCommGroup R] {k : ℕ}
    {Q : Index R k → ℕ} [∀ i, NeZero (Q i)] {M : ℕ} [NeZero M] (e : ZMod M ≃+ Full Q)
    (D : ∀ i, Finset (ZMod (Q i))) (hD : ∀ i, (D i).Nonempty) (rank : R ↪ ℕ)
    (v : ℚ) (hv : ∀ t, v ≤ (Fintype.card (Full Q) : ℚ)*∑ x, registered D rank t x) :
    ∃ law : CyclicLaw M, ∀ t, v ≤ law.ordered t := by
  classical
  let law : CyclicLaw M := {
    weight := fun x => mass D (e x)
    nonnegative := fun x => mass_nonneg _ _
    normalized := (e.toEquiv.sum_comp _).trans (mass_sum_one D hD)
    edge := fun x y => Adj D (e x) (e y)
    symmetric := fun _ _ h => adj_symm _ h
    irreflexive := fun _ h => h.1 rfl
    select := fun t x => Select D rank (e t) (e x)
    independent := fun _ _ _ => selected_independent D rank }
  refine ⟨law,fun t => ?_⟩
  have hm : Fintype.card (Full Q) = M := (Fintype.card_congr e.toEquiv).symm.trans (ZMod.card _)
  have h := hv (e t)
  rw [hm,← e.toEquiv.sum_comp (registered D rank (e t))] at h
  simpa only [CyclicLaw.ordered,law,registered,map_sub] using h

#print axioms choose_supports
#print axioms choose_repetitions
#print axioms cyclicize

end ROCore.PhaseTable