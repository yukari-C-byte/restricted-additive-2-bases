import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Real.Sqrt

/-! Section 5.1, pp. 8–9. Digits and all actual summands live in ℤ. -/
set_option autoImplicit false
namespace RO0001

namespace Digits

/-- The paper's I_{P-1} for P > 0, without truncated subtraction. -/
def window (P : ℕ) : Finset ℤ := Finset.Ico 0 (P : ℤ)

theorem mem_window {x : ℤ} {P : ℕ} : x ∈ window P ↔ 0 ≤ x ∧ x < (P : ℤ) :=
  Finset.mem_Ico

def sumAt (A B : Finset ℤ) (z : ℤ) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, a + b = z

/-- One representative of every residue, with no restriction on the lift of its sum. -/
def coversMod (P : ℕ) (A B : Finset ℤ) : Prop :=
  ∀ r ∈ window P, ∃ a ∈ A, ∃ b ∈ B, Int.ModEq (P : ℤ) (a + b) r

def coversInt (P : ℕ) (A B : Finset ℤ) : Prop :=
  ∀ r ∈ window P, sumAt A B r

structure Family52 (k D p : ℕ) (F : Fin k → Finset ℤ) (J : Finset ℤ) : Prop where
  longInside : ∀ i, F i ⊆ window (p ^ 2)
  shortInside : J ⊆ window (p ^ 2)
  interval : ∃ a b : ℤ, J = Finset.Icc a b
  longSize : ∀ i, (F i).card = p + D
  shortSize : J.card = p + D
  longLong : ∀ i j, i ≠ j → coversMod (p ^ 2) (F i) (F j)
  longShort : ∀ i, coversInt (p ^ 2) (F i) J

/-- Nat.ModEq includes D = 1. Lemma52 separately requires D > 0. -/
def eventually52 (k D : ℕ) : Prop :=
  ∃ p₀ : ℕ, 0 < p₀ ∧ ∀ p : ℕ, p₀ ≤ p → Nat.ModEq D p 1 →
    ∃ (F : Fin k → Finset ℤ) (J : Finset ℤ), Family52 k D p F J

/-- One short type (none), and k long types (some i). -/
abbrev Kind (k : ℕ) := Option (Fin k)

def bit (c : ℤ) : Prop := c = 0 ∨ c = 1

/-- A single fixed c must work for both inputs, possibly with different summands. -/
def works (P : ℕ) (A B : Finset ℤ) (v c : ℤ) : Prop :=
  ∀ e : ℤ, bit e → sumAt A B (v - e + (P : ℤ) * c)

theorem works_swap {P : ℕ} {A B : Finset ℤ} {v c : ℤ}
    (h : works P A B v c) : works P B A v c := by
  intro e he
  obtain ⟨a, ha, b, hb, hs⟩ := h e he
  exact ⟨b, hb, a, ha, (add_comm b a).trans hs⟩

structure Family53 (k P : ℕ) (ξ : ℝ) (D : Kind k → Finset ℤ) (bad : Finset ℤ) : Prop where
  inside : ∀ i, D i ⊆ window P
  size : ∀ i, ((D i).card : ℝ) ≤ (1 + ξ) * Real.sqrt (P : ℝ)
  badInside : bad ⊆ window P
  badSize : (bad.card : ℝ) ≤ ξ * (P : ℝ)
  sync : ∀ v ∈ window P, v ∉ bad → ∀ i j, i ≠ j →
    ∃ c : ℤ, bit c ∧ ((i = none ∨ j = none) → c = 0) ∧ works P (D i) (D j) v c

/-- If a long type exists, the mixed pair at zero with input one would have sum -1. -/
theorem zero_bad {k P : ℕ} {ξ : ℝ} {D : Kind k → Finset ℤ} {bad : Finset ℤ}
    (h : Family53 k P ξ D bad) (hP : 0 < P) (i : Fin k) : 0 ∈ bad := by
  by_contra hg
  have hv : (0 : ℤ) ∈ window P := mem_window.mpr ⟨le_rfl, by omega⟩
  obtain ⟨c, _, hz, hc⟩ := h.sync 0 hv hg (some i) none (by simp)
  have h0 := hz (.inr rfl)
  subst c
  obtain ⟨a, ha, b, hb, he⟩ := hc 1 (.inr rfl)
  have h1 := (mem_window.mp (h.inside (some i) ha)).1
  have h2 := (mem_window.mp (h.inside none hb)).1
  simp only [mul_zero] at he
  omega

end Digits

open Digits

/-- Lemma 5.2. The threshold and D do not depend on p. -/
def Lemma52 : Prop := ∀ k : ℕ, ∃ D : ℕ, 0 < D ∧ eventually52 k D

/-- Additional choices from the proof of 5.2, recorded separately. -/
def Lemma52Construction : Prop :=
  ∀ k : ℕ, let D := Nat.factorial (k + 1)
    ∃ p₀ : ℕ, 0 < p₀ ∧ ∀ p : ℕ, p₀ ≤ p → Nat.ModEq D p 1 →
      ∃ F : Fin k → Finset ℤ, Family52 k D p F (window (p + D))

theorem construction_to_52 (h : Lemma52Construction) : Lemma52 := by
  intro k
  obtain ⟨p₀, hp₀, hF⟩ := h k
  refine ⟨_, Nat.factorial_pos (k + 1), p₀, hp₀, ?_⟩
  intro p hp hm
  obtain ⟨F, hF'⟩ := hF p hp hm
  exact ⟨F, _, hF'⟩

/-- Lemma 5.3. Arbitrarily large periods, with one bad set before all digits and pairs. -/
def Lemma53 : Prop :=
  ∀ k M : ℕ, 0 < M → ∀ ξ : ℝ, 0 < ξ →
  ∀ N : ℕ, ∃ P : ℕ, N < P ∧ Nat.Coprime P M ∧
    ∃ (D : Kind k → Finset ℤ) (bad : Finset ℤ), Family53 k P ξ D bad

/-- Some extra properties of the product construction on p. 9. -/
def Lemma53Construction : Prop :=
  ∀ k M : ℕ, 0 < M → ∀ ξ : ℝ, 0 < ξ →
  ∀ N : ℕ, ∃ P : ℕ, N < P ∧ Nat.Coprime P M ∧
    Nat.ModEq M P 1 ∧ (∃ r : ℕ, P = r ^ 2) ∧
    ∃ (D : Kind k → Finset ℤ) (bad : Finset ℤ),
      Family53 k P ξ D bad ∧ 0 ∈ bad ∧
      ∀ i : Fin k, coversInt P (D (some i)) (D none)

theorem construction_to_53 (h : Lemma53Construction) : Lemma53 := by
  intro k M hM ξ hξ N
  obtain ⟨P, hP, hcop, _, _, D, bad, hD, _, _⟩ := h k M hM ξ hξ N
  exact ⟨P, hP, hcop, D, bad, hD⟩

end RO0001
