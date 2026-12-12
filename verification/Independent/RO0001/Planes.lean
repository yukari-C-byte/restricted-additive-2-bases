import RO0001.Matching
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Lemma 4.2, p. 7. Distinguish the statement from the stronger construction. -/
set_option autoImplicit false
noncomputable section
namespace RO0001

abbrev Candidates (q : ℕ) (X B : Type) := B → Slot q → Finset (X × X)

namespace Blocks

variable {q : ℕ} {X B : Type} (A : Candidates q X B)

def incident (d : B) (s : Slot q) (x : X) : Prop :=
  ∃ e ∈ A d s, Edge.touches e x

/-- Unmatched vertices are singletons. The two incident edges need not be the same. -/
def sameGroup (d : B) (x y : X) : Prop :=
  x = y ∨ ∃ s, incident A d s x ∧ incident A d s y

structure Valid (G : SimpleGraph X) : Prop where
  adjacent : ∀ d s, ∀ e ∈ A d s, G.Adj e.1 e.2
  disjoint : ∀ d s t, ∀ e ∈ A d s, ∀ f ∈ A d t,
    (s, e) ≠ (t, f) → Edge.apart e f
  separate : ∀ d s, ∀ e ∈ A d s, ∀ d', d' ≠ d → ¬ sameGroup A d' e.1 e.2

def filled : Prop := ∀ d s, (A d s).Nonempty

/-- A registered edge cannot even meet two different alternatives of a common slot elsewhere. -/
theorem no_shared_slot {G : SimpleGraph X} (h : Valid A G) (d d' : B) (hne : d' ≠ d)
    (s t : Slot q) (e : X × X) (he : e ∈ A d s)
    (hu : incident A d' t e.1) (hv : incident A d' t e.2) : False :=
  h.separate d s e he d' hne (.inr ⟨t, hu, hv⟩)

end Blocks

/-- The basis is common to all blocks. Its first summand indexes disjoint pairs of
private coordinates; the second indexes every remaining coordinate. -/
abbrev Coord (B : Type) (r : ℕ) := (B × Fin 2) ⊕ Fin r

/-- Existence of the field, primal space, and the whole family of labels is part
of the conclusion. The label space is the actual linear dual V = Wᵛ. -/
structure Planes (q : ℕ) (X B : Type) where
  K : Type
  [fieldK : Field K]
  [finiteK : Finite K]
  orderK : Nat.card K = q ^ 2
  W : Type
  [addW : AddCommGroup W]
  [moduleW : Module K W]
  [finiteW : Finite W]
  [dimW : FiniteDimensional K W]
  [finiteDual : Finite (Module.Dual K W)]
  rest : ℕ
  basis : Basis (Coord B rest) K W
  slope : B → (Slot q ≃ Option K)
  P : X → Submodule K (Module.Dual K W)
  prices : ∀ x, price q (Nat.card ↥(P x)) (Nat.card (Module.Dual K W))

attribute [instance] Planes.fieldK Planes.finiteK Planes.addW Planes.moduleW
  Planes.finiteW Planes.dimW Planes.finiteDual

namespace Planes

variable {q : ℕ} {X B : Type} (L : Planes q X B)

abbrev V := Module.Dual L.K L.W

def axis (d : B) (i : Fin 2) : L.W := L.basis (.inl (d, i))

def plane (d : B) : Submodule L.K L.W :=
  Submodule.span L.K (Set.range (L.axis d))

/-- The projective directions (0,1) and (1,m) in the private plane. -/
def generator (d : B) (s : Slot q) : L.W :=
  match L.slope d s with
  | none => L.axis d 1
  | some m => L.axis d 0 + m • L.axis d 1

def line (d : B) (s : Slot q) : Submodule L.K L.W :=
  Submodule.span L.K {L.generator d s}

def kills (d : B) (s : Slot q) (φ : L.V) : Prop := φ (L.generator d s) = 0

theorem kills_iff (d : B) (s : Slot q) (φ : L.V) :
    L.kills d s φ ↔ φ ∈ (L.line d s).dualAnnihilator := by
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · intro h w hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_smul, show φ (L.generator d s) = 0 from h, smul_zero]
  · exact fun h => h _ (Submodule.mem_span_singleton_self _)

def reads (d : B) (φ : L.V) : Fin 2 → L.K := fun i => φ (L.axis d i)

def realizes (e : X × X) (φ : L.V) : Prop :=
  Edge.realizes (fun x => ↑(L.P x)) e φ

/-- No hidden restrictions on dual coordinates. This also covers other blocks' entries. -/
theorem extend (f : Coord B L.rest → L.K) :
    ∃ φ : L.V, ∀ i, φ (L.basis i) = f i :=
  ⟨L.basis.constr L.K f, L.basis.constr_basis L.K f⟩

/-- Choose a direction before receiving the remaining entries of the functional. -/
def pick (d : B) (z : Fin 2 → L.K) : Slot q := by
  classical
  exact (L.slope d).symm (if z 1 = 0 then none else some (-(z 0) / z 1))

theorem pick_kills (d : B) (z : Fin 2 → L.K) (φ : L.V) (h : L.reads d φ = z) :
    L.kills d (L.pick d z) φ := by
  classical
  have h0 : φ (L.axis d 0) = z 0 := congrFun h 0
  have h1 : φ (L.axis d 1) = z 1 := congrFun h 1
  by_cases hz : z 1 = 0
  · simp [kills, generator, pick, hz, h1]
  · simp [kills, generator, pick, hz, map_add, map_smul, h0, h1, div_mul_cancel₀ _ hz]

/-- Text of the lemma. The first clause also covers lines not returned by the selector. -/
def serves (A : Candidates q X B) : Prop :=
  (∀ d s, ∀ e ∈ A d s, ∀ φ : L.V, L.kills d s φ → L.realizes e φ) ∧
  ∃ choose : B → (Fin 2 → L.K) → Slot q, ∀ d z, ∀ φ : L.V, L.reads d φ = z →
    L.kills d (choose d z) φ ∧ ∀ e ∈ A d (choose d z), L.realizes e φ

/-- The proof supplies dimensions, annihilators, the exact intersection and equality
with the whole hyperplane. These extra assertions are kept out of serves. -/
def exactConstruction (A : Candidates q X B) : Prop :=
  ∃ (h : ℕ) (U : X → Submodule L.K L.W),
    Module.finrank L.K L.W = 2 * h + 1 ∧
    Module.finrank L.K L.V = 2 * h + 1 ∧
    (∀ x, Module.finrank L.K ↥(L.P x) = h ∧
      Module.finrank L.K ↥(U x) = h + 1 ∧ L.P x = (U x).dualAnnihilator) ∧
    (∀ d, Module.finrank L.K ↥(L.plane d) = 2) ∧
    (∀ d s, Module.finrank L.K ↥(L.line d s) = 1 ∧ L.line d s ≤ L.plane d) ∧
    ∀ d s, ∀ e ∈ A d s,
      U e.1 ⊓ U e.2 = L.line d s ∧
      ∀ φ : L.V, L.realizes e φ ↔ L.kills d s φ

theorem exact_serves {A : Candidates q X B} (h : L.exactConstruction A) : L.serves A := by
  obtain ⟨_, _, _, _, _, _, _, he⟩ := h
  have each : ∀ d s, ∀ e ∈ A d s, ∀ φ : L.V, L.kills d s φ → L.realizes e φ :=
    fun d s e hem φ => ((he d s e hem).2 φ).mpr
  refine ⟨each, L.pick, ?_⟩
  intro d z φ hr
  have hk := L.pick_kills d z φ hr
  exact ⟨hk, fun e hem => each d _ e hem φ hk⟩

/-- With a candidate in every slot the selected slot is usable, even if the
actual edge is chosen after the private coordinates have been read. -/
theorem usable {A : Candidates q X B} (h : L.serves A) (ha : Blocks.filled A)
    (d : B) (z : Fin 2 → L.K) :
    ∃ s, (A d s).Nonempty ∧ ∀ φ : L.V, L.reads d φ = z →
      L.kills d s φ ∧ ∀ e ∈ A d s, L.realizes e φ := by
  obtain ⟨choose, hc⟩ := h.2
  exact ⟨choose d z, ha d _, hc d z⟩

end Planes

/-- Lemma 4.2, the per-candidate assertion and the two-coordinate selector. -/
def Lemma42 : Prop :=
  ∀ q : ℕ, IsPrimePow q →
  ∀ (X B : Type) [Finite X] [Finite B] (G : SimpleGraph X)
    (A : Candidates q X B), Blocks.Valid A G →
    ∃ L : Planes q X B, L.serves A

/-- Proof-level strengthening, not an assumption in Lemma42. -/
def Lemma42Exact : Prop :=
  ∀ q : ℕ, IsPrimePow q →
  ∀ (X B : Type) [Finite X] [Finite B] (G : SimpleGraph X)
    (A : Candidates q X B), Blocks.Valid A G →
    ∃ L : Planes q X B, L.exactConstruction A

theorem exact_to_42 (h : Lemma42Exact) : Lemma42 := by
  intro q hq X B _ _ G A ha
  obtain ⟨L, he⟩ := h q hq X B G A ha
  exact ⟨L, L.exact_serves he⟩

end RO0001
