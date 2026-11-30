import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Assembly of all MC16.5 operator blocks in one labelled vector space.
All blocks may use one ambient E, since normalized_forms makes simultaneous
choices across any finite set of block and modified-end indices. -/
namespace RO0001.Blocks

variable {K E D V : Type*} [Field K] [AddCommGroup E] [Module K E]
abbrev Ambient (K E D : Type*) := (D → E) × ((D → E) × K)

variable (T : V → D → E →ₗ[K] E) (a : V → D → E)

/-- The scalar in the last coordinate is shared by all blocks. -/
def graph (v : V) : ((D → E) × K) →ₗ[K] Ambient K E D where
  toFun p := (p.1,(fun d => T v d (p.1 d) + p.2 • a v d,p.2))
  map_add' p q := by
    ext d <;> simp [add_smul,add_add_add_comm]
  map_smul' c p := by
    ext d <;> simp [smul_add,mul_smul]

theorem graph_injective (v : V) : Function.Injective (graph T a v) := by
  intro p q h
  exact Prod.ext (congrArg (fun (s : Ambient K E D) => s.1) h) (congrArg (fun (w : Ambient K E D) => w.2.2) h)

theorem graph_finrank [Finite D] [FiniteDimensional K E] (v : V) :
    Module.finrank K (LinearMap.range (graph T a v)) = Module.finrank K (D → E) + 1 := by
  rw [LinearMap.finrank_range_of_inj (graph_injective T a v),Module.finrank_prod,Module.finrank_self]

theorem ambient_finrank [Finite D] [FiniteDimensional K E] :
    Module.finrank K (Ambient K E D) = 2 * Module.finrank K (D → E) + 1 := by
  unfold Ambient
  rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_self]
  omega

/-- A single private block supplies the two local coordinates of an
intersection line; every other block has zero in both coordinate lists. -/
def privateVector [DecidableEq D] (d : D) (w z : E) : Ambient K E D :=
  (Pi.single d w,(Pi.single d z,0))

theorem intersection [DecidableEq D] (d : D) (left right : V) (w z : E)
    (own : ∀ (x : E) (c : K), T left d x + c • a left d = T right d x + c • a right d →
      c = 0 ∧ ∃ k : K, x = k • w)
    (line : T left d w = z)
    (foreign : ∀ e ≠ d, ∀ x, T left e x = T right e x → x = 0) :
    LinearMap.range (graph T a left) ⊓ LinearMap.range (graph T a right) ≤
      Submodule.span K {privateVector (K := K) d w z} := by
  rintro _ ⟨⟨p,rfl⟩,q,hq⟩
  have hpq : q = p := Prod.ext (congrArg (fun (s : Ambient K E D) => s.1) hq)
    (congrArg (fun (s : Ambient K E D) => s.2.2) hq)
  subst q
  have agree (e : D) : T left e (p.1 e) + p.2 • a left e =
      T right e (p.1 e) + p.2 • a right e :=
    congrArg (fun (s : Ambient K E D) => s.2.1 e) hq.symm
  obtain ⟨hc,k,hk⟩ := own (p.1 d) p.2 (agree d)
  have other (e : D) (he : e ≠ d) : p.1 e = 0 :=
    foreign e he _ (by simpa [hc] using agree e)
  apply Submodule.mem_span_singleton.mpr
  use k
  apply Prod.ext
  · ext e
    by_cases he : e = d
    · subst e; simpa [privateVector,graph] using hk.symm
    · simp [privateVector,graph,Pi.single_eq_of_ne he,other e he]
  · apply Prod.ext
    · ext e
      by_cases he : e = d
      · subst e; simp [privateVector,graph,hc,hk,line]
      · simp [privateVector,graph,Pi.single_eq_of_ne he,other e he,hc]
    · simp [privateVector,graph,hc]

end RO0001.Blocks

#print axioms RO0001.Blocks.graph_finrank
#print axioms RO0001.Blocks.ambient_finrank
#print axioms RO0001.Blocks.intersection

