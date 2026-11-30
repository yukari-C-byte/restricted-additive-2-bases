import ROCore.CandidateDraw
import ROCore.SampledChoice

noncomputable section
namespace ROCore.Sampled
open MeasureTheory Set PhaseSampling Candidates CrossCollisions
open scoped NNReal ENNReal BigOperators

/-- Data common to every address of a block. A zero allocation never fails. -/
structure BlockQuota (M J : ℕ) [NeZero M] where
  tag : Bool
  phase : ZMod M
  coarse : Fin J → ℤ
  slots : ZMod M → ℕ
  floorMean : ZMod M → ℝ

variable {M J V m k : ℕ} [NeZero M]

def BlockQuota.short (b : BlockQuota M J) (a : Fin J) (r : ZMod M) :
    Set (Site M (m+k) → Bool) :=
  {ω | (realized (test (W := m+k) (b := b.coarse a-carry b.phase r)
    b.tag r (b.phase-r)) ω).card < b.slots r}

def BlockQuota.target (b : BlockQuota M J) (a : Fin J) : ℤ :=
  2 * site (b.coarse a) b.phase + b.tag.toNat

def BlockQuota.bad (b : BlockQuota M J) (index : Fin (V+1) ↪ Site M (m+k)) :
    Set (Site M (m+k) → Bool) :=
  {ω | ¬ Clean b.target (fun _ => {true}) (ω ∘ index)} ∪
    ⋃ a : Fin J, ⋃ r : ZMod M, b.short a r

def BlockQuota.error (b : BlockQuota M J) (e K : ℝ) (V : ℕ) : ℝ :=
  blockConstant J K / Real.sqrt (V+1) +
    ∑ _ : Fin J, ∑ r : ZMod M, if b.slots r = 0 then 0 else 1/(e^2*b.floorMean r)

/-- The collision and quota bounds hold in the same two-row product law.
The embedding may interleave the outer and middle physical coordinates. -/
theorem block_error (b : BlockQuota M J) (index : Fin (V+1) ↪ Site M (m+k))
    (hk : 0 < k) (L : ℝ≥0) (B D : ZMod M → FM)
    (valid : ∀ j, prob (m := m) (k := k) L B D j ≤ 1)
    (hB : ∀ r, Supported (B r).toMeasure) (hD : ∀ r, Supported (D r).toMeasure)
    (e K : ℝ) (he : 0 < e) (hK : 0 ≤ K)
    (cap : ∀ j, (prob L B D (index j)).toReal ≤ K / Real.sqrt (V+1))
    (supply : ∀ r, b.slots r ≠ 0 →
      (b.tag = true ∨ r ≠ b.phase-r) ∧ 0 < b.floorMean r ∧
      (b.slots r : ℝ) ≤ (1-e)*b.floorMean r ∧ ∀ a,
      b.floorMean r ≤ (load m k L B (if b.tag then D else B) b.phase r (b.coarse a)).toReal) :
    (Measure.pi (siteLaw (m := m) (k := k) L B D)).real (b.bad index) ≤ b.error e K V := by
  classical
  let μj := siteLaw (m := m) (k := k) L B D
  haveI (j) : IsProbabilityMeasure (μj j) := coin_prob _ (valid j)
  let P := Measure.pi μj
  have coll : P.real {ω | ¬ Clean b.target (fun _ => {true}) (ω ∘ index)} ≤
      blockConstant J K / Real.sqrt (V+1) := by
    let event := ⋃ z : Pattern J, patternEvent (fun _ : Fin (V+1) => ({true} : Set Bool)) b.target z
    have eq : {ω : Site M (m+k) → Bool | ¬ Clean b.target (fun _ => {true}) (ω ∘ index)} =
        (fun ω => ω ∘ index) ⁻¹' event := by ext ω; exact not_not
    rw [eq,measureReal_def,← Measure.map_apply (coordinate_law index μj).measurable
      (Set.toFinite event).measurableSet,(coordinate_law index μj).map_eq]
    exact block_collision_probability _ _ b.target K hK (fun j => by
      simpa only [μj,siteLaw,measureReal_def,coin_true] using cap j)
  have short (a : Fin J) (r : ZMod M) : P.real (b.short (m := m) (k := k) a r) ≤
      if b.slots r = 0 then 0 else 1/(e^2*b.floorMean r) := by
    split_ifs with h
    · simp [BlockQuota.short,h]
    · obtain ⟨sep,pos,q,mean⟩ := supply r h
      apply quota_error hk L B D valid b.tag b.phase r (b.coarse a) sep (hB _) _ _ _ e pos he (mean a) q
      split <;> first | apply hD | apply hB
  change P.real (_ ∪ _) ≤ _ + _
  apply (measureReal_union_le _ _).trans (add_le_add coll ?_)
  apply (measureReal_iUnion_fintype_le _).trans
  apply Finset.sum_le_sum
  intro a _
  exact (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun r _ => short a r)

/-- One sample pays both physical row costs and bounds the number of blocks
with any actual quota shortfall or geometric collision in either layer. -/
theorem shared_blocks {I : Type*} [Fintype I] (blocks : I → BlockQuota M J)
    (index : Fin (V+1) ↪ Site M (m+k)) (hk : 0 < k)
    (L c : ℝ≥0) (B D : ZMod M → FM) (μ ν : FM)
    (valid : ∀ j, prob (m := m) (k := k) L B D j ≤ 1)
    (hB : ∀ r, Supported (B r).toMeasure) (hD : ∀ r, Supported (D r).toMeasure)
    (massB : (∑ r, (B r).toMeasure) = c • μ.toMeasure)
    (massD : (∑ r, (D r).toMeasure) = c • ν.toMeasure)
    (d f R e K : ℝ) (hd : 0 < d) (hf : 0 < f) (hR : 0 < R) (he : 0 < e) (hK : 0 ≤ K)
    (cap : ∀ j, (prob L B D (index j)).toReal ≤ K / Real.sqrt (V+1))
    (supply : ∀ i r, (blocks i).slots r ≠ 0 →
      let b := blocks i
      (b.tag = true ∨ r ≠ b.phase-r) ∧ 0 < b.floorMean r ∧
      (b.slots r : ℝ) ≤ (1-e)*b.floorMean r ∧ ∀ a,
      b.floorMean r ≤ (load m k L B (if b.tag then D else B) b.phase r (b.coarse a)).toReal)
    (budget : (↑(L*c):ℝ)*μ.mass/d^2 + (↑(L*c):ℝ)*ν.mass/f^2 +
      (∑ i, (blocks i).error e K V)/R < 1) :
    ∃ ω : Site M (m+k) → Bool,
      ((realized (rowTest false) ω).card : ℝ) < (↑(L*c):ℝ)*μ.mass+d ∧
      ((realized (rowTest true) ω).card : ℝ) < (↑(L*c):ℝ)*ν.mass+f ∧
      (badCount (fun i => (blocks i).bad index) ω : ℝ) < R :=
  two_row_seed hk L c B D μ ν valid hB hD massB massD d f R hd hf hR _ _
    (fun i => block_error (blocks i) index hk L B D valid hB hD e K he hK cap (supply i)) budget

#print axioms block_error
#print axioms shared_blocks
end ROCore.Sampled

