import ROCore.SampledEdges
import ROCore.CandidateGeometry

noncomputable section
namespace ROCore.Candidates
open MeasureTheory Set Finset PhaseSampling Sampled CrossCollisions

/-- Restricting a finite independent draw to an embedded collection of
coordinates gives exactly the product of those marginals. -/
theorem coordinate_law {I T : Type*} [Fintype I] [Fintype T] (e : I ↪ T)
    (μ : T → Measure Bool) [∀ j, IsProbabilityMeasure (μ j)] :
    MeasurePreserving (fun x : T → Bool => x ∘ e) (Measure.pi μ) (Measure.pi (fun i => μ (e i))) := by
  classical
  have hm : Measurable (fun x : T → Bool => x ∘ e) :=
    measurable_pi_lambda _ (fun i => measurable_pi_apply (e i))
  refine ⟨hm,(Measure.pi_eq (fun s hs => ?_)).symm⟩
  let B := fun j => if h : ∃ i, e i=j then s h.choose else univ
  have choose (i : I) : B (e i) = s i := by
    have h : ∃ a, e a = e i := ⟨i,rfl⟩
    simp [B,h,e.injective h.choose_spec]
  have eq : (fun x : T → Bool => x ∘ e) ⁻¹' (univ.pi s) = univ.pi B := by
    ext x
    constructor
    · intro hx j _
      dsimp [B]
      split
      next h =>
        exact Eq.mp (congrArg (fun t => x t ∈ s h.choose) h.choose_spec) (hx h.choose (mem_univ _))
      next => exact mem_univ _
    · intro hx i _
      simpa only [choose] using hx (e i) (mem_univ _)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),eq,Measure.pi_pi]
  calc
    _ = ∏ j ∈ Finset.univ.image e, μ j (B j) := by
      symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro j _ hj
      have hn : ¬ ∃ i, e i=j := by simpa using hj
      simp only [B,dif_neg hn,measure_univ]
    _ = _ := by rw [Finset.prod_image e.injective.injOn]; simp only [choose]

variable {M W N : ℕ} [NeZero M]

private def windowEquiv (W : ℕ) : (window W) ≃ Fin W where
  toFun u := ⟨u.val.toNat,by have := Finset.mem_Ico.mp u.property; omega⟩
  invFun i := ⟨(i.val:ℤ),Finset.mem_Ico.mpr ⟨by positivity,by exact_mod_cast i.isLt⟩⟩
  left_inv u := Subtype.ext (Int.toNat_of_nonneg (Finset.mem_Ico.mp u.property).1)
  right_inv _ := Fin.ext (by simp)

private def residueEquiv (M : ℕ) [NeZero M] : ZMod M ≃ Fin M where
  toFun s := ⟨s.val,s.val_lt⟩
  invFun i := i.val
  left_inv := ZMod.natCast_zmod_val
  right_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)

def physicalEquiv (hN : N+1 = W*M) : ZMod M × (window W) ≃ Fin (N+1) :=
  (Equiv.prodComm ..).trans (((windowEquiv W).prodCongr (residueEquiv M)).trans
    (finProdFinEquiv.trans (finCongr hN.symm)))

theorem physical_value (hN : N+1 = W*M) (s : ZMod M) (u : window W) :
    ((physicalEquiv hN (s,u)).val:ℤ) = site u.val s := by
  change ((s.val+M*u.val.toNat:ℕ):ℤ) = _
  push_cast
  rw [Int.toNat_of_nonneg (Finset.mem_Ico.mp u.property).1]
  unfold site
  omega

def rowIndex (hN : N+1 = W*M) (tag : Bool) : Fin (N+1) ↪ Site M W :=
  ⟨fun a => (tag,(physicalEquiv hN).symm a), fun _ _ he =>
    (physicalEquiv hN).symm.injective (congrArg Prod.snd he)⟩

/-- The geometric collision estimate holds on the same full two-row draw as
the per-color quota events. The projection decodes each integer site to its
unique (residue,coarse position) in the specified row. -/
theorem sampled_collision {J : ℕ} (hN : N+1 = W*M) (μ : Site M W → Measure Bool)
    [∀ j, IsProbabilityMeasure (μ j)] (addr : Fin J → ℤ) (K : ℝ) (hK : 0 ≤ K)
    (hp : ∀ a, (μ (rowIndex hN false a)).real {true} ≤ K/Real.sqrt (N+1)) :
    (Measure.pi μ).real {ω | ¬ Clean addr (fun _ => {true}) (ω ∘ rowIndex hN false)} ≤
      blockConstant J K/Real.sqrt (N+1) := by
  classical
  let e := rowIndex hN false
  let bad := ⋃ z : Pattern J, patternEvent (fun _ : Fin (N+1) => ({true} : Set Bool)) addr z
  have event : {ω : Site M W → Bool | ¬ Clean addr (fun _ => {true}) (ω ∘ e)} =
      (fun ω => ω ∘ e) ⁻¹' bad := by ext ω; exact not_not
  rw [event,measureReal_def,← Measure.map_apply (coordinate_law e μ).measurable
    (Set.toFinite bad).measurableSet,(coordinate_law e μ).map_eq]
  exact block_collision_probability _ _ addr K hK hp

#print axioms coordinate_law
#print axioms physical_value
#print axioms sampled_collision
end ROCore.Candidates
