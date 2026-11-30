import ROCore.PhaseSampling
import ROCore.SampledMoments

/-! Bernoulli trials on row-tagged physical sites. One oriented phase pair
and one actual target give a matching with independent edge indicators. -/
noncomputable section
namespace ROCore.Sampled
open Set MeasureTheory PhaseSampling PhaseTable Quantization
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {M : ℕ} [NeZero M]

def window (W : ℕ) := Finset.Ico (0:ℤ) (W:ℤ)
abbrev Site (M W : ℕ) := Bool × ZMod M × (window W)

def prob {m k : ℕ} (L : ℝ≥0) (B D : ZMod M → FM) (j : Site M (m+k)) : ℝ≥0∞ :=
  intensity m k L (if j.1 then D else B) j.2.1 j.2.2

def siteLaw {m k : ℕ} (L : ℝ≥0) (B D : ZMod M → FM) (j : Site M (m+k)) : Measure Bool :=
  coin (prob (m := m) (k := k) L B D j)

def edges (W : ℕ) (b : ℤ) : Finset ℤ :=
  (window W).filter fun u => b-u ∈ window W

def leftSite {W : ℕ} {b : ℤ} (r : ZMod M) (u : edges W b) : Site M W :=
  (false,r,⟨u, (Finset.mem_filter.mp u.property).1⟩)

def rightSite {W : ℕ} {b : ℤ} (tag : Bool) (s : ZMod M) (u : edges W b) : Site M W :=
  (tag,s,⟨b-u, (Finset.mem_filter.mp u.property).2⟩)

def test {W : ℕ} {b : ℤ} (tag : Bool) (r s : ZMod M) (u : edges W b) : Finset (Site M W) :=
  {leftSite r u, rightSite tag s u}

theorem endpoint_sum {W : ℕ} (tag : Bool) (r t : ZMod M) (a : ℤ) (u : edges W (a-carry t r)) :
    let j := leftSite r u
    let j' := rightSite tag (t-r) u
    site j.2.2.val j.2.1 + site j'.2.2.val j'.2.1 = site a t :=
  (site_sum_iff t r a u _).mpr rfl

private theorem cross_ne {W : ℕ} {b : ℤ} {tag : Bool} {r s : ZMod M} (sep : tag = true ∨ r ≠ s)
    (u v : edges W b) : leftSite r u ≠ rightSite tag s v := by
  intro eq
  rcases sep with h | h
  · have hh := congrArg Prod.fst eq
    simp [leftSite,rightSite,h] at hh
  · exact h (congrArg (fun j : Site M W => j.2.1) eq)

theorem matching_disjoint {W : ℕ} {b : ℤ} {tag : Bool} {r s : ZMod M}
    (sep : tag = true ∨ r ≠ s) (u v : edges W b) (hne : u ≠ v) :
    Disjoint (test tag r s u) (test tag r s v) := by
  apply Finset.disjoint_left.mpr
  intro j hj hv
  simp only [test, Finset.mem_insert,Finset.mem_singleton] at hj hv
  rcases hj with h|h <;> rcases hv with e|e
  · exact hne (Subtype.ext (congrArg (fun i : Site M W => i.2.2.val) (h.symm.trans e)))
  · exact cross_ne sep u v (h.symm.trans e)
  · exact cross_ne sep v u (e.symm.trans h)
  · have H := congrArg (fun i : Site M W => i.2.2.val) (h.symm.trans e)
    change b-u.val=b-v.val at H
    exact hne (Subtype.ext (by omega))

theorem outside (m : ℕ) {k : ℕ} (hk : 0 < k) (L : ℝ≥0)
    (R : ZMod M → FM) (s : ZMod M) (hs : Supported (R s).toMeasure) (u : ℤ)
    (hu : u ∉ window (m+k)) : intensity m k L R s u = 0 := by
  have hn : u ∉ Icc (0:ℤ) ((m:ℤ)+k-1) := by
    intro hi
    apply hu
    rcases hi with ⟨l,v⟩
    change u ∈ Finset.Ico _ _
    exact Finset.mem_Ico.mpr ⟨l,by push_cast; omega⟩
  have null := ae_iff.mp (boxRow_supported m hk hs)
  have sub : {u} ⊆ (Icc (0:ℤ) ((m:ℤ)+k-1))ᶜ := singleton_subset_iff.mpr hn
  simp [intensity,measure_mono_null sub null]

/-- The infinite expression for the intensity equals a finite sum on the
available physical aperture, including the possible carry. -/
theorem finite_load {m k : ℕ} (hk : 0 < k) (L : ℝ≥0) (B D : ZMod M → FM)
    (r t : ZMod M) (a : ℤ) (hB : Supported (B r).toMeasure) (hD : Supported (D (t-r)).toMeasure) :
    load m k L B D t r a = ∑ u : edges (m+k) (a-carry t r),
      intensity m k L B r u * intensity m k L D (t-r) (a-carry t r-u) := by
  classical
  let f := fun u : ℤ => intensity m k L B r u * intensity m k L D (t-r) (a-carry t r-u)
  change (∑' u, f u) = ∑ u : edges (m+k) (a-carry t r), f u
  rw [Finset.sum_coe_sort]
  apply tsum_eq_sum
  intro u hu
  dsimp only [f]
  by_cases h : u ∈ window (m+k)
  · have hv : a-carry t r-u ∉ window (m+k) := fun hv => hu (Finset.mem_filter.mpr ⟨h,hv⟩)
    rw [outside m hk L D _ hD _ hv,mul_zero]
  · rw [outside m hk L B _ hB _ h,zero_mul]

/-- For an actual Bernoulli draw, the mean number of surviving edges equals
the proved deterministic load and the probability of a shortfall is bounded
by that same mean divided by the squared margin. -/
theorem sampled_color {m k : ℕ} (hk : 0 < k) (L : ℝ≥0) (B D : ZMod M → FM)
    (valid : ∀ j, prob (m := m) (k := k) L B D j ≤ 1) (tag : Bool) (t r : ZMod M) (a : ℤ)
    (sep : tag = true ∨ r ≠ t-r) (hB : Supported (B r).toMeasure)
    (hD : Supported ((if tag then D else B) (t-r)).toMeasure) (δ : ℝ) (hδ : 0 < δ) :
    let P := Measure.pi (siteLaw (m := m) (k := k) L B D)
    let T := test (W := m+k) (b := a-carry t r) tag r (t-r)
    let z := (load m k L B (if tag then D else B) t r a).toReal
    avg P (fun ω => ((realized T ω).card:ℝ)) = z ∧
      P.real {ω | ((realized T ω).card:ℝ) ≤ z-δ} ≤ z/δ^2 := by
  classical
  let μ := siteLaw (m := m) (k := k) L B D
  let P := Measure.pi μ
  let T := test (W := m+k) (b := a-carry t r) tag r (t-r)
  let R := if tag then D else B
  haveI (j) : IsProbabilityMeasure (μ j) := coin_prob _ (valid j)
  have bit (j) : (μ j).real {true} = (prob (m := m) (k := k) L B D j).toReal := by
    simp only [μ,siteLaw,measureReal_def,coin_true]
  have he (u : edges (m+k) (a-carry t r)) :
      P.real (hits (T u)) =
      (intensity m k L B r u * intensity m k L R (t-r) (a-carry t r-u)).toReal := by
    rw [hit_prob]
    dsimp only [T,test]
    rw [Finset.prod_insert (by
      simpa only [Finset.mem_singleton] using cross_ne sep u u),Finset.prod_singleton,bit,bit,
      ENNReal.toReal_mul]
    rfl
  have H (u : edges (m+k) (a-carry t r)) :
      intensity m k L B r u * intensity m k L R (t-r) (a-carry t r-u) ≠ ⊤ := by
    apply ENNReal.mul_ne_top
    · exact ((valid (leftSite r u)).trans_lt ENNReal.one_lt_top).ne
    · exact ((valid (rightSite tag (t-r) u)).trans_lt ENNReal.one_lt_top).ne
  have mean : ∑ u, P.real (hits (T u)) = (load m k L B R t r a).toReal := by
    rw [finite_load hk L B R r t a hB hD,ENNReal.toReal_sum (fun u _ => H u)]
    exact Finset.sum_congr rfl fun u _ => he u
  change avg P _ = _ ∧ P.real _ ≤ _
  rw [← mean]
  refine ⟨?_, count_shortfall μ T (matching_disjoint sep) δ hδ⟩
  convert count_mean μ T using 1
  · dsimp only [P,T]
    congr 1 <;> apply Subsingleton.elim
  · simp only [P,hit_prob]

#print axioms endpoint_sum
#print axioms matching_disjoint
#print axioms finite_load
#print axioms sampled_color
end ROCore.Sampled
