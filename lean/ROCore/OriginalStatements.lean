import ROCore.Targets

noncomputable section
namespace ROCore
open Filter Topology Asymptotics

/-- Every point of an exact rectangular sum basis lies in the half-box:
its double belongs to the target rectangle. -/
theorem exact_rect_iff (n h : ℕ) (A : Finset RO.Point) :
    RO.Height.BasisH n h A ↔ RO.PSum A A = RO.J (2*n) ×ˢ RO.J (2*h) := by
  refine ⟨And.right,fun exactSum => ⟨?_,exactSum⟩⟩
  intro p hp
  have doubled : (p.1+p.1,p.2+p.2) ∈ RO.PSum A A :=
    RO.mem_PSum.mpr ⟨p,hp,p,hp,rfl⟩
  rw [exactSum] at doubled
  simp only [RO.J,Finset.mem_product,Finset.mem_Icc,Nat.cast_mul,Nat.cast_ofNat] at doubled ⊢
  omega

private theorem sqrt_remainder {f : ℕ → ℝ} {t : ℝ}
    (h : Tendsto (fun n : ℕ => f n / Real.sqrt n) atTop (𝓝 t)) :
    (fun n : ℕ => f n - t*Real.sqrt n) =o[atTop] (fun n : ℕ => Real.sqrt n) := by
  have nonzero : ∀ᶠ n : ℕ in atTop, Real.sqrt n ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (Real.sqrt_pos.mpr (by exact_mod_cast hn : (0:ℝ)<n)).ne'
  apply isLittleO_of_tendsto' (nonzero.mono (fun _ hn h => (hn h).elim))
  have limit := h.sub (tendsto_const_nhds (x := t) (f := (atTop : Filter ℕ)))
  rw [sub_self] at limit
  refine limit.congr' ?_
  filter_upwards [nonzero] with n hn
  simp [sub_div,hn]

/-- M16-09 in the additive small-o notation used in the frozen statement. -/
theorem height_remainders (h : HeightLimits) :
    ((fun n : ℕ => (K4 n:ℝ)-T 2 1*Real.sqrt n) =o[atTop] (fun n : ℕ => Real.sqrt n)) ∧
    ((fun n : ℕ => (K6 n:ℝ)-T 2 2*Real.sqrt n) =o[atTop] (fun n : ℕ => Real.sqrt n)) :=
  ⟨sqrt_remainder h.1,sqrt_remainder h.2⟩

#print axioms exact_rect_iff
#print axioms height_remainders
end ROCore
