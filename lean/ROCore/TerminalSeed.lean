import ROCore.BandSeed
import ROCore.PlannedDraw
import ROCore.SquarePrice
import ROCore.MacroLoss
import ROCore.RowTolerance

noncomputable section
namespace ROCore
open Sampled Sampled.Layout Deployment PhaseTable
open scoped NNReal BigOperators

/-- One finite physical seed meets both row budgets for the given measures
and tolerance, including the separate repair charges. -/
theorem finite_row_seed (μ ν : FM) (hf : Feasible μ ν) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m M K : ℕ, 0 < M ∧ ∃ s : Transfer.CoarseSeed m M K,
      seedPrice 1 0 s ≤ μ.mass+δ ∧ seedPrice 0 1 s ≤ ν.mass+δ := by
  classical
  obtain ⟨η,hη,tolA,tolB⟩ := row_tolerance μ.mass ν.mass δ hδ
  let c : ℝ≥0 := ⟨1+η,by linarith⟩
  have hc : 1 < c := by change (1:ℝ) < 1+η; linarith
  obtain ⟨M,nonzero,law,B,D,massB,massD,supported,_,splitRow,amp⟩ := phase_measure_split μ ν hf c hc
  have hM := NeZero.pos M
  obtain ⟨h,hh,ρ,hρ,geom⟩ := choose_geometry η hη
  let J := h
  have small := geom h J le_rfl le_rfl ρ le_rfl
  obtain ⟨q,prime,cop,K,field,fintype,algebra,hK,slots,floor,total,allow,n₁,draw⟩ :=
    planned_draw hf law c c hc.le hc amp B D splitRow (fun r => (supported r).1)
      (fun r => (supported r).2) massB massD h (J+1) hh ρ η hρ hη
  have hq := prime.out.pos
  obtain ⟨n₂,boundary⟩ := square_boundary M hM hη
  let n := n₁+n₂+J+1
  let k := n^2
  let m := h*k
  let N := (m+k)*M-1
  have npos : 0 < n := by dsimp [n]; omega
  have kpos : 0 < k := pow_pos npos _
  have kJ : J+1 ≤ k := (show J+1 ≤ n by dsimp [n]; omega).trans
    (show n ≤ n^2 by nlinarith)
  have hN : N+1=(m+k)*M := Nat.sub_add_cancel (Nat.mul_pos (by omega) hM)
  have hi : first k ≤ 2*m := (Nat.sub_le (2*k) 2).trans
    (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left k hh))
  let H := count m k J
  let cap := fits (J := J) hN kpos hi
  let boards := board (first k) cap law slots floor total allow
  obtain ⟨ω,oa,ob,x,keep,los,⟨table⟩⟩ := draw n (by dsimp [n]; omega) N hN
    (Bool × Band M H) boards (fun _ => rfl) (fun _ => rfl)
    (fun i j => interior hi i.2 j)
  let G := goodBoards hN ω boards
  obtain ⟨w,s,priced⟩ := priced_bands (p := q) hK hq cop hN ω (first k) cap law slots
    floor total allow η hη keep x table
  have loss := uniform_missing (h := h) (J := J) (m := m) rfl hh kJ hN hi G keep ρ η hρ.le small
    (by simpa only [Nat.cast_add,Nat.cast_one,Finset.card_compl] using los)
  simp only [missing_card] at loss
  have priceA := square_row_bound hM hq hN c c μ.mass.coe_nonneg hη.le oa.le
  have priceB := square_row_bound hM hq hN c c ν.mass.coe_nonneg hη.le ob.le
  obtain ⟨fixed,unit⟩ := boundary n (by dsimp [n]; omega) h N hN
  have z : ((max (2*N+1-(retainedBands G keep false).card*J)
      (2*N+1-(retainedBands G keep true).card*J) : ℕ):ℝ) ≤ η*(N+M:ℕ) := by
    rw [Nat.cast_max,Nat.cast_add]
    exact max_le (loss false) (loss true)
  have both (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :=
    (priced u v hu hv).trans (coarse_price_le hu hv hη.le hq (show 0 < N+M by omega)
      priceA priceB z fixed unit)
  exact ⟨w,M,M,hM,s,(both 1 0 zero_le_one le_rfl).trans (by simpa only [one_mul,zero_mul,add_zero,c] using tolA),
    (both 0 1 le_rfl zero_le_one).trans (by simpa only [one_mul,zero_mul,zero_add,c] using tolB)⟩

#print axioms finite_row_seed
end ROCore
