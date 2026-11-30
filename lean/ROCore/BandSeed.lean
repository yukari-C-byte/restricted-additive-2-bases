import ROCore.RegisteredPrice
import ROCore.PhysicalBoards

noncomputable section
namespace ROCore.Sampled.Layout
open Candidates Registered PhaseTable PhaseSampling RO0001 SlotStages Deployment Finset

attribute [local instance] Classical.propDecidable

private def intAddress (N : ℕ) : Address N ↪ ℤ :=
  ⟨fun i => i.val,fun a b h => Fin.ext (Int.ofNat_inj.mp (show (a.val:ℤ)=b.val from h))⟩

/-- Starting at the physical board registration selected by the common draw
and deletion experiment, build the seed with its price on the original scale.
Unretained targets and the heads of retained outer bands are counted exactly;
the same conservative convention is used on mixed bands. -/
theorem priced_bands {m k M N H J q p : ℕ} [NeZero M]
    {K : Type} [Field K] [Fintype K] [Fact p.Prime] [Algebra (ZMod p) K]
    (hK : Nat.card K=q^2) (hq : 0<q) (cop : p.Coprime M)
    (hN : N+1=(m+k)*M) (ω : Site M (m+k) → Bool)
    (lo : ℕ) (cap : M*lo + H*(J+1)*M ≤ 2*N+1)
    (law : CyclicLaw M) (slots : Bool × ZMod M → ZMod M → ℕ)
    (floorMean : Bool × ZMod M → ZMod M → ℝ)
    (total : ∀ z, ∑ c, slots z c = q^2+1)
    (allow : ∀ z c, 0 < slots z c → z.1 = false → allowed law z.2 c)
    (ε : ℝ) (hε : 0<ε) :
    let boards := board lo cap law slots floorMean total allow
    let G := goodBoards hN ω boards
    ∀ (keep : Finset G) (x : Outcome (2*N+1)),
      (∀ d : keep, Registration ((boards d.val).block hN ω hK (mem_filter.mp d.val.property).2) x) →
      ∃ m' : ℕ, ∃ seed : Transfer.CoarseSeed m' M M, ∀ w v : ℝ, 0≤w → 0≤v →
        seedPrice w v seed ≤ coarsePrice w v ε (realized (rowTest false) ω).card
          (realized (rowTest true) ω).card q N M
          (2*N+1-(retainedBands G keep false).card*J)
          (2*N+1-(retainedBands G keep true).card*J) := by
  classical
  intro boards G keep x table
  let blocks := fun d : keep => (boards d.val).block hN ω hK (mem_filter.mp d.val.property).2
  let omitted := fun t => (missing lo cap (retainedBands G keep t)).map (intAddress N)
  let mix := fun d : keep => d.val.val.1
  let phase := fun d : keep => d.val.val.2.2
  have separate (d e : keep) (hne : d≠e) (i j : Fin (J+1)) :
      (blocks d).addr i ≠ (blocks e).addr j := by
    apply flagged_separate lo cap d.val.val e.val.val _ i j
    intro h
    exact hne (Subtype.ext (Subtype.ext h))
  have cover t s (hs : s ∈ RO.J (2*N)) (hz : s ∉ omitted t) : ∃ d : keep, mix d=t ∧
      (∃ i, (((blocks d).addr i).val:ℤ)/2=s) ∧
      (mix d=false → ∃ i, (((blocks d).addr i).val:ℤ)/2=s-M) := by
    obtain ⟨s0,s1⟩ := mem_Icc.mp hs
    let a : Address N := ⟨s.toNat,by omega⟩
    have eq : (a.val:ℤ) = s := Int.toNat_of_nonneg s0
    have ok : a ∉ missing lo cap (retainedBands G keep t) := by
      intro h
      apply hz
      exact mem_map.mpr ⟨a,h,eq⟩
    obtain ⟨b,hb,j,here,prev⟩ := available lo cap _ a ok
    obtain ⟨d,hd⟩ := retained_iff.mp hb
    have et : mix d=t := congrArg Prod.fst hd
    have eb : d.val.val.2=b := congrArg Prod.snd hd
    have read (i : Fin (J+1)) : (((blocks d).addr i).val:ℤ)/2 =
        ((integerAddr lo cap b i).val:ℤ) := by
      change ((2*(integerAddr lo cap d.val.val.2 i).val+d.val.val.1.toNat:ℕ):ℤ)/2=_
      rw [eb]
      cases hh : d.val.val.1 <;> simp <;> omega
    exact ⟨d,et,⟨j.succ,(read _).trans ((congrArg (fun z : Address N => (z.val:ℤ)) here).trans eq)⟩,
      fun _ => ⟨j.castSucc,(read _).trans (by simpa only [eq] using prev)⟩⟩
  obtain ⟨m',s,price⟩ := priced_registration hK hq cop blocks table separate law mix phase
    (fun d => (boards d.val).marked hN ω hK (mem_filter.mp d.val.property).2)
    (fun d => (boards d.val).outer) omitted cover ε hε
  exact ⟨m',s,by simpa only [omitted,card_map,missing_card] using price⟩

#print axioms priced_bands
end ROCore.Sampled.Layout
