import ROCore.StockPrice
import ROCore.RegisteredRows

noncomputable section
namespace ROCore.Registered
open Candidates Sampled PhaseTable RO0001 SlotStages PrivateCoordinates Deployment Finset

/-- Every retained target has its actual mixed board, or its adjacent pair
of addresses in a single outer board. All groups and fibers are constructed
here from this same registered sample. -/
theorem priced_registration {M W N p q : ℕ} [NeZero M] {K D : Type}
    [Field K] [Finite K] [Finite D] [Fact p.Prime] [Algebra (ZMod p) K]
    (hK : Nat.card K=q^2) (hq : 0<q) (cop : p.Coprime M)
    {hN : N+1=W*M} {ω : Site M W → Bool} {x : Outcome (2*N+1)}
    (blocks : D → DrawBlock K hN ω) (table : ∀ d, Registration (blocks d) x)
    (separate : ∀ d e, d ≠ e → ∀ i j, (blocks d).addr i ≠ (blocks e).addr j)
    (law : CyclicLaw M) (mix : D → Bool) (phase : D → ZMod M)
    (marked : ∀ d, Marked (blocks d) (mix d) (phase d))
    (allow : ∀ d c, 0 < (blocks d).quota c → mix d=false → PhaseSampling.allowed law (phase d) c)
    (missing : Bool → Finset ℤ)
    (cover : ∀ t s, s ∈ RO.J (2*N) → s ∉ missing t → ∃ d, mix d=t ∧
      (∃ i, (((blocks d).addr i).val:ℤ)/2=s) ∧
      (mix d=false → ∃ i, (((blocks d).addr i).val:ℤ)/2=s-M))
    (ε : ℝ) (hε : 0<ε) :
    ∃ m : ℕ, ∃ seed : Transfer.CoarseSeed m M M, ∀ w v : ℝ, 0≤w → 0≤v →
      seedPrice w v seed ≤ coarsePrice w v ε (realized (rowTest false) ω).card
        (realized (rowTest true) ω).card q N M (missing false).card (missing true).card := by
  classical
  let k := (2*N+1)+1+M
  let long : Vertex N ↪ Fin k := ⟨fun v => ⟨v.val,by have := v.isLt; dsimp [k]; omega⟩,
    fun a b h => Fin.ext (congrArg (fun z : Fin k => z.val) h)⟩
  let colors : ZMod M ↪ Fin k := ⟨fun v => ⟨v.val,by have := v.val_lt; dsimp [k]; omega⟩,
    fun a b h => ZMod.val_injective M (congrArg (fun z : Fin k => z.val) h)⟩
  let A := occupied hN ω false
  let B := occupied hN ω true
  have stock (t : Bool) s (hs : s ∈ RO.J (2*N)) (hz : s ∉ missing t) :
      Stock (registeredSlots blocks table) (shortSet law hN mix phase) (fun v => (role hN v).map colors)
        (oldSite hN) M s (fun l r => if t then (l∈A ∧ r∈B) ∨ (r∈A ∧ l∈B)
          else l∈A ∧ r∈A ∧ phaseLabel hN l ≠ phaseLabel hN r) := by
    obtain ⟨d,ht,here,prev⟩ := cover t s hs hz
    rw [←ht]
    exact row_stock blocks table separate law mix phase colors d (marked d) (allow d) s here prev
  obtain ⟨n,f,loc,H,pr,select⟩ := coordinate_slots p q hK (registeredSlots blocks table)
  obtain ⟨T,hT,_,seed,oa,ob,ba,bb⟩ := seed_of_stocks (registeredSlots blocks table)
    (shortSet law hN mix phase) long (fun v => (role hN v).map colors)
    (by dsimp [k]; omega) (NeZero.pos M) cop loc H pr select (oldSite hN) A B (phaseLabel hN)
    (fun l _ => ⟨oldSite_bounds hN l,phaseLabel_bounds hN l⟩) (fun l _ => oldSite_bounds hN l)
    (missing false) (missing true) (fun s hs hz => by simpa only [Bool.false_eq_true,if_false] using stock false s hs hz)
    (fun s hs hz => by simpa only [if_true] using stock true s hs hz) (3*M)
    (δ := 1/((2*N+1:ℕ):ℝ)) (by positivity) hε
  refine ⟨_,seed,fun w v hw hv => ?_⟩
  simpa only [A,B,occupied_card] using coarse_price_bound hq hw hv hT seed oa ob ba bb

#print axioms priced_registration
end ROCore.Registered
