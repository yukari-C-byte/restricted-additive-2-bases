import ROCore.Construction
import ROCore.Recovery
import ROCore.Cyclic
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic

namespace ROCore.Transfer

open RO Finset
open scoped BigOperators

/-- Each folded progression starts at a nonnegative physical address. -/
structure Band where
  start : ℕ
  length : ℕ
  high : Bool

def covered (n q : ℕ) (s : Band) (x : ℤ) : Prop :=
  ∃ i < s.length, s.start+q*i ≤ n ∧
    x = if s.high then 2*(n:ℤ)-((s.start+q*i : ℕ):ℤ) else ((s.start+q*i : ℕ):ℤ)

private def mirror (n : ℕ) (a : Finset ℤ) := a.image (fun x => (n:ℤ)-x)

private theorem mirror_sub {n : ℕ} {a : Finset ℤ} (ha : a ⊆ J n) : mirror n a ⊆ J n := by
  intro x hx
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
  obtain ⟨lo,hi⟩ := mem_Icc.mp (ha ht)
  exact mem_Icc.mpr ⟨by omega,by omega⟩

private def residues (n q k : ℕ) :=
  ((range k).image (fun i => ((q*i : ℕ):ℤ))) ∩ J n

private def common (n q k : ℕ) := residues n q k ∪ mirror n (residues n q k)

private def lowHeads (n q k : ℕ) (s : Band) :=
  ((range (s.length/k+1)).image (fun j => ((s.start+q*(j*k) : ℕ):ℤ))) ∩ J n

private def heads (n q k : ℕ) (s : Band) :=
  if s.high then mirror n (lowHeads n q k s) else lowHeads n q k s

private def table (n q k : ℕ) : List Band → Finset ℤ
  | [] => ∅
  | s :: tail => heads n q k s ∪ table n q k tail

def groupBudget (k : ℕ) (s : List Band) : ℕ := (s.map (fun a => a.length/k+1)).sum

/-- Collecting group heads costs at most total length divided by k plus one per band. -/
theorem groupBudget_bound (k : ℕ) (ss : List Band) :
    groupBudget k ss*k ≤ (ss.map Band.length).sum + ss.length*k := by
  induction ss with
  | nil => simp [groupBudget]
  | cons s ss ih =>
    change (s.length/k+1+groupBudget k ss)*k ≤ (s.length+(ss.map Band.length).sum) + (ss.length+1)*k
    rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.one_mul]
    have := Nat.div_mul_le_self s.length k
    omega

private theorem common_bounds (n q k : ℕ) : common n q k ⊆ J n ∧ (common n q k).card ≤ 2*k := by
  have h : residues n q k ⊆ J n := inter_subset_right
  have cap : (residues n q k).card ≤ k := by
    exact ((card_le_card inter_subset_left).trans card_image_le).trans (card_range _).le
  have reflCap : (mirror n (residues n q k)).card ≤ k := card_image_le.trans cap
  exact ⟨union_subset h (mirror_sub h), (card_union_le ..).trans (by omega)⟩

private theorem heads_bounds (n q k : ℕ) (s : Band) :
    heads n q k s ⊆ J n ∧ (heads n q k s).card ≤ s.length/k+1 := by
  have h : lowHeads n q k s ⊆ J n := inter_subset_right
  have cap : (lowHeads n q k s).card ≤ s.length/k+1 :=
    ((card_le_card inter_subset_left).trans card_image_le).trans (card_range _).le
  unfold heads
  split
  · exact ⟨mirror_sub h,card_image_le.trans cap⟩
  · exact ⟨h,cap⟩

private theorem table_bounds (n q k : ℕ) (ss : List Band) :
    table n q k ss ⊆ J n ∧ (table n q k ss).card ≤ groupBudget k ss := by
  induction ss with
  | nil => simp [table,groupBudget]
  | cons s ss ih =>
    have he := heads_bounds n q k s
    exact ⟨union_subset he.1 ih.1,(card_union_le ..).trans (Nat.add_le_add he.2 ih.2)⟩

private theorem heads_sub {n q k : ℕ} {ss : List Band} {s : Band} (hs : s ∈ ss) :
    heads n q k s ⊆ table n q k ss := by
  induction ss with
  | nil => cases hs
  | cons t ss ih =>
    rcases List.mem_cons.mp hs with rfl | rest
    · exact subset_union_left
    · exact (ih rest).trans subset_union_right

private theorem band_cover {n q k : ℕ} (hk : 0 < k) {s : Band} {x : ℤ} (hc : covered n q s x) :
    x ∈ ISum (common n q k) (heads n q k s) := by
  obtain ⟨i,hi,fit,rfl⟩ := hc
  let j := i/k
  let r := i%k
  have hq : j ≤ s.length/k := Nat.div_le_div_right hi.le
  have hr : r < k := Nat.mod_lt _ hk
  have he : r+j*k=i := by simpa [r,j,Nat.mul_comm] using Nat.mod_add_div i k
  have eq : q*r+(s.start+q*(j*k)) = s.start+q*i := by rw [← he, Nat.mul_add]; omega
  have e : ((q*r:ℕ):ℤ)+((s.start+q*(j*k):ℕ):ℤ) = ((s.start+q*i:ℕ):ℤ) := by exact_mod_cast eq
  have er : ((q*r:ℕ):ℤ) ∈ residues n q k := mem_inter.mpr
    ⟨mem_image_of_mem _ (mem_range.mpr hr),mem_Icc.mpr ⟨by positivity,by exact_mod_cast (show q*r≤n by omega)⟩⟩
  have eh : ((s.start+q*(j*k):ℕ):ℤ) ∈ lowHeads n q k s := mem_inter.mpr
    ⟨mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hq)),mem_Icc.mpr
      ⟨by positivity,by exact_mod_cast (show s.start+q*(j*k)≤n by omega)⟩⟩
  cases hs : s.high
  · simp only [heads,hs,Bool.false_eq_true,if_false]
    exact mem_ISum.mpr ⟨_,mem_union_left _ er,_,eh,e⟩
  · simp only [heads,hs,if_true]
    exact mem_ISum.mpr ⟨_,mem_union_right _ (mem_image_of_mem _ er),
      _,mem_image_of_mem _ eh,by omega⟩

private theorem sum_mono {u v a b : Finset ℤ} (hu : u ⊆ a) (hv : v ⊆ b) : ISum u v ⊆ ISum a b := by
  intro x hx
  obtain ⟨s,hs,t,ht,e⟩ := mem_ISum.mp hx
  exact mem_ISum.mpr ⟨s,hu hs,t,hv ht,e⟩

/-- R12.1 with unweighted, simultaneous per-row counts. A common pool of at most 2k
sites in the outer row serves all four tables (both halves of both sum layers). -/
theorem repair_bands {n q k : ℕ} (hk : 0 < k) (b c : Finset ℤ) (hb : b ⊆ J n) (hc : c ⊆ J n)
    (outer mixed : List Band)
    (hs : ∀ x ∈ J (2*n), x ∈ ISum b b ∨ ∃ s ∈ outer, covered n q s x)
    (hm : ∀ x ∈ J (2*n), x ∈ ISum b c ∨ ∃ s ∈ mixed, covered n q s x) :
    ∃ B C, b ⊆ B ∧ c ⊆ C ∧ PairOK n B C ∧
      B.card ≤ b.card + 2*k + groupBudget k outer ∧ C.card ≤ c.card + groupBudget k mixed := by
  let d := common n q k
  let u := table n q k outer
  let v := table n q k mixed
  let B := (b ∪ d) ∪ u
  let C := c ∪ v
  have hd := common_bounds n q k
  have hu := table_bounds n q k outer
  have hv := table_bounds n q k mixed
  have Bsub : B ⊆ J n := union_subset (union_subset hb hd.1) hu.1
  have Csub : C ⊆ J n := union_subset hc hv.1
  have bB : b ⊆ B := subset_union_left.trans subset_union_left
  have dB : d ⊆ B := subset_union_right.trans subset_union_left
  have cC : c ⊆ C := subset_union_left
  have cover {a T : Finset ℤ} {ss : List Band} (ag : a ⊆ T) (tg : table n q k ss ⊆ T)
      (h : ∀ x ∈ J (2*n), x ∈ ISum b a ∨ ∃ s ∈ ss, covered n q s x) :
      J (2*n) ⊆ ISum B T := by
    intro x hx
    rcases h x hx with done_ | ⟨s,ht,hs'⟩
    · exact sum_mono bB ag done_
    · exact sum_mono dB ((heads_sub ht).trans tg) (band_cover hk hs')
  refine ⟨B,C,bB,cC,⟨Bsub,Csub,Subset.antisymm (sum_subset Bsub Bsub) (cover bB subset_union_right hs),
    Subset.antisymm (sum_subset Bsub Csub) (cover cC subset_union_right hm)⟩,?_,?_⟩
  · exact (card_union_le ..).trans <| Nat.add_le_add
      ((card_union_le ..).trans (Nat.add_le_add_left hd.2 _)) hu.2
  · exact (card_union_le ..).trans (Nat.add_le_add_left hv.2 _)

/-- Lift a row of actually occupied coordinate/label incidences into the integer aperture. -/
def lift (Q l : ℤ) (sites : Finset (ℤ × ℕ)) (fib : ℕ → Finset ℤ) : Finset ℤ :=
  sites.biUnion (fun z => (fib z.2).image (fun u => Q*z.1+l*u))

private theorem mem_lift {Q l x u : ℤ} {i : ℕ} {sites : Finset (ℤ × ℕ)} {fib : ℕ → Finset ℤ}
    (hx : (x,i) ∈ sites) (hu : u ∈ fib i) : Q*x+l*u ∈ lift Q l sites fib :=
  mem_biUnion.mpr ⟨_,hx,mem_image_of_mem _ hu⟩

theorem lift_card {Q l : ℤ} (sites : Finset (ℤ × ℕ)) (fib : ℕ → Finset ℤ) :
    (lift Q l sites fib).card ≤ ∑ z ∈ sites, (fib z.2).card :=
  card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le))

/-- Row-specific endpoints are required; the two label names may be assigned either way. -/
def labelPair (A B : Finset (ℤ × ℕ)) (s : ℤ) (i j : ℕ) : Prop :=
  ∃ x y : ℤ, x+y=s ∧ (((x,i) ∈ A ∧ (y,j) ∈ B) ∨ ((x,j) ∈ A ∧ (y,i) ∈ B))

private theorem lift_at {Q l s xsum carry u v : ℤ} {i j : ℕ} {A B} {fib : ℕ → Finset ℤ}
    (sites : labelPair A B (s-l*carry) i j) (hu : u ∈ fib i) (hv : v ∈ fib j)
    (e : u+v = xsum+Q*carry) :
    Q*s+l*xsum ∈ ISum (lift Q l A fib) (lift Q l B fib) := by
  obtain ⟨x,y,addr,slots | slots⟩ := sites
  · exact mem_ISum.mpr ⟨_,mem_lift slots.1 hu,_,mem_lift slots.2 hv,RO0001.Recovery.switch_edge addr e⟩
  · exact mem_ISum.mpr ⟨_,mem_lift slots.1 hv,_,mem_lift slots.2 hu,
      RO0001.Recovery.switch_edge addr ((add_comm ..).trans e)⟩

/-- N08. The edge at s or s-l supplies the required integer carry for the same label pair. -/
theorem lift_common_pair {Q l s r : ℤ} (hr : 0 ≤ r ∧ r < Q) {i j : ℕ}
    {A B : Finset (ℤ × ℕ)} {fib : ℕ → Finset ℤ}
    (h0 : labelPair A B s i j) (h1 : labelPair A B (s-l) i j)
    (hi : ∀ u ∈ fib i, 0 ≤ u ∧ u < Q) (hj : ∀ u ∈ fib j, 0 ≤ u ∧ u < Q)
    (cyclic : ∀ t : ℤ, ∃ u ∈ fib i, ∃ v ∈ fib j, (u+v)%Q=t%Q) :
    Q*s+l*r ∈ ISum (lift Q l A fib) (lift Q l B fib) := by
  let d : RO0001.Recovery.Digit := ⟨Q,r,fib i,fib j⟩
  obtain ⟨o,u,hu,v,hv,he⟩ := RO0001.Recovery.step_of_modular_cover d hr hi hj cyclic false
  cases o with
  | false => exact lift_at (carry := 0) (by simpa using h0) hu hv (by simpa [d,RO0001.Recovery.bit] using he)
  | true => exact lift_at (carry := 1) (by simpa using h1) hu hv (by simpa [d,RO0001.Recovery.bit] using he)

/-- A clipped progression A+q*i, 0≤i<Q, has a single clipped folded band of length ≤Q.
Empty bands can be retained in any table. -/
private noncomputable def clip (A : ℤ) (q Q : ℕ) (high : Bool) : Band := by
  classical
  exact if h : ∃ i : ℕ, i < Q ∧ 0 ≤ A+(q:ℤ)*i then
    ⟨(A+(q:ℤ)*Nat.find h).toNat,Q-Nat.find h,high⟩ else ⟨0,0,high⟩

private theorem clip_len (A : ℤ) (q Q : ℕ) (high : Bool) : (clip A q Q high).length ≤ Q := by
  classical
  unfold clip
  split <;> simp

private theorem clip_covers {A : ℤ} {n q Q i : ℕ} (hi : i < Q) (fit : A+(q:ℤ)*i ∈ J n) (high : Bool) :
    covered n q (clip A q Q high) (if high then 2*(n:ℤ)-(A+(q:ℤ)*i) else A+(q:ℤ)*i) := by
  classical
  obtain ⟨h0,h1⟩ := mem_Icc.mp fit
  have has : ∃ j : ℕ, j<Q ∧ 0≤ A+(q:ℤ)*j := ⟨i,hi,h0⟩
  let j := Nat.find has
  have hj : j ≤ i := Nat.find_min' has ⟨hi,h0⟩
  have hpos : 0 ≤ A+(q:ℤ)*j := (Nat.find_spec has).2
  have e : (((A+(q:ℤ)*j).toNat + q*(i-j) : ℕ):ℤ) = A+(q:ℤ)*i := by
    push_cast [Nat.cast_sub hj,Int.toNat_of_nonneg hpos]
    ring1
  unfold clip
  rw [dif_pos has]
  refine ⟨i-j,by change i-j<Q-j; omega,?_,?_⟩
  · change (A+(q:ℤ)*j).toNat + q*(i-j) ≤ n
    exact_mod_cast (e.trans_le h1)
  · change _ = if high then 2*(n:ℤ)-↑((A+(q:ℤ)*j).toNat+q*(i-j)) else ↑((A+(q:ℤ)*j).toNat+q*(i-j))
    rw [e]

private noncomputable def pivot (n q Q : ℕ) (A : ℤ) := by
  classical
  exact if h : ∃ i : ℕ, i<Q ∧ (n:ℤ)<A+(q:ℤ)*i then Nat.find h else Q

private theorem pivot_le (n q Q : ℕ) (A : ℤ) : pivot n q Q A ≤ Q := by
  classical
  unfold pivot
  split
  next h => exact (Nat.find_spec h).1.le
  next => exact le_rfl

private theorem pivot_iff {n q Q i : ℕ} {A : ℤ} (hi : i<Q) :
    (A+(q:ℤ)*i ≤ n) ↔ i < pivot n q Q A := by
  classical
  unfold pivot
  split
  next h =>
    constructor
    · intro lo
      by_contra! hit
      have mon := mul_le_mul_of_nonneg_left (show ((Nat.find h : ℕ):ℤ) ≤ i by exact_mod_cast hit)
        (show 0 ≤ (q:ℤ) by positivity)
      linarith [(Nat.find_spec h).2]
    · intro lt
      by_contra! high
      exact (Nat.find_min h lt) ⟨hi,high⟩
  next empty =>
    constructor
    · intro
      exact hi
    · intro
      exact le_of_not_gt (fun above => empty ⟨i,hi,above⟩)

private noncomputable def bands (n q Q : ℕ) (A : ℤ) : List Band :=
  [clip A q (pivot n q Q A) false, clip (2*(n:ℤ)-A-(q:ℤ)*(Q-1:ℕ)) q (Q-pivot n q Q A) true]

private theorem split_band {n q Q i : ℕ} {A x : ℤ} (hi : i<Q) (e : x=A+(q:ℤ)*i)
    (hx : x ∈ J (2*n)) : ∃ s ∈ bands n q Q A, covered n q s x := by
  obtain ⟨lo,top⟩ := mem_Icc.mp hx
  push_cast at top
  by_cases low : x ≤ (n:ℤ)
  · have hpiv := (pivot_iff (n := n) (q := q) (A := A) hi).mp (e ▸ low)
    exact ⟨_,List.mem_cons_self,by simpa [e] using clip_covers hpiv (mem_Icc.mpr ⟨e ▸ lo,e ▸ low⟩) false⟩
  · let revA := 2*(n:ℤ)-A-(q:ℤ)*(Q-1:ℕ)
    have high : pivot n q Q A ≤ i := le_of_not_gt (fun lt => low (e ▸ (pivot_iff hi).mpr lt))
    have hr : (Q-1-i) < Q-pivot n q Q A := by omega
    have eq : revA+(q:ℤ)*(Q-1-i:ℕ) = 2*(n:ℤ)-x := by
      dsimp [revA]
      push_cast [Nat.cast_sub (show i≤Q-1 by omega)]
      rw [e]
      ring1
    have hf : revA+(q:ℤ)*(Q-1-i:ℕ) ∈ J n := mem_Icc.mpr ⟨by rw [eq]; omega,by rw [eq]; omega⟩
    exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,by simpa [eq] using clip_covers hr hf true⟩

/-- For a finite list of bad coarse addresses, turn every fine target Q*s+q*i
into a real folded progression, allowing negative coarse addresses and both boundary cuts. -/
noncomputable def badBands (n q Q : ℕ) (bad : List ℤ) :=
  bad.flatMap (fun s => bands n q Q ((Q:ℤ)*s))

theorem badBands_cover {n q Q i : ℕ} {bad : List ℤ} {s x : ℤ} (hs : s ∈ bad)
    (hi : i<Q) (e : x=(Q:ℤ)*s+(q:ℤ)*i) (hx : x ∈ J (2*n)) :
    ∃ a ∈ badBands n q Q bad, covered n q a x := by
  obtain ⟨a,ha,h⟩ := split_band hi e hx
  exact ⟨a,List.mem_flatMap.mpr ⟨_,hs,ha⟩,h⟩

theorem badBands_budget (n q Q k : ℕ) (bad : List ℤ) :
    groupBudget k (badBands n q Q bad) ≤ bad.length*(Q/k+2) := by
  induction bad with
  | nil => simp [groupBudget,badBands]
  | cons s bad ih =>
    let A := (Q:ℤ)*s
    let revA := 2*(n:ℤ)-A-(q:ℤ)*(Q-1:ℕ)
    let t := pivot n q Q A
    have ht : t ≤ Q := pivot_le ..
    have h0 : (clip A q t false).length/k ≤ t/k := Nat.div_le_div_right (clip_len ..)
    have h1 : (clip revA q (Q-t) true).length/k ≤ (Q-t)/k := Nat.div_le_div_right (clip_len ..)
    have whole := Nat.add_div_le_add_div t (Q-t) k
    rw [Nat.add_sub_of_le ht] at whole
    change (clip A q t false).length/k+1 + ((clip revA q (Q-t) true).length/k+1 + groupBudget k (badBands n q Q bad)) ≤
      (bad.length+1)*(Q/k+2)
    rw [Nat.add_mul,Nat.one_mul]
    omega

/-- The actual (inclusive) physical half-width after lifting. -/
def liftedWidth (m Q l : ℕ) := Q*m+l*(Q-1)

private theorem lift_aperture {m Q l : ℕ} (hQ : 0<Q) (A : Finset (ℤ × ℕ)) (fib : ℕ → Finset ℤ)
    (bounds : ∀ p ∈ A, p.1 ∈ J m) (fine : ∀ i u, u ∈ fib i → 0 ≤ u ∧ u < Q) :
    lift Q l A fib ⊆ J (liftedWidth m Q l) := by
  intro x hx
  obtain ⟨p,hp,ht⟩ := mem_biUnion.mp hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  apply mem_Icc.mpr
  simpa only [liftedWidth,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hQ.ne'),
    Nat.cast_one] using RO0001.Recovery.physical_range (by exact_mod_cast hQ)
      (show (0:ℤ) ≤ l by positivity) (mem_Icc.mp (bounds _ hp)) (fine _ _ hu)

/-- P13.2 finite transfer. All bad addresses, including those outside [0,2m],
are supplied over the actual feasible coarse window. Each produces at most two
clipped progressions. Their lengths sum to at most Q, including the boundary bands. -/
theorem second_lift {m Q l k : ℕ} (hQ : 0<Q) (hl : 0<l) (hk : 0<k) (coprime : Q.gcd l=1)
    (A C : Finset (ℤ × ℕ)) (long : ℕ → Finset ℤ) (short : Finset ℤ)
    (aBox : ∀ z ∈ A, z.1 ∈ J m) (cBox : ∀ z ∈ C, z.1 ∈ J m)
    (longBox : ∀ i u, u ∈ long i → 0 ≤ u ∧ u < Q)
    (shortBox : ∀ u ∈ short, 0 ≤ u ∧ u < Q)
    (longShort : ∀ z ∈ A, ∀ r : ℤ, 0 ≤ r ∧ r < Q → ∃ u ∈ long z.2, ∃ v ∈ short, u+v=r)
    (badSelf badMixed : List ℤ)
    (selfGood : ∀ s : ℤ, -(l:ℤ) < s → s < 2*(m:ℤ)+2*l → s ∈ badSelf ∨
      ∃ i j, labelPair A A s i j ∧ labelPair A A (s-l) i j ∧
        ∀ t : ℤ, ∃ u ∈ long i, ∃ v ∈ long j, (u+v)%Q=t%Q)
    (mixedGood : ∀ s : ℤ, -(l:ℤ) < s → s < 2*(m:ℤ)+2*l → s ∈ badMixed ∨
      ∃ a ∈ A, ∃ c ∈ C, a.1+c.1=s) :
    ∃ B D, PairOK (liftedWidth m Q l) B D ∧
      B.card ≤ (∑ a ∈ A, (long a.2).card) + 2*k + badSelf.length*(Q/k+2) ∧
      D.card ≤ C.card*short.card + badMixed.length*(Q/k+2) := by
  let N := liftedWidth m Q l
  let b := lift Q l A long
  let c := lift Q l C (fun _ => short)
  have atAddress (x : ℤ) (hx : x ∈ J (2*N)) :
      ∃ s r : ℤ, 0 ≤ r ∧ r < Q ∧ x=(Q:ℤ)*s+(l:ℤ)*r ∧ -(l:ℤ)<s ∧ s<2*(m:ℤ)+2*l := by
    obtain ⟨⟨s,r⟩,⟨r0,rQ,e⟩,_⟩ := RO0001.Recovery.physical_address Q l hQ coprime x
    have range : 0 ≤ x ∧ x ≤ 2*((Q:ℤ)*m+(l:ℤ)*(Q-1)) := by
      simpa only [N,liftedWidth,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,
        Nat.cast_sub (by omega : 1 ≤ Q),Nat.cast_one] using mem_Icc.mp hx
    have hs := RO0001.Recovery.coarse_bounds (by exact_mod_cast hQ) (by exact_mod_cast hl) range ⟨r0,rQ⟩ e
    exact ⟨s,r,r0,rQ,e,hs⟩
  have bad {x s r : ℤ} {L : List ℤ} (hx : x ∈ J (2*N)) (hs : s ∈ L) (r0 : 0 ≤ r) (rQ : r < Q)
      (e : x=(Q:ℤ)*s+(l:ℤ)*r) : ∃ a ∈ badBands N l Q L, covered N l a x := by
    apply badBands_cover (i := r.toNat) hs (by omega) _ hx
    rwa [Int.toNat_of_nonneg r0]
  have selfCover (x : ℤ) (hx : x ∈ J (2*N)) :
      x ∈ ISum b b ∨ ∃ a ∈ badBands N l Q badSelf, covered N l a x := by
    obtain ⟨s,r,r0,rQ,e,lo,hi⟩ := atAddress x hx
    rcases selfGood s lo hi with miss | ⟨i,j,here,adj,cycles⟩
    · exact Or.inr (bad hx miss r0 rQ e)
    · rw [e]
      exact Or.inl (lift_common_pair ⟨r0,rQ⟩ here adj (longBox i) (longBox j) cycles)
  have mixedCover (x : ℤ) (hx : x ∈ J (2*N)) :
      x ∈ ISum b c ∨ ∃ a ∈ badBands N l Q badMixed, covered N l a x := by
    obtain ⟨s,r,r0,rQ,e,lo,hi⟩ := atAddress x hx
    rcases mixedGood s lo hi with miss | ⟨a,ha,d,hd,hSum⟩
    · exact Or.inr (bad hx miss r0 rQ e)
    · obtain ⟨u,hu,v,hv,fine⟩ := longShort a ha r ⟨r0,rQ⟩
      have hrep : (Q:ℤ)*a.1+l*u + (Q*d.1+l*v) = x := by
        rw [e,← hSum,← fine]
        ring1
      exact Or.inl (mem_ISum.mpr ⟨_,mem_lift (x := a.1) (i := a.2) ha hu,
        _,mem_lift (fib := fun _ => short) (x := d.1) (i := d.2) hd hv,hrep⟩)
  obtain ⟨B,D,_,_,ok,ub,ud⟩ := repair_bands hk b c (lift_aperture hQ A long aBox longBox)
    (lift_aperture hQ C _ cBox (fun _ => shortBox)) _ _ selfCover mixedCover
  have cb := lift_card (Q := Q) (l := l) A long
  have cc : c.card ≤ C.card*short.card := by simpa [c] using
    (lift_card (Q := Q) (l := l) C (fun _ => short))
  exact ⟨B,D,ok,ub.trans (Nat.add_le_add (Nat.add_le_add_right cb _) (badBands_budget ..)),
    ud.trans (Nat.add_le_add cc (badBands_budget ..))⟩

/-- Widths of the second lift when p runs through one permitted arithmetic progression. -/
def familyWidth (m l p0 d j : ℕ) := liftedWidth m ((p0+j*d)*(p0+j*d)) l

private theorem width_eq {m l p0 d : ℕ} (hp : 0 < p0) (j : ℕ) :
    familyWidth m l p0 d j + l = (m+l)*((p0+j*d)*(p0+j*d)) := by
  let v := (p0+j*d)*(p0+j*d)
  have pos : 0 < v := Nat.mul_pos (by omega) (by omega)
  change v*m+l*(v-1)+l = (m+l)*v
  calc
    _ = v*m+l*(v-1+1) := by ring1
    _ = _ := by rw [show v-1+1=v by omega]; ring1

/-- Every integer width past the first seed lies before a next seed. The uncovered
difference is bounded uniformly in terms of sqrt(N+l), with all seed parameters fixed. -/
theorem bracket {m l p0 d N : ℕ} (hl : 0 < l) (hp : 0 < p0) (hd : 0 < d)
    (hstart : familyWidth m l p0 d 0 ≤ N) :
    ∃ j rem, familyWidth m l p0 d j + rem = N ∧ N < familyWidth m l p0 d (j+1) ∧
      rem ≤ (m+l)*(2*d*(N+l).sqrt + d*d) := by
  let W := familyWidth m l p0 d
  have hcoef : 1 ≤ m+l := by omega
  have lower (j : ℕ) : p0+j*d ≤ W j+l := by
    rw [show W j+l=(m+l)*((p0+j*d)*(p0+j*d)) from width_eq hp j]
    exact le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_left _ hcoef)
  have grows : ∃ j, N < W j := by
    let j := N+l+1
    have e := lower j
    have hj := Nat.le_mul_of_pos_right j hd
    exact ⟨j,by dsimp [j] at hj e ⊢; omega⟩
  let t := Nat.find grows
  have gt : N < W t := Nat.find_spec grows
  have tpos : 0 < t := by
    by_contra! bad
    have e : t=0 := by omega
    rw [e] at gt
    exact (Nat.not_lt_of_ge hstart) gt
  let j := t-1
  have jt : j+1=t := by dsimp [j]; omega
  have below : W j ≤ N := Nat.le_of_not_lt (Nat.find_min grows (show j < t by omega))
  let u := p0+j*d
  have sq : u*u ≤ N+l :=
    (Nat.le_mul_of_pos_left _ hcoef).trans ((width_eq hp j).symm.le.trans (Nat.add_le_add_right below _))
  have hroot : u ≤ (N+l).sqrt := Nat.le_sqrt.mpr sq
  have delta : W (j+1)+l = W j+l + (m+l)*(2*d*u+d*d) := by
    rw [show W (j+1)+l=_ from width_eq hp (j+1),show W j+l=_ from width_eq hp j]
    dsimp [u]
    ring1
  have bound := Nat.mul_le_mul_left (m+l)
    (Nat.add_le_add_right (Nat.mul_le_mul_left (2*d) hroot) (d*d))
  exact ⟨j,N-W j,by change W j + (N-W j) = N; omega,by rwa [jt],by rw [← jt] at gt; omega⟩

/-- From a layout at each second-lift seed to a complete layout at every integer width. -/
theorem all_widths {m l p0 d : ℕ} (hl : 0<l) (hp : 0<p0) (hd : 0<d) (U V : ℕ → ℕ)
    (seed : ∀ j, ∃ b c, PairOK (familyWidth m l p0 d j) b c ∧ b.card ≤ U j ∧ c.card ≤ V j)
    (N : ℕ) (start : familyWidth m l p0 d 0 ≤ N) :
    ∃ j B C, familyWidth m l p0 d j ≤ N ∧ N < familyWidth m l p0 d (j+1) ∧ PairOK N B C ∧
      B.card ≤ U j + 4*((((m+l)*(2*d*(N+l).sqrt+d*d)).sqrt)+1) ∧
      C.card ≤ V j + 4*((((m+l)*(2*d*(N+l).sqrt+d*d)).sqrt)+1) := by
  obtain ⟨j,r,e,next,rb⟩ := bracket hl hp hd start
  obtain ⟨b,c,ok,bu,cv⟩ := seed j
  obtain ⟨B,C,ok',hc,hd'⟩ := ROCore.fill_remainder ok r
  rw [e] at ok'
  have hb := Nat.mul_le_mul_left 4 (Nat.add_le_add_right (Nat.sqrt_le_sqrt rb) 1)
  exact ⟨j,B,C,by omega,next,ok',hc.trans (Nat.add_le_add bu hb),hd'.trans (Nat.add_le_add cv hb)⟩

#print axioms bracket
#print axioms all_widths
#print axioms second_lift
#print axioms lift_card
#print axioms lift_common_pair
#print axioms badBands_cover
#print axioms badBands_budget
#print axioms groupBudget_bound
#print axioms repair_bands
end ROCore.Transfer
