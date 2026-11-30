import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring.Basic

/-! Verified components of theorem U.  Endpoints can be taken to be the
positive-probability refined roles.  No existence of a high-density table is
assumed or concluded here. -/
namespace ROCore.Universal

section SingerOrders

/-- An explicit tower of powers of three. Its Singer orders supply both
the odd base modulus and arbitrarily many pairwise coprime private moduli. -/
def fieldSize (i : ℕ) := 3 ^ (3 ^ i)
def singerOrder (i : ℕ) := (fieldSize i)^2 + fieldSize i + 1

theorem fieldSize_succ (i : ℕ) : fieldSize (i+1) = (fieldSize i)^3 := by
  simp only [fieldSize, pow_succ 3 i, pow_mul]

theorem fieldSize_gt_index (i : ℕ) : i < fieldSize i :=
  (Nat.lt_pow_self (by decide : 1 < 3)).trans (Nat.lt_pow_self (by decide : 1 < 3))

private theorem fieldSize_mod_three (i : ℕ) : fieldSize i % 3 = 0 := by
  induction i with
  | zero => decide
  | succ i ih => rw [fieldSize_succ, pow_succ]; simp [Nat.mul_mod, ih]

theorem singerOrder_mod_three (i : ℕ) : singerOrder i % 3 = 1 := by
  simp [singerOrder, pow_two, Nat.add_mod, Nat.mul_mod, fieldSize_mod_three]

theorem singerOrder_odd (i : ℕ) : singerOrder i % 2 = 1 := by
  have h : fieldSize i % 2 = 0 ∨ fieldSize i % 2 = 1 := by omega
  rcases h with h | h <;> simp [singerOrder, pow_two, Nat.add_mod, Nat.mul_mod, h]

private theorem singerOrder_gt_three (i : ℕ) : 3 < singerOrder i := by
  have h : 3 ≤ fieldSize i := Nat.le_self_pow (by exact pow_ne_zero _ (by decide) : 3^i ≠ 0) 3
  unfold singerOrder
  omega

private theorem later_size_mod (i j : ℕ) (hij : i < j) :
    fieldSize j % singerOrder i = 1 := by
  have hbig := singerOrder_gt_three i
  have hsmall : 1 % singerOrder i = 1 := Nat.mod_eq_of_lt (by omega)
  induction j with
  | zero => omega
  | succ j ih =>
    rw [fieldSize_succ]
    rcases Nat.eq_or_lt_of_le (by omega : i ≤ j) with rfl | h
    · obtain ⟨a, ha⟩ : ∃ a, fieldSize i = a+1 := ⟨fieldSize i - 1, by
        have := fieldSize_gt_index i
        omega⟩
      have hfac : fieldSize i ^ 3 = 1 + a * singerOrder i := by
        simp only [singerOrder, ha]
        ring1
      rw [hfac, Nat.add_mul_mod_self_right, hsmall]
    · have hmod := ih h
      simp [pow_succ, Nat.mul_mod, hmod, hsmall]

theorem singerOrder_coprime (i j : ℕ) (hij : i < j) :
    Nat.gcd (singerOrder i) (singerOrder j) = 1 := by
  have hbig := singerOrder_gt_three i
  have hsmall (a : ℕ) (ha : a ≤ 3) : a % singerOrder i = a := Nat.mod_eq_of_lt (by omega)
  have hmod : singerOrder j % singerOrder i = 3 := by
    change (fieldSize j ^ 2 + fieldSize j + 1) % singerOrder i = 3
    simp [pow_two, Nat.add_mod, Nat.mul_mod, later_size_mod i j hij, hsmall 1,
      hsmall 2, hsmall 3]
  rw [Nat.gcd_rec, hmod, Nat.gcd_rec, singerOrder_mod_three]
  decide

/-- One cyclic phase parametrizes every assignment to every factor of an
arbitrary finite consecutive segment of the tower, preserving group addition. -/
noncomputable def phaseCRT (start count : ℕ) :
    ZMod (∏ i : Fin count, singerOrder (start+i.val)) ≃+*
      ((i : Fin count) → ZMod (singerOrder (start+i.val))) := by
  apply ZMod.prodEquivPi
  intro i j hij
  have hv : i.val ≠ j.val := by exact fun he => hij (Fin.ext he)
  by_cases h : i.val < j.val
  · exact singerOrder_coprime _ _ (by omega)
  · exact Nat.Coprime.symm (singerOrder_coprime _ _ (show start+j.val < start+i.val by omega))

#print axioms phaseCRT
#print axioms singerOrder_coprime
#print axioms singerOrder_odd
#print axioms fieldSize_gt_index

end SingerOrders

section ConditionalFiber

/-- Bounded representative tests for x+y=t and x-y=d in a cyclic group of
odd order. Each disjunction accounts for all possible wraps, including zero. -/
def HasSum {n : ℕ} (t x y : Fin n) : Prop :=
  x.val + y.val = t.val ∨ x.val + y.val = t.val + n

def HasDifference {n : ℕ} (d x y : Fin n) : Prop :=
  x.val = y.val + d.val ∨ x.val + n = y.val + d.val

private theorem halfPhase (m : ℕ) (t d : Fin (2*m+1)) :
    ∃ x : Fin (2*m+1), 2*x.val = t.val+d.val ∨
      2*x.val = t.val+d.val+(2*m+1) ∨ 2*x.val+(2*m+1) = t.val+d.val := by
  have ht := t.isLt
  have hd := d.isLt
  by_cases he : (t.val+d.val)%2 = 0
  · exact ⟨⟨(t.val+d.val)/2, by omega⟩, Or.inl (by dsimp; omega)⟩
  · by_cases hlo : t.val+d.val < 2*m+1
    · exact ⟨⟨(t.val+d.val+(2*m+1))/2, by omega⟩, Or.inr (Or.inl (by dsimp; omega))⟩
    · exact ⟨⟨(t.val+d.val-(2*m+1))/2, by omega⟩, Or.inr (Or.inr (by dsimp; omega))⟩

/-- For *each* full local sum t, every difference d has one ordered
representation. This gives uniform conditional difference for two uniform
endpoints at an active deletion coordinate, including t = 0. -/
theorem unique_pair_of_sum_difference (m : ℕ) (t d : Fin (2*m+1)) :
    ∃! p : Fin (2*m+1) × Fin (2*m+1), HasSum t p.1 p.2 ∧ HasDifference d p.1 p.2 := by
  have ht := t.isLt
  have hd := d.isLt
  obtain ⟨x, hx⟩ := halfPhase m t d
  have hxlt := x.isLt
  let z := if x.val ≤ t.val then t.val - x.val else t.val + (2*m+1) - x.val
  have hz : z < 2*m+1 := by dsimp [z]; split <;> omega
  let y : Fin (2*m+1) := ⟨z,hz⟩
  have hsum : HasSum t x y := by
    change x.val + z = t.val ∨ x.val + z = t.val + (2*m+1)
    dsimp [z]
    split <;> omega
  have hdiff : HasDifference d x y := by
    change x.val = z+d.val ∨ x.val + (2*m+1) = z+d.val
    dsimp [z]
    split <;> omega
  refine ⟨(x,y), ⟨hsum, hdiff⟩, ?_⟩
  rintro ⟨a,b⟩ ⟨hs, hh⟩
  have ha := a.isLt
  have hb := b.isLt
  have hy := y.isLt
  change HasSum t a b at hs
  change HasDifference d a b at hh
  unfold HasSum at hsum hs
  unfold HasDifference at hdiff hh
  apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega

#print axioms unique_pair_of_sum_difference

end ConditionalFiber

section DeleteMask

/-- The local deletion test sees at most d(d+1)/2 sums of a d-element
set. This uses only commutativity and works with repeated representations. -/
theorem twice_self_sum_card_le {A : Type*} [AddCommSemigroup A] [DecidableEq A]
    (s : Finset A) :
    2 * ((s ×ˢ s).image (fun p => p.1+p.2)).card ≤ s.card * (s.card+1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    let old := (s ×ˢ s).image fun p => p.1+p.2
    let fresh := (insert a s).image fun y => a+y
    have hsub : ((insert a s ×ˢ insert a s).image (fun p => p.1+p.2)) ⊆ old ∪ fresh := by
      intro z hz
      obtain ⟨⟨x,y⟩, hp, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
      change x ∈ insert a s at hx
      change y ∈ insert a s at hy
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y,hy,rfl⟩)
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,hx,
          add_comm _ _⟩)
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩)
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le old fresh)
    have hfresh : fresh.card ≤ (insert a s).card := Finset.card_image_le
    change 2 * old.card ≤ _ at ih
    rw [Finset.card_insert_of_not_mem ha] at hfresh ⊢
    have hid : (s.card+1)*(s.card+1+1) = s.card*(s.card+1)+2*(s.card+1) := by ring1
    omega

/-- Uniform constant used for a single private deletion coordinate, in
integer arithmetic so the estimate needs no floating-point rounding. -/
theorem three_fifths_mask {A : Type*} [AddCommSemigroup A] [DecidableEq A]
    (q : ℕ) (hq : 10 ≤ q) (D : Finset A) (hD : D.card = q+1) :
    5 * ((D ×ˢ D).image (fun p => p.1+p.2)).card ≤ 3*(q^2+q+1) := by
  have hc := twice_self_sum_card_le D
  rw [hD] at hc
  obtain ⟨k,rfl⟩ : ∃ k, q = 10+k := ⟨q-10,by omega⟩
  have hid : 5*((10+k+1)*(10+k+1+1))+(k^2+11*k+6) = 6*((10+k)^2+(10+k)+1) := by ring1
  omega

#print axioms twice_self_sum_card_le
#print axioms three_fifths_mask

end DeleteMask

section PrivateBlocks

variable {B I R X H : Type*} [Add H]

/-- For each base sum and pair of matching edges, retain the projection to the
whole private block (all k coordinates). The two endpoints of one edge are
specified by their base roles. -/
structure Table (B I R X H : Type*) [Add H] where
  base : X → R
  phase : X → H
  short : B → I → R
  long : B → I → R
  LocalPhase : B → I → I → Type*
  project : (b : B) → (i j : I) → H → LocalPhase b i j

variable (T : Table B I R X H)

/-- Two shorts conflict if their possible completions to long endpoints
have equal sums in their private block. The predicate is frozen across
all full targets. Only the projection of the sums is compared. -/
def Conflict (x y : X) : Prop :=
  ∃ (b : B) (i j : I), i ≠ j ∧ T.base x = T.short b i ∧ T.base y = T.short b j ∧
    ∃ (v w : X), T.base v = T.long b i ∧ T.base w = T.long b j ∧
      T.project b i j (T.phase x + T.phase v) = T.project b i j (T.phase y + T.phase w)

def Adj (x y : X) : Prop :=
  T.base x ≠ T.base y ∧ ¬ Conflict T x y ∧ ¬ Conflict T y x

theorem adj_symm {x y : X} (h : Adj T x y) : Adj T y x :=
  ⟨Ne.symm h.1, h.2.2, h.2.1⟩

theorem adj_irrefl (x : X) : ¬ Adj T x x :=
  fun h => h.1 rfl

/-- Short endpoints admitting an actual completion at this one full target.
Using this subset of the paper's selected shorts suffices to hit every
matching representation. No intersection over target real coordinates is used. -/
def Selected (b : B) (t : H) (x : X) : Prop :=
  ∃ (i : I) (y : X), T.base x = T.short b i ∧ T.base y = T.long b i ∧
    T.phase x + T.phase y = t

theorem selected_independent {b : B} {t : H} {x y : X}
    (hx : Selected T b t x) (hy : Selected T b t y) : ¬ Adj T x y := by
  obtain ⟨i, v, hxi, hvi, hv⟩ := hx
  obtain ⟨j, w, hyj, hwj, hw⟩ := hy
  intro hedge
  have hij : i ≠ j := by
    rintro rfl
    exact hedge.1 (hxi.trans hyj.symm)
  exact hedge.2.1 ⟨b, i, j, hij, hxi, hyj, v, w, hvi, hwj,
    congrArg (T.project b i j) (hv.trans hw.symm)⟩

theorem match_hits_exactly_one {b : B} {t : H} {x y : X} {i : I}
    (hx : T.base x = T.short b i) (hy : T.base y = T.long b i)
    (hsum : T.phase x + T.phase y = t) (hedge : Adj T x y) :
    Selected T b t x ∧ ¬ Selected T b t y := by
  have hs : Selected T b t x := ⟨i, y, hx, hy, hsum⟩
  exact ⟨hs, fun h => selected_independent T hs h hedge⟩

end PrivateBlocks

namespace FiberMass

/-- One atom in a private coordinate's finite law of the two endpoints.
The flags record the requested local sum and membership in each block's
local deletion mask. Set the mask to true outside the block. -/
structure Atom (B : Type*) where
  mass : ℕ
  sumHit : Bool
  mask : B → Bool

variable {B : Type*}

def join (a b : Atom B) : Atom B :=
  ⟨a.mass*b.mass, a.sumHit && b.sumHit, fun h => a.mask h && b.mask h⟩

def joint (rows : List (List (Atom B))) : List (Atom B) :=
  match rows with
  | [] => [⟨1,true,fun _ => true⟩]
  | row :: rest => row.flatMap fun x => (joint rest).map (join x)

def weight (f : Atom B → ℕ) (xs : List (Atom B)) := (xs.map f).sum

def fiber (a : Atom B) : ℕ := if a.sumHit then a.mass else 0

def loss (h : B) (a : Atom B) : ℕ := if a.sumHit && a.mask h then a.mass else 0

private theorem weight_append (f : Atom B → ℕ) (xs ys : List (Atom B)) :
    weight f (xs ++ ys) = weight f xs + weight f ys := by simp [weight]

private theorem weight_map_join (f : Atom B → ℕ) (hm : ∀ x y, f (join x y) = f x * f y)
    (x : Atom B) (ys : List (Atom B)) :
    weight f (ys.map (join x)) = f x * weight f ys := by
  induction ys with
  | nil => simp [weight]
  | cons y ys ih => simpa [weight, hm, Nat.mul_add] using congrArg (f x*f y + ·) ih

private theorem weight_step (f : Atom B → ℕ) (hm : ∀ x y, f (join x y) = f x * f y)
    (xs ys : List (Atom B)) :
    weight f (xs.flatMap fun x => ys.map (join x)) = weight f xs * weight f ys := by
  induction xs with
  | nil => simp [weight]
  | cons x xs ih =>
    rw [List.flatMap_cons, weight_append, weight_map_join f hm, ih]
    simp [weight, Nat.add_mul]

private theorem fiber_join (x y : Atom B) : fiber (join x y) = fiber x * fiber y := by
  cases h : x.sumHit <;> cases k : y.sumHit <;> simp [join,fiber,h,k]

private theorem loss_join (h : B) (x y : Atom B) : loss h (join x y) = loss h x * loss h y := by
  cases a : x.sumHit <;> cases b : y.sumHit <;> cases c : x.mask h <;> cases d : y.mask h <;>
    simp [join,loss,a,b,c,d]

/-- The unnormalized weight at each fixed full sum factors exactly. -/
theorem joint_fiber (rows : List (List (Atom B))) :
    weight fiber (joint rows) = (rows.map (weight fiber)).prod := by
  induction rows with
  | nil => simp [joint,weight,fiber]
  | cons row rest ih => simp [joint,weight_step fiber fiber_join,ih]

/-- The numerator of conditional loss factors over coordinates even with
nonuniform or zero-mass atoms and at exceptional high-multiplicity sums. -/
theorem joint_loss (h : B) (rows : List (List (Atom B))) :
    weight (loss h) (joint rows) = (rows.map (weight (loss h))).prod := by
  induction rows with
  | nil => simp [joint,weight,loss]
  | cons row rest ih => simp [joint,weight_step (loss h) (loss_join h),ih]

private theorem weight_loss_le (h : B) (row : List (Atom B)) :
    weight (loss h) row ≤ weight fiber row := by
  induction row with
  | nil => simp [weight]
  | cons a row ih =>
    change loss h a + weight (loss h) row ≤ fiber a + weight fiber row
    apply Nat.add_le_add _ ih
    cases x : a.sumHit <;> cases y : a.mask h <;> simp [loss,fiber,x,y]

/-- A tagged coordinate marks whether this block uses it. Records in a
tagged row must satisfy the single-coordinate 3/5 estimate at this target.
Other coordinates may have any law. -/
theorem block_loss_bound (h : B) (rows : List (Bool × List (Atom B)))
    (hlocal : ∀ c ∈ rows, c.1 = true → 5*weight (loss h) c.2 ≤ 3*weight fiber c.2) :
    5^(rows.countP Prod.fst) * weight (loss h) (joint (rows.map Prod.snd)) ≤
    3^(rows.countP Prod.fst) * weight fiber (joint (rows.map Prod.snd)) := by
  rw [joint_loss, joint_fiber]
  induction rows with
  | nil => simp
  | cons c rest ih =>
    have hrest := ih (fun d hd => hlocal d (List.mem_cons_of_mem _ hd))
    rcases c with ⟨active,row⟩
    cases active with
    | false =>
      simpa [List.countP_cons, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
        Nat.mul_le_mul (weight_loss_le h row) hrest
    | true =>
      have hc := hlocal (true,row) (by simp) rfl
      simpa [List.countP_cons, Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
        Nat.mul_le_mul hc hrest

#print axioms joint_fiber
#print axioms joint_loss
#print axioms block_loss_bound

def survive (blocks : List B) (a : Atom B) : ℕ :=
  if a.sumHit && !(blocks.any a.mask) then a.mass else 0

private theorem union_step (h : B) (blocks : List B) (xs : List (Atom B)) :
    weight (survive blocks) xs ≤ weight (survive (h::blocks)) xs + weight (loss h) xs := by
  induction xs with
  | nil => simp [weight]
  | cons a xs ih =>
    have hp : survive blocks a ≤ survive (h::blocks) a + loss h a := by
      cases x : a.sumHit <;> cases y : a.mask h <;> cases z : blocks.any a.mask <;>
        simp [survive,loss,x,y,z]
    change survive blocks a + weight (survive blocks) xs ≤ survive (h::blocks) a + weight (survive (h::blocks)) xs + (loss h a + weight (loss h) xs)
    omega

private theorem union_bound (blocks : List B) (xs : List (Atom B)) :
    weight fiber xs ≤ weight (survive blocks) xs + (blocks.map (fun h => weight (loss h) xs)).sum := by
  induction blocks with
  | nil =>
    have he : survive ([] : List B) = fiber := by funext a; simp [survive,fiber]
    simp [he]
  | cons h blocks ih =>
    have := union_step h blocks xs
    simp only [List.map_cons,List.sum_cons]
    omega

private theorem scaled_sum_bound (P U : ℕ) (g : B → ℕ) (bs : List B)
    (hg : ∀ h ∈ bs, P * g h ≤ U) : P * (bs.map g).sum ≤ bs.length * U := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have hr := ih (fun h hh => hg h (List.mem_cons_of_mem _ hh))
    have hb := hg b (by simp)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.add_mul,Nat.one_mul]
    omega

/-- For a specified complete sum vector, choose flags for that vector's
coordinate fibers, and mark each block's k active coordinates. The surviving
weight satisfies 5^k total ≤ 5^k retained + F 3^k total for that very target.
No independence of different blocks is assumed or needed. -/
theorem target_retention (blocks : List B) (rows : List ((B → Bool) × List (Atom B))) (k : ℕ)
    (hcount : ∀ h ∈ blocks,
      ((rows.map fun c => (c.1 h, c.2)).countP Prod.fst) = k)
    (hlocal : ∀ h ∈ blocks, ∀ c ∈ rows, c.1 h = true →
      5 * weight (loss h) c.2 ≤ 3 * weight fiber c.2) :
    let xs := joint (rows.map Prod.snd)
    5^k * weight fiber xs ≤ 5^k * weight (survive blocks) xs +
      blocks.length * (3^k * weight fiber xs) := by
  let xs := joint (rows.map Prod.snd)
  have hblock (h : B) (hb : h ∈ blocks) : 5^k * weight (loss h) xs ≤ 3^k * weight fiber xs := by
    have he := block_loss_bound h (rows.map fun c => (c.1 h,c.2)) (by
      intro c hc
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
      exact hlocal h hb z hz)
    rw [hcount h hb] at he
    simpa [xs,List.map_map,Function.comp_def] using he
  have hsum := scaled_sum_bound _ _ _ blocks hblock
  have hub := Nat.mul_le_mul_left (5^k) (union_bound blocks xs)
  rw [Nat.mul_add] at hub
  exact hub.trans (Nat.add_le_add_left hsum _)

#print axioms target_retention

end FiberMass

section Orientation
open Finset
open scoped BigOperators

variable {X A : Type*} [AddCommMonoid A]

/-- A symmetric weight can include the iid product weight and the indicator
of the requested full phase sum. Each surviving edge carries that weight in
both orientations. The right side counts it once, from the selected endpoint.
The same independent set is used throughout the double sum. -/
theorem ordered_eq_twice_oriented (s : Finset X) (edge : X → X → Prop)
    [DecidableRel edge] (sel : X → Prop) [DecidablePred sel]
    (w : X → X → A) (hsym : ∀ x y, edge x y ↔ edge y x)
    (hw : ∀ x y, w x y = w y x)
    (hind : ∀ x y, sel x → sel y → ¬ edge x y) :
    (∑ x ∈ s, ∑ y ∈ s, if edge x y ∧ (sel x ∨ sel y) then w x y else 0) =
    (∑ x ∈ s, ∑ y ∈ s, if edge x y ∧ sel x ∧ ¬sel y then w x y else 0) +
    (∑ x ∈ s, ∑ y ∈ s, if edge x y ∧ sel x ∧ ¬sel y then w x y else 0) := by
  classical
  let f := fun x y => if edge x y ∧ sel x ∧ ¬sel y then w x y else 0
  have pointwise (x y : X) :
      (if edge x y ∧ (sel x ∨ sel y) then w x y else 0) = f x y + f y x := by
    by_cases he : edge x y <;> by_cases hx : sel x <;> by_cases hy : sel y
    all_goals first | exact (hind x y hx hy he).elim | simp [f, ← hsym x y, he, hx, hy, hw y x]
  calc
    _ = ∑ x ∈ s, ∑ y ∈ s, (f x y + f y x) := by simp_rw [pointwise]
    _ = (∑ x ∈ s, ∑ y ∈ s, f x y) + (∑ x ∈ s, ∑ y ∈ s, f y x) := by
      simp_rw [sum_add_distrib]
    _ = _ := congrArg ((∑ x ∈ s, ∑ y ∈ s, f x y) + ·) sum_comm

end Orientation

#print axioms selected_independent
#print axioms match_hits_exactly_one
#print axioms ordered_eq_twice_oriented

end ROCore.Universal
