import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic

/-! Integer realizations in the two amplification steps of MC16.15. -/

namespace RO0001.Recovery

/-- A target digit, its base and the two sets of permitted summands. -/
structure Digit where
  base : ℤ
  target : ℤ
  left : Set ℤ
  right : Set ℤ

def bit (b : Bool) : ℤ := if b then 1 else 0

/-- Least significant digit first. -/
def period : List Digit → ℤ
  | [] => 1
  | d :: tail => d.base * period tail

def targetValue : List Digit → ℤ
  | [] => 0
  | d :: tail => d.target + d.base * targetValue tail

def digits (side : Digit → Set ℤ) : List Digit → Set ℤ
  | [] => {0}
  | d :: tail => {n | ∃ u ∈ side d, ∃ z ∈ digits side tail, n = u + d.base * z}

/-- The two word values, with the incoming carry, add up in the integers. -/
def Realizes (ds : List Digit) (i o : Bool) : Prop :=
  ∃ x ∈ digits Digit.left ds, ∃ y ∈ digits Digit.right ds,
    x + y + bit i = targetValue ds + period ds * bit o

def Step (d : Digit) (i o : Bool) : Prop :=
  ∃ x ∈ d.left, ∃ y ∈ d.right, x + y + bit i = d.target + d.base * bit o

private theorem empty_realizes (i : Bool) : Realizes [] i i :=
  ⟨0, rfl, 0, rfl, by simp [targetValue, period]⟩

theorem realizes_cons {d : Digit} {ds : List Digit} {i mid o : Bool}
    (first : Step d i mid) (rest : Realizes ds mid o) : Realizes (d :: ds) i o := by
  obtain ⟨x, hx, y, hy, he⟩ := first
  obtain ⟨z, hz, t, ht, hf⟩ := rest
  refine ⟨_, ⟨x, hx, z, hz, rfl⟩, _, ⟨y, hy, t, ht, rfl⟩, ?_⟩
  simp only [targetValue, period]
  calc
    (x + d.base * z) + (y + d.base * t) + bit i =
        (x + y + bit i) + d.base * (z + t) := by ring1
    _ = d.target + d.base * (z + t + bit mid) := by rw [he]; ring1
    _ = _ := by rw [hf]; ring1

theorem realizes_of_total (ds : List Digit)
    (total : ∀ d ∈ ds, ∀ i, ∃ o, Step d i o) (i : Bool) :
    ∃ o, Realizes ds i o := by
  induction ds generalizing i with
  | nil => exact ⟨i, empty_realizes i⟩
  | cons d ds ih =>
    obtain ⟨mid, hmid⟩ := total d List.mem_cons_self i
    obtain ⟨o, ho⟩ := ih (fun e he => total e (List.mem_cons_of_mem d he)) mid
    exact ⟨o, realizes_cons hmid ho⟩

/-- MC16.1, (2). A single successful dedicated digit of a word makes
the outgoing carry independent of the incoming carry. -/
theorem synchronizing_digit (ds : List Digit)
    (total : ∀ d ∈ ds, ∀ i, ∃ o, Step d i o)
    (reset : ∃ d ∈ ds, ∃ o, ∀ i, Step d i o) :
    ∃ o, ∀ i, Realizes ds i o := by
  induction ds with
  | nil => simp at reset
  | cons d ds ih =>
    have tailTotal := fun e (he : e ∈ ds) => total e (List.mem_cons_of_mem d he)
    obtain ⟨e, he, o, hreset⟩ := reset
    rcases List.mem_cons.mp he with rfl | he
    · obtain ⟨out, hout⟩ := realizes_of_total ds tailTotal o
      exact ⟨out, fun i => realizes_cons (hreset i) hout⟩
    · obtain ⟨out, hout⟩ := ih tailTotal ⟨e, he, o, hreset⟩
      refine ⟨out, fun i => ?_⟩
      obtain ⟨mid, hmid⟩ := total d List.mem_cons_self i
      exact realizes_cons hmid (hout mid)

/-- Extended Euclid, on natural moduli with signed coefficients. -/
private theorem bezout (a b : ℕ) :
    ∃ x y : ℤ, (a.gcd b : ℤ) = a * x + b * y := by
  induction a, b using Nat.gcd.induction with
  | H0 b => exact ⟨0, 1, by simp⟩
  | H1 a b ha ih =>
    obtain ⟨x, y, hxy⟩ := ih
    refine ⟨y - (b / a : ℕ) * x, x, ?_⟩
    have hdiv : ((b % a : ℕ) : ℤ) + (a : ℤ) * ((b / a : ℕ) : ℤ) = b := by
      exact_mod_cast Nat.mod_add_div b a
    rw [Nat.gcd_rec, hxy]
    calc
      _ = (((b % a : ℕ) : ℤ) + a * ((b / a : ℕ) : ℤ)) * x +
          a * (y - ((b / a : ℕ) : ℤ) * x) := by ring1
      _ = _ := by rw [hdiv]; ring1

/-- Unique physical representation, including negative coarse addresses
in the left boundary layer. No primality of either modulus is needed. -/
theorem physical_address (T M : ℕ) (hT : 0 < T) (coprime : T.gcd M = 1) (n : ℤ) :
    ∃! sr : ℤ × ℤ, 0 ≤ sr.2 ∧ sr.2 < T ∧ n = T * sr.1 + M * sr.2 := by
  obtain ⟨u, v, hb⟩ := bezout T M
  rw [coprime] at hb
  have hT' : (0 : ℤ) < T := by exact_mod_cast hT
  let r := (v * n) % T
  let s := u * n + M * ((v * n) / T)
  have hr₀ : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hT')
  have hr₁ : r < T := Int.emod_lt_of_pos _ hT'
  have addr : n = T * s + M * r := by
    have hdiv := Int.emod_add_ediv (v * n) (T : ℤ)
    change r + T * (v * n / T) = v * n at hdiv
    calc
      n = ((T : ℤ) * u + M * v) * n := by rw [← hb]; simp
      _ = T * (u * n) + M * (v * n) := by ring1
      _ = _ := by rw [← hdiv]; dsimp [s]; ring1
  refine ⟨(s,r), ⟨hr₀,hr₁,addr⟩, ?_⟩
  rintro ⟨a,b⟩ ⟨hb₀,hb₁,hab⟩
  have hbr : b = r := by
    change 0 ≤ b at hb₀
    change b < (T : ℤ) at hb₁
    change n = T * a + M * b at hab
    have congr : v * n = b + (T : ℤ) * (v * a - u * b) := by
      calc
        v * n = v * (T * a + M * b) := by rw [hab]
        _ = (((T : ℤ) * u + M * v) * b) + T * (v * a - u * b) := by ring1
        _ = _ := by rw [← hb]; simp
    dsimp [r]
    rw [congr, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hb₀ hb₁]
  subst b
  change n = T * a + M * r at hab
  have ha : a = s := by exact mul_left_cancel₀ (ne_of_gt hT') (by linarith)
  exact Prod.ext ha rfl

/-- If the top digit produces carry c, the selected old edge uses coarse
sum s-M*c. The equality holds for actual integer coordinates. -/
theorem switch_edge {T M s r c x y u v : ℤ}
    (coarse : x + y = s - M * c) (fine : u + v = r + T * c) :
    (T*x + M*u) + (T*y + M*v) = T*s + M*r := by
  calc
    _ = T * (x + y) + M * (u + v) := by ring1
    _ = _ := by rw [coarse, fine]; ring1

/-- Complementarity modulo the base supplies a legal transition, with a
carry in {0,1}, for either input and any canonical target digit. -/
theorem step_of_modular_cover (d : Digit)
    (ht : 0 ≤ d.target ∧ d.target < d.base)
    (hl : ∀ x ∈ d.left, 0 ≤ x ∧ x < d.base)
    (hr : ∀ y ∈ d.right, 0 ≤ y ∧ y < d.base)
    (cover : ∀ t : ℤ, ∃ x ∈ d.left, ∃ y ∈ d.right, (x + y) % d.base = t % d.base)
    (i : Bool) : ∃ o, Step d i o := by
  obtain ⟨x,hx,y,hy,hmod⟩ := cover (d.target - bit i)
  have hx' := hl x hx
  have hy' := hr y hy
  have hbit : 0 ≤ bit i ∧ bit i ≤ 1 := by cases i <;> decide
  let z := x + y + bit i
  have hz : z % d.base = d.target := by
    dsimp [z]
    calc
      _ = ((d.target - bit i) + bit i) % d.base := by
        simp only [Int.add_emod (x+y) (bit i), Int.add_emod (d.target-bit i) (bit i), hmod]
      _ = _ := by rw [sub_add_cancel, Int.emod_eq_of_lt ht.1 ht.2]
  by_cases h : z < d.base
  · exact ⟨false,x,hx,y,hy,by simpa [bit, Int.emod_eq_of_lt (show 0 ≤ z by dsimp [z]; omega) h] using hz⟩
  · have hcanon : (z - d.base) % d.base = z - d.base :=
      Int.emod_eq_of_lt (by omega) (by dsimp [z] at *; omega)
    have hz' : z - d.base = d.target := by
      rw [← hcanon, sub_eq_add_neg, Int.add_neg_emod_self, hz]
    exact ⟨true,x,hx,y,hy,by simp [bit]; change z = _; omega⟩

/-- Decimal-style words remain in the finite physical aperture whenever each
digit belongs to its canonical interval. -/
theorem digits_in_range (side : Digit → Set ℤ) (ds : List Digit)
    (legal : ∀ d ∈ ds, 0 < d.base ∧ ∀ x ∈ side d, 0 ≤ x ∧ x < d.base)
    {z : ℤ} (hz : z ∈ digits side ds) : 0 ≤ z ∧ z < period ds := by
  induction ds generalizing z with
  | nil => change z = 0 at hz; simp [hz,period]
  | cons d ds ih =>
    obtain ⟨lo,hlo,hi,hhi,rfl⟩ := hz
    obtain ⟨hb,hd⟩ := legal d List.mem_cons_self
    obtain ⟨hl₀,hl₁⟩ := hd lo hlo
    obtain ⟨ht₀,ht₁⟩ := ih (fun e he => legal e (List.mem_cons_of_mem d he)) hhi
    simp only [period]
    constructor
    · exact add_nonneg hl₀ (mul_nonneg hb.le ht₀)
    · have := mul_le_mul_of_nonneg_left (show hi + 1 ≤ period ds by omega) hb.le
      nlinarith

/-- First-layer physical coordinates of entities are within the advertised
aperture. Distinct (coarse,fine) pairs have distinct coordinates by
`physical_address`. -/
theorem physical_range {T M m x u : ℤ} (hT : 0 < T) (hM : 0 ≤ M)
    (hx : 0 ≤ x ∧ x ≤ m) (hu : 0 ≤ u ∧ u < T) :
    0 ≤ T*x + M*u ∧ T*x + M*u ≤ T*m + M*(T-1) := by
  exact ⟨add_nonneg (mul_nonneg hT.le hx.1) (mul_nonneg hM hu.1),
    add_le_add (mul_le_mul_of_nonneg_left hx.2 hT.le)
      (mul_le_mul_of_nonneg_left (by omega) hM)⟩

/-- The physical target window introduces at most the two indicated coarse
boundary layers. These bounds apply also when the coarse index is negative. -/
theorem coarse_bounds {T M m n s r : ℤ} (hT : 0 < T) (hM : 0 < M)
    (hn : 0 ≤ n ∧ n ≤ 2*(T*m+M*(T-1)))
    (hr : 0 ≤ r ∧ r < T) (addr : n = T*s + M*r) :
    -M < s ∧ s < 2*m + 2*M := by
  constructor
  · by_contra! h
    have hs := mul_le_mul_of_nonneg_left h hT.le
    have hmr := mul_lt_mul_of_pos_left hr.2 hM
    nlinarith
  · by_contra! h
    have hs := mul_le_mul_of_nonneg_left h hT.le
    have hmr := mul_nonneg hM.le hr.1
    nlinarith

/-- The slot labelled by none is the vertical line. The other slots are
the lines through (1,m). -/
def killsLine {K : Type*} [Field K] (a b : K) : Option K → Prop
  | none => b = 0
  | some m => a + b*m = 0

theorem projective_cover {K : Type*} [Field K] (a b : K) :
    ∃ s : Option K, killsLine a b s := by
  by_cases hb : b = 0
  · exact ⟨none,hb⟩
  · refine ⟨some (b⁻¹ * (-a)), ?_⟩
    change a + b * (b⁻¹ * -a) = 0
    rw [← mul_assoc, mul_inv_cancel₀ hb, one_mul, add_neg_cancel]

/-- The private request is fixed before selecting a slot. The requested
coordinates off the private plane may depend arbitrarily on the selected
slot, as can the chosen backup edge. The premise is the output needed from
the annihilator calculation for that edge. -/
theorem private_request {K F L R : Type*} [Field K] (a b : K)
    (free : Option K → F)
    (available : Option K → L → R → K → K → F → Prop)
    (fiber : ∀ s x y f, killsLine x y s → ∃ l r, available s l r x y f) :
    ∃ s l r, available s l r a b (free s) := by
  obtain ⟨s,hs⟩ := projective_cover a b
  obtain ⟨l,r,h⟩ := fiber s a b (free s) hs
  exact ⟨s,l,r,h⟩

def endpoint (x : ℤ) (e : ℤ × ℤ) : Prop := x = e.1 ∨ x = e.2

/-- X16.49. Co-slot alternatives cannot give a second common slot to an
edge registered outside the current block. The globally abandoned cross sums
and the disjoint coarse address blocks are both used here. -/
theorem no_foreign_slot (block abandoned : Set ℤ) (slot : Set (ℤ × ℤ))
    (inBlock : ∀ e ∈ slot, e.1 + e.2 ∈ block)
    (cross : ∀ e ∈ slot, ∀ f ∈ slot, e ≠ f →
      ∀ x y, endpoint x e → endpoint y f → x+y ∈ abandoned)
    {x y : ℤ} (hxy : x ≠ y) (outside : x+y ∉ block) (retained : x+y ∉ abandoned) :
    ¬ ((∃ e ∈ slot, endpoint x e) ∧ ∃ f ∈ slot, endpoint y f) := by
  rintro ⟨⟨e,he,hx⟩,f,hf,hy⟩
  by_cases hef : e = f
  · subst f
    obtain h | h := hx <;> obtain h' | h' := hy
    · exact hxy (h.trans h'.symm)
    · exact outside (by simpa [h,h'] using inBlock e he)
    · exact outside (by simpa [h,h',add_comm] using inBlock e he)
    · exact hxy (h.trans h'.symm)
  · exact retained (cross e he f hf hef x y hx hy)
end RO0001.Recovery

#print axioms RO0001.Recovery.realizes_cons
#print axioms RO0001.Recovery.realizes_of_total
#print axioms RO0001.Recovery.synchronizing_digit
#print axioms RO0001.Recovery.physical_address
#print axioms RO0001.Recovery.switch_edge
#print axioms RO0001.Recovery.step_of_modular_cover
#print axioms RO0001.Recovery.digits_in_range
#print axioms RO0001.Recovery.physical_range
#print axioms RO0001.Recovery.coarse_bounds
#print axioms RO0001.Recovery.projective_cover
#print axioms RO0001.Recovery.private_request
#print axioms RO0001.Recovery.no_foreign_slot

