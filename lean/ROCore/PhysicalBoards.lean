import ROCore.SampledRegistration

noncomputable section
namespace ROCore.Sampled.Layout
open PhaseTable PhaseSampling RO0001 SlotStages

variable {M N J H : ℕ} [NeZero M]

abbrev Band (M H : ℕ) := Fin H × ZMod M

def coarse (lo : ℕ) (b : Band M H) (i : Fin (J+1)) : ℕ :=
  lo + (finProdFinEquiv (b.1,i)).val

private def localAddr (b : Band M H) (i : Fin (J+1)) : Fin (H*(J+1)*M) :=
  finProdFinEquiv (finProdFinEquiv (b.1,i),⟨b.2.val,b.2.val_lt⟩)

variable (lo : ℕ) (cap : M*lo + H*(J+1)*M ≤ 2*N+1)

def integerAddr (b : Band M H) (i : Fin (J+1)) : Address N :=
  ⟨M*lo + (localAddr b i).val, by have := (localAddr b i).isLt; omega⟩

theorem integer_val (b : Band M H) (i : Fin (J+1)) :
    ((integerAddr lo cap b i).val:ℤ) = site (coarse lo b i) b.2 := by
  change ((M*lo + (b.2.val+M*(finProdFinEquiv (b.1,i)).val):ℕ):ℤ) =
    M*(↑(lo + (finProdFinEquiv (b.1,i)).val):ℤ) + b.2.val
  push_cast
  ring

theorem integer_inj : Function.Injective (fun z : Band M H × Fin (J+1) => integerAddr lo cap z.1 z.2) := by
  rintro ⟨⟨b,t⟩,i⟩ ⟨⟨d,s⟩,j⟩ eq
  have h := Nat.add_left_cancel (congrArg Fin.val eq)
  have h' := finProdFinEquiv.injective (Fin.ext h)
  have hb := finProdFinEquiv.injective (congrArg Prod.fst h')
  have ht := ZMod.val_injective M (congrArg (fun z => z.2.val) h')
  change (b,i)=(d,j) at hb
  cases hb
  change t=s at ht
  rw [ht]

def flagged (tag : Bool) (b : Band M H) (i : Fin (J+1)) : Address (2*N+1) :=
  ⟨2*(integerAddr lo cap b i).val+tag.toNat,by
    have h := (integerAddr lo cap b i).isLt
    cases tag <;> simp <;> omega⟩

theorem flagged_separate (d e : Bool × Band M H) (hne : d ≠ e) (i j : Fin (J+1)) :
    flagged lo cap d.1 d.2 i ≠ flagged lo cap e.1 e.2 j := by
  intro he
  apply hne
  have h := congrArg Fin.val he
  change 2*(integerAddr lo cap d.2 i).val + d.1.toNat =
    2*(integerAddr lo cap e.2 j).val + e.1.toNat at h
  have ⟨same, v⟩ : d.1=e.1 ∧ integerAddr lo cap d.2 i = integerAddr lo cap e.2 j := by
    cases h₁ : d.1 <;> cases h₂ : e.1 <;> simp [h₁,h₂] at h ⊢ <;> first | omega | (apply Fin.ext; omega)
  exact Prod.ext same (congrArg Prod.fst (integer_inj lo cap (a₁ := (d.2,i)) (a₂ := (e.2,j)) v))

theorem predecessor (b : Band M H) (j : Fin J) :
    ((integerAddr lo cap b j.castSucc).val:ℤ) =
      ((integerAddr lo cap b j.succ).val:ℤ) - M := by
  rw [integer_val,integer_val]
  change (M:ℤ)*(↑(lo + (j.val+(J+1)*b.1.val)):ℤ) + b.2.val =
    M*(↑(lo + ((j.val+1)+(J+1)*b.1.val)):ℤ) + b.2.val - M
  push_cast
  ring

def board {q : ℕ} (law : CyclicLaw M) (slots : Bool × ZMod M → ZMod M → ℕ)
    (floorMean : Bool × ZMod M → ZMod M → ℝ)
    (total : ∀ z, ∑ c, slots z c = q^2+1)
    (allow : ∀ z c, 0 < slots z c → z.1 = false → allowed law z.2 c)
    (d : Bool × Band M H) : Board M N (J+1) q law where
  tag := d.1
  phase := d.2.2
  coarse := fun i => coarse lo d.2 i
  slots := slots (d.1,d.2.2)
  floorMean := floorMean (d.1,d.2.2)
  addr := flagged lo cap d.1 d.2
  addr_val := by
    intro i
    change ((2*(integerAddr lo cap d.2 i).val+d.1.toNat:ℕ):ℤ) = 2*site _ _ + _
    push_cast
    rw [integer_val]
  coarse_inj := by
    intro i j h
    have eq : coarse lo d.2 i = coarse lo d.2 j := Int.ofNat_inj.mp h
    exact congrArg Prod.snd (finProdFinEquiv.injective (Fin.ext (Nat.add_left_cancel eq)))
  outer := allow _
  total := total _

/-- Exact set of physical sums still needing repair in this layer. Each
retained band supplies all J non-head positions with a preceding address. -/
def missing (keep : Finset (Band M H)) : Finset (Address N) :=
  (Finset.univ.image (fun z : keep × Fin J => integerAddr lo cap z.1.val z.2.succ))ᶜ

theorem missing_card (keep : Finset (Band M H)) :
    (missing lo cap keep).card = 2*N+1 - keep.card*J := by
  classical
  have emb : Function.Injective (fun z : keep × Fin J => integerAddr lo cap z.1.val z.2.succ) := by
    intro x y eq
    have hh := integer_inj lo cap (a₁ := (x.1.val,x.2.succ)) (a₂ := (y.1.val,y.2.succ)) eq
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hh)) (Fin.succ_inj.mp (congrArg Prod.snd hh))
  simp [missing,Finset.card_compl,Finset.card_image_of_injective _ emb,Fintype.card_prod]

theorem available (keep : Finset (Band M H)) (s : Address N) (hs : s ∉ missing lo cap keep) :
    ∃ b ∈ keep, ∃ i : Fin J, integerAddr lo cap b i.succ = s ∧
      ((integerAddr lo cap b i.castSucc).val:ℤ) = s.val - M := by
  classical
  have hin : s ∈ Finset.univ.image (fun z : keep × Fin J => integerAddr lo cap z.1.val z.2.succ) := by
    simpa [missing] using hs
  obtain ⟨⟨b,i⟩,_,eq⟩ := Finset.mem_image.mp hin
  exact ⟨b,b.property,i,eq,eq ▸ predecessor lo cap b i⟩

/-- Fit the maximal collection of full blocks in the common no-carry and
one-carry interior used by the two color-load estimates. -/
def first (k : ℕ) := 2*k-2
def count (m k J : ℕ) := (2*m-first k)/(J+1)

private theorem count_bounds {m k J : ℕ} (hm : first k ≤ 2*m) :
    first k + count m k J*(J+1) ≤ 2*m ∧
    2*m ≤ first k + count m k J*(J+1) + J := by
  have eq := Nat.div_add_mod' (2*m-first k) (J+1)
  have rem : (2*m-first k)%(J+1) < J+1 := Nat.mod_lt _ (Nat.succ_pos J)
  unfold count
  omega

theorem fits {m k : ℕ} (hN : N+1 = (m+k)*M) (hk : 0 < k) (hm : first k ≤ 2*m) :
    M*first k + count m k J*(J+1)*M ≤ 2*N+1 := by
  have h := Nat.mul_le_mul_right M (count_bounds (J := J) hm).1
  have pos := Nat.mul_pos hk (NeZero.pos M)
  rw [Nat.add_mul] at h hN
  rw [Nat.mul_assoc 2 m M] at h
  rw [Nat.mul_comm M]
  omega

theorem interior {m k : ℕ} (hm : first k ≤ 2*m) (b : Band M (count m k J)) (i : Fin (J+1)) :
    2*(k:ℤ)-2 ≤ (coarse (first k) b i:ℤ) ∧ (coarse (first k) b i:ℤ) ≤ 2*(m:ℤ)-1 := by
  have hi := (finProdFinEquiv (b.1,i)).isLt
  have hc := (count_bounds (J := J) hm).1
  unfold coarse first at *
  omega

/-- Boundary and tail cells, first addresses, and omitted full blocks give
three explicit charges in the original physical aperture. -/
theorem missing_bound {m k : ℕ} (hN : N+1 = (m+k)*M) (hk : 0 < k)
    (hm : first k ≤ 2*m) (keep : Finset (Band M (count m k J))) :
    (missing (first k) (fits hN hk hm) keep).card ≤
      (4*k+J)*M + count m k J*M + ((count m k J)*M-keep.card)*J := by
  rw [missing_card]
  have h := (count_bounds (J := J) hm).2
  have lo : first k ≤ 2*k := Nat.sub_le _ _
  have hi : 2*m+2*k ≤ 4*k+J + count m k J*(J+1) := by omega
  have total := Nat.mul_le_mul_right M hi
  have size : keep.card ≤ count m k J*M := by
    simpa [Band,Fintype.card_prod,ZMod.card] using (Finset.card_le_univ keep)
  have recover := congrArg (fun n : ℕ => n*J) (Nat.sub_add_cancel size)
  have endcap : 2*N+1 ≤ (2*m+2*k)*M := by rw [show 2*m+2*k=2*(m+k) by ring, Nat.mul_assoc,←hN]; omega
  have cover := endcap.trans total
  rw [Nat.add_mul] at cover
  rw [show count m k J*(J+1)*M = count m k J*M + count m k J*M*J by ring] at cover
  dsimp at recover
  rw [Nat.add_mul] at recover
  omega

variable {B : Type} [Fintype B] [DecidableEq B]

def retainedBands (G : Finset (Bool × B)) (keep : Finset G) (tag : Bool) : Finset B := by
  classical
  exact Finset.univ.filter fun b => ∃ i : keep, i.val.val = (tag,b)

theorem retained_iff {G : Finset (Bool × B)} {keep : Finset G} {tag : Bool} {b : B} :
    b ∈ retainedBands G keep tag ↔ ∃ i : keep, i.val.val = (tag,b) := by
  classical
  simp [retainedBands]

/-- A layer loses at most all the pre-registration failures and all the
post-registration failures together. Both terms use the original sample. -/
theorem lost_bands (G : Finset (Bool × B)) (keep : Finset G) (tag : Bool) :
    Fintype.card B - (retainedBands G keep tag).card ≤ Gᶜ.card + keepᶜ.card := by
  classical
  let allKeep := keep.map (Function.Embedding.subtype (fun i => i ∈ G))
  let lost := (retainedBands G keep tag)ᶜ
  have cover : lost.image (fun b => (tag,b)) ⊆ allKeepᶜ := by
    intro v hv
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
    apply Finset.mem_compl.mpr
    intro ok
    obtain ⟨i,hi,eq⟩ := Finset.mem_map.mp ok
    exact (Finset.mem_compl.mp hb) (retained_iff.mpr ⟨⟨i,hi⟩,eq⟩)
  have h := Finset.card_le_card cover
  rw [Finset.card_image_of_injective _ (fun _ _ eq => congrArg Prod.snd eq)] at h
  simp only [lost,allKeep,Finset.card_compl,Finset.card_map] at h
  have hG := Finset.card_le_univ G
  have hkeep := Finset.card_le_univ keep
  simp only [Fintype.card_coe] at hkeep
  simp only [Finset.card_compl,Fintype.card_coe]
  omega

#print axioms integer_val
#print axioms flagged_separate
#print axioms board
#print axioms predecessor
#print axioms missing_card
#print axioms available
#print axioms fits
#print axioms interior
#print axioms missing_bound
#print axioms retained_iff
#print axioms lost_bands
end ROCore.Sampled.Layout
