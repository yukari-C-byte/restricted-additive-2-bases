import ROCore.FactorialTransfer

noncomputable section
namespace ROCore.Amplified
open Finset RO ROCore.Transfer RO0001.Recovery

def width (m T M : ℕ) := T*m + M*(T-1)
def atSite (T M : ℕ) (s r : ℤ) := T*s + M*r

private def boundaries (m M : ℕ) :=
  Ico (-(M:ℤ)) 0 ∪ Ioc (2*(m:ℤ)) (2*m+2*M)

def excluded (m T M : ℕ) (C : Finset ℤ) (D : ℤ → Finset ℤ) :=
  ((((C ∪ boundaries m M) ×ˢ Ico (0:ℤ) T).image (fun t => atSite T M t.1 t.2)) ∪
    (J (2*m)).biUnion (fun s => (D s).image (atSite T M s))) ∩ J (2*width m T M)

theorem excluded_card (m T M : ℕ) (C : Finset ℤ) (D : ℤ → Finset ℤ) :
    (excluded m T M C D).card ≤ (C.card+3*M)*T+∑ s ∈ J (2*m), (D s).card := by
  have bd : (boundaries m M).card ≤ 3*M := by
    apply (card_union_le ..).trans
    simp [Int.card_Ico,Int.card_Ioc]
    omega
  apply (card_le_card inter_subset_left).trans
  apply (card_union_le ..).trans
  apply Nat.add_le_add
  · apply card_image_le.trans
    rw [card_product]
    simp only [Int.card_Ico,sub_zero,Int.toNat_natCast]
    exact Nat.mul_le_mul_right _ ((card_union_le ..).trans (Nat.add_le_add_left bd _))
  · exact card_biUnion_le.trans (sum_le_sum fun s _ => card_image_le)

private theorem decode {m T M : ℕ} (hT : 0<T) (hM : 0<M) (gcd : T.Coprime M)
    {C : Finset ℤ} {D : ℤ → Finset ℤ} {n : ℤ} (hn : n ∈ J (2*width m T M))
    (ok : n ∉ excluded m T M C D) :
    ∃ s ∈ J (2*m), s ∉ C ∧ ∃ r ∈ Ico (0:ℤ) T, r ∉ D s ∧ n = atSite T M s r := by
  obtain ⟨⟨s,r⟩,⟨hr₀,hr₁,addr⟩,_⟩ := physical_address T M hT gcd n
  change n = atSite T M s r at addr
  have he : r ∈ Ico (0:ℤ) T := mem_Ico.mpr ⟨hr₀,hr₁⟩
  have hco : s ∉ C ∪ boundaries m M := by
    intro hh
    exact ok (mem_inter.mpr ⟨mem_union_left _ (addr ▸ mem_image_of_mem _ (show (s,r) ∈
      (C ∪ boundaries m M) ×ˢ Ico (0:ℤ) T from mem_product.mpr ⟨hh,he⟩)),hn⟩)
  have hspan := mem_Icc.mp hn
  have hb := coarse_bounds (by exact_mod_cast hT : (0:ℤ)<T) (by exact_mod_cast hM : (0:ℤ)<M)
    (m := (m:ℤ)) (n := n) (by
      simpa [width,Nat.cast_sub (show 1≤T by omega)] using hspan)
    ⟨hr₀,hr₁⟩ addr
  have hJ : s ∈ J (2*m) := by
    have hh : s ∉ boundaries m M := fun h => hco (mem_union_right _ h)
    simp only [boundaries,mem_union,mem_Ico,mem_Ioc] at hh
    apply mem_Icc.mpr
    push_cast
    omega
  refine ⟨s,hJ,fun h => hco (mem_union_left _ h),r,he,?_,addr⟩
  intro hd
  exact ok (mem_inter.mpr ⟨mem_union_right _ (mem_biUnion.mpr ⟨s,hJ,addr ▸ mem_image_of_mem _ hd⟩),hn⟩)

/-- The two physical rows can have different vertex sets; two distinct
physical entities may share a site. A lift uses that entity's own integer fiber. -/
structure Row (m T : ℕ) (V : Type*) where
  vertices : Finset V
  site : V → ℤ
  fiber : V → Finset ℤ
  sites : ∀ a ∈ vertices, site a ∈ J m
  bounds : ∀ a ∈ vertices, ∀ u ∈ fiber a, 0 ≤ u ∧ u < T

def witness {m T V U} (A : Row m T V) (B : Row m T U) (M : ℕ) (s r : ℤ)
    (a : V) (b : U) (e : Bool) : Prop :=
  ∃ out : Bool, A.site a + B.site b = s - M*bit out ∧
    ∃ u ∈ A.fiber a, ∃ v ∈ B.fiber b, u+v+bit e = r+T*bit out

private theorem lifted {m T V U} {A : Row m T V} {B : Row m T U} {M : ℕ} {s r a b e}
    (w : witness A B M s r a b e) : ∃ u ∈ A.fiber a, ∃ v ∈ B.fiber b,
      atSite T M (A.site a) u + atSite T M (B.site b) v = atSite T M s r - M*bit e := by
  obtain ⟨c,hc,u,hu,v,hv,he⟩ := w
  refine ⟨u,hu,v,hv,?_⟩
  unfold atSite
  linear_combination (T:ℤ)*hc + (M:ℤ)*he

private theorem inside {m T M V} (A : Row m T V) (hT : 0<T) {a} (ha : a ∈ A.vertices)
    {u} (hu : u ∈ A.fiber a) : atSite T M (A.site a) u ∈ J (width m T M) := by
  apply mem_Icc.mpr
  simpa [width,atSite,Nat.cast_sub (show 1≤T by omega)] using
    physical_range (by exact_mod_cast hT : (0:ℤ)<T) (Int.natCast_nonneg M)
      (mem_Icc.mp (A.sites _ ha)) (A.bounds _ ha _ hu)

theorem make_seed {m T M K : ℕ} (hT : 0<T) (hM : 0<M) (gcd : T.Coprime M)
    {V U : Type*} (A : Row m T V) (B : Row m T U) (label : V → ℕ)
    (labels : ∀ a ∈ A.vertices, 0 < label a ∧ label a ≤ K)
    (C E : Finset ℤ) (D F : ℤ → Finset ℤ)
    (self : ∀ s ∈ J (2*m), s ∉ C → ∀ r ∈ Ico (0:ℤ) T, r ∉ D s →
      ∃ i j, 0 < i ∧ i < j ∧ j ≤ K ∧ ∀ e : Bool, ∃ a ∈ A.vertices, ∃ b ∈ A.vertices,
        label a = j ∧ label b = i ∧ witness A A M s r a b e)
    (mixed : ∀ s ∈ J (2*m), s ∉ E → ∀ r ∈ Ico (0:ℤ) T, r ∉ F s →
      ∃ a ∈ A.vertices, ∃ b ∈ B.vertices, witness A B M s r a b false) :
    ∃ W : CoarseSeed (width m T M) M K,
      W.outerRow.card ≤ ∑ a ∈ A.vertices, (A.fiber a).card ∧
      W.middleRow.card ≤ ∑ b ∈ B.vertices, (B.fiber b).card ∧
      W.selfBad.length ≤ (C.card+3*M)*T+∑ s ∈ J (2*m), (D s).card ∧
      W.mixedBad.length ≤ (E.card+3*M)*T+∑ s ∈ J (2*m), (F s).card := by
  classical
  let outer := A.vertices.biUnion fun a => (A.fiber a).image fun u => (atSite T M (A.site a) u,label a)
  let middle := B.vertices.biUnion fun a => (B.fiber a).image (atSite T M (B.site a))
  have mo a (ha : a ∈ A.vertices) u (hu : u ∈ A.fiber a) :
      (atSite T M (A.site a) u,label a) ∈ outer :=
    mem_biUnion.mpr ⟨a,ha,mem_image_of_mem _ hu⟩
  let W : CoarseSeed (width m T M) M K := {
    outerRow := outer
    middleRow := middle
    selfBad := (excluded m T M C D).toList
    mixedBad := (excluded m T M E F).toList
    outerBox := by
      intro z hz
      obtain ⟨a,ha,ha'⟩ := mem_biUnion.mp hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ha'
      exact ⟨inside A hT ha hu,labels a ha⟩
    middleBox := by
      intro z hz
      obtain ⟨a,ha,ha'⟩ := mem_biUnion.mp hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ha'
      exact inside B hT ha hu
    selfCover := by
      intro n hn hn'
      obtain ⟨s,hs,hc,r,hr,hd,haddr⟩ := decode hT hM gcd hn (by simpa using hn' : n ∉ excluded m T M C D)
      obtain ⟨i,j,hi,hij,hj,H⟩ := self s hs hc r hr hd
      have both e : labelPair outer outer (n-M*bit e) j i := by
        obtain ⟨a,ha,b,hb,za,zb,hw⟩ := H e
        obtain ⟨u,hu,v,hv,he⟩ := lifted hw
        refine ⟨_,_,haddr ▸ he,Or.inl ⟨za ▸ mo _ ha _ hu,zb ▸ mo _ hb _ hv⟩⟩
      exact ⟨i,j,hi,hij,hj,by simpa [bit] using both false,by simpa [bit] using both true⟩
    mixedCover := by
      intro n hn hn'
      obtain ⟨s,hs,hc,r,hr,hd,haddr⟩ := decode hT hM gcd hn (by simpa using hn' : n ∉ excluded m T M E F)
      obtain ⟨a,ha,b,hb,hw⟩ := mixed s hs hc r hr hd
      obtain ⟨u,hu,v,hv,he⟩ := lifted hw
      exact ⟨_,mo _ ha _ hu,_,mem_biUnion.mpr ⟨b,hb,mem_image_of_mem _ hv⟩,by simpa [bit,haddr] using he⟩
  }
  exact ⟨W,card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le),
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le),
    by simpa [W] using excluded_card m T M C D,by simpa [W] using excluded_card m T M E F⟩

#print axioms excluded_card
#print axioms make_seed
end ROCore.Amplified
