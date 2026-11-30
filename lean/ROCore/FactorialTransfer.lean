import ROCore.Transfer
noncomputable section
namespace ROCore.Transfer
open RO Finset
open scoped BigOperators
private def extendBad (m l : ℕ) (bad : List ℤ) :=
  bad ++ (List.range l).map (fun j : ℕ => -(j:ℤ)-1) ++
    (List.range (2*l)).map (fun j : ℕ => 2*(m:ℤ)+1+j)

private theorem extend_len (m l : ℕ) (bad : List ℤ) :
    (extendBad m l bad).length = bad.length+3*l := by simp [extendBad]; omega

private theorem extend_cases {m l : ℕ} {bad : List ℤ} {s : ℤ}
    (lo : -(l:ℤ)<s) (hi : s<2*(m:ℤ)+2*l) :
    s ∈ extendBad m l bad ∨ (s ∈ J (2*m) ∧ s ∉ bad) := by
  simp only [extendBad,List.mem_append,List.mem_map,List.mem_range]
  by_cases h : s ∈ bad
  · exact Or.inl (Or.inl (Or.inl h))
  by_cases neg : s<0
  · exact Or.inl (Or.inl (Or.inr ⟨(-s-1).toNat,by omega,by omega⟩))
  by_cases top : 2*(m:ℤ)<s
  · exact Or.inl (Or.inr ⟨(s-2*(m:ℤ)-1).toNat,by omega,by omega⟩)
  · exact Or.inr ⟨mem_Icc.mpr ⟨by omega,by push_cast; omega⟩,h⟩

/-- P13.2 at an actual seed width, with explicit arithmetic-progression parameters.
Only bad coarse addresses inside the seed aperture are required as input.
The middle row has plain physical sites and carries no labels. -/
theorem factorial_lift (m l K j k : ℕ) (hl : 0<l) (hk : 0<k)
    (A : Finset (ℤ × ℕ)) (C : Finset ℤ)
    (ha : ∀ a ∈ A, a.1 ∈ J m ∧ 0<a.2 ∧ a.2≤K) (hc : C ⊆ J m)
    (bs bm : List ℤ)
    (outer : ∀ s ∈ J (2*m), s ∉ bs → ∃ i z : ℕ, 0<i ∧ i<z ∧ z≤K ∧
      labelPair A A s z i ∧ labelPair A A (s-l) z i)
    (mixed : ∀ s ∈ J (2*m), s ∉ bm → ∃ a ∈ A, ∃ c ∈ C, a.1+c=s) :
    let D := K.factorial
    let p := 1+D*(l*(j+2))
    let Q := p*p
    ∃ B E, PairOK (liftedWidth m Q l) B E ∧
      B.card ≤ A.card*(p+D) + 2*k + (bs.length+3*l)*(Q/k+2) ∧
      E.card ≤ C.card*(p+D) + (bm.length+3*l)*(Q/k+2) := by
  let D := K.factorial
  let h := l*(j+2)
  let p := 1+D*h
  let Q := p*p
  have hz : 0<D := K.factorial_pos
  have hh : 1<h := by
    have := Nat.le_mul_of_pos_left (j+2) hl
    dsimp [h]
    omega
  have pp : 0<p := by dsimp [p]; omega
  have hQ : 0<Q := Nat.mul_pos pp pp
  have Dp : D < p := by dsimp [p]; have := Nat.le_mul_of_pos_right D (by omega : 0<h); omega
  have p2 : 2≤p := by omega
  have fit : p+D ≤ Q := by
    dsimp [Q]; have := Nat.mul_le_mul_right p p2; omega
  have pe : 1+(K.factorial:ℤ)*(h:ℤ)=(p:ℤ) := by dsimp [p,D]; push_cast; ring1
  have qe : (Q:ℤ)=(p:ℤ)*p := Nat.cast_mul _ _
  let L := fun i : ℕ => ROCore.Cyclic.long p D (-(i:ℤ)*(h:ℤ))
  let S := Finset.Ico (0:ℤ) ((p:ℤ)+D)
  let C' := C.image (fun c : ℤ => (c,(0:ℕ)))
  have pc : p.Coprime l := by
    have ident : p = 1+(D*(j+2))*l := by dsimp [p,h]; ring1
    rw [ident,Nat.coprime_add_mul_right_left]
    exact Nat.coprime_one_left _
  have cop : Q.gcd l = 1 := Nat.coprime_mul_iff_left.mpr ⟨pc,pc⟩
  have lx (i : ℕ) (u : ℤ) (hu : u∈L i) : 0≤u ∧ u<Q := by
    rw [qe]
    exact ROCore.Cyclic.long_in_aperture (by exact_mod_cast pp) (by exact_mod_cast Dp.le) hu
  have sx (u : ℤ) (hu : u∈S) : 0≤u ∧ u<Q := by
    obtain ⟨h0,h1⟩ := mem_Ico.mp hu
    exact ⟨h0,h1.trans_le (by exact_mod_cast fit)⟩
  have hw : 1<(h:ℤ) := by exact_mod_cast hh
  have cyclic (i z : ℕ) (iz : i<z) (zK : z≤K) (t : ℤ) :
      ∃ u ∈ L z, ∃ v ∈ L i, (u+v)%Q=t%Q := by
    have hr : 0≤t%p ∧ t%p<(p:ℤ) := ⟨Int.emod_nonneg _ (by exact_mod_cast pp.ne'),Int.emod_lt_of_pos _ (by exact_mod_cast pp)⟩
    have o := ROCore.Cyclic.factorial_pair K z i iz zK h (t%p) (t/p) hw (pe ▸ hr)
    dsimp only at o
    rw [pe,Int.emod_add_ediv] at o
    simpa only [L,D,qe,Int.ModEq] using o
  have commonShort (a : ℤ × ℕ) (am : a∈A) (r : ℤ) (hr : 0≤r ∧ r<Q) :
      ∃ u ∈ L a.2, ∃ v ∈ S, u+v=r := by
    have ppos : 0<(p:ℤ) := by exact_mod_cast pp
    have rlow : 0≤r%p ∧ r%p<(p:ℤ) := ⟨Int.emod_nonneg _ ppos.ne',Int.emod_lt_of_pos _ ppos⟩
    have rhi : 0≤r/p ∧ r/p<(p:ℤ) :=
      ⟨Int.ediv_nonneg hr.1 ppos.le,(Int.ediv_lt_iff_lt_mul ppos).mpr (qe ▸ hr.2)⟩
    have o := ROCore.Cyclic.factorial_short K a.2 (ha _ am).2.1 (ha _ am).2.2 h (r%p) (r/p)
      hw (pe ▸ rlow) (pe ▸ rhi)
    dsimp only at o
    rw [pe,Int.emod_add_ediv] at o
    exact o
  have cm : ∀ c ∈ C', c.1 ∈ J m := by
    intro c mem
    obtain ⟨x,hx,rfl⟩ := mem_image.mp mem
    exact hc hx
  have outer' (s : ℤ) (lo : -(l:ℤ)<s) (hi : s<2*(m:ℤ)+2*l) :
      s ∈ extendBad m l bs ∨ ∃ i z, labelPair A A s i z ∧ labelPair A A (s-l) i z ∧
        ∀ t : ℤ, ∃ u∈L i, ∃ v∈L z, (u+v)%Q=t%Q := by
    rcases extend_cases lo hi with miss | ⟨hs,good⟩
    · exact Or.inl miss
    · obtain ⟨i,z,_,iz,zK,here,adj⟩ := outer s hs good
      exact Or.inr ⟨z,i,here,adj,cyclic i z iz zK⟩
  have mixed' (s : ℤ) (lo : -(l:ℤ)<s) (hi : s<2*(m:ℤ)+2*l) :
      s ∈ extendBad m l bm ∨ ∃ a ∈ A, ∃ c ∈ C', a.1+c.1=s := by
    rcases extend_cases lo hi with miss | ⟨hs,good⟩
    · exact Or.inl miss
    · obtain ⟨a,am,c,cm,e⟩ := mixed s hs good
      exact Or.inr ⟨a,am,(c,0),mem_image_of_mem _ cm,e⟩
  obtain ⟨B,E,ok,ub,ue⟩ := second_lift hQ hl hk cop A C' L S (fun a am => (ha a am).1)
    cm lx sx commonShort _ _ outer' mixed'
  rw [extend_len] at ub ue
  have per_label (a : ℤ × ℕ) : (L a.2).card ≤ p+D := by
    simpa only [L, Int.toNat_natCast] using
      (ROCore.Cyclic.long_card_le (p := (p:ℤ)) (D := (D:ℤ)) (a := -(a.2:ℤ)*h))
  have lc : (∑ a ∈ A, (L a.2).card) ≤ A.card*(p+D) := by
    calc
      _ ≤ ∑ _ ∈ A, (p+D) := Finset.sum_le_sum (fun (a : ℤ × ℕ) _ => per_label a)
      _ = _ := by simp
  have sc : S.card = p+D := by simp only [S,Int.card_Ico,sub_zero,← Nat.cast_add,Int.toNat_natCast]
  rw [sc] at ue
  exact ⟨B,E,ok,ub.trans (Nat.add_le_add_right (Nat.add_le_add_right lc _) _),
    ue.trans (Nat.add_le_add_right (Nat.mul_le_mul_right (p+D) card_image_le) _)⟩

/-- A single coarse layout supplies both the self-sum comparison at s and s-l
and the mixed-sum witnesses. Each bad list refers to actual integer addresses. -/
structure CoarseSeed (m l K : ℕ) where
  outerRow : Finset (ℤ × ℕ)
  middleRow : Finset ℤ
  selfBad : List ℤ
  mixedBad : List ℤ
  outerBox : ∀ a ∈ outerRow, a.1 ∈ J m ∧ 0 < a.2 ∧ a.2 ≤ K
  middleBox : middleRow ⊆ J m
  selfCover : ∀ s ∈ J (2*m), s ∉ selfBad → ∃ i z : ℕ, 0<i ∧ i<z ∧ z≤K ∧
    labelPair outerRow outerRow s z i ∧ labelPair outerRow outerRow (s-l) z i
  mixedCover : ∀ s ∈ J (2*m), s ∉ mixedBad → ∃ a ∈ outerRow, ∃ c ∈ middleRow, a.1+c=s

def digitWidth (K l j : ℕ) := 1+K.factorial*(l*(j+2))

/-- From one fixed labelled coarse layout, cover every integer width beyond
the first lifted width. The grouping size may vary across the lift sequence. -/
theorem factorial_all_widths {m l K : ℕ} (hl : 0<l) (s : CoarseSeed m l K)
    (groups : ℕ → ℕ) (hg : ∀ j, 0 < groups j) (N : ℕ)
    (start : familyWidth m l (digitWidth K l 0) (K.factorial*l) 0 ≤ N) :
    ∃ j B C, familyWidth m l (digitWidth K l 0) (K.factorial*l) j ≤ N ∧
      N < familyWidth m l (digitWidth K l 0) (K.factorial*l) (j+1) ∧ PairOK N B C ∧
      let p := digitWidth K l j
      let d := K.factorial*l
      let extra := 4*((((m+l)*(2*d*(N+l).sqrt+d*d)).sqrt)+1)
      B.card ≤ s.outerRow.card*(p+K.factorial) + 2*groups j +
        (s.selfBad.length+3*l)*(p*p/groups j+2) + extra ∧
      C.card ≤ s.middleRow.card*(p+K.factorial) +
        (s.mixedBad.length+3*l)*(p*p/groups j+2) + extra := by
  let d := K.factorial*l
  let p := digitWidth K l
  let U := fun j => s.outerRow.card*(p j+K.factorial) + 2*groups j +
      (s.selfBad.length+3*l)*(p j*p j/groups j+2)
  let V := fun j => s.middleRow.card*(p j+K.factorial) +
      (s.mixedBad.length+3*l)*(p j*p j/groups j+2)
  have seeds (j : ℕ) : ∃ B C, PairOK (familyWidth m l (p 0) d j) B C ∧
      B.card ≤ U j ∧ C.card ≤ V j := by
    have eqp : p 0 + j*d = p j := by dsimp [p,d,digitWidth]; ring
    unfold familyWidth
    rw [eqp]
    exact factorial_lift m l K j (groups j) hl (hg j) s.outerRow s.middleRow
      s.outerBox s.middleBox s.selfBad s.mixedBad s.selfCover s.mixedCover
  have hp : 0 < p 0 := by dsimp [p,digitWidth]; omega
  exact all_widths hl hp (Nat.mul_pos K.factorial_pos hl) U V seeds N start

#print axioms factorial_all_widths
#print axioms factorial_lift
end ROCore.Transfer
