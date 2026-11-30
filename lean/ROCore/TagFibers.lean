import ROCore.TagWords

noncomputable section
namespace ROCore.TagFibers
open Finset PrivateCoordinates TagWords RO0001.Matching RO0001.Recovery
variable {p n f : ℕ} [NeZero p]

def flat (x : Labels p n f) (i : Fin (n*f)) : ZMod p :=
  x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

def fiber (P : ℕ) (H : AddSubgroup (Labels p n f))
    (U : Fin (n*f+1) → Finset ℤ) : Finset ℤ := by
  classical
  exact (univ : Finset H).biUnion fun x => (Fintype.piFinset U).image
      (TagWords.pack p P fun j => (flat x.val j).val)

theorem fiber_card (P : ℕ) (H : AddSubgroup (Labels p n f)) (U : Fin (n*f+1) → Finset ℤ) :
    (fiber P H U).card ≤ Nat.card H * ∏ j, (U j).card := by
  classical
  unfold fiber
  apply (Finset.card_biUnion_le).trans
  calc _ ≤ ∑ _x : H, (Fintype.piFinset U).card := sum_le_sum fun _ _ => card_image_le
       _ = _ := by simp [Fintype.card_piFinset,Nat.card_eq_fintype_card]

theorem fiber_range (P : ℕ) (H : AddSubgroup (Labels p n f)) (U : Fin (n*f+1) → Finset ℤ)
    (hb : ∀ i z, z∈U i → 0≤z ∧ z<P) : ∀ z ∈ fiber P H U, 0≤z ∧ z<TagWords.period p P (n*f) := by
  classical
  intro z hz
  obtain ⟨x,_,hx⟩ := mem_biUnion.mp hz
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  exact pack_range _ _ (fun j => ⟨Int.natCast_nonneg _,by exact_mod_cast (flat x.val j).val_lt⟩)
    (fun j => hb j _ (Fintype.mem_piFinset.mp hu j))

private theorem mem_fiber (P : ℕ) {H : AddSubgroup (Labels p n f)} {U : Fin (n*f+1) → Finset ℤ}
    {x : Labels p n f} (hx : x∈H) {u : Fin (n*f+1) → ℤ} (hu : ∀ j, u j ∈ U j) :
    pack p P (fun j => (flat x j).val) u ∈ fiber P H U := by
  classical
  exact mem_biUnion.mpr ⟨⟨x,hx⟩,mem_univ _,mem_image_of_mem _ (Fintype.mem_piFinset.mpr hu)⟩

/-- First choose the slot using only the target private digits. For its
actual backup edge choose the remaining digit requests using that edge's
buffer outputs. The chosen slot and edge answer both adjacent integer targets. -/
theorem chosen_edge {K D V : Type} (S : Slots K D V) (d : D) (loc : D ⊕ D ↪ Fin n)
    (H : V → AddSubgroup (Labels p n f)) (P : ℕ) (U : V → Fin (n*f+1) → Finset ℤ)
    (select : ∀ a b : Fin f → ZMod p, ∃ s : Option K,
      ∀ l r, Eligible S d s l r → ∀ ψ : Labels p n f,
        ψ (loc (.inl d))=a → ψ (loc (.inr d))=b → ∃ x∈H l, ∃ y∈H r, x+y=ψ)
    (l r : Option K → V) (he : ∀ s, Eligible S d s (l s) (r s))
    (t : Labels p n f) (u : Fin (n*f+1) → ℤ) (out : Option K → Fin (n*f+1) → Bool)
    (privateZero : ∀ s (side : Bool) (j : Fin f), out s (finProdFinEquiv (loc (if side then .inl d else .inr d),j)).castSucc = false)
    (buf : ∀ s j c, ∃ a ∈ U (l s) j, ∃ b ∈ U (r s) j,
      a+b+bit c = u j+(P:ℤ)*bit (out s j)) :
    ∃ s : Option K, ∀ c, ∃ a ∈ fiber P (H (l s)) (U (l s)), ∃ b ∈ fiber P (H (r s)) (U (r s)),
      a+b+bit c = pack p P (fun j => (flat t j).val) u +
        (TagWords.period p P (n*f):ℤ)*bit (out s (Fin.last _)) := by
  classical
  obtain ⟨s,slot⟩ := select (t (loc (.inl d))) (t (loc (.inr d)))
  let req : Labels p n f := fun i j => t i j -
    ((bit (out s (finProdFinEquiv (i,j)).castSucc):ℤ) : ZMod p)
  have ha : req (loc (.inl d)) = t (loc (.inl d)) := by
    funext j
    have hz := privateZero s true j
    change out s (finProdFinEquiv (loc (.inl d),j)).castSucc = false at hz
    simp [req,hz,bit]
  have hb : req (loc (.inr d)) = t (loc (.inr d)) := by
    funext j
    have hz := privateZero s false j
    change out s (finProdFinEquiv (loc (.inr d),j)).castSucc = false at hz
    simp [req,hz,bit]
  obtain ⟨x,hx,y,hy,xy⟩ := slot _ _ (he s) req ha hb
  have htag (j) : flat x j + flat y j + (bit (out s j.castSucc):ℤ) = flat t j := by
    change flat (x+y) j + _ = _
    rw [xy]
    have ej : finProdFinEquiv ((finProdFinEquiv.symm j).1,(finProdFinEquiv.symm j).2) = j := finProdFinEquiv.apply_symm_apply j
    simp only [flat,req,ej,sub_add_cancel]
  refine ⟨s,fun c => ?_⟩
  obtain ⟨u₁,u₂,mem,h⟩ := pack_realizes (flat x) (flat y) (flat t) _ _ u (out s) (buf s) htag c
  exact ⟨_,mem_fiber P hx (fun j => (mem j).1),_,mem_fiber P hy (fun j => (mem j).2),h⟩

#print axioms fiber_card
#print axioms fiber_range
#print axioms chosen_edge
end ROCore.TagFibers
