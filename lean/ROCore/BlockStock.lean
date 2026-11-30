import ROCore.Deployment

noncomputable section
namespace ROCore.Deployment
open RO0001.Matching RO0001.Recovery BufferResponse TagWords TagFibers PrivateCoordinates

/-- A retained coarse target and its actual registered backup edges. A top pair
with a short end needs only the unshifted address. -/
def Stock {K D V : Type} {k : ℕ} (S : Slots K D V) (short : D → Set V)
    (top : V → Option (Fin k)) (site : V → ℤ) (M : ℕ) (s : ℤ)
    (keep : V → V → Prop) : Prop :=
  ∃ (d : D) (L R : Option K → Option (Fin k)), (∀ i, L i ≠ R i) ∧
    ∀ i (c : Bool), (c = false ∨ L i ≠ none ∧ R i ≠ none) →
      ∃ l r, Eligible S d i l r ∧ keep l r ∧ site l + site r = s-M*bit c ∧
        ((top l=L i ∧ top r=R i) ∨ (top l=R i ∧ top r=L i)) ∧
        (∀ b, l ∈ short b → r ∉ short b) ∧ (l ∈ short d ∨ r ∈ short d)

theorem Stock.realizes {K D V : Type} {p k n f P M : ℕ} [NeZero p]
    {S : Slots K D V} {short : D → Set V} {top : V → Option (Fin k)} {site : V → ℤ}
    {s : ℤ} {keep : V → V → Prop} (stock : Stock S short top site M s keep)
    (loc : D ⊕ D ↪ Fin n) (H : V → AddSubgroup (Labels p n f))
    (select : ∀ d (a b : Fin f → ZMod p), ∃ t : Option K, ∀ l r, Eligible S d t l r →
      ∀ ψ : Labels p n f, ψ (loc (.inl d))=a → ψ (loc (.inr d))=b →
      ∃ x∈H l, ∃ y∈H r, x+y=ψ)
    (W : Buffers.System k P) (hP : 0<P) (long : V ↪ Fin k)
    {r₀ : ℤ} (hr : r₀ ∈ Finset.Ico (0:ℤ) (period p P (n*f)))
    (good : r₀ ∉ MicroAddresses.excluded (n*f) p P (bad W)) :
    let U := fun v j => row W (digitType loc short long top v j)
    ∃ l r, keep l r ∧ ∃ c : Bool, site l+site r=s-M*bit c ∧ ∀ e : Bool,
      ∃ a ∈ fiber P (H l) (U l), ∃ b ∈ fiber P (H r) (U r),
        a+b+bit e=r₀+(period p P (n*f):ℤ)*bit c := by
  obtain ⟨d,L,R,hd,supply⟩ := stock
  obtain ⟨h0,h1⟩ := Finset.mem_Ico.mp hr
  let t : Fin (period p P (n*f)) := ⟨r₀.toNat, by omega⟩
  have ht : (t.val:ℤ)=r₀ := Int.toNat_of_nonneg h0
  obtain ⟨i,l,r,h⟩ := realize_block S d loc H (select d) W hP short long top site M s L R hd
    (fun _ => keep) supply t (ht ▸ good)
  exact ⟨l,r,ht ▸ h⟩

#print axioms Stock.realizes
end ROCore.Deployment
