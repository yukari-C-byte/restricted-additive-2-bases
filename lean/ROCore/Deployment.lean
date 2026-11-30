import ROCore.BufferResponse
import ROCore.MicroAddresses
import ROCore.AmplifiedSeed

noncomputable section
namespace ROCore.Deployment
open Finset TagFibers TagWords BufferResponse Buffers PrivateCoordinates RO0001.Matching RO0001.Recovery

variable {D K V : Type} {p k n f P : ℕ} [NeZero p]

/-- The owner of a prime digit, if its coordinate belongs to a private plane. -/
def owner (loc : D ⊕ D ↪ Fin n) (i : Fin n) : Option D := by
  classical
  exact if h : ∃ b, loc b = i then some (Sum.elim id id h.choose) else none

private theorem owner_at (loc : D ⊕ D ↪ Fin n) (b : D ⊕ D) :
    owner loc (loc b) = some (Sum.elim id id b) := by
  classical
  have h : ∃ b', loc b' = loc b := ⟨b,rfl⟩
  simp [owner,h,loc.injective h.choose_spec]

/-- At an owned digit exactly the specified vertices take the common short type.
All other internal types distinguish physical vertices. At the top only roles matter. -/
def digitType (loc : D ⊕ D ↪ Fin n) (short : D → Set V) (long : V ↪ Fin k)
    (top : V → Option (Fin k)) (v : V) : Fin (n*f+1) → Option (Fin k) := by
  classical
  exact Fin.lastCases (top v) fun j => if ∃ d ∈ owner loc (finProdFinEquiv.symm j).1,
    v ∈ short d then none else some (long v)

private theorem diff {loc : D ⊕ D ↪ Fin n} {short : D → Set V} {long : V ↪ Fin k}
    {top : V → Option (Fin k)} {l r : V} (ne : l ≠ r)
    (safe : ∀ b, l ∈ short b → r ∉ short b) (j : Fin (n*f)) :
    digitType loc short long top l j.castSucc ≠ digitType loc short long top r j.castSucc := by
  classical
  simp only [digitType,Fin.lastCases_castSucc]
  cases h : owner loc (finProdFinEquiv.symm j).1 with
  | none => simpa using fun e => ne (long.injective e)
  | some d =>
    by_cases hl : l ∈ short d
    · simp [hl,safe d hl]
    · by_cases hr : r ∈ short d
      · simp [hl,hr]
      · simpa [hl,hr] using fun e => ne (long.injective e)

private theorem own_short {loc : D ⊕ D ↪ Fin n} {short : D → Set V} {long : V ↪ Fin k}
    {top : V → Option (Fin k)} {l r : V} {d : D}
    (touch : l ∈ short d ∨ r ∈ short d) (side : Bool) (z : Fin f) :
    let j := (finProdFinEquiv (loc (if side then .inl d else .inr d),z)).castSucc
    digitType loc short long top l j = none ∨ digitType loc short long top r j = none := by
  classical
  simp only [digitType,Fin.lastCases_castSucc,Equiv.symm_apply_apply,owner_at]
  cases side <;> rcases touch with h|h <;> simp [h]

/-- The condition for a zero top carry requires one backup only. Two long top
roles may request either address. Edge orientation may vary between backups. -/
theorem realize_block (S : Slots K D V) (d : D) (loc : D ⊕ D ↪ Fin n)
    (H : V → AddSubgroup (Labels p n f))
    (select : ∀ a b : Fin f → ZMod p, ∃ s : Option K, ∀ l r, Eligible S d s l r →
      ∀ ψ : Labels p n f, ψ (loc (.inl d))=a → ψ (loc (.inr d))=b →
      ∃ x∈H l, ∃ y∈H r, x+y=ψ)
    (W : System k P) (hP : 0<P) (short : D → Set V) (long : V ↪ Fin k)
    (top : V → Option (Fin k)) (site : V → ℤ) (M : ℕ) (s : ℤ)
    (L R : Option K → Option (Fin k)) (different : ∀ i, L i ≠ R i)
    (keep : Option K → V → V → Prop)
    (supply : ∀ i (c : Bool), (c = false ∨ L i ≠ none ∧ R i ≠ none) →
      ∃ l r, Eligible S d i l r ∧ keep i l r ∧ site l + site r = s - M*bit c ∧
        ((top l=L i ∧ top r=R i) ∨ (top l=R i ∧ top r=L i)) ∧
        (∀ b, l ∈ short b → r ∉ short b) ∧ (l ∈ short d ∨ r ∈ short d))
    (r₀ : Fin (period p P (n*f))) (good : (r₀.val:ℤ) ∉
      MicroAddresses.excluded (n*f) p P (bad W)) :
    let U := fun v j => row W (digitType loc short long top v j)
    ∃ i l r, keep i l r ∧ ∃ c : Bool, site l + site r = s-M*bit c ∧ ∀ e : Bool,
      ∃ a ∈ fiber P (H l) (U l), ∃ b ∈ fiber P (H r) (U r),
        a+b+bit e=(r₀.val:ℤ)+(period p P (n*f):ℤ)*bit c := by
  classical
  let T := digitType (f := f) loc short long top
  obtain ⟨x,u,eqword,goodu⟩ := MicroAddresses.good_decode (NeZero.pos p) hP _ r₀ good
  choose resp zero works using fun j => response W (u j) (goodu j)
  let last := Fin.last (n*f)
  let carry := fun i => resp last (L i) (R i)
  have admissible i : carry i = false ∨ L i ≠ none ∧ R i ≠ none := by
    cases hl : L i with
    | none =>
      cases hr : R i with
      | none => exact False.elim (different i (hl.trans hr.symm))
      | some v => exact Or.inl (by simpa [carry,hl,hr] using (zero last v).1)
    | some v =>
      cases hr : R i with
      | none => exact Or.inl (by simpa [carry,hl,hr] using (zero last v).2)
      | some w => simp [hl,hr]
  choose l r he hk hsum order safe touch using fun i => supply i (carry i) (admissible i)
  let out : Option K → Fin (n*f+1) → Bool := fun i => Fin.lastCases (carry i) (fun j => resp j.castSucc (T (l i) j.castSucc) (T (r i) j.castSucc))
  let t : Labels p n f := fun a b => ((x (finProdFinEquiv (a,b))).val : ZMod p)
  have zero' i (side : Bool) z : out i (finProdFinEquiv (loc (if side then .inl d else .inr d),z)).castSucc = false := by
    let j := finProdFinEquiv (loc (if side then .inl d else .inr d),z)
    simp only [out,Fin.lastCases_castSucc]
    change resp j.castSucc (T (l i) j.castSucc) (T (r i) j.castSucc) = false
    have hne := diff (loc := loc) (long := long) (top := top) (fun h => by
      have hfalse := (he i).2.2.1
      rw [h,(he i).2.2.2.1] at hfalse
      contradiction) (safe i) j
    have hz := own_short (loc := loc) (long := long) (top := top) (touch i) side z
    change T (l i) j.castSucc = none ∨ T (r i) j.castSucc = none at hz
    change T (l i) j.castSucc ≠ T (r i) j.castSucc at hne
    rcases hz with hz|hz
    · rw [hz]
      cases hr : T (r i) j.castSucc with
      | none => exact (hne (hz.trans hr.symm)).elim
      | some b => exact (zero _ b).1
    · rw [hz]
      cases hl : T (l i) j.castSucc with
      | none => exact (hne (hl.trans hz.symm)).elim
      | some a => exact (zero _ a).2
  have run i j e : ∃ a ∈ row W (T (l i) j), ∃ b ∈ row W (T (r i) j),
      a+b+bit e=(u j).val+(P:ℤ)*bit (out i j) := by
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rcases order i with ⟨ha,hb⟩|⟨ha,hb⟩
      · simpa [T,digitType,out,carry,last,ha,hb] using works last (L i) (R i) (different i) e
      · obtain ⟨b,hb',a,ha',hs⟩ := works last (L i) (R i) (different i) e
        refine ⟨a,by simpa [T,digitType,ha] using ha',b,by simpa [T,digitType,hb] using hb',?_⟩
        simpa [out,carry,last,add_comm a b] using hs
    · simp only [out,Fin.lastCases_castSucc]
      apply works
      apply diff _ (safe i)
      intro h
      have hh := (he i).2.2.1
      rw [h,(he i).2.2.2.1] at hh
      contradiction
  obtain ⟨i,answer⟩ := chosen_edge S d loc H P (fun v j => row W (T v j)) select l r he t
    (fun j => (u j).val) out zero' run
  refine ⟨i,l i,r i,hk i,carry i,hsum i,?_⟩
  have hx (j : Fin (n*f)) : (flat t j).val = (x j).val := by
    have h : finProdFinEquiv ((finProdFinEquiv.symm j).1,(finProdFinEquiv.symm j).2) = j := finProdFinEquiv.apply_symm_apply j
    simp only [t,flat,h,ZMod.val_natCast_of_lt (x j).isLt]
  simpa only [hx,out,Fin.lastCases_last,←eqword,MicroAddresses.encode] using answer

#print axioms realize_block
end ROCore.Deployment
