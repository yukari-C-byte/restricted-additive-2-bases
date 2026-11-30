import ROCore.FlagSites
import ROCore.CandidateRows

noncomputable section
namespace ROCore.Candidates
open Sampled PhaseSampling PhaseTable

variable {M W N J : ℕ} [NeZero M]

def flagAddr (tag : Bool) (a : ℤ) (t : ZMod M) : ℤ := 2*site a t + tag.toNat

def edgeList (ω : Site M W → Bool) (tag : Bool) (t c : ZMod M) (a : ℤ) :=
  realized (test (W := W) (b := a-carry t c) tag c (t-c)) ω

/-- Convert the actual quota-sized lists of one sample to a family of
unordered edges. The endpoint order remembers the selected outer class,
including at mixed targets where both physical coordinates may coincide. -/
theorem sampled_family (hN : N+1 = W*M) (law : CyclicLaw M)
    (ω : Site M W → Bool) (tag : Bool) (t : ZMod M)
    (a : Fin J → ℤ) (ha : Function.Injective a) (r : ZMod M → ℕ)
    (allow : ∀ c, 0 < r c → tag = false → allowed law t c)
    (supply : ∀ c j, r c ≤ (edgeList ω tag t c (a j)).card) :
    ∃ F : Family (Choices (ZMod M) J r) (fun j => flagAddr tag (a j) t)
          (fun _ => ({true} : Set Bool)) (ω ∘ (flagSite hN).symm),
      ∀ c j k, let z : Choices (ZMod M) J r := ⟨c,j,k⟩
        F.target z = j ∧
        (((flagSite hN).symm (F.pt z false)).1 = false ∧
         ((flagSite hN).symm (F.pt z false)).2.1 = c) ∧
        (((flagSite hN).symm (F.pt z true)).1 = tag ∧
         ((flagSite hN).symm (F.pt z true)).2.1 = t-c) := by
  classical
  let E := Choices (ZMod M) J r
  let pick (c : ZMod M) (j : Fin J) : Fin (r c) ↪ edgeList ω tag t c (a j) :=
    (Function.Embedding.nonempty_of_card_le (by simpa using supply c j)).some
  let l (z : E) := leftSite z.1 (pick z.1 z.2.1 z.2.2).val
  let v (z : E) := rightSite tag (t-z.1) (pick z.1 z.2.1 z.2.2).val
  let L (z : E) := flagSite hN (l z)
  let V (z : E) := flagSite hN (v z)
  have sum (z : E) : ((V z).val:ℤ) + (L z).val = flagAddr tag (a z.2.1) t := by
    rw [flagSite_val, flagSite_val]
    have h := endpoint_sum tag z.1 t (a z.2.1) (pick z.1 z.2.1 z.2.2).val
    change 2*site (v z).2.2.val (v z).2.1 + (tag.toNat:ℤ) +
      (2*site (l z).2.2.val (l z).2.1 + 0) = 2*site (a z.2.1) t + tag.toNat
    change site (l z).2.2.val (l z).2.1 + site (v z).2.2.val (v z).2.1 = _ at h
    omega
  have addr_inj : Function.Injective (fun j => flagAddr tag (a j) t) := by
    intro i j eq
    apply ha
    change 2*((M:ℤ)*a i + t.val) + tag.toNat = 2*((M:ℤ)*a j + t.val) + tag.toNat at eq
    have h : (M:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne M
    exact mul_left_cancel₀ h (show (M:ℤ)*a i = (M:ℤ)*a j by omega)
  have no_swap (x y : E) (same : x.2.1=y.2.1) : L x ≠ V y := by
    intro eq
    have h := (flagSite hN).injective eq
    have tag' : false = tag := congrArg Prod.fst h
    have col : x.1 = t-y.1 := congrArg (fun j : Site M W => j.2.1) h
    exact (allow _ (Nat.zero_lt_of_lt y.2.2.isLt) tag'.symm).2.2
      (col ▸ (allow _ (Nat.zero_lt_of_lt x.2.2.isLt) tag'.symm).2.1)
  have iden (x y : E) (same : x.2.1=y.2.1) (eq : L x=L y) : x=y := by
    have h := (flagSite hN).injective eq
    have col := congrArg (fun j : Site M W => j.2.1) h
    have u := congrArg (fun j : Site M W => j.2.2.val) h
    rcases x with ⟨c,j,k⟩
    rcases y with ⟨d,i,n⟩
    change c=d at col
    change j=i at same
    subst d
    subst i
    have hk : k=n := (pick c j).injective (Subtype.ext (Subtype.ext u))
    subst n
    rfl
  let point (z : E) (b : Bool) := if b then V z else L z
  let F : Family E (fun j => flagAddr tag (a j) t) (fun _ => ({true} : Set Bool))
      (ω ∘ (flagSite hN).symm) := {
    target := fun z => z.2.1
    pt := point
    sum_eq := sum
    live := by
      intro z b
      have h := (Finset.mem_filter.mp (pick z.1 z.2.1 z.2.2).property).2
      have hl := h (l z) (by simp [test,l])
      have hv := h (v z) (by simp [test,v])
      cases b <;> simp [point,L,V,hl,hv]
    nonloop := fun z => Ne.symm (no_swap z z rfl)
    unique := by
      intro x y he
      have H : ({V x,L x} : Set _) = {V y,L y} := by
        simpa [point] using congrArg (fun S : Finset (Fin ((2*N+1)+1)) => (↑S : Set (Fin ((2*N+1)+1)))) he
      rcases Set.pair_eq_pair_iff.mp H with ⟨hv,hl⟩|⟨hv,hl⟩
      · have same := addr_inj ((sum x).symm.trans (by rw [hv,hl,sum]))
        exact iden x y same hl
      · have same := addr_inj ((sum x).symm.trans (by rw [hv,hl,add_comm,sum]))
        exact (no_swap x y same hl).elim }
  refine ⟨F,?_⟩
  intro c j k
  simp [F,point,L,V,l,v,leftSite,rightSite]

#print axioms sampled_family
end ROCore.Candidates
