import ROCore.TagWords
import Mathlib.Data.Fintype.BigOperators

noncomputable section
namespace ROCore.MicroAddresses
open Finset TagWords

/-- Every physical residue, including both endpoint residues, has tag
and buffer digits in the prescribed mixed radix order. -/
theorem decode {a p P : ℕ} (hp : 0<p) (hP : 0<P) (r : Fin (TagWords.period p P a)) :
    ∃ x : Fin a → Fin p, ∃ u : Fin (a+1) → Fin P,
      pack p P (fun j => (x j).val) (fun j => (u j).val) = (r.val:ℤ) := by
  induction a with
  | zero =>
    exact ⟨Fin.elim0,fun _ => ⟨r.val,by simpa [TagWords.period] using r.isLt⟩,rfl⟩
  | succ a ih =>
    let v := r.val
    have eq : TagWords.period p P (a+1) = TagWords.period p P a*(P*p) := by
      simp [TagWords.period,pow_succ]; ring
    have ht : v/(P*p) < TagWords.period p P a :=
      (Nat.div_lt_iff_lt_mul (Nat.mul_pos hP hp)).2 (eq ▸ r.isLt)
    obtain ⟨xs,us,tail⟩ := ih ⟨_,ht⟩
    let x : Fin p := ⟨v/P%p,Nat.mod_lt _ hp⟩
    let u : Fin P := ⟨v%P,Nat.mod_lt _ hP⟩
    refine ⟨Fin.cons x xs,Fin.cons u us,?_⟩
    simp only [pack,Fin.cons_zero,Function.comp_def,Fin.cons_succ]
    rw [tail]
    change ((v%P:ℕ):ℤ)+P*((v/P%p:ℕ):ℤ)+(p:ℤ)*P*(v/(P*p):ℕ) = (v:ℤ)
    exact_mod_cast (show v%P+P*(v/P%p)+p*P*(v/(P*p)) = v by
      rw [←Nat.div_div_eq_div_mul]
      calc _ = v%P+P*(v/P%p+p*(v/P/p)) := by ring
           _ = v := by rw [Nat.mod_add_div,Nat.mod_add_div])

def encode {a p P : ℕ} (x : Fin a → Fin p) (u : Fin (a+1) → Fin P) : ℤ :=
  pack p P (fun j => (x j).val) (fun j => (u j).val)

private def oneBad {a P : ℕ} (j : Fin (a+1)) (D : Finset (Fin P)) :=
  Fintype.piFinset (fun i => if i=j then D else univ)

def excluded (a p P : ℕ) (D : Finset (Fin P)) : Finset ℤ :=
  univ.biUnion fun j : Fin (a+1) =>
    ((univ : Finset (Fin a → Fin p)) ×ˢ oneBad j D).image (fun z => encode z.1 z.2)

theorem good_decode {a p P : ℕ} (hp : 0<p) (hP : 0<P) (D : Finset (Fin P))
    (r : Fin (TagWords.period p P a)) (h : (r.val:ℤ) ∉ excluded a p P D) :
    ∃ x : Fin a → Fin p, ∃ u : Fin (a+1) → Fin P,
      encode x u = (r.val:ℤ) ∧ ∀ j, u j ∉ D := by
  obtain ⟨x,u,e⟩ := decode hp hP r
  refine ⟨x,u,e,fun j hj => h ?_⟩
  apply mem_biUnion.mpr
  refine ⟨j,mem_univ _,mem_image.mpr ⟨(x,u),mem_product.mpr ⟨mem_univ _,?_⟩,e⟩⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  by_cases hi : i=j <;> simp [hi,hj]

theorem excluded_card (a p P : ℕ) (D : Finset (Fin P)) :
    (excluded a p P D).card ≤ (a+1)*(p*P)^a*D.card := by
  classical
  have one (j : Fin (a+1)) : (oneBad j D).card = P^a*D.card := by
    rw [oneBad,Fintype.card_piFinset,←univ.prod_erase_mul (fun i => (if i=j then D else univ).card) (mem_univ j)]
    simp only [if_true]
    congr 1
    calc _ = ∏ _i ∈ (univ.erase j), P := by
                apply prod_congr rfl
                intro i hi
                simp [ne_of_mem_erase hi]
         _ = _ := by simp
  apply (card_biUnion_le).trans
  calc _ ≤ ∑ j : Fin (a+1), ((univ : Finset (Fin a → Fin p)) ×ˢ oneBad j D).card :=
               sum_le_sum fun _ _ => card_image_le
       _ = _ := by simp [card_product,one,Fintype.card_fun,mul_pow]; ring

#print axioms good_decode
#print axioms excluded_card
end ROCore.MicroAddresses
