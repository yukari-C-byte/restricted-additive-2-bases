import ROCore.BlockCollisions
import Mathlib.Data.Finset.Sort

noncomputable section
namespace ROCore.Candidates
open CrossCollisions Finset Set

variable {N J : ℕ} {E A : Type*} {addr : Fin J → ℤ} {on : Fin (N+1) → Set A}
    {ω : Fin (N+1) → A}

/-- Any enumerated subset of the actual nondegenerate unordered candidate
edges, with an orientation (for example by color) on each edge. -/
structure Family (E : Type*) (addr : Fin J → ℤ) (on : Fin (N+1) → Set A)
    (ω : Fin (N+1) → A) where
  target : E → Fin J
  pt : E → Bool → Fin (N+1)
  sum_eq : ∀ e, ((pt e true).val:ℤ) + (pt e false).val = addr (target e)
  live : ∀ e b, ω (pt e b) ∈ on (pt e b)
  nonloop : ∀ e, pt e true ≠ pt e false
  unique : Function.Injective (fun e => ({pt e true,pt e false} : Finset _))

variable (F : Family E addr on ω)

private def pos {k} (f : Fin k → E) : Positions k N := fun i => F.pt (f i) true
private def sums {k} (f : Fin k → E) := addr ∘ F.target ∘ f
private theorem actual {k} (f : Fin k → E) (i : Fin k) (b : Bool) :
    endpoint b (sums F f i) (coords (pos F f) i) = ((F.pt (f i) b).val:ℤ) := by
  have h := F.sum_eq (f i)
  cases b <;> simp [endpoint,sums,pos,coords] <;> omega

private theorem site_set {k} (f : Fin k → E) :
    sites (sums F f) (pos F f) =
    Finset.univ.image (fun z : Fin k × Bool => F.pt (f z.1) z.2) := by
  ext a
  simp only [sites,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
  constructor
  · rintro ⟨i,hi|hi⟩
    · change ((F.pt (f i) true).val:ℤ) = a.val at hi
      exact ⟨(i,true),Fin.ext (by exact_mod_cast hi)⟩
    · have h := actual F f i false
      change sums F f i - coords (pos F f) i = _ at h
      exact ⟨(i,false),Fin.ext (by exact_mod_cast h.symm.trans hi)⟩
  · rintro ⟨⟨i,b⟩,rfl⟩
    cases b
    · exact ⟨i,Or.inr (actual F f i false)⟩
    · exact ⟨i,Or.inl rfl⟩

private theorem site_live {k} (f : Fin k → E) :
    ∀ a ∈ sites (sums F f) (pos F f), ω a ∈ on a := by
  rw [site_set]
  rintro a ha
  obtain ⟨⟨i,b⟩,_,rfl⟩ := Finset.mem_image.mp ha
  exact F.live _ _

def Clean (addr : Fin J → ℤ) (on : Fin (N+1) → Set A) (ω : Fin (N+1) → A) : Prop :=
  ω ∉ ⋃ z : Pattern J, patternEvent on addr z

theorem different_sites (clean : Clean addr on ω) :
    Function.Injective (fun z : E × Bool => F.pt z.1 z.2) := by
  rintro ⟨e,u⟩ ⟨g,v⟩ he
  change F.pt e u = F.pt g v at he
  by_cases eg : e=g
  · subst g
    cases u <;> cases v <;> simp_all [F.nonloop,Ne.symm (F.nonloop e)]
  exfalso
  let f : Fin 2 → E := ![e,g]
  let p : Cross 2 := ⟨0,1,by decide,u,v⟩
  apply clean
  apply mem_iUnion.mpr
  refine ⟨.inl (F.target ∘ f,p),pos F f,?_,?_,site_live F f⟩
  · exact (actual F f 0 u).trans ((congrArg (fun a : Fin (N+1) => (a.val:ℤ)) he).trans
      (actual F f 1 v).symm)
  · change (sites (sums F f) (pos F f)).card = 3
    rw [site_set]
    have flip (a : E) (b : Bool) : F.pt a b ≠ F.pt a (!b) := by
      cases b <;> simp [F.nonloop,Ne.symm (F.nonloop a)]
    have other : F.pt e (!u) ≠ F.pt g (!v) := by
      intro hh
      apply eg
      apply F.unique
      cases u <;> cases v <;> simp_all [Finset.pair_comm]
    have sites3 : Finset.univ.image (fun z : Fin 2 × Bool => F.pt (f z.1) z.2) =
        {F.pt e u,F.pt e (!u),F.pt g (!v)} := by
      ext y
      simp only [Finset.mem_image,Finset.mem_univ,true_and,Prod.exists,Fin.exists_fin_succ_pi]
      simp only [Fin.exists_fin_two,Bool.exists_bool,f,Matrix.cons_val_zero,Matrix.cons_val_one,
        Finset.mem_insert,Finset.mem_singleton]
      cases u <;> cases v <;> simp_all [eq_comm,or_comm,or_left_comm,or_assoc]
    rw [sites3,Finset.card_insert_of_not_mem,Finset.card_pair other]
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨flip e u,he ▸ flip g v⟩

@[ext] structure Pair (E : Type*) [LT E] where
  lo : E
  hi : E
  before : lo < hi
  lside : Bool
  hside : Bool

variable [LinearOrder E]

def Pair.sum (p : Pair E) : ℤ := (F.pt p.lo p.lside).val + (F.pt p.hi p.hside).val

private def Pair.code (p : Pair E) (s : Finset E) {k : ℕ} (hk : s.card=k)
    (hl : p.lo ∈ s) (hr : p.hi ∈ s) : Cross k :=
  let e := (s.orderIsoOfFin hk).symm
  ⟨e ⟨p.lo,hl⟩,e ⟨p.hi,hr⟩,e.strictMono p.before,p.lside,p.hside⟩

private theorem code_val (p : Pair E) (s : Finset E) {k} (hk : s.card=k) (hl hr) :
    (p.code s hk hl hr).value (sums F (s.orderEmbOfFin hk)) (coords (pos F (s.orderEmbOfFin hk))) =
      p.sum F := by
  unfold Cross.value
  rw [actual,actual]
  simp [Pair.code,Pair.sum,← Finset.coe_orderIsoOfFin_apply]

private theorem tuple_card {k} (f : Fin k ↪ E) (clean : Clean addr on ω) :
    (sites (sums F f) (pos F f)).card = 2*k := by
  rw [site_set,Finset.card_image_of_injective]
  · simp [Fintype.card_prod,Nat.mul_comm]
  · intro x y he
    have h := different_sites F clean (a₁ := (f x.1,x.2)) (a₂ := (f y.1,y.2)) he
    exact Prod.ext (f.injective (congrArg Prod.fst h)) (congrArg (Prod.snd (α := E)) h)

theorem cross_outside (clean : Clean addr on ω) (p : Pair E) (t : Fin J) :
    p.sum F ≠ addr t := by
  intro he
  let s : Finset E := {p.lo,p.hi}
  have hk : s.card = 2 := Finset.card_pair p.before.ne
  let f := s.orderEmbOfFin hk
  let c := p.code s hk (by simp [s]) (by simp [s])
  apply clean
  apply mem_iUnion.mpr
  refine ⟨.inr ⟨0,F.target ∘ f,c,.inl t⟩,pos F f,?_,tuple_card F f.toEmbedding clean,site_live F f⟩
  exact (code_val F p s hk _ _).trans he

theorem cross_injective (clean : Clean addr on ω) : Function.Injective (Pair.sum F : Pair E → ℤ) := by
  intro p q he
  by_contra hp
  let s : Finset E := {p.lo,p.hi,q.lo,q.hi}
  have hl : 2 ≤ s.card := by
    rw [← Finset.card_pair p.before.ne]
    apply Finset.card_le_card
    intro e he
    rcases Finset.mem_insert.mp he with rfl|h
    · simp [s]
    · rw [Finset.mem_singleton.mp h]; simp [s]
  have hu : s.card ≤ 4 := Finset.card_le_four
  let b : Fin 3 := ⟨s.card-2,by omega⟩
  have hk : s.card = b.val+2 := by dsimp [b]; omega
  let f := s.orderEmbOfFin hk
  let c := p.code s hk (by simp [s]) (by simp [s])
  let d := q.code s hk (by simp [s]) (by simp [s])
  have cd : c ≠ d := by
    intro h
    apply hp
    apply Pair.ext
    · exact congrArg Subtype.val ((s.orderIsoOfFin hk).symm.injective (congrArg Cross.i h))
    · exact congrArg Subtype.val ((s.orderIsoOfFin hk).symm.injective (congrArg Cross.j h))
    · exact congrArg Cross.first h
    · exact congrArg Cross.second h
  apply clean
  apply mem_iUnion.mpr
  refine ⟨.inr ⟨b,F.target ∘ f,c,.inr d⟩,?_⟩
  simp only [patternEvent,if_neg cd]
  refine ⟨pos F f,?_,tuple_card F f.toEmbedding clean,site_live F f⟩
  exact (code_val F p s hk _ _).trans (he.trans (code_val F q s hk _ _).symm)

#print axioms different_sites
#print axioms cross_outside
#print axioms cross_injective
end ROCore.Candidates
