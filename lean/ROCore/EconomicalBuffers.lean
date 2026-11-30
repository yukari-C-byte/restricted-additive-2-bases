import ROCore.BufferResponse
import ROCore.MicroAddresses

noncomputable section
namespace ROCore.Deployment
open Finset TagFibers TagWords BufferResponse Buffers PrivateCoordinates Filter Topology

private theorem fiber_price {p n f k P q : ℕ} [NeZero p]
    (H : AddSubgroup (Labels p n f)) (subprice : (q*Nat.card H)^2=p^(f*n))
    (W : System k P) (types : Fin (n*f+1) → Option (Fin k)) (α : ℝ)
    (pr : ∀ i, ((row W i).card:ℝ) ≤ (1+α)*Real.sqrt P) :
    (q:ℝ)*(fiber P H (fun j => row W (types j))).card ≤
      (1+α)^(n*f+1)*Real.sqrt (period p P (n*f)) := by
  classical
  have pf := Nat.cast_le (α := ℝ) |>.2 (fiber_card P H (fun j => row W (types j)))
  push_cast at pf
  have prod : (∏ j, ((row W (types j)).card:ℝ)) ≤ ((1+α)*Real.sqrt P)^(n*f+1) := by
    calc _ ≤ ∏ _j : Fin (n*f+1), (1+α)*Real.sqrt P :=
              prod_le_prod (fun _ _ => by positivity) fun j _ => pr (types j)
         _ = _ := by simp
  have sq : ((q:ℝ)*Nat.card H)^2=(p:ℝ)^(n*f) := by
    exact_mod_cast (by simpa only [Nat.mul_comm n f] using subprice :
      (q*Nat.card H)^2=p^(n*f))
  have square : ((q:ℝ)*Nat.card H*(Real.sqrt P)^(n*f+1))^2 = period p P (n*f) := by
    rw [mul_pow,sq,pow_right_comm,Real.sq_sqrt (by positivity)]
    simp only [period,Nat.cast_mul,Nat.cast_pow,mul_pow,pow_succ]
    ring
  have root := congrArg Real.sqrt square
  rw [Real.sqrt_sq (by positivity)] at root
  calc _ ≤ (q:ℝ) * (Nat.card H * ∏ j, ((row W (types j)).card:ℝ)) :=
            mul_le_mul_of_nonneg_left pf (by positivity)
       _ ≤ q * (Nat.card H * ((1+α)*Real.sqrt P)^(n*f+1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left prod (by positivity)) (by positivity)
       _ = _ := by rw [←root,mul_pow]; ring

/-- Choose a single real integer-buffer system after fixing the tag dimension,
prime and coarse stride. Every allocation of one buffer type per digit pays the
same normalized bound, and all word failures share one small deletion set. -/
theorem economical_buffers {p : ℕ} [NeZero p] (n f k M H₀ : ℕ)
    (hk : 0<k) (hM : 0<M) (cop : p.Coprime M)
    {δ ε : ℝ} (hδ : 0<δ) (hε : 0<ε) :
    ∃ P : ℕ, H₀ < P ∧ (period p P (n*f)).Coprime M ∧ ∃ W : System k P,
      ((MicroAddresses.excluded (n*f) p P (bad W)).card:ℝ) ≤ δ*period p P (n*f) ∧
      ∀ q (H : AddSubgroup (Labels p n f)), (q*Nat.card H)^2=p^(f*n) →
        ∀ types : Fin (n*f+1) → Option (Fin k), (q:ℝ)*(fiber P H (fun j => row W (types j))).card
          ≤ (1+ε)*Real.sqrt (period p P (n*f)) := by
  let A := (n*f+1 : ℕ)
  have apos : 0<(A:ℝ) := by dsimp [A]; positivity
  have kpos : 0<(k:ℝ) := by exact_mod_cast hk
  let η := δ/(2*A*(k:ℝ)^2)
  have heta : 0<η := div_pos hδ (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt (2*(A:ℝ)/δ)
  have lim : Tendsto (fun i : ℕ => (1+1/((i:ℝ)+1))^A) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat).pow A
  obtain ⟨i,hi⟩ := (lim.eventually_lt_const (by linarith : 1<1+ε)).exists
  let α := 1/((i:ℝ)+1)
  obtain ⟨P,hP,cP,W,wo,wm,wb⟩ := exists_buffers k M (max H₀ N) hk hM η α heta (by dsimp [α]; positivity)
  have hlarge : N<P := (le_max_right H₀ N).trans_lt hP
  have hsmall : 2*(A:ℝ) ≤ δ*P := by
    have h := (div_lt_iff₀ hδ).mp (hN.trans (by exact_mod_cast hlarge : (N:ℝ)<P))
    linarith
  have hb := bad_size W η heta.le (fun x y hy => (wb x y hy).le)
  have coeff : (k:ℝ)^2*η = δ/(2*A) := by dsimp [η]; field_simp; ring
  rw [coeff] at hb
  have rect : (A:ℝ)*(bad W).card ≤ δ*P := by
    have hh := mul_le_mul_of_nonneg_left hb apos.le
    have c : (A:ℝ)*(δ/(2*A)) = δ/2 := by field_simp; ring
    rw [mul_add,mul_one,←mul_assoc,c] at hh
    linarith
  have powers (a : ℕ) : ((p*P)^a).Coprime M := by
    induction a with
    | zero => simp
    | succ a ih => simpa only [pow_succ,Nat.coprime_mul_iff_left] using And.intro ih (And.intro cop cP)
  refine ⟨P,(le_max_left _ _).trans_lt hP,Nat.coprime_mul_iff_left.mpr ⟨cP,powers _⟩,W,?_,?_⟩
  · have h := Nat.cast_le (α := ℝ) |>.2 (MicroAddresses.excluded_card (n*f) p P (bad W))
    calc _ ≤ (((n*f+1)*(p*P)^(n*f)*(bad W).card:ℕ):ℝ) := h
         _ = ((A:ℝ)*(bad W).card) * ((p:ℝ)*P)^(n*f) := by dsimp [A]; push_cast; ring
         _ ≤ δ*P * ((p:ℝ)*P)^(n*f) := mul_le_mul_of_nonneg_right rect (by positivity)
         _ = _ := by simp only [period,Nat.cast_mul,Nat.cast_pow]; ring
  · intro q H hq types
    have pr (t : Option (Fin k)) : ((row W t).card:ℝ) ≤ (1+α)*Real.sqrt P := by
      cases t with
      | none => exact wm
      | some v => exact wo v
    exact (fiber_price H hq W types α pr).trans
      (mul_le_mul_of_nonneg_right hi.le (Real.sqrt_nonneg _))

#print axioms economical_buffers
end ROCore.Deployment
