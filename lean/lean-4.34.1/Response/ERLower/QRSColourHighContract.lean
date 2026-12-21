module

public import Response.ERLower.QRSColourHighBound
public import Response.ERLower.QRSColourHighNumeric
public import Response.ERLower.LowContraction
@[expose] public section

open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Channel Response.ER.Probe
noncomputable section
namespace Response.ERLower.QRSColour

variable {k : ℕ} {X : Type} [Fintype X]

def degreeHigh (n : ℕ) (μ : Probe.Law X) (P Q : X → Letter k) :=
  ∑ a,avg (iid μ (Fin n)) (fun x => rawHighCharge (List.ofFn (P ∘ x)) (List.ofFn (Q ∘ x)) a)

def highDegreeFactor (k n : ℕ) (r : ℝ) :=
  (k:ℝ)*((n:ℝ)+1)*(1+1/((k:ℝ)*(starR k)^(n+1)))*r^n

def highPoissonFactor (k : ℕ) (d r : ℝ) :=
  (k:ℝ)*d*exp (d*(r-1))+(d/starR k)*exp (d*(r/starR k-1))

theorem competing_rate (hk : 2≤k) (n : ℕ) (μ : Probe.Law X) (P Q : X → Letter k)
    (u : X → ℝ) (hu : ∀ x a,(Q x).p a=u x) (hU : ∀ x,u x≤1/k)
    {r : ℝ} (hr0 : 0≤r)
    (hr : ∀ a b, a≠b → avg μ (fun x => highOutside (P x) a b)≤r) :
    degreeHigh (n+1) μ P Q ≤ highDegreeFactor k n r *avg μ (fun x => highSignal (P x)) := by
  let B := ((n:ℝ)+1)*(1+1/((k:ℝ)*(starR k)^(n+1)))
  have hB : 0≤B := by
    unfold B
    have hh := (starR_pos hk).le
    positivity
  have hM (b : Fin k) : 0≤avg μ (fun x => highMark (P x) b) :=
    Probe.nonneg _ (fun _ => sqrt_nonneg _)
  have hR (a b : Fin k) : 0≤avg μ (fun x => highOutside (P x) a b) :=
    Probe.nonneg _ (fun _ => sqrt_nonneg _)
  have hM' : avg μ (fun x => highSignal (P x)) = ∑ b,avg μ (fun x => highMark (P x) b) :=
    avg_finite_sum μ _
  have H (a : Fin k) :
      avg (iid μ (Fin (n+1))) (fun x => rawHighCharge (List.ofFn (P ∘ x)) (List.ofFn (Q ∘ x)) a) ≤
      B*r^n*avg μ (fun x => highSignal (P x)) := by
    apply (true_high_degree hk n μ P Q u hu hU a).trans
    rw [hM',mul_assoc B]
    change B*(∑ b∈(univ : Finset (Fin k)).erase a,
      avg μ (fun x => highMark (P x) b)*(avg μ (fun x => highOutside (P x) a b))^n) ≤ _
    apply mul_le_mul_of_nonneg_left _ hB
    rw [Finset.mul_sum]
    refine (sum_le_sum (fun b hb => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hR a b) (hr a b (Ne.symm (mem_erase.mp hb).1)) _) (hM b))).trans ?_
    simp_rw [mul_comm (r^n)]
    exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun b _ _ =>
      mul_nonneg (hM b) (pow_nonneg hr0 _))
  unfold degreeHigh highDegreeFactor
  refine (sum_le_sum (fun a _=>H a)).trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold B
  ring

theorem degreeHigh_zero (hk : 2≤k) (μ : Probe.Law X) (P Q : X → Letter k) :
    degreeHigh 0 μ P Q=0 := by
  unfold degreeHigh
  have h (a : Fin k) : (univ : Finset (Fin k))≠{a} := by
    intro e
    have := congrArg Finset.card e
    simp only [card_univ,Fintype.card_fin,card_singleton] at this
    omega
  simp [List.ofFn_zero,rawHighCharge,rawLetter,readLetter,exactOne,E,h]

theorem high_poisson_factor (hk : 2≤k) (d r : ℝ) :
    HasSum (fun n => poissonMass d (n+1)*highDegreeFactor k n r) (highPoissonFactor k d r) := by
  have h0 : (k:ℝ)≠0 := by exact_mod_cast (show k≠0 by omega)
  have hR := (starR_pos hk).ne'
  have H := ((poisson_pgf d r).mul_left ((k:ℝ)*d)).add
    ((poisson_pgf d (r/starR k)).mul_left (d/starR k))
  apply H.congr_fun
  intro n
  have hmark : poissonMass d (n+1)*((n:ℝ)+1)=d*poissonMass d n := by
    unfold poissonMass
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    have hfa : (n.factorial:ℝ)≠0 := by positivity
    have hna : ((n:ℝ)+1)≠0 := by positivity
    field_simp
  unfold highDegreeFactor
  rw [show poissonMass d (n+1)*(k*((n:ℝ)+1)*(1+1/(k*starR k^(n+1)))*r^n) =
        (poissonMass d (n+1)*((n:ℝ)+1))*(k*(1+1/(k*starR k^(n+1)))*r^n) by ring,hmark]
  rw [pow_succ,div_pow]
  have hq : (starR k)^n≠0 := pow_ne_zero _ hR
  field_simp

theorem poisson_high_contraction (hk : 2≤k) (d : ℝ) (hd : 0≤d)
    (μ : Probe.Law X) (P Q : X → Letter k)
    (u : X → ℝ) (hu : ∀ x a,(Q x).p a=u x) (hU : ∀ x,u x≤1/k)
    {r : ℝ} (hr0 : 0≤r)
    (hr : ∀ a b, a≠b → avg μ (fun x => highOutside (P x) a b)≤r) :
    (∑' n,poissonMass d n*degreeHigh n μ P Q) ≤
      highPoissonFactor k d r *avg μ (fun x => highSignal (P x)) := by
  have hNN (n : ℕ) : 0≤degreeHigh n μ P Q :=
    sum_nonneg fun a _ => Probe.nonneg _ (fun _ => div_nonneg (sqrt_nonneg _) (channel_z_mem _).1)
  have H := (high_poisson_factor hk d r).mul_right (avg μ (fun x => highSignal (P x)))
  have hh (n : ℕ) : poissonMass d (n+1)*degreeHigh (n+1) μ P Q ≤
      poissonMass d (n+1)*highDegreeFactor k n r*avg μ (fun x => highSignal (P x)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (competing_rate hk n μ P Q u hu hU hr0 hr)
      (mass_nonneg hd _)
  have hs : Summable fun n => poissonMass d (n+1)*degreeHigh (n+1) μ P Q :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (mass_nonneg hd _) (hNN _)) hh H.summable
  have hx : HasSum (fun n => poissonMass d n*degreeHigh n μ P Q)
    (∑' n,poissonMass d (n+1)*degreeHigh (n+1) μ P Q) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [sum_range_one,degreeHigh_zero hk,mul_zero,sub_zero]
    exact hs.hasSum
  rw [← H.tsum_eq,hx.tsum_eq]
  exact hs.tsum_le_tsum hh H.summable

theorem high_fix_pure (μ : Probe.Law X) (P : X → Letter k) {B : ℝ}
    (hB : B<1)
    (h : avg μ (fun x => highSignal (P x))≤B*avg μ (fun x => highSignal (P x))) :
    ∀ x, 0<μ.w x → ∀ a,(P x).p a=0 ∨ (P x).p a=1 := by
  have hpos (x : X) : 0≤highSignal (P x) := sum_nonneg (fun a _ => sqrt_nonneg _)
  have hM : 0≤avg μ (fun x => highSignal (P x)) := Probe.nonneg _ hpos
  have hZ : avg μ (fun x => highSignal (P x))=0 := by
    by_contra hne
    nlinarith only [h,mul_pos (sub_pos.mpr hB) (lt_of_le_of_ne hM (Ne.symm hne))]
  intro x hx a
  have hxZ := point_eq_zero_of_avg_zero μ (fun x => highSignal (P x)) hpos hZ hx
  have ha : highMark (P x) a=0 := le_antisymm
    ((single_le_sum (f:=highMark (P x)) (fun b _ => sqrt_nonneg _) (mem_univ a)).trans hxZ.le)
    (sqrt_nonneg _)
  have hprod : (P x).p a*(1-(P x).p a)=0 := by
    have h := sq_sqrt (mul_nonneg ((P x).nn a) (sub_nonneg.mpr ((P x).le a)))
    change √((P x).p a*(1-(P x).p a))=0 at ha
    simpa only [ha,zero_pow (by decide : (2:ℕ)≠0)] using h.symm
  rcases mul_eq_zero.mp hprod with H|H
  · exact Or.inl H
  · exact Or.inr (by linarith)

end Response.ERLower.QRSColour

#print axioms Response.ERLower.QRSColour.poisson_high_contraction
#print axioms Response.ERLower.QRSColour.high_fix_pure