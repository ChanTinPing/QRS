module

public import Response.ERLower.QRSColourDegree
public import Response.ERLower.PoissonTail
public import Mathlib.Analysis.Calculus.SmoothSeries
@[expose] public section

/-! Poisson averaging is explicit: a whole derivative is charged in the
original probability law before the unobserved DEGREE is shifted. -/
open scoped Classical BigOperators Topology
open Finset Real Response.ER Response.ER.Channel Set Filter
noncomputable section
namespace Response.ERLower.QRSColour

variable {I : Type} [Fintype I]

def iidResponse {n : ℕ} (F : (Fin n → I) → ℝ) (v : I → ℝ) :=
  ∑ x,(∏ j,v (x j))*F x

def markedResponse {n : ℕ} (F : (Fin n → I) → ℝ) (v c : I → ℝ) :=
  ∑ x,(∑ s,(∏ j∈(univ : Finset (Fin n)).erase s,v (x j))*c (x s))*F x

theorem response_deriv {n : ℕ} (F : (Fin n → I) → ℝ) (v c : I → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => iidResponse F (fun i => v i+s*c i))
      (markedResponse F (fun i => v i+t*c i) c) t := by
  unfold iidResponse markedResponse
  apply HasDerivAt.fun_sum
  intro x _
  apply HasDerivAt.mul_const
  have h (j : Fin n) : HasDerivAt (fun s : ℝ => v (x j)+s*c (x j)) (c (x j)) t := by
    simpa only [id_eq,one_mul] using
      (((hasDerivAt_id t).mul_const (c (x j))).const_add (v (x j)))
  simpa only [smul_eq_mul] using
    HasDerivAt.fun_finsetProd (u:=(univ : Finset (Fin n))) (fun j _ => h j)

theorem response_bound {n : ℕ} (F : (Fin n → I) → ℝ) (v : I → ℝ) {C E : ℝ}
    (hC : 0≤C) (_hE : 0≤E) (hv : ∀i,|v i|≤C) (hF : ∀ x,|F x|≤E) :
    |iidResponse F v| ≤ E*((Fintype.card I:ℝ)*C)^n := by
  unfold iidResponse
  calc
    _ ≤ ∑ x : Fin n → I,|(∏ j,v (x j))*F x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n → I,C^n*E := by
      apply sum_le_sum
      intro x _
      rw [abs_mul,Finset.abs_prod]
      apply mul_le_mul _ (hF x) (abs_nonneg _) (pow_nonneg hC _)
      calc
        _ ≤ ∏ _ : Fin n,C := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => hv (x j))
        _ = _ := by simp
    _ = _ := by
      simp [mul_pow]
      ring

theorem marked_response_bound {n : ℕ} (F : (Fin n → I) → ℝ) (v c : I → ℝ) {C E : ℝ}
    (hC : 1≤C) (_hE : 0≤E) (hv : ∀i,|v i|≤C) (hc : ∀ i,|c i|≤C) (hF : ∀ x,|F x|≤E) :
    |markedResponse F v c| ≤ E*C*(n:ℝ)*((Fintype.card I:ℝ)*C)^n := by
  unfold markedResponse
  simp_rw [Finset.sum_mul]
  calc
    _ ≤ ∑ x : Fin n → I, |∑ s : Fin n,
         (∏ j∈(univ : Finset (Fin n)).erase s,v (x j))*c (x s)*F x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n → I, ∑ _ : Fin n, C^n*C*E := by
      apply sum_le_sum
      intro x _
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro s _
      simp_rw [abs_mul,Finset.abs_prod]
      apply mul_le_mul _ (hF x) (abs_nonneg _) (by positivity)
      apply mul_le_mul _ (hc (x s)) (abs_nonneg _) (pow_nonneg (by linarith) _)
      calc
        _ ≤ ∏ _ ∈(univ : Finset (Fin n)).erase s,C :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => hv (x j))
        _ ≤ _ := by
          rw [prod_const]
          apply pow_le_pow_right₀ hC
          simp
    _ = _ := by
      simp [mul_pow]
      ring

theorem poisson_response_deriv (F : (n : ℕ) → (Fin n → I) → ℝ) (v c : I → ℝ)
    {d C B R : ℝ} (hd : 0≤d) (hC : 1≤C) (hB : 0≤B) (hR : 0≤R)
    (hvc : ∀ i, |v i|+|c i|≤C) (hF : ∀ n x, |F n x|≤B*R^n) :
    HasDerivAt (fun t : ℝ => ∑' n,poissonMass d n*iidResponse (F n) (fun i => v i+t*c i))
      (∑' n,poissonMass d n*markedResponse (F n) v c) 0 ∧
        Summable (fun n => poissonMass d n*markedResponse (F n) v c) := by
  let g (n : ℕ) (t : ℝ) := poissonMass d n*iidResponse (F n) (fun i => v i+t*c i)
  let g' (n : ℕ) (t : ℝ) := poissonMass d n*markedResponse (F n) (fun i => v i+t*c i) c
  let T := R*((Fintype.card I:ℝ)*C)
  have hT : 0≤T := by unfold T; positivity
  have hBound : Summable (fun n => poissonMass d n*T^n*(B*C)*(n:ℝ)) := by
    have H := (((mass_mean (mul_nonneg hd hT)).mul_left (exp (d*(T-1)))).mul_right (B*C)).summable
    apply H.congr
    intro n
    rw [poisson_tilt_mass]
    ring
  have h0 : Summable fun n => g n 0 := by
    apply Summable.of_norm_bounded ((poisson_pgf d T).summable.mul_right B)
    intro n
    simp only [g,Real.norm_eq_abs,abs_mul,abs_of_nonneg (mass_nonneg hd n),zero_mul,add_zero]
    have hh := response_bound (F n) v (by linarith : 0≤C) (mul_nonneg hB (pow_nonneg hR n))
      (fun i => (le_add_of_nonneg_right (abs_nonneg (c i))).trans (hvc i)) (hF n)
    apply (mul_le_mul_of_nonneg_left hh (mass_nonneg hd n)).trans_eq
    unfold T
    rw [mul_pow]
    ring
  have hlocal (n : ℕ) (t : ℝ) (ht : t∈Set.Ioo (-1:ℝ) 1) :
      ‖g' n t‖≤poissonMass d n*T^n*(B*C)*(n:ℝ) := by
    have hb : |t|≤1 := abs_le.mpr ⟨ht.1.le,ht.2.le⟩
    have hv (i : I) : |v i+t*c i|≤C := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      calc
        _ ≤ |v i|+1*|c i| := add_le_add_right
          (mul_le_mul_of_nonneg_right hb (abs_nonneg _)) _
        _ ≤ C := by simpa using hvc i
    have hc (i : I) : |c i|≤C := (le_add_of_nonneg_left (abs_nonneg (v i))).trans (hvc i)
    have hm := marked_response_bound (F n) (fun i => v i+t*c i) c hC
      (mul_nonneg hB (pow_nonneg hR n)) hv hc (hF n)
    simp only [g',Real.norm_eq_abs,abs_mul,abs_of_nonneg (mass_nonneg hd n)]
    apply (mul_le_mul_of_nonneg_left hm (mass_nonneg hd n)).trans_eq
    unfold T
    rw [mul_pow]
    ring
  have hz : (0:ℝ)∈Set.Ioo (-1:ℝ) 1 := by norm_num
  have hh : HasDerivAt (fun t : ℝ => ∑' n,g n t) (∑' n,g' n 0) 0 :=
    hasDerivAt_tsum_of_isPreconnected hBound isOpen_Ioo isPreconnected_Ioo
      (fun n t _ => (response_deriv (F n) v c t).const_mul (poissonMass d n))
      hlocal hz h0 hz
  constructor
  · simpa only [g,g',zero_mul,add_zero] using hh
  · have hs := Summable.of_norm_bounded hBound (fun n => hlocal n 0 hz)
    simpa only [g',zero_mul,add_zero] using hs

theorem degree_mark_poisson_shift (d : ℝ) (a : ℕ → ℝ) :
    (∑' n,poissonMass d (n+1)*((n:ℝ)+1)*a n) = d*(∑' n,poissonMass d n*a n) := by
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  unfold poissonMass
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
  have hf : (n.factorial:ℝ)≠0 := by positivity
  have hh : ((n:ℝ)+1)≠0 := by positivity
  field_simp

end Response.ERLower.QRSColour

#print axioms Response.ERLower.QRSColour.poisson_response_deriv
#print axioms Response.ERLower.QRSColour.degree_mark_poisson_shift