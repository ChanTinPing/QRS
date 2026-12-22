module

public import CriticalQueryTrueResidualForestSixthTemplateMoment
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X Ω : Type*}

def forestActualMeanDegree (H : Finset X) (G : SimpleGraph X) : ℝ :=
  forestUniformMean H (forestHostDegree H (forestAdjMatrix G))

theorem forest_actual_mean_degree_eq (H : Finset X) (G : SimpleGraph X) (hN : 0<(H.card:ℝ)) :
    (∑ x ∈ H,forestHostDegree H (forestAdjMatrix G) x)=
      (H.card:ℝ)*forestActualMeanDegree H G := by
  unfold forestActualMeanDegree forestUniformMean
  field_simp [hN.ne']

theorem forest_actual_mean_degree_nonneg (H : Finset X) (G : SimpleGraph X) :
    0≤forestActualMeanDegree H G := by
  unfold forestActualMeanDegree forestUniformMean
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg
  intro x hx
  apply sum_nonneg
  intro y hy
  unfold forestAdjMatrix
  split_ifs <;> norm_num

theorem forest_adj_matrix_symm (G : SimpleGraph X) (x y : X) :
    forestAdjMatrix G x y=forestAdjMatrix G y x := by
  classical
  by_cases h : G.Adj x y
  · simp only [forestAdjMatrix,ite_eq_left h,ite_eq_left h.symm]
  · have hn : ¬G.Adj y x := fun hh=>h hh.symm
    simp only [forestAdjMatrix,ite_eq_right h,ite_eq_right hn]

def forestSpectralOpOK (H : Finset X) (G : SimpleGraph X) (A : ℝ) : Prop :=
  ∀ f : X→ℝ,
    forestSq H (forestKernelApply H
      (fun x y=>forestAdjMatrix G x y-forestActualMeanDegree H G/(H.card:ℝ)) f)≤A*forestSq H f

def forestDegreeAtMeanOK (H : Finset X) (G : SimpleGraph X) (d a : ℝ) : Prop :=
  0<forestActualMeanDegree H G ∧ forestActualMeanDegree H G≤2*d ∧
    ∀ x ∈ H,|forestHostDegree H (forestAdjMatrix G) x-forestActualMeanDegree H G|≤
      a*forestActualMeanDegree H G

theorem forest_spectral_of_excess_on_degree_good (H : Finset X) (G : SimpleGraph X)
    (d a : ℝ) (hd : 0<d) (ha : 0<a) (ha1 : a≤1) (hN : 0<(H.card:ℝ))
    (hD : forestDegreeAtMeanOK H G d a)
    (hEx : forestClosedSixMass H (forestAdjMatrix G)-(forestActualMeanDegree H G)^6≤a*d^6) :
    forestSpectralOpOK H G (26*d^2*a^(1/3:ℝ)) := by
  let D := forestActualMeanDegree H G
  let A := forestAdjMatrix G
  let L := 3*d*a^(1/6:ℝ)
  have hL6 : L^6 = 729*d^6*a := by
    have he : (a^(1/6:ℝ))^6=a := by
      rw [←Real.rpow_natCast,←Real.rpow_mul ha.le]
      norm_num
    unfold L
    rw [mul_pow,mul_pow,he]
    norm_num
  have hL2 : L^2 = 9*d^2*a^(1/3:ℝ) := by
    have he : (a^(1/6:ℝ))^2=a^(1/3:ℝ) := by
      rw [←Real.rpow_natCast,←Real.rpow_mul ha.le]
      norm_num
    unfold L
    rw [mul_pow,mul_pow,he]
    norm_num
  have hSix : forestFrobSq H (forestKernelCube H A)-D^6+6*a*D^6≤L^6 := by
    have hSym : ∀ x ∈ H,∀ y ∈ H,A x y=A y x := by
      intro x hx y hy
      change forestAdjMatrix G x y=forestAdjMatrix G y x
      exact forest_adj_matrix_symm G x y
    rw [←forest_closed_six_is_frob H A hSym,hL6]
    have hDeg6 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hD.1.le hD.2.1 6) (by positivity : 0≤6*a)
    change forestClosedSixMass H A-D^6≤a*d^6 at hEx
    nlinarith only [hEx,hDeg6,mul_nonneg ha.le (pow_nonneg hd.le 6)]
  have hA : ∀ x ∈ H,∀ y ∈ H,0≤A x y := by
    intro x hx y hy
    unfold A forestAdjMatrix
    split_ifs <;> norm_num
  have hSym : ∀ x ∈ H,∀ y ∈ H,A x y=A y x := by
    intro x hx y hy
    change forestAdjMatrix G x y=forestAdjMatrix G y x
    exact forest_adj_matrix_symm G x y
  intro f
  refine (forest_signed_operator_of_sixth H A D a L hD.1 hN ha1 hA hSym hD.2.2 hSix f).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun _ _=>sq_nonneg _))
  have hD2 : (a*D)^2≤(a*(2*d))^2 :=
    pow_le_pow_left₀ (mul_nonneg ha.le hD.1.le) (mul_le_mul_of_nonneg_left hD.2.1 ha.le) _
  have haR : a^2≤a^(1/3:ℝ) := by
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge ha ha1 (by norm_num)
  rw [hL2]
  have haR' := mul_le_mul_of_nonneg_left haR (show 0≤4*d^2 by positivity)
  nlinarith only [hD2,haR']

/-- Finite terminal law spectral error from closed-walk averaged counts.
The sole extra failure is the separately proved terminal uniform-degree
event; no hidden spectral comparison is assumed. -/
theorem forest_spectral_fail_mass (O : Finset Ω) (w : Ω→ℝ) (G : Ω→SimpleGraph X)
    (H : Finset X) (d u a : ℝ) (hd : 0<d) (hu : u≤1) (ha : 0<a) (ha1 : a≤1)
    (hN : 0<(H.card:ℝ)) (hw : ∀ i ∈ O,0≤w i) (hw1 : ∑ i ∈ O,w i=1)
    (hMu : d*(1-u)≤forestExpect O w (fun i=>forestActualMeanDegree H (G i)))
    (hTrace : forestExpect O w (fun i=>forestClosedSixMass H (forestAdjMatrix (G i)))≤d^6*(1+u)) :
    (by
      classical
      exact (∑ i ∈ O,if ¬forestSpectralOpOK H (G i) (26*d^2*a^(1/3:ℝ)) then w i else 0)≤
        (∑ i ∈ O,if ¬forestDegreeAtMeanOK H (G i) d a then w i else 0)+7*u/a) := by
  classical
  let X := fun i=>forestActualMeanDegree H (G i)
  let tr := fun i=>forestClosedSixMass H (forestAdjMatrix (G i))
  have htr : ∀ i∈O,(X i)^6≤tr i := by
    intro i hi
    have hSym : ∀ x ∈ H,∀ y ∈ H,forestAdjMatrix (G i) x y=forestAdjMatrix (G i) y x := by
      intro x hx y hy
      exact forest_adj_matrix_symm (G i) x y
    exact forest_sixth_at_least_degree_mean H _ hN hSym (X i) (forest_actual_mean_degree_eq H (G i) hN)
  have ht := forest_sixth_excess_tail O w X tr d u a hd hu ha hw hw1
    (fun i hi=>forest_actual_mean_degree_nonneg H (G i)) htr hMu hTrace
  calc
    _ ≤ ∑ i ∈ O,((if ¬forestDegreeAtMeanOK H (G i) d a then w i else 0)+
          if a*d^6≤tr i-(X i)^6 then w i else 0) := by
      apply sum_le_sum
      intro i hi
      by_cases hDeg : forestDegreeAtMeanOK H (G i) d a
      · by_cases hE : a*d^6≤tr i-(X i)^6
        · simp only [hDeg,not_true_eq_false,ite_false,ite_eq_left hE,zero_add]; split_ifs <;> linarith [hw i hi]
        · have hEx : tr i-(X i)^6≤a*d^6 := (lt_of_not_ge hE).le
          have hs := forest_spectral_of_excess_on_degree_good H (G i) d a hd ha ha1 hN hDeg hEx
          rw [ite_eq_right (not_not_intro hs),ite_eq_right (not_not_intro hDeg),ite_eq_right hE]
          norm_num
      · rw [ite_eq_left hDeg]
        split_ifs <;> linarith [hw i hi]
    _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add_right ht _

end
end JSP960.CriticalQuery.FixedSample
