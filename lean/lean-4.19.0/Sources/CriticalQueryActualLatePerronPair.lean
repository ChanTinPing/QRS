module

public import CriticalQueryActualLatePredictableDebtPath
public import CriticalQueryActualCodegreePerronL2
@[expose] public section

/-! The signed column's main rank-one term is not bounded by uniform
degree error. Its parent variation and its column coefficient are both
paid by population L² and the already checked actual-label marginal. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem actual_codegree_pair_use_population_L2
    (G : SimpleGraph V) [DecidableRel G.Adj] (φ : V→ℝ) (x : V)
    (P : Finset V) (D A C : ℝ)
    (hA : |coeff (fun y=>codegreeOff G y x) φ|≤A)
    (hS : |scoreSum (codegreeResidual G φ x) P|≤C) :
    ((∑ y∈P,codegreeOff G y x)-(P.card:ℝ)*(D^2/(Fintype.card V:ℝ)))^2≤
      3*(C^2+A^2*(P.card:ℝ)*(∑ y∈P,(φ y-1)^2)+
        (P.card:ℝ)^2*(coeff (fun y=>codegreeOff G y x) φ-D^2/(Fintype.card V:ℝ))^2) := by
  classical
  let a := coeff (fun y=>codegreeOff G y x) φ
  let f := codegreeResidual G φ x
  let u := scoreSum f P
  let v := ∑ y∈P,(φ y-1)
  let j : ℝ := P.card
  let c := D^2/(Fintype.card V:ℝ)
  have hE : (∑ y∈P,codegreeOff G y x)-j*c=u+a*v+j*(a-c) := by
    have hY (y : V) : codegreeOff G y x=f y+a*(φ y-1)+a := by
      simp only [f,codegreeResidual,a]
      ring
    simp_rw [hY,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
    change u+a*v+j*a-j*c=_
    ring
  have hv : v^2≤j*(∑ y∈P,(φ y-1)^2) := by
    have hh := sum_mul_sq_le_sq_mul_sq P (fun _=> (1:ℝ)) (fun y=>φ y-1)
    simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using hh
  have ha' : a^2≤A^2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hA _
  have hu : u^2≤C^2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hS _
  have hMul : (a*v)^2≤A^2*(j*(∑ y∈P,(φ y-1)^2)) := by
    rw [mul_pow]
    exact mul_le_mul ha' hv (sq_nonneg _) (sq_nonneg _)
  change ((∑ y∈P,codegreeOff G y x)-j*c)^2≤
    3*(C^2+A^2*j*(∑ y∈P,(φ y-1)^2)+j^2*(a-c)^2)
  rw [hE]
  nlinarith only [hu,hMul,three_signed_square_upper u (a*v) (-(j*(a-c)))]

theorem actual_late_codegree_tests_uniform
    (G : SimpleGraph V) [DecidableRel G.Adj] (φ : V→ℝ) (p ξ ω Δ B : ℝ)
    (hp : 0≤p) (hω : 0≤ω) (hΔ : 0≤Δ) (hB : 0≤B)
    (hφnorm : 0<hostDot φ φ)
    (hDeg : ∀ x,degreeReal G x≤Δ)
    (hφ : ∀ x,hostStep G p φ x=ξ*φ x)
    (hGap : ∀ f,hostDot f φ=0→euclid (hostStep G p f)≤ω*euclid f)
    (hTest : ∀ x y,|codegreeResidual G φ x y|≤B) (s : ℕ) :
    (∀ x y,|finitePotential G p (codegreeResidual G φ x) s y|≤ B*(∑ i∈range s,(p*Δ)^i)) ∧
    (∀ x y,|(hostStep G p)^[s] (codegreeResidual G φ x) y|≤
      ω^s*(√(Fintype.card V:ℝ)*B)) := by
  refine ⟨fun x y=>finitePotential_uniform G p Δ hp hΔ hDeg _ B hB (hTest x) s y,?_⟩
  intro x y
  exact (centered_iterates_uniform G p ξ ω φ (codegreeResidual G φ x) hω hφ
    (codegreeResidual_orthogonal G φ x hφnorm) hGap s y).trans
      (mul_le_mul_of_nonneg_left (euclid_le_sqrt_card _ B hB (hTest x)) (pow_nonneg hω s))

#print axioms actual_codegree_pair_use_population_L2
#print axioms actual_late_codegree_tests_uniform
end
end JSP960.CriticalQuery.FixedSample
