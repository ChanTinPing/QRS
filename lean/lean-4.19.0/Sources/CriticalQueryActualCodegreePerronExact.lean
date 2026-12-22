module

public import CriticalQueryUniformRootPayoff
public import CriticalQueryActualHostBins
@[expose] public section

/-! At the late horizon, the uniform centering error is too expensive.
The actual Perron coefficient retains its exact diagonal correction,
so its variation can instead be paid in a population second moment. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def vertexDelta (y : V) (x : V) : ℝ := if x=y then 1 else 0

theorem actual_host_one_step_delta (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    hostStep G 1 (vertexDelta y) x=if G.Adj x y then 1 else 0 := by
  classical
  simp [hostStep,vertexDelta,neighbors,hostHits]

theorem actual_host_two_step_delta (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    hostStep G 1 (hostStep G 1 (vertexDelta y)) x =
      codegreeOff G x y+(if x=y then degreeReal G y else 0) := by
  classical
  rw [hostStep,one_mul]
  simp_rw [actual_host_one_step_delta,G.adj_comm _ y]
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  by_cases he : x=y
  · subst x
    simp [codegreeOff,degreeReal,neighbors,hostHits,filter_filter]
  · unfold codegreeOff
    rw [ite_eq_right he,ite_eq_right he,add_zero]
    apply congrArg (fun s : Finset V=>(s.card:ℝ))
    ext z
    simp only [neighbors,hostHits,mem_filter,mem_univ,true_and,and_comm]

theorem actual_codegree_perron_exact_column (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : V→ℝ) (Λ : ℝ) (hφ : ∀ x,hostStep G 1 φ x=Λ*φ x) (y : V) :
    (∑ x,codegreeOff G x y*φ x)=(Λ^2-degreeReal G y)*φ y := by
  have hd : hostDot (vertexDelta y) φ=φ y := by simp [hostDot,vertexDelta,ite_mul]
  have hp := hostStep_perron_projection G 1 Λ φ (vertexDelta y) hφ 2
  rw [hd] at hp
  have hIt : (hostStep G 1)^[2] (vertexDelta y)=hostStep G 1 (hostStep G 1 (vertexDelta y)) := by
    funext x
    rfl
  rw [hIt] at hp
  unfold hostDot at hp
  simp_rw [actual_host_two_step_delta,add_mul,sum_add_distrib,ite_mul,zero_mul,
    sum_ite_eq',mem_univ,ite_true] at hp
  linarith only [hp]

theorem actual_codegree_perron_coefficient (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : V→ℝ) (Λ : ℝ) (hφ : ∀ x,hostStep G 1 φ x=Λ*φ x)
    (hNorm : ∑ x,(φ x)^2=(Fintype.card V:ℝ)) (y : V) :
    coeff (fun x=>codegreeOff G x y) φ=(Λ^2-degreeReal G y)*φ y/(Fintype.card V:ℝ) := by
  rw [coeff,actual_codegree_perron_exact_column G φ Λ hφ,hNorm]

#print axioms actual_codegree_perron_exact_column
#print axioms actual_codegree_perron_coefficient
end
end JSP960.CriticalQuery.FixedSample
