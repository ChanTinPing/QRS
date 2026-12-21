module

public import TrueFourCycleEffectiveSignedResourceProxyTetraRivalKernel
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory intervalIntegral
noncomputable section
set_option maxHeartbeats 1200000

theorem effective_proxy_tetra_bracket_continuous
    (P R S : ℝ→ℝ) (hP : Continuous P) (hR : Continuous R) (hS : Continuous S) :
    Continuous (fun x=>1-effectiveProxyTetraRival1 P R x-effectiveProxyTetraRival1 P S x+
       effectiveProxyTetraRival2 P R S x) := by
  have hOne (F : ℝ→ℝ) (hF : Continuous F) :
    Continuous (fun x=>effectiveProxyTetraRival1 P F x) :=
    effective_proxy_mixed_source_continuous (I:=Unit) (T:=Unit)
      (fun _ s _ _=>F s*P s) () () ((hF.mul hP).comp continuous_snd)
  let A := fun (v w : ℝ)=>R v*S w*P (max v w)
  have hA : Continuous (fun p : ℝ×ℝ=>A p.1 p.2) :=
    ((hR.comp continuous_fst).mul (hS.comp continuous_snd)).mul
      (hP.comp (continuous_fst.max continuous_snd))
  have H := effective_clock_interval_joint_continuous A hA
  have L := H.comp ((continuous_fst : Continuous (Prod.fst : ℝ×ℝ→ℝ)).prodMk (continuous_const (y:=(0:ℝ))))
  have hInner (p : ℝ×ℝ) :
    (∫ w in (0:ℝ)..p.2,A p.1 w) = (∫ w in p.1..(0:ℝ),A p.1 w)*(-1)+
       (∫ w in p.1..p.2,A p.1 w) := by
    rw [mul_neg_one, ← intervalIntegral.integral_symm]
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((hA.comp ((continuous_const (y:=p.1)).prodMk continuous_id)).intervalIntegrable _ _)
      ((hA.comp ((continuous_const (y:=p.1)).prodMk continuous_id)).intervalIntegrable _ _)).symm
  have hInnerC : Continuous (fun p : ℝ×ℝ=>∫ w in (0:ℝ)..p.2,A p.1 w) := by
    simp_rw [hInner, mul_neg_one, neg_add_eq_sub]
    exact H.sub L
  let F : ℝ×ℝ→ℝ := fun p=>∫ w in (0:ℝ)..p.2,A p.1 w
  have hF : Continuous F := hInnerC
  have hSwap' : Continuous (F ∘ Prod.swap) := hF.comp continuous_swap
  have hSwap : Continuous (fun z : ℝ×ℝ => ∫ w in (0:ℝ)..z.1,A z.2 w) := hSwap' 
  let B : ℝ→ℝ→ℝ := fun x v=>∫ w in (0:ℝ)..x,A v w
  have hBC : Continuous (Function.uncurry B) := hSwap
  have hRun := effective_clock_interval_joint_continuous B hBC
  have hTwo : Continuous (effectiveProxyTetraRival2 P R S) := by
    have L' := hRun.comp ((continuous_id : Continuous (id : ℝ→ℝ)).prodMk
      (continuous_const (y:=(0:ℝ))))
    have hEq (x : ℝ) : effectiveProxyTetraRival2 P R S x =
        -(∫ v in x..(0:ℝ), B x v) :=
      intervalIntegral.integral_symm (μ:=volume) (f:=B x) x 0
    rw [show effectiveProxyTetraRival2 P R S = (fun x=>-(∫ v in x..(0:ℝ), B x v)) from funext hEq]
    exact L'.neg
  exact ((continuous_const.sub (hOne R hR)).sub (hOne S hS)).add hTwo

#print axioms effective_proxy_tetra_bracket_continuous
end
end JSP960.TrueFourCycle

