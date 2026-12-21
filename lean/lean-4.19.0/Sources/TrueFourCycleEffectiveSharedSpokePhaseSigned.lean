module

public import TrueFourCycleEffectiveSharedSpokeTimeChange
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Matrix Set
open scoped Interval
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Transport each arm and the centre's two marks to the same phase
clock. The positive factorial budget can now be applied using the
small norm of the actual normalized link generator. -/
theorem effective_two_time_signed_term_phase
    (l r : Bool) (F G : ℝ→EffectiveEucEnd I) (C : ℝ×ℝ→Matrix I I ℝ)
    (hF : Continuous F) (hG : Continuous G) (hC : Continuous C)
    (p q : ℕ) (u v : I) {h A B : ℝ} (hh : 0<h) (hB : 0≤B) :
    let t := effectiveLinkPhysicalTime h
    let d := effectiveLinkPhaseRate h
    let F' := fun a=>d a • F (t a)
    let G' := fun b=>d b • G (t b)
    (∫ x in (0:ℝ)..t A,∫ y in (0:ℝ)..t B,
      (effectiveOperatorMatrix (orderedLinkDyson l x F (fun _=>1) p (t A))*
        C (x,y)*(effectiveOperatorMatrix (orderedLinkDyson r y G (fun _=>1) q (t B)))ᵀ) u v) =
      ∫ a in (0:ℝ)..A,∫ b in (0:ℝ)..B,
        (effectiveOperatorMatrix (orderedLinkDyson l a F' (fun _=>1) p A) *
          ((d a*d b) • C (t a,t b)) *
          (effectiveOperatorMatrix (orderedLinkDyson r b G' (fun _=>1) q B))ᵀ) u v := by
  dsimp only
  let t := effectiveLinkPhysicalTime h
  let d := effectiveLinkPhaseRate h
  let L := fun x=>effectiveOperatorMatrix (orderedLinkDyson l x F (fun _=>1) p (t A))
  let R := fun y=>effectiveOperatorMatrix (orderedLinkDyson r y G (fun _=>1) q (t B))
  have hL : Continuous L := effective_operator_matrix_continuous.comp
    ((effective_ordered_dyson_joint_continuous l F _ hF continuous_const p).comp
      (continuous_id.prodMk continuous_const))
  have hR : Continuous R := effective_operator_matrix_continuous.comp
    ((effective_ordered_dyson_joint_continuous r G _ hG continuous_const q).comp
      (continuous_id.prodMk continuous_const))
  have hT : Continuous (fun M : Matrix I I ℝ=>Mᵀ) := by
    exact continuous_pi (fun i=>continuous_pi (fun j=>(continuous_apply i).comp (continuous_apply j)))
  let f := fun x y=>(L x*C (x,y)*(R y)ᵀ) u v
  have hf : Continuous (Function.uncurry f) :=
    (continuous_apply v).comp ((continuous_apply u).comp
      (((hL.comp continuous_fst).mul hC).mul (hT.comp (hR.comp continuous_snd))))
  change (∫ x in (0:ℝ)..t A,∫ y in (0:ℝ)..t B,f x y)=_
  rw [effective_two_physical_clocks_change hh hB f hf]
  apply intervalIntegral.integral_congr
  intro a _
  apply intervalIntegral.integral_congr
  intro b _
  dsimp [f,L,R]
  rw [effective_ordered_link_dyson_time_change l hh a F (fun _=>1) hF continuous_const p A,
    effective_ordered_link_dyson_time_change r hh b G (fun _=>1) hG continuous_const q B]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul]

#print axioms effective_two_time_signed_term_phase
end
end JSP960.TrueFourCycle
