module

public import TrueFourCycleEffectiveSignedPrefixNativePortDyson
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset
open JSP960.BookJointSurvival JSP960.BookPrivateCavity JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical BigOperators
noncomputable section

/-- The ordinary-arm phase chart only needs continuous real survival
functions. The common unbanned depth-map limit can use its continuous
clamped extension directly, without constructing a new global
probability law for that limiting field. Finite literal trimmed laws
can instead use their exact rectangle-preserving auxiliary extension. -/
theorem effective_proxy_functional_native_dyson_chart
    (g : Graph) (u : GraphVertex g) {h : ℝ} (hh : 0<h)
    (θ : CutEdge g→ℝ→ℝ)
    (m : effectivePhysicalSpoke g u→ℝ→ℝ)
    (r : effectivePhysicalSpoke g u→effectivePhysicalSpoke g u→ℝ→ℝ)
    (hm : ∀ y,Continuous (m y)) (hr : ∀ x y,Continuous (r x y))
    (right : Bool) {a b : ℝ} (hab : a≤b)
    (hM : ∀ s∈Icc a b,∀ y,m y (effectiveLinkPhysicalTime h s)=
      Real.exp (-s)*θ y.1 s)
    (hR : ∀ s∈Icc a b,∀ x y,r x y (effectiveLinkPhysicalTime h s)=
      (h*Real.exp (-s))*effectiveNativeRimMatrix g u h θ s x y) :
    let F := fun t=>effectiveMatrixCLM (I:=effectivePhysicalSpoke g u)
      (fun x y=>m y t*r x y t)
    let W := fun t=>effectiveMatrixCLM (I:=effectivePhysicalSpoke g u)
      (effectiveWeightedLink (effectivePhysicalLink g u h)
        (effectivePhysicalArrivalRatio g u θ t) (effectivePhysicalRimRatio g u θ t))
    (∀ k,orderedLinkDyson right (effectiveLinkPhysicalTime h a) F (fun _=>1) k
      (effectiveLinkPhysicalTime h b) = orderedLinkDyson right a W (fun _=>1) k b) ∧
    effectiveOrderedEvolution right (effectiveLinkPhysicalTime h a) F
      (effectiveLinkPhysicalTime h b)=effectiveOrderedEvolution right a W b := by
  intro F W
  have hF : Continuous F := effective_matrix_clm_continuous.comp
    (continuous_pi (fun x=>continuous_pi (fun y=>(hm y).mul (hr x y))))
  let G := fun s=>effectiveLinkPhaseRate h s • F (effectiveLinkPhysicalTime h s)
  have hEq : EqOn G W (Icc a b) := by
    intro s hs
    let A : Matrix (effectivePhysicalSpoke g u) (effectivePhysicalSpoke g u) ℝ :=
      fun x y => m y (effectiveLinkPhysicalTime h s) * r x y (effectiveLinkPhysicalTime h s)
    change effectiveLinkPhaseRate h s • effectiveMatrixCLM A = W s
    unfold W
    rw [←map_smul]
    congr 1
    ext x y
    rw [←effective_native_rim_matrix_as_weight,Matrix.smul_apply,smul_eq_mul]
    dsimp only [A]
    rw [hM s hs,hR s hs]
    calc
      _ = (effectiveNativeRimMatrix g u h θ s x y * θ y.1 s) *
        (Real.exp (-s)*(effectiveLinkPhaseRate h s*(h*Real.exp (-s)))) := by ring
      _ = _ := by
        rw [effective_single_rim_rate hh.ne',←Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
  have hf (k : ℕ) : orderedLinkDyson right (effectiveLinkPhysicalTime h a) F (fun _=>1) k
      (effectiveLinkPhysicalTime h b) = orderedLinkDyson right a W (fun _=>1) k b := by
    rw [effective_ordered_link_dyson_time_change right hh a F (fun _=>1) hF continuous_const k b]
    exact effective_dyson_local_field_congr right G W _ _ a b hab hEq (fun _ _=>rfl) k
  exact ⟨hf,by unfold effectiveOrderedEvolution; exact tsum_congr hf⟩

#print axioms effective_proxy_functional_native_dyson_chart
end
end JSP960.TrueFourCycle
