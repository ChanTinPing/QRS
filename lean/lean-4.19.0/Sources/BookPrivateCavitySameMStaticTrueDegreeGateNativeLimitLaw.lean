module

public import BookPrivateCavitySameMStaticTrueDegreeGateNativeCavity
public import BookPrivateCavitySameMStaticTrueDegreeGateExistingIncidence
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Finset Filter NormedSpace
open JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped ENNReal BigOperators Topology Classical
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

theorem degree_gate_analytic_mass_limit (C : Catalog (E := E) (T := T))
    (τ : T) (a : ℝ≥0∞) [Fact (a≤1)]
    (M : C(ClockWindow,(E×T)→ℝ)) (hM : Tendsto (C.degreeGateDepthMap τ a) atTop (𝓝 M))
    (e : E) (p : Option T) (t : ClockWindow) :
    Tendsto (fun n=>(C.gatedMass (degreeGateFixedTypeClock τ a) n e p t).toReal) atTop
      (𝓝 ((if τ∈C.privateOffers e p then (1-a).toReal else 1)*
        ∏ q∈C.privateOffers e p,(1-extendMap M e q t))) := by
  have hP : Tendsto (fun n=>∏ q∈C.privateOffers e p,(1-C.degGateDepth τ a n e q t)) atTop
      (𝓝 (∏ q∈C.privateOffers e p,(1-extendMap M e q t))) :=
    tendsto_finset_prod _ (fun q _=>tendsto_const_nhds.sub (degree_gate_depth_pointwise C τ a M hM e q t))
  apply (tendsto_add_atTop_iff_nat 1).1
  simp only [Function.comp_def,degree_gate_regular_product_toReal C τ a]
  exact tendsto_const_nhds.mul hP

theorem degree_gate_normal_time_final (h : ℝ) (hh : 0<h) :
    degreeGateTime h (degreeGateNormHorizon h)=1 := by
  unfold degreeGateTime degreeGateNormHorizon
  rw [show 2*(Real.log (1+2*h)/2)=Real.log (1+2*h) by ring,Real.exp_log (by positivity)]
  field_simp

theorem degree_gate_native_curve_limit (u v : ℕ) (s0 : Offer) (g : Graph) (T : Finset Offer)
    (hT : ∀ q∈T,Eligible g q) (hr : canonicalEdge u v∈g) (τ : CutFace T) (a : ℝ≥0∞) [Fact (a≤1)]
    (h : ℝ) (hh : 0<h) :
    let C := physicalCatalog g T hT
    let e : CutEdge g := ⟨canonicalEdge u v,List.mem_toFinset.mpr hr⟩
    ∃ M : C(ClockWindow,(CutEdge g×CutFace T)→ℝ),
      Tendsto (C.degreeGateDepthMap τ a) atTop (𝓝 M) ∧
      Tendsto (fun n=>degreeGateSyncPay (degreeGateCoverStart u v s0) T (0,1) (fun _=>true) τ.1 n a.toReal)
        atTop (𝓝 ((if τ∈C.offers e then (1-a).toReal else 1)*
          degreeGateRegularProduct (C.offers e) (degreeGateNormalHit M h e) (degreeGateNormHorizon h))) := by
  intro C e
  have hCard (e : CutEdge g) : ((C.offers e).card : ℝ)≤(Fintype.card (CutFace T):ℝ) := by
    exact_mod_cast Finset.card_le_univ (C.offers e)
  obtain ⟨M,hM⟩ := degree_gate_depth_map_limit C τ a (by positivity) hCard
  refine ⟨M,hM,?_⟩
  simp only [degree_gate_sync_pay_eq_native_finite u v s0 g T hT hr]
  have H := degree_gate_analytic_mass_limit C τ a M hM e none ⟨1,by norm_num⟩
  change Tendsto (fun n=>(C.gatedMass (degreeGateFixedTypeClock τ a) n e none 1).toReal) atTop _
  simpa only [degreeGateRegularProduct,degreeGateNormalHit,degree_gate_normal_time_final h hh,
    Catalog.privateOffers] using H

end
end JSP960.BookPrivateCavity
