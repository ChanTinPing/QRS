module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedRootJet
public import BookPrivateCavitySameMStaticTrueDegreeGateNativeLimitLaw
public import BookPrivateCavitySameMStaticTrueDegreeGateHostGuardedIntegral
public import BookPrivateCavitySameMStaticTrueDegreeGateParameterNormalized
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Finset Filter JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw MeasureTheory
open scoped Classical Topology ENNReal BigOperators
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

def Catalog.degreeGateNativeTapeJet (C : Catalog (E:=E) (T:=T)) (τ : T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T)) (e : E) (t : ℝ) : DegreeGateParameterJet :=
  (DegreeGateParameterJet.affine 1 (if τ∈C.offers e then -1 else 0)).mul
    (DegreeGateParameterJet.prod (fun q=>(degreeGateParameterLimitAt M e q t).oneSub) (C.offers e).toList)

theorem degree_gate_native_tape_jet_wellFormed (C : Catalog (E:=E) (T:=T)) (τ : T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (e : E) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    (C.degreeGateNativeTapeJet τ M e t).WellFormed (Ioo (0:ℝ) 1) := by
  apply DegreeGateParameterJet.mul_wellFormed
  · apply DegreeGateParameterJet.affine_wellFormed
  · apply DegreeGateParameterJet.prod_wellFormed
    intro q _
    exact DegreeGateParameterJet.oneSub_wellFormed _ _ (degree_gate_parameter_limit_wellFormed C τ M hM e q t ht)

omit [Fintype E] [Fintype T] in
theorem degree_gate_native_tape_jet_joint (C : Catalog (E:=E) (T:=T)) (τ : T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T)) (e : E) :
    DegreeGateParameterJet.JointContinuous (C.degreeGateNativeTapeJet τ M e) := by
  apply DegreeGateParameterJet.mul_joint
  · apply DegreeGateParameterJet.const_joint
    exact ⟨by unfold DegreeGateParameterJet.affine; dsimp only; fun_prop,continuous_const,continuous_const,continuous_const⟩
  · apply DegreeGateParameterJet.prod_joint
    intro q _
    exact DegreeGateParameterJet.oneSub_joint _ (degree_gate_parameter_limit_joint M e q)

omit [Fintype E] [Fintype T] in
theorem degree_gate_native_tape_jet_value (C : Catalog (E:=E) (T:=T)) (τ : T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T)) (e : E) (t a : ℝ) :
    (C.degreeGateNativeTapeJet τ M e t).v a =
      (if τ∈C.offers e then 1-a else 1)*(∏ q∈C.offers e,(1-(degreeGateParameterLimitAt M e q t).v a)) := by
  unfold Catalog.degreeGateNativeTapeJet
  rw [show ((DegreeGateParameterJet.affine 1 (if τ∈C.offers e then -1 else 0)).mul
      (DegreeGateParameterJet.prod (fun q=>(degreeGateParameterLimitAt M e q t).oneSub) (C.offers e).toList)).v a=
      (DegreeGateParameterJet.affine 1 (if τ∈C.offers e then -1 else 0)).v a*
      (DegreeGateParameterJet.prod (fun q=>(degreeGateParameterLimitAt M e q t).oneSub) (C.offers e).toList).v a by rfl,
      DegreeGateParameterJet.prod_value]
  simp only [DegreeGateParameterJet.oneSub,Finset.prod_map_toList,DegreeGateParameterJet.affine]
  split_ifs <;> ring

set_option maxHeartbeats 650000 in
theorem degree_gate_native_tape_jet_is_physical_curvature (N u v : ℕ) (g : Graph) (base : Offer)
    (hr : canonicalEdge u v∈g) :
    let T := liveProposals (physicalCompleteOffers N) g
    let hw : ∀ q∈T,Eligible g q := fun _ hq=>(Finset.mem_filter.mp hq).2
    let C := physicalCatalog g T hw
    let e : CutEdge g := ⟨canonicalEdge u v,List.mem_toFinset.mpr hr⟩
    ∀ (τ : CutFace T) (M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T))),
    Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M) →
    Set.EqOn (degreeGateNativeRootCurvLimit N g e.1 τ.1 base)
      (C.degreeGateNativeTapeJet τ M e 1).dd (Icc (0:ℝ) 1) := by
  intro T hw C e τ M hM
  let S := degreeGateCoverStart u v base
  have hTyped : degreeGateTyped S T := by simp [S,degreeGateTyped,degreeGateCoverStart]
  have hSize : S.roster.card≤S.graph.length := by simp [S,degreeGateCoverStart]
  have hR : (0,1)∈S.graph := (degree_gate_tree_start _ _ _).root_mem
  obtain ⟨P,D,K,hP,hD,hK,hPD⟩ :=
    degree_gate_sync_uniform_derivative_limits clockMeasure S T hTyped hSize (0,1) hR (fun _=>true) τ.1
  let J := C.degreeGateNativeTapeJet τ M e 1
  have hJ := degree_gate_native_tape_jet_wellFormed C τ M hM e 1 (show (1:ℝ)∈Set.Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  have hEqP : Set.EqOn P J.v (Icc (0:ℝ) 1) := by
    intro a ha
    have hb : ENNReal.ofReal a≤1 := by simpa using ENNReal.ofReal_le_ofReal ha.2
    let : Fact (ENNReal.ofReal a≤1) := ⟨hb⟩
    obtain ⟨L,hL⟩ := degree_gate_depth_map_limit C τ (.ofReal a) (B:=Fintype.card (CutFace T))
      (by positivity) (fun _=>by exact_mod_cast Finset.card_le_univ _)
    have hv := degree_gate_analytic_mass_limit C τ (.ofReal a) L hL e none ⟨1,by norm_num⟩
    have hLim : Tendsto (fun n=>degreeGateSyncPay S T (0,1) (fun _=>true) τ.1 n a) atTop (𝓝 (J.v a)) := by
      rw [show J.v a=(C.degreeGateNativeTapeJet τ M e 1).v a by rfl,degree_gate_native_tape_jet_value]
      have hPay : (fun n=>degreeGateSyncPay S T (0,1) (fun _=>true) τ.1 n a) =
          (fun n=>(C.gatedMass (degreeGateFixedTypeClock τ (.ofReal a)) n e none 1).toReal) := by
        funext n
        calc
          _ = degreeGateSyncPay S T (0,1) (fun _=>true) τ.1 n (ENNReal.ofReal a).toReal := by rw [ENNReal.toReal_ofReal ha.1]
          _ = _ := degree_gate_sync_pay_eq_native_finite u v base g T hw hr n τ (.ofReal a)
      rw [hPay]
      change Tendsto (fun n=>(C.gatedMass (degreeGateFixedTypeClock τ (.ofReal a)) n e none 1).toReal) atTop _
      simp only [Catalog.privateOffers] at hv
      have hFactors (q : CutFace T) : (degreeGateParameterLimitAt M e q 1).v a=extendMap L e q 1 := by
        rw [degree_gate_parameter_limit_value C τ M hM a ha L hL e q 1 (by norm_num)]
      simp_rw [hFactors]
      simpa only [ENNReal.toReal_sub_of_le hb ENNReal.one_ne_top,ENNReal.toReal_one,ENNReal.toReal_ofReal ha.1] using hv
    exact tendsto_nhds_unique (hP.tendsto_at ha) hLim
  have hEqD : Set.EqOn D J.d (Ioo (0:ℝ) 1) := by
    intro a ha
    have hE : P=ᶠ[𝓝 a]J.v := by
      filter_upwards [Ioo_mem_nhds ha.1 ha.2] with b hb
      exact hEqP (Ioo_subset_Icc_self hb)
    exact (((hPD a ha).1).congr_of_eventuallyEq hE.symm).unique ((hJ a ha).1)
  have hEqK : Set.EqOn K J.dd (Ioo (0:ℝ) 1) := by
    intro a ha
    have hE : D=ᶠ[𝓝 a]J.d := by
      filter_upwards [Ioo_mem_nhds ha.1 ha.2] with b hb
      exact hEqD hb
    exact (((hPD a ha).2).congr_of_eventuallyEq hE.symm).unique ((hJ a ha).2.1)
  have hNativeOrder : e.1.1≤e.1.2 := min_le_max
  have hKnative : Set.EqOn (degreeGateNativeRootCurvLimit N g e.1 τ.1 base) K (Icc (0:ℝ) 1) := by
    intro a ha
    have hU := (degree_gate_native_root_curv_limit N g e.1 τ.1 base hNativeOrder).tendsto_at ha
    have hV := (hK.tendsto_at ha).congr' (Eventually.of_forall fun d=>(degree_gate_direct_curv_eq_physical u v base T d τ.1 ha).symm)
    exact tendsto_nhds_unique hU hV
  have hJK : Continuous J.dd := by
    have H := (degree_gate_native_tape_jet_joint C τ M e).2.2.1
    change Continuous (fun a=>(C.degreeGateNativeTapeJet τ M e 1).dd a)
    exact H.comp (continuous_id.prodMk (continuous_const (y:=(1:ℝ))))
  have hEqOpen : Set.EqOn (degreeGateNativeRootCurvLimit N g e.1 τ.1 base) J.dd (Ioo (0:ℝ) 1) :=
    fun a ha=>(hKnative (Ioo_subset_Icc_self ha)).trans (hEqK ha)
  exact hEqOpen.of_subset_closure (degree_gate_native_root_curv_continuousOn N g e.1 τ.1 base hNativeOrder)
    hJK.continuousOn Ioo_subset_Icc_self (by rw [closure_Ioo (zero_ne_one)])

end
end JSP960.BookPrivateCavity
