module

public import TrueFourCycleEffectiveRelativeCoreActualBand
public import TrueFourCycleEffectiveSignedResourceCoefficient
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Finset Filter Set JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators
noncomputable section

def effectiveResourceClampedWeight {E T : Type} [DecidableEq T]
    (C : Catalog (E:=E) (T:=T)) (K : C(ClockWindow,(E×T)→ℝ)) (h : ℝ)
    (s : ℝ) (e : E) (a : T) : ℝ :=
  let u := max 0 (min (degreeGateNormHorizon h) s)
  Real.exp (2*u)*effectiveCoreTriangleWeight C (extendMap K) e a (degreeGateTime h u)

theorem effective_resource_weight_in_window {E T : Type} [DecidableEq T]
    (C : Catalog (E:=E) (T:=T)) (K : C(ClockWindow,(E×T)→ℝ)) (h : ℝ)
    {s : ℝ} (hs : s∈Set.Icc 0 (degreeGateNormHorizon h)) (e : E) (a : T) :
    effectiveResourceClampedWeight C K h s e a =
      let J := extendMap K
      let t := degreeGateTime h s
      effectiveResourceGateWeight (Real.exp (-s)) (C.survive J e t)
        (C.omit J e a t) (C.omit J (C.left e a) a t) (C.omit J (C.right e a) a t) := by
  unfold effectiveResourceClampedWeight
  rw [min_eq_right hs.2,max_eq_right hs.1]
  unfold effectiveResourceGateWeight effectiveCoreTriangleWeight privateOmittedTriple
  dsimp only
  rw [Real.exp_neg,inv_pow,show Real.exp (2*s)=(Real.exp s)^2 by
    rw [pow_two,←Real.exp_add]; congr 1; ring]
  by_cases hh : C.survive (extendMap K) e (degreeGateTime h s)=0
  · simp [hh]
  · field_simp [hh,Real.exp_ne_zero]
    ring

set_option maxHeartbeats 3300000 in
theorem effective_resource_native_weight {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v) (hvε : v≤canonicalBFLGamma/10000) :
    ∀ᶠ N : ℕ in atTop,∀ r i : ℕ,∀ g,degreeGateStrongPrefix N r a i g →
      let h := sharedBFLD N i
      let ζ := nativeDegreeMovingStripe N i
      let X := (N:ℝ)^v
      let T := liveProposals (physicalCompleteOffers N) g
      let hw : ∀ q∈T,Eligible g q := fun _ hq=>(mem_filter.mp hq).2
      let C := physicalCatalog g T hw
      ∃ K : C(ClockWindow,(CutEdge g×CutFace T)→ℝ),
        Tendsto C.depthMap atTop (𝓝 K) ∧
          (∀ e q,Continuous (fun s=>effectiveResourceClampedWeight C K h s e q)) ∧
          ∀ s e q,e∈physicalFace g T hw q→
            |effectiveResourceClampedWeight C K h s e q-1|≤2200*X^3*ζ := by
  filter_upwards [effective_core_actual_original_weights ha haε hv hvε,
    effective_core_actual_old_hit_log ha haε hv hvε,
    effective_core_physical_numbers hv hvε,native_moving_stripe_jet_feasible v hv hvε,
    eventually_ge_atTop (12:ℕ)] with N hW hM hNum hFeas hN
  intro r i g hg h ζ X T hw C
  have hi : i≤lowerCommonSteps N := hg.1.1.1.1
  have hh : 0<h := zero_lt_one.trans_le (native_moving_stripe_pointwise N hN i hi).1
  let R := degreeGateNormHorizon h
  have hR : 0<R := degree_gate_normal_horizon_pos h hh
  obtain ⟨K,hK,hWeights⟩ := hW r i g hg
  obtain ⟨L,hL,hLog⟩ := hM r i g hg
  have heq : K=L := tendsto_nhds_unique hK hL
  subst L
  have hHalf : 500*X^3*ζ≤1/2 := by
    have H := (hFeas i hi).2.2.2.2.2.2.1
    have hζ : 0≤ζ := (one_div_nonneg.mpr hh.le).trans (hFeas i hi).2.2.1
    change 2200*X^3*ζ≤1 at H
    nlinarith only [H,mul_nonneg (pow_nonneg (Real.rpow_nonneg (by positivity : 0≤(N:ℝ)) v) 3) hζ]
  have hHit := (hNum i hi).2.2.2.2.2.2.2
  have hBand (e : CutEdge g) := effective_core_marginal_band_closed C K e hR
    (fun s hs=>(hLog s hs e).1.trans hHalf)
    (fun s hs q hq=>(le_abs_self _).trans_lt (((hLog s hs e).2 q hq).2.trans_lt
      (lt_of_le_of_lt hHit (by norm_num))))
  let u := fun s : ℝ=>max 0 (min R s)
  have hu (s : ℝ) : u s∈Set.Icc 0 R :=
    ⟨le_max_left _ _,max_le hR.le (min_le_left _ _)⟩
  have htc : Continuous (degreeGateTime h) := by unfold degreeGateTime; fun_prop
  have huC : Continuous u := continuous_const.max (continuous_const.min continuous_id)
  have hmC (e : CutEdge g) :
      Continuous (fun s=>C.survive (extendMap K) e (degreeGateTime h s)) :=
    (effective_core_survive_continuous C (extendMap K) (continuous_extendMap K) e).comp htc
  have hJ (e : CutEdge g) (q : CutFace T) :
      Continuous (fun s=>privateOmittedTriple C (extendMap K) e q (degreeGateTime h s)) := by
    unfold privateOmittedTriple
    exact ((continuous_omit C _ (continuous_extendMap K) e q).mul
      ((continuous_omit C _ (continuous_extendMap K) (C.left e q) q).mul
        (continuous_omit C _ (continuous_extendMap K) (C.right e q) q))).comp htc
  have hNZ (e : CutEdge g) (s : ℝ) (hs : s∈Set.Icc 0 R) :
      C.survive (extendMap K) e (degreeGateTime h s) ≠0 :=
    (lt_of_lt_of_le (by positivity : 0<Real.exp (-s)/2) (hBand e s hs).1).ne'
  let f := fun (e : CutEdge g) (q : CutFace T) (s : ℝ)=>
    Real.exp (2*s)*effectiveCoreTriangleWeight C (extendMap K) e q (degreeGateTime h s)
  have hFC (e : CutEdge g) (q : CutFace T) : ContinuousOn (f e q) (Set.Icc 0 R) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((hJ e q).continuousOn.div (hmC e).continuousOn (hNZ e))
  refine ⟨K,hK,fun e q=>?_,?_⟩
  · exact continuous_iff_continuousOn_univ.mpr ((hFC e q).comp huC.continuousOn (fun s _=>hu s))
  intro s e q he
  have he' : q∈C.offers e := (mem_physicalCatalog g T hw q e).mpr ((mem_physicalFace g T hw q e).mp he)
  obtain ⟨hl,hr⟩ := degree_gate_physical_catalog_incident g T hw e q he'
  have hStrict (y : ℝ) (hy : y∈Set.Ico 0 R) : |f e q y-1|≤2200*X^3*ζ := by
    have H := (hWeights y hy e q he' hl hr).2
    change |(Real.exp (2*y)/h)*effectiveCoreTriangleWeight C (extendMap K) e q (degreeGateTime h y)-1/h|≤ _ at H
    rw [div_mul_eq_mul_div,←sub_div,abs_div,abs_of_pos hh] at H
    exact (div_le_div_iff_of_pos_right hh).mp H
  have hInto : MapsTo (f e q) (Set.Ico 0 R) {y| |y-1|≤2200*X^3*ζ} := hStrict
  have hSet : IsClosed {y : ℝ | |y-1|≤2200*X^3*ζ} :=
    isClosed_le ((continuous_id.sub continuous_const).abs) continuous_const
  have hIco : closure (Set.Ico (0:ℝ) R)=Set.Icc 0 R := closure_Ico hR.ne
  have hFall : MapsTo (f e q) (Set.Icc 0 R) {y| |y-1|≤2200*X^3*ζ} := by
    have H := hInto.closure_of_continuousOn (hIco.symm ▸ hFC e q)
    rwa [hIco,hSet.closure_eq] at H
  exact hFall (hu s)

#print axioms effective_resource_weight_in_window
#print axioms effective_resource_native_weight
end
end JSP960.TrueFourCycle
