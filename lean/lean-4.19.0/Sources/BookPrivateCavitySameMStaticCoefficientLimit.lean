module

public import BookPrivateCavitySameMStaticBallFinite
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Classical Filter
open scoped Topology BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def physicalColorCenter (A : V→V→Bool) : ℝ :=
  ((Fintype.card V:ℝ)-4)*(observedDensity A)^2

noncomputable def centeredC4Capacity (A : V→V→Bool) : ℝ :=
  let n := (Fintype.card V:ℝ)
  n*(n-1)*(n-2)*(n-3)*(observedDensity A)^5/8

set_option maxHeartbeats 1400000 in
theorem static_fullColor_from_forcedPath_limits
    {I : Type*} (l : Filter I) {V : I→Type*} [∀ i,Fintype (V i)] [∀i,DecidableEq (V i)]
    (A : ∀ i,V i→V i→Bool) (comp : ∀i,V i→V i→V i→V i) (d : I→ℝ) (b : ℝ)
    (hd : Tendsto d l atTop) (hSquare : ∀ᶠ i in l, (Fintype.card (V i):ℝ)=(d i)^2)
    (hDen : Tendsto (fun i => observedDensity (A i)*d i) l (𝓝 b))
    (hComp : ∀ᶠ i in l,∀ u v x y,y∈xorNeighborhood (A i) u v x→comp i u v x=comp i u v y)
    (hGraph : ∀ᶠ i in l,Reservoir.triangleFreeBool (A i) ∧
      (∀ x y,A i x y=A i y x) ∧ (∀ x,A i x x=false))
    (hP₁ : Tendsto (fun i => forcedPathCount (A i) 1/(d i)^5) l (𝓝 (2*b^3)))
    (hP₂ : Tendsto (fun i => forcedPathCount (A i) 2/(d i)^5) l (𝓝 (2*b^5)))
    (hFresh : Tendsto (fun i => lengthTwoFreshCentered (A i) (physicalColorCenter (A i))/(d i)^5) l (𝓝 0))
    (hCross : Tendsto (fun i => physicalCrossTotal (A i) (physicalColorCenter (A i)) (comp i)/(d i)^5) l (𝓝 0))
    (hLate : ∀ r≥2,Tendsto (fun i => longFinitePathCentered (A i) (physicalColorCenter (A i)) r/(d i)^5) l (𝓝 0))
    (hDup : ∀ r≥2,Tendsto (fun i => physicalNearDuplicates (A i) (physicalColorCenter (A i)) r/(d i)^5) l (𝓝 0))
    (hTail : ∀ ε>0,∃ r≥2,∀ᶠ i in l,
      physicalFarWeights (A i) (physicalColorCenter (A i)) r (comp i)/(d i)^5≤ε) :
    Tendsto (fun i => physicalFullColor (A i)/(d i)^5) l (𝓝 (b^5)) := by
  let m (i : I) := physicalColorCenter (A i)
  let Lead (i : I) := (m i*forcedPathCount (A i) 1+forcedPathCount (A i) 2)/(4*(d i)^5)
  have hd₂ : Tendsto (fun i => (d i)^2) l atTop := by
    simpa only [Function.comp_apply,Real.rpow_two] using (tendsto_rpow_atTop (show (0:ℝ)<2 by norm_num)).comp hd
  have hM : Tendsto m l (𝓝 (b^2)) := by
    have h1 : Tendsto (fun i => 1-4/(d i)^2) l (𝓝 1) := by
      simpa only [sub_zero] using (hd₂.const_div_atTop (4:ℝ)).const_sub (1:ℝ)
    have hh := h1.mul (hDen.pow 2)
    simp only [one_mul] at hh
    apply hh.congr'
    filter_upwards [hSquare,hd.eventually_ge_atTop 1] with i hS hi
    dsimp [m,physicalColorCenter]
    rw [hS]
    have hpos : 0<d i := by linarith
    field_simp [hpos.ne']
    ring
  have hLead : Tendsto Lead l (𝓝 (b^5)) := by
    have h := ((hM.mul hP₁).add hP₂).div_const 4
    have hI : (b^2*(2*b^3)+2*b^5)/4=b^5 := by ring
    rw [hI] at h
    apply h.congr'
    filter_upwards [hd.eventually_ge_atTop 1] with i hi
    have hd0 : 0<d i := by linarith
    dsimp [Lead]
    rw [←mul_div_assoc,←add_div,div_div,mul_comm ((d i)^5) 4]
  have hGap : Tendsto (fun i=>physicalFullColor (A i)/(d i)^5-Lead i) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨r,hr,hFar⟩ := hTail (ε/2) (by positivity)
    have hC := hCross.norm.eventually_lt_const (show (‖(0:ℝ)‖:ℝ)<ε/2 by simpa using half_pos hε)
    have hF := hFresh.norm.eventually_lt_const (show (‖(0:ℝ)‖:ℝ)<ε/2 by simpa using half_pos hε)
    have hL := (hLate r hr).norm.eventually_lt_const (show (‖(0:ℝ)‖:ℝ)<ε/2 by simpa using half_pos hε)
    have hD := (hDup r hr).eventually_lt_const (show (0:ℝ)<ε/2 by positivity)
    filter_upwards [hComp,hGraph,hd.eventually_ge_atTop 1,hFar,hC,hF,hL,hD] with i hComp hG hi hFa hCr hFr hLt hDp
    have hd0 : 0<d i := by linarith
    rw [Real.dist_eq,sub_zero]
    have hRaw := physical_Ball_four_error (A i) (m i) r hr (comp i) hComp hG.1 hG.2.1 hG.2.2
    have hScaled := div_le_div_of_nonneg_right hRaw (pow_nonneg hd0.le 5)
    have hLeft :
        |physicalFullColor (A i)/(d i)^5-Lead i| =
        |orderedColorKernel (edgeWeight (A i)) (fun u v x y=>tipPairWeight (A i) (m i) u v x y)
          -(m i*forcedPathCount (A i) 1+forcedPathCount (A i) 2)|/(4*(d i)^5) := by
      unfold physicalFullColor Lead
      simp only [m,physicalColorCenter,tipPairWeight]
      rw [show ∀ a b : ℝ, a/4/(d i)^5 - b/(4*(d i)^5) = (a-b)/(4*(d i)^5) by
        intro a b; rw [div_div,←sub_div]]
      rw [abs_div,abs_of_nonneg (by positivity : 0≤(4:ℝ)*(d i)^5)]
    rw [hLeft,show ∀ x:ℝ,x/(4*(d i)^5)=x/(d i)^5/4 by intro x; rw [div_div,mul_comm ((d i)^5) 4]]
    simp only [Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos hd0 5)] at hCr hFr hLt
    dsimp only [m] at hScaled ⊢
    simp only [add_div] at hScaled
    linarith only [hScaled,hFa,hCr,hFr,hLt,hDp,hε]
  have hFinal := hGap.add hLead
  simp only [zero_add,sub_add_cancel] at hFinal
  exact hFinal

theorem static_C4_coefficient_from_color_and_bias {I : Type*} (l : Filter I)
    {V : I→Type*} [∀i,Fintype (V i)] [∀i,DecidableEq (V i)]
    (A : ∀i,V i→V i→Bool) (d : I→ℝ) (b : ℝ)
    (hb : 0<b) (hd : Tendsto d l atTop)
    (hSquare : ∀ᶠ i in l,(Fintype.card (V i):ℝ)=(d i)^2)
    (hDen : Tendsto (fun i=>observedDensity (A i)*d i) l (𝓝 b))
    (hColor : Tendsto (fun i=>physicalFullColor (A i)/(d i)^5) l (𝓝 (b^5)))
    (hBias : Tendsto (fun i=> (physicalFullColor (A i)-
      4*((Fintype.card (V i):ℝ)-3)*signedC4 (centeredAdjacency (A i) (observedDensity (A i))))/(d i)^5)
        l (𝓝 0)) :
    Tendsto (fun i => signedC4 (centeredAdjacency (A i) (observedDensity (A i)))/
         centeredC4Capacity (A i)) l (𝓝 2) := by
  let T (i : I) := signedC4 (centeredAdjacency (A i) (observedDensity (A i)))
  have hd₂ : Tendsto (fun i => (d i)^2) l atTop := by
    simpa only [Function.comp_apply,Real.rpow_two] using (tendsto_rpow_atTop (show (0:ℝ)<2 by norm_num)).comp hd
  have hNorm (k : ℝ) : Tendsto (fun i=>1-k/(d i)^2) l (𝓝 1) := by
    simpa only [sub_zero] using (hd₂.const_div_atTop k).const_sub (1:ℝ)
  have h13 : Tendsto (fun i=>1-3/(d i)^2) l (𝓝 1) := hNorm 3
  have hUC : Tendsto (fun i=>4*((Fintype.card (V i):ℝ)-3)*T i/(d i)^5) l (𝓝 (b^5)) := by
    have h := hColor.sub hBias
    simp only [sub_zero] at h
    apply h.congr'
    exact Eventually.of_forall fun i => by dsimp [T]; ring
  have hT : Tendsto (fun i=>T i/(d i)^3) l (𝓝 (b^5/4)) := by
    have h4 := h13.const_mul (4:ℝ)
    simp only [mul_one] at h4
    apply (hUC.div h4 (by norm_num : (4:ℝ)≠0)).congr'
    filter_upwards [hSquare,hd.eventually_ge_atTop 2] with i hS hi
    change (4*((Fintype.card (V i):ℝ)-3)*T i/(d i)^5)/(4*(1-3/(d i)^2))=T i/(d i)^3
    rw [hS]
    have hd0 : 0<d i := by linarith
    have he : (d i)^2-3≠0 := by intro hh; nlinarith [sq_nonneg (d i-2)]
    have he' : 1-3/(d i)^2≠0 := by intro hh; field_simp [hd0.ne'] at hh; exact he (by linarith)
    field_simp [hd0.ne',he']
    ring
  have hC : Tendsto (fun i=>centeredC4Capacity (A i)/(d i)^3) l (𝓝 (b^5/8)) := by
    have h := ((((hNorm 1).mul (hNorm 2)).mul (hNorm 3)).mul (hDen.pow 5)).div_const 8
    simp only [one_mul] at h
    apply h.congr'
    filter_upwards [hSquare,hd.eventually_ge_atTop 1] with i hS hi
    unfold centeredC4Capacity
    rw [hS]
    have hd0 : 0<d i := by linarith
    field_simp [hd0.ne']
    ring
  have hB : b^5/8≠0 := (div_pos (pow_pos hb _) (by norm_num)).ne'
  have h := hT.div hC hB
  have hEq : (b^5/4)/(b^5/8)=2 := by field_simp [hb.ne']; ring
  rw [hEq] at h
  apply h.congr'
  filter_upwards [hd.eventually_ge_atTop 1] with i hi
  have hdi : (d i)^3≠0 := by positivity
  exact div_div_div_cancel_right₀ hdi (T i) (centeredC4Capacity (A i))

end JSP960.BookPrivateCavity.SameM

