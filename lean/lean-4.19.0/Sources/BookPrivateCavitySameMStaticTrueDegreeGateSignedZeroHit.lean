module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedFirstExact
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedFaceBounds
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedFirstPhysicalSource
public import BookPrivateCavitySameMStaticTrueDegreeGateParameterTimeVectorFlow
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Finset Filter NormedSpace JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical Topology BigOperators Interval
noncomputable section

theorem degree_gate_zero_hit_linear_source {E T : Type} [DecidableEq T]
    (C : Catalog (E:=E) (T:=T)) (τ : T)
    (Z : E→DegreeGateParameterJet) (Y : E→T→DegreeGateParameterJet)
    (e : E) (q : T) (h B D M N k : ℝ)
    (hh : 0<h) (hB : 0≤B) (_hD : 0≤D) (hN : 0≤N) (hk : 0≤k)
    (hW : C.degreeGateParameterWeight τ e q=DegreeGateParameterJet.affine 1 (-k))
    (hBase : |Real.exp ((C.degreeGateParameterBranchExponent Z Y e q).v 0)|≤B ∧
      |Real.exp ((C.degreeGateParameterBranchExponent Z Y e q).v 0)-1|≤D)
    (hZ : ∀ e,|(Z e).d 0|≤M)
    (hY : ∀ i∈[C.left e q,C.right e q],|(Y i q).d 0|≤N ∧ (Y i q).v 0≤1/2) :
    |(C.degreeGateParameterBody τ Z Y h e q).d 0+k/h|≤(B*(2*M+4*N)+D*k)/h := by
  let v := Real.exp ((C.degreeGateParameterBranchExponent Z Y e q).v 0)
  let x := (C.degreeGateParameterBranchExponent Z Y e q).d 0
  have hx : |x|≤2*M+4*N := degree_gate_signed_branch_first_bound C Z Y e q 0 M N hN hZ hY
  have he : (C.degreeGateParameterBody τ Z Y h e q).d 0+k/h=(v*x-(v-1)*k)/h := by
    rw [degree_gate_signed_child_first_exact C τ Z Y (fun _=>k) h 0 e q hW]
    change v*((1-0*k)*x-k)/h+k/h=(v*x-(v-1)*k)/h
    ring
  rw [he,abs_div,abs_of_nonneg hh.le]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add
    (by rw [abs_mul]; exact mul_le_mul hBase.1 hx (abs_nonneg _) hB)
    (by rw [abs_mul,abs_of_nonneg hk]; exact mul_le_mul_of_nonneg_right hBase.2 hk))) hh.le

set_option maxHeartbeats 500000 in
theorem degree_gate_zero_hit_linear_error (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (τ : CutFace T)
    (L : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T)))
    (hL : Tendsto ((physicalCatalog g T hw).degreeGateParameterContinuousDepth τ) atTop (𝓝 L))
    (h S B D M N : ℝ) (hh : 0<h) (hS : 0≤S) (hCut : S<degreeGateNormHorizon h)
    (hB : 0≤B) (hD : 0≤D) (hN : 0≤N) :
    let C := physicalCatalog g T hw
    let Z := C.degreeGateParameterClampedLog L h S
    let Y := degreeGateParameterClampedHit L h S
    (∀ s∈Icc 0 S,∀ e,|(Z s e).d 0|≤M)→
    (∀ s∈Icc 0 S,∀ e q,q∈C.offers e→|(Y s e q).d 0|≤N ∧ (Y s e q).v 0≤1/2)→
    (∀ s∈Icc 0 S,∀ e q,q∈C.offers e→
      |Real.exp ((C.degreeGateParameterBranchExponent (Z s) (Y s) e q).v 0)|≤B ∧
      |Real.exp ((C.degreeGateParameterBranchExponent (Z s) (Y s) e q).v 0)-1|≤D)→
    ∀ s∈Icc 0 S,∀ e q,q∈C.offers e→
      let k : ℝ := if degreeGateAttenuated e.1 q.1 τ.1 then 1 else 0
      |(Y s e q).d 0+s*k/h|≤s*((B*(2*M+4*N)+D*k)/h) := by
  intro C Z Y hz hy hbase s hs e q hq k
  let H := degree_gate_physical_catalog_incident g T hw
  let i : C.GateMark := ⟨(e,q),hq⟩
  let V := C.degreeGateClampedHitVector L h S 0 1
  let J := C.degreeGateClampedHitRhs L τ h S 0 1
  have ha : (0:ℝ)∈Set.Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hV : Continuous V := degree_gate_clamped_hit_vector_cont C L h S 0 1
  have hJ : Continuous J := degree_gate_clamped_hit_rhs_cont C τ L hL h S 0 hh hS hCut 1
  let F := fun t=>V t i+t*k/h
  let j := fun t=>J t i+k/h
  have hF₀ : F 0=0 := by
    have h := congrFun (degree_gate_clamped_hit_vector_zero C τ L hL h S 0 hh hS hCut 1 H ha) i
    change V 0 i=0 at h
    simp [F,h]
  have hF : Continuous F := ((continuous_apply i).comp hV).add (by fun_prop)
  have hj : Continuous j := ((continuous_apply i).comp hJ).add continuous_const
  have hDerv (u : ℝ) (hu : u∈Ioo 0 s) : HasDerivAt F (j u) u := by
    have hDv := (hasDerivAt_pi.mp (degree_gate_clamped_hit_vector_time C τ L hL h S 0 hh hS hCut 1 H ha u
      ⟨hu.1,hu.2.trans_le hs.2⟩)) i
    have hLin : HasDerivAt (fun t:ℝ=>t*k/h) (k/h) u := by simpa using (((hasDerivAt_id u).mul_const k).div_const h)
    exact hDv.add hLin
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hF.continuousOn hDerv
    (hj.intervalIntegrable 0 s)
  rw [hF₀,sub_zero] at hFTC
  have hk : 0≤k := by dsimp [k]; split_ifs <;> norm_num
  have hb (u : ℝ) (hu : u∈Ι (0:ℝ) s) : ‖j u‖ ≤ (B*(2*M+4*N)+D*k)/h := by
    have hu' : u∈Icc 0 s := by simpa only [uIcc_of_le hs.1] using uIoc_subset_uIcc hu
    have huS : u∈Icc 0 S := ⟨hu'.1,hu'.2.trans hs.2⟩
    rw [Real.norm_eq_abs]
    exact degree_gate_zero_hit_linear_source C τ (Z u) (Y u) e q h B D M N k hh hB hD hN hk
      (degree_gate_physical_weight_is_affine g T hw τ e q hq) (hbase u huS e q hq) (hz u huS)
      (fun r hr=>by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl|rfl
        · exact hy u huS _ q (H e q hq).1
        · exact hy u huS _ q (H e q hq).2)
  have HInt := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [hFTC,Real.norm_eq_abs,sub_zero,abs_of_nonneg hs.1] at HInt
  exact HInt.trans_eq (mul_comm _ _)

end
end JSP960.BookPrivateCavity
