module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedZeroPhysicalSource
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedZeroFirstDuhamel
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedZeroHit
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Finset Filter NormedSpace JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 750000 in
theorem degree_gate_signed_zero_physical_first_kernel (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (τ : CutFace T)
    (L : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T)))
    (hL : Tendsto ((physicalCatalog g T hw).degreeGateParameterContinuousDepth τ) atTop (𝓝 L))
    (h S P B D D₀ δ G W M N : ℝ) (hh : 0<h) (hS : 0≤S) (hCut : S<degreeGateNormHorizon h)
    (hP : 0≤P) (hB : 0≤B) (hD : 0≤D) (hD₀ : 0≤D₀) (hδ : 0≤δ) (hW : 0≤W) (hM : 0≤M) (hN : 0≤N) :
    let C := physicalCatalog g T hw
    let H := degree_gate_physical_catalog_incident g T hw
    let A := (C.degreeGateIncidence H).transition h
    let Z := C.degreeGateParameterClampedLog L h S
    let Y := degreeGateParameterClampedHit L h S
    let w : CutEdge g→ℝ := fun e=>degreeGateIncWeight τ.1 e.1
    let J := S*((B*(2*M+4*N)+D₀)/h)
    let R := 2*S*(W+4/h)
    let ε := 3*D/h+G*(D*(2*M+6*N)+6*N*δ+3*J)+R/h
    (∀ s∈Icc 0 S,‖exp ℝ ((-s) • A)‖≤P)→
    (∀ e,((C.offers e).card:ℝ)/h≤G ∧ |((C.offers e).card:ℝ)/h-1|≤W)→
    (∀ s∈Icc 0 S,∀ e,|(Z s e).d 0|≤M)→
    (∀ s∈Icc 0 S,∀ e q,q∈C.offers e→|(Y s e q).d 0|≤N ∧ |(Y s e q).v 0|≤δ ∧ (Y s e q).v 0≤1/2)→
    (∀ s∈Icc 0 S,∀ e q,q∈C.offers e→
      |Real.exp ((C.degreeGateParameterFaceExponent (Z s) (Y s) e q).v 0)-1|≤D ∧
      |Real.exp ((C.degreeGateParameterBranchExponent (Z s) (Y s) e q).v 0)|≤B ∧
      |Real.exp ((C.degreeGateParameterBranchExponent (Z s) (Y s) e q).v 0)-1|≤D₀)→
    ∀ e,|(Z S e).d 0-(degreeGateSignedFirstKernel A h S w) e|≤P*S*ε := by
  intro C H A Z Y w J R ε hOp hRow hZord hYord hBase e
  have hA : (0:ℝ)∈Set.Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  let X := C.degreeGateClampedLogVector L h S 0 1
  let F := C.degreeGateClampedLogRhs L τ h S 0 1
  let E := fun t=>F t+A (X t)-(A w+((2/h)*(t-1)) • w)
  let k : CutEdge g→CutFace T→ℝ := fun i q=>if degreeGateAttenuated i.1 q.1 τ.1 then 1 else 0
  have hk (i : CutEdge g) (q : CutFace T) : 0≤k i q ∧ k i q≤1 := by
    dsimp [k]; split_ifs <;> norm_num
  have hX : Continuous X := degree_gate_clamped_log_vector_cont C τ L hL h S 0 hh hS hCut 1
  have hF : Continuous F := degree_gate_clamped_log_rhs_cont C τ L hL h S 0 hh hS hCut 1
  have hE : Continuous E := (hF.add (A.continuous.comp hX)).sub
    (continuous_const.add (((continuous_const.mul (continuous_id.sub continuous_const))).smul continuous_const))
  have hX0 : X 0=0 := degree_gate_clamped_log_vector_zero C τ L hL h S 0 hh hS hCut 1 H hA
  have hDerv (t : ℝ) (ht : t∈Ioo 0 S) : HasDerivAt X ((-A) (X t)+(A w+((2/h)*(t-1)) • w)+E t) t := by
    have he : (-A) (X t)+(A w+((2/h)*(t-1)) • w)+E t=F t := by
      dsimp only [E]
      rw [ContinuousLinearMap.neg_apply]
      abel
    rw [he]
    exact degree_gate_clamped_log_vector_time C τ L hL h S 0 hh hS hCut 1 H hA t ht
  have hJ (t : ℝ) (ht : t∈Icc 0 S) (i : CutEdge g) (q : CutFace T) (hq : q∈C.offers i) :
      |(Y t i q).d 0+t*k i q/h|≤J := by
    have HJ := degree_gate_zero_hit_linear_error g T hw τ L hL h S B D₀ M N hh hS hCut hB hD₀ hN
      hZord (fun s hs e q hq=>⟨(hYord s hs e q hq).1,(hYord s hs e q hq).2.2⟩)
      (fun s hs e q hq=>(hBase s hs e q hq).2) t ht i q hq
    dsimp only at HJ
    refine HJ.trans ?_
    dsimp [J]
    exact (mul_le_mul_of_nonneg_right ht.2 (by positivity)).trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (add_le_add_left ((mul_le_mul_of_nonneg_left (hk i q).2 hD₀).trans_eq (mul_one _)) _) hh.le) hS)
  have hRw (t : ℝ) (ht : t∈Icc 0 S) (i : CutEdge g) :
      |(∑ q∈C.offers i,(t/h)*(k i q+k (C.left i q) q+k (C.right i q) q))-2*t*w i|≤R := by
    have hK (q : CutFace T) (_ : q∈C.offers i) := (hk i q).1
    have hwi : |w i|≤1 := by dsimp [w,degreeGateIncWeight]; split_ifs <;> norm_num
    exact (degree_gate_signed_parent_numeric (C.offers i)
      (fun q=>k i q+k (C.left i q) q+k (C.right i q) q) (k i)
      h t W (w i) hh ht.1 hwi (hRow i).2 hK (degree_gate_physical_signed_gate_roster g T hw τ i)
      (degree_gate_physical_parent_row_sum g T hw i τ)).trans
      (by dsimp [R]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 (by norm_num)) (by positivity))
  have hNorm (t : ℝ) (ht : t∈Icc 0 S) : ‖E t‖≤ε := by
    have hG : 0≤G := ((by positivity : 0≤((C.offers e).card:ℝ)/h)).trans (hRow e).1
    apply (pi_norm_le_iff_of_nonneg (by dsimp [ε,J,R]; positivity)).mpr
    intro i
    change |(C.degreeGateParameterLogForce τ (Z t) (Y t) h i).d 0+
      A (fun r=>(Z t r).d 0) i-(A w i+((2/h)*(t-1))*w i)|≤ε
    refine (degree_gate_physical_zero_first_source g T hw τ (Z t) (Y t) h t D δ M N J R hh hD hδ hN i
      (fun q hq=>(hBase t ht i q hq).1) (hZord t ht) (hYord t ht) (hJ t ht) (hRw t ht i)).trans ?_
    calc
      _ = 3*D/h+(((C.offers i).card:ℝ)/h)*(D*(2*M+6*N)+6*N*δ+3*J)+R/h := by ring
      _ ≤ _ := by
        dsimp [ε]
        have hm := mul_le_mul_of_nonneg_right (hRow i).1
          (show 0≤D*(2*M+6*N)+6*N*δ+3*J by dsimp [J]; positivity)
        linarith
  exact (norm_le_pi_norm (X S-degreeGateSignedFirstKernel A h S w) e).trans
    (degree_gate_signed_first_forced_kernel A w X E h S P ε hS hP hX.continuousOn hE.continuousOn hX0 hDerv hNorm hOp)

end
end JSP960.BookPrivateCavity
