module

public import CriticalQueryActualLateNativeDepth
public import CriticalQueryActualLatePhysicalPerronDebt
public import CriticalQueryActualLateNativeWindowSize
@[expose] public section

/-! Concrete true-host signed-drive inputs for the late FIFO. Spectral
tests and row availability are automatic on one actual terminal event.
The remaining old-history cost exposes the true population degree
energy explicitly. -/
namespace JSP960.CriticalQuery.FixedSample
open Filter Finset JSP960.TerminalDegreeAdaptive
open scoped Topology
noncomputable section

structure NativeSignedFIFOData {n : ℕ} (z : OriginalRank n)
    (W : FixedRawHostWindow (terminalSampleHost n z)) (s : ℕ) (M : ℝ) where
  Λ : ℝ
  φ : Fin n→ℝ
  normSq : ∑ x,(φ x)^2=(n:ℝ)
  adjacency : ∀ x,hostStep (terminalSampleHost n z) 1 φ x=Λ*φ x
  width : ∀ x,|φ x|≤2*(2^s+2:ℝ)
  lambdaMin : FixedRawHostWindow.mean (terminalSampleHost n z)≤Λ
  lambdaMax : Λ≤2*FixedRawHostWindow.mean (terminalSampleHost n z)
  coefficient : ∀ y,|coeff (fun x=>codegreeOff (terminalSampleHost n z) x y) φ|≤12*(2^s+2:ℝ)
  potential : ∀ x y,
    let G := terminalSampleHost n z
    let p := (W.r:ℝ)/(n:ℝ)
    let C : ℝ := 2*(2^s+2:ℝ)
    |finitePotential G p (codegreeResidual G φ x) s y|≤
      ((W.B:ℝ)+6*C^2)*(∑ i∈range s,(4:ℝ)^i)
  remainder : ∀ x y,
    let G := terminalSampleHost n z
    let p := (W.r:ℝ)/(n:ℝ)
    let C : ℝ := 2*(2^s+2:ℝ)
    |(hostStep G p)^[s] (codegreeResidual G φ x) y|≤(n:ℝ)^(-M)*((W.B:ℝ)+6*C^2)
  perronDebt :
    let G := terminalSampleHost n z
    let D := FixedRawHostWindow.mean G
    let U := (euclid (fun x=>degreeReal G x-D))^2
    (∑ x,(φ x-1)^2)≤16*(U/D^2) ∧ Λ-D≤2*U/((n:ℝ)*D)
  shapeDebt :
    let G := terminalSampleHost n z
    let D := FixedRawHostWindow.mean G
    let U := (euclid (fun x=>degreeReal G x-D))^2
    (∑ y,(coeff (fun x=>codegreeOff G x y) φ-D^2/(n:ℝ))^2)≤876*(U/D^2)+12

set_option maxHeartbeats 1600000 in
theorem native_signed_fifo_data_eventually (M : ℝ) (hM : 0≤M) :
    ∃ s : ℕ, ∀ᶠ n : ℕ in atTop, ∀ z : OriginalRank n,
      terminalHostDegreeBad n z=false →
      ∀ W : FixedRawHostWindow (terminalSampleHost n z),
        W.spectral=nativeFIFOSpectralScale n →
        ((W.r:ℝ)/(n:ℝ))*FixedRawHostWindow.mean (terminalSampleHost n z)≤2 →
        Nonempty (NativeSignedFIFOData z W s M) := by
  obtain ⟨s,hS⟩ := native_fifo_fix_depth M hM
  refine ⟨s,?_⟩
  filter_upwards [hS,eventually_gt_atTop (0:ℕ),
    terminal_host_degree_radius_small (1/4) (by norm_num)] with n hS hn hδ
  intro z hG W hSp hP
  let G := terminalSampleHost n z
  let L := Real.sqrt W.spectral
  let D := FixedRawHostWindow.mean G
  let B : ℝ := W.B
  let Δ := 2*D
  let p := (W.r:ℝ)/(n:ℝ)
  let C : ℝ := 2*(2^s+2:ℝ)
  let N := (n:ℝ)
  have hN : 0<N := by
    change (0:ℝ)<(n:ℝ)
    exact_mod_cast hn
  have hN1 : 1≤N := by
    change (1:ℝ)≤(n:ℝ)
    exact_mod_cast (show 1≤n by omega)
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hD : 0<D := W.mean_pos
  have hL : 0≤L := Real.sqrt_nonneg _
  have hp : 0≤p := by dsimp only [p]; positivity
  have hD' : D≤Real.sqrt N := by
    have hDmax := (terminal_host_degree_gate_extract hn z hG hδ).2.1
    have hκ : 0≤terminalHostDegreeRadius n := by unfold terminalHostDegreeRadius; positivity
    exact hDmax.trans (native_fifo_nominal_degree_room n hκ hδ).2
  have hD2 : D^2≤N := by
    have h := (sq_le_sq₀ hD.le (Real.sqrt_nonneg _)).mpr hD'
    simpa only [Real.sq_sqrt hN.le] using h
  have hSpec : forestSpectralOpOK univ G (L^2) := by
    unfold L
    rw [Real.sq_sqrt W.spectral_nonneg]
    exact W.spectral_bound
  have hB (x y : Fin n) : codegreeOff G x y≤B := by
    by_cases he : x=y
    · unfold codegreeOff
      rw [if_pos he]
      positivity
    · exact W.codegrees x y he
  obtain ⟨hThin,hMix,hDamp⟩ := hS z hG W hSp
  change L≤D/6 at hThin
  have hMix' : (3*L/D)^s*Real.sqrt (Fintype.card (Fin n):ℝ)≤1 := by
    simpa only [Fintype.card_fin] using hMix
  have hL2 : L≤D/2 := by linarith
  have hDamp' := hDamp p hp hP
  have R := native_perron_uniform_delayed_label_inputs G hD hL hThin hSpec
    (show 0≤Δ by dsimp [Δ]; positivity) W.mean_max le_rfl (Nat.cast_nonneg _) hB hp s hMix'
  obtain ⟨Λ,φ,hNorm,hΛ,hPoint,hEq,hCoeff,hErr,hCorr,hPot,hRem⟩ := R
  change D≤Λ at hΛ
  let E := euclid (fun x=>degreeReal G x-D)
  let U := E^2
  let A := ((Λ^2+Δ)/N)*C
  let F := B+A*C
  have hE : E≤L*Real.sqrt N := by
    have hh := native_host_error_operator_norm G hL hSpec (fun _=>1)
    rw [host_euclid_ones,funext (host_error_operator_constant_profile G),Fintype.card_fin] at hh
    exact hh
  have hDΛ : 0<Λ-L := by linarith
  have hLambda : Λ≤2*D := by
    have h := (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mpr hE
    rw [mul_pow,Real.sq_sqrt hN.le] at h
    have hs : Λ-D≤L^2/(Λ-L) := by
      apply hCorr.trans
      rw [Fintype.card_fin]
      have h := div_le_div_of_nonneg_right h (show 0≤N*(Λ-L) by positivity)
      exact h.trans_eq (by field_simp [hN.ne',hDΛ.ne']; ring)
    have hs' : L^2/(Λ-L)≤L := (div_le_iff₀ hDΛ).mpr (by
      have H : L≤Λ-L := by linarith
      nlinarith only [mul_le_mul_of_nonneg_left H hL])
    linarith only [hs,hs',hL2,hD]
  have hC : 0≤C := by dsimp only [C]; positivity
  have hA0 : 0≤A := by dsimp only [A,Δ]; positivity
  have hA : A≤6*C := by
    have hΛ2 := (sq_le_sq₀ (hD.le.trans hΛ) (show 0≤2*D by positivity)).mpr hLambda
    have hN' : Real.sqrt N≤N := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) hN.le).mp
      rw [Real.sq_sqrt hN.le]
      nlinarith only [mul_le_mul_of_nonneg_right hN1 hN.le]
    have hNum : Λ^2+Δ≤6*N := by
      have hN2 := hD'.trans hN'
      change Λ^2+2*D≤6*N
      nlinarith only [hΛ2,hD2,hN2]
    unfold A
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hN).mpr hNum) hC
  have hF : F≤B+6*C^2 := by
    have hh := mul_le_mul_of_nonneg_right hA hC
    unfold F
    nlinarith only [hh]
  have hBase : p*Δ≤4 := by
    change p*D≤2 at hP
    unfold Δ
    nlinarith only [hP]
  have hGeom : (∑ i∈range s,(p*Δ)^i)≤∑ i∈range s,(4:ℝ)^i :=
    sum_le_sum fun i _=>pow_le_pow_left₀ (by positivity) hBase i
  have hGeom0 : 0≤∑ i∈range s,(4:ℝ)^i := by positivity
  have hDebt := native_late_perron_coeff_debt_from_degree_energy G Λ L Δ (1:ℝ) φ
    hEq hNorm hD hΛ hLambda hL hL2 hSpec (show 0≤Δ by dsimp [Δ]; positivity) W.mean_max le_rfl
      (by rw [Fintype.card_fin]; exact (div_le_one hN).mpr hD2) ⟨hErr,hCorr⟩
  refine ⟨⟨Λ,φ,by simpa only [Fintype.card_fin] using hNorm,hEq,hPoint,hΛ,hLambda,?_,?_,?_,?_,?_⟩⟩
  · intro y
    have hh := hCoeff y
    rw [Fintype.card_fin] at hh
    change |coeff (fun x=>codegreeOff G x y) φ|≤A at hh
    exact hh.trans (by unfold C at hA; linarith only [hA])
  · intro x y
    have hp0' : 0≤∑ i∈range s,(p*Δ)^i := by positivity
    have hh := mul_le_mul hF hGeom hp0' (by positivity : 0≤B+6*C^2)
    have h := hPot x y
    rw [Fintype.card_fin] at h
    change |finitePotential G p (codegreeResidual G φ x) s y|≤F*(∑ i∈range s,(p*Δ)^i) at h
    exact h.trans hh
  · intro x y
    have hh : (3*p*L)^s*Real.sqrt N*F≤N^(-M)*(B+6*C^2) :=
      mul_le_mul hDamp' hF (by dsimp only [F]; positivity) (Real.rpow_nonneg hN.le _)
    have hr := hRem x y
    rw [Fintype.card_fin] at hr
    change |(hostStep G p)^[s] (codegreeResidual G φ x) y|≤(3*p*L)^s*(Real.sqrt N*F) at hr
    change _≤N^(-M)*(B+6*C^2)
    exact hr.trans (by simpa only [mul_assoc] using hh)
  · change (∑ x,(φ x-1)^2)≤16*(U/D^2) ∧ Λ-D≤2*U/(N*D)
    have hDL : D/2≤Λ-L := by linarith
    have hE0 : 0≤E := Real.sqrt_nonneg _
    change euclid (fun x=>φ x-1)≤2*E/(Λ-L) at hErr
    have hErr' : euclid (fun x=>φ x-1)≤4*E/D := by
      have hh := hErr.trans (div_le_div_of_nonneg_left (mul_nonneg (by norm_num : (0:ℝ)≤2) hE0) (half_pos hD) hDL)
      exact hh.trans_eq (by ring)
    have hPhi := (sq_le_sq₀ (Real.sqrt_nonneg _) (div_nonneg (mul_nonneg (by norm_num) hE0) hD.le)).mpr hErr'
    change (euclid (fun x=>φ x-1))^2≤(4*E/D)^2 at hPhi
    unfold euclid at hPhi
    rw [Real.sq_sqrt (by positivity)] at hPhi
    refine ⟨hPhi.trans_eq (by unfold U; ring),?_⟩
    rw [Fintype.card_fin] at hCorr
    have hh := div_le_div_of_nonneg_left (show 0≤U by positivity) (mul_pos hN (half_pos hD))
      (mul_le_mul_of_nonneg_left hDL hN.le)
    exact (hCorr.trans hh).trans_eq (by ring)
  · simpa only [Fintype.card_fin,one_pow,mul_one] using hDebt

#print axioms native_signed_fifo_data_eventually
end
end JSP960.CriticalQuery.FixedSample
