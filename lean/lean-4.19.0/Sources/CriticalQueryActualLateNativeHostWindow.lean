module

public import CriticalQueryActualLateNativeHostSpectralGate
@[expose] public section

/-! Build the physical FIFO host window from the degree, spectral,
and codegree events on one genuine rank. -/
namespace JSP960.CriticalQuery.FixedSample
open Filter Finset JSP960.TerminalDegreeAdaptive JSP960.RemovalProcess JSP960.TerminalInvariants
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.CodegreeMomentAssembly JSP960.BookSingleSurvival
open scoped Topology
noncomputable section

def actualLateNativeHostWindow
    (n : ℕ) (hN : 1<n) (z : OriginalRank n) (r cap K Δ B : ℕ)
    (hD : terminalHostDegreeBad n z=false) (hS : nativeFIFOSpectralBad n z=false)
    (hκ : terminalHostDegreeRadius n≤1/4)
    (hC : ∀ x y : Fin n,x≠y→codegreeOff (terminalSampleHost n z) x y≤(B:ℝ))
    (hQ : K*(cap+1)≤r) (hN' : r+(K*Δ+K)+Δ≤n)
    (hUp : (1+terminalHostDegreeRadius n)*nativeDegreeScale n≤(Δ:ℝ))
    (hLo : ((cap+K*B+K:ℕ):ℝ)≤(1-terminalHostDegreeRadius n)*nativeDegreeScale n) :
    FixedRawHostWindow (terminalSampleHost n z) := by
  let G := terminalSampleHost n z
  let t := nativeDegreeScale n
  let δ := terminalHostDegreeRadius n
  obtain ⟨_,_,hpos,hrel,_⟩ := terminal_host_degree_gate_extract (by omega) z hD hκ
  have hf (v : Fin n) : (1-δ)*t≤degreeReal G v ∧ degreeReal G v≤(1+δ)*t := by
    have hv : ¬ δ*t < |degreeReal G v-t| := by
      intro hc
      have ht : terminalHostDegreeBad n z=true := (t4ClassicalBit_iff _).mpr ⟨v,hc⟩
      simp [hD] at ht
    obtain ⟨hl,hu⟩ := abs_le.mp (not_lt.mp hv)
    constructor <;> linarith only [hl,hu]
  refine ⟨r,cap,K,Δ,B,nativeFIFOSpectralScale n,nativeFIFOSpectralScale_nonneg n,
    native_fifo_spectral_gate_extract z hS,?_,?_,hpos,fun x=>(hrel x).1,fun x=>(hrel x).2,
    hQ,hC,?_,?_,?_⟩
  · rw [Fintype.card_fin]
    exact_mod_cast hN
  · intro x
    have hh : 0<degreeReal G x := (half_pos hpos).trans_le (hrel x).1
    change (0:ℝ)<((neighbors (terminalSampleHost n z) x).card:ℝ) at hh
    exact card_pos.mp (by exact_mod_cast hh)
  · intro x
    have hh := (hf x).2.trans hUp
    change ((neighbors (terminalSampleHost n z) x).card:ℝ)≤(Δ:ℝ) at hh
    exact_mod_cast hh
  · intro x
    have hh := hLo.trans (hf x).1
    change ((cap+K*B+K:ℕ):ℝ)≤((neighbors (terminalSampleHost n z) x).card:ℝ) at hh
    exact_mod_cast hh
  · rwa [Fintype.card_fin]

def nativeFIFOMixExponent : ℝ := min (nativeFIFOSpectralEta/12) (terminalUniformDegreeExponent/2)

theorem nativeFIFOMixExponent_pos : 0<nativeFIFOMixExponent :=
  lt_min (div_pos nativeFIFOSpectralEta_pos (by norm_num))
    (half_pos terminalUniformDegreeExponent_pos)

theorem native_fifo_window_mix_sq {n : ℕ} (hn : 0<n) (z : OriginalRank n)
    (hD : terminalHostDegreeBad n z=false) (hκ : terminalHostDegreeRadius n≤1/4)
    (W : FixedRawHostWindow (terminalSampleHost n z))
    (hSpec : W.spectral=nativeFIFOSpectralScale n) :
    (FixedRawHostWindow.ω (terminalSampleHost n z) W)^2 ≤
      624*(((n:ℝ)^(-nativeFIFOSpectralEta))^(1/3:ℝ))+
      162*(terminalHostDegreeRadius n)^2 := by
  let G := terminalSampleHost n z
  let D := FixedRawHostWindow.mean G
  let b := nativeDegreeScale n
  let κ := terminalHostDegreeRadius n
  let a := ((n:ℝ)^(-nativeFIFOSpectralEta))^(1/3:ℝ)
  obtain ⟨hMean,_,hPos,_,hVar⟩ := terminal_host_degree_gate_extract hn z hD hκ
  have hB : 0<b := by
    have hh : 0<(n:ℝ) := by exact_mod_cast hn
    unfold b nativeDegreeScale
    positivity
  have hD' : b/2≤D := by
    have hA := mul_le_mul_of_nonneg_right (show (1/2:ℝ)≤1-κ by linarith) hB.le
    change (1-κ)*b≤D at hMean
    linarith only [hMean,hA]
  have hF : (Real.sqrt W.spectral/D)^2≤52*a := by
    rw [div_pow,Real.sq_sqrt W.spectral_nonneg,hSpec]
    apply (div_le_iff₀ (sq_pos_of_pos hPos)).mpr
    have hs : (b/2)^2≤D^2 := (sq_le_sq₀ (by positivity) hPos.le).mpr hD'
    have hh := mul_le_mul_of_nonneg_left hs (show 0≤52*a by dsimp [a]; positivity)
    change 13*b^2*a≤52*a*D^2
    nlinarith only [hh]
  have hv : 0≤terminalRelativeDegreeVariance G := by
    unfold terminalRelativeDegreeVariance forestUniformMean
    positivity
  unfold FixedRawHostWindow.ω
  rw [Real.sq_sqrt (by positivity)]
  change 12*(Real.sqrt W.spectral/D)^2+18*terminalRelativeDegreeVariance G≤624*a+162*κ^2
  nlinarith only [hF,hVar]

theorem native_fifo_window_mix_decay :
    ∀ᶠ n : ℕ in atTop, ∀ z : OriginalRank n,
      terminalHostDegreeBad n z=false →
      ∀ W : FixedRawHostWindow (terminalSampleHost n z),
        W.spectral=nativeFIFOSpectralScale n →
        FixedRawHostWindow.ω (terminalSampleHost n z) W≤(n:ℝ)^(-nativeFIFOMixExponent) := by
  let ε := nativeFIFOMixExponent
  let η := nativeFIFOSpectralEta
  let γ := terminalUniformDegreeExponent
  have hη : 0<η := nativeFIFOSpectralEta_pos
  have hγ : 0<γ := terminalUniformDegreeExponent_pos
  have hA : -η/3 < -2*ε := by
    have h : ε≤η/12 := min_le_left _ _
    linarith
  have hB : -2*γ < -2*ε := by
    have h : ε≤γ/2 := min_le_right _ _
    linarith
  filter_upwards [eventually_gt_atTop (0:ℕ),terminal_host_degree_radius_small (1/4) (by norm_num),
    eventual_const_rpow_absorption (c:=1248) hA,
    eventual_const_rpow_absorption (c:=20736) hB] with n hn hδ hA' hB'
  intro z hD W hSpec
  have hh := native_fifo_window_mix_sq hn z hD hδ W hSpec
  let x := (n:ℝ)
  have hn0 : 0<x := by
    change (0:ℝ)<(n:ℝ)
    exact_mod_cast hn
  have h1 : (x^(-η))^(1/3:ℝ)=x^(-η/3) := by rw [←Real.rpow_mul hn0.le]; congr 1; ring
  have h2 : (terminalHostDegreeRadius n)^2=64*x^(-2*γ) := by
    unfold terminalHostDegreeRadius
    rw [mul_pow,←Real.rpow_mul_natCast hn0.le]
    change (8:ℝ)^2*x^(-γ*(2:ℕ))=64*x^(-2*γ)
    norm_num
    congr 2
    ring
  have h3 : (x^(-ε))^2=x^(-2*ε) := by
    rw [←Real.rpow_mul_natCast hn0.le]
    congr 1
    push_cast
    ring
  change (FixedRawHostWindow.ω (terminalSampleHost n z) W)^2≤
    624*(x^(-η))^(1/3:ℝ)+162*(terminalHostDegreeRadius n)^2 at hh
  rw [h1,h2] at hh
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (Real.rpow_nonneg hn0.le _)).mp
  change (FixedRawHostWindow.ω (terminalSampleHost n z) W)^2≤(x^(-ε))^2
  rw [h3]
  linarith only [hh,hA',hB']

#print axioms native_fifo_window_mix_decay
end
end JSP960.CriticalQuery.FixedSample
