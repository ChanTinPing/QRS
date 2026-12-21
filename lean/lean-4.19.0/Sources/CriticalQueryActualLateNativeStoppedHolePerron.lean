module

public import CriticalQueryActualLateNativeStoppedHoleDensity
public import CriticalQueryTrueResidualForestNativeRayleighRMS
public import CriticalQueryTrueResidualForestNativeHolePerron
@[expose] public section

/-! Interface to the existing Perron theorem on the literal production
hole. Any relative degree energy bounded by a constant times the
square of the subcritical window is more than sufficient here. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable Poissonization FIFO JSP960.BookJointSurvival.Timeline
open JSP960.TerminalDegreeAdaptive
open scoped Topology
noncomputable section

theorem native_physical_perron_margin
    {u s n p d lam w δ : ℝ}
    (hu : 0<u) (huU : u≤1/6) (hs : 0≤s) (hn : 0<n)
    (hδ : 0<δ) (hδU : δ≤1/8192)
    (hGapL : u/64≤1-s*p) (hGapU : 1-s*p≤3*u)
    (hD : |s*d/n-s*p|≤δ*u)
    (hTop : d≤lam ∧ lam≤d*(1+2*w))
    (hw : 0≤w) (hwU : w≤δ*u/8) :
    |s*lam/n-s*p|≤3*δ*u ∧ u/128≤1-s*lam/n ∧ 1-s*lam/n≤(9/2)*u := by
  let η := 2*δ*u
  let α := 1-s*p
  have hsp : 1/2≤s*p := by linarith only [hGapU,huU]
  have hspU : s*p≤1 := by linarith only [hGapL,hu]
  have hp : 0<p := by
    by_contra! hh
    linarith only [mul_nonpos_of_nonneg_of_nonpos hs hh,hsp]
  have hs0 : 0<s := by
    by_contra! hh
    linarith only [mul_nonpos_of_nonpos_of_nonneg hh hp.le,hsp]
  have hα : 0<α := (by positivity : 0<u/64).trans_le hGapL
  have hη : 0≤η := by positivity
  have hηU : η≤1 := by
    have h := mul_le_mul hδU huU hu.le (by norm_num : (0:ℝ)≤1/8192)
    dsimp [η]
    nlinarith only [h]
  have hBase : |d/n-p|≤p*η := by
    have hh : s*|d/n-p|=|s*d/n-s*p| := by
      calc
        s*|d/n-p|= |s| * |d/n-p| := by rw [abs_of_nonneg hs]
        _ = |s*(d/n-p)| := (abs_mul _ _).symm
        _ = _ := congrArg abs (by ring)
    apply le_of_mul_le_mul_left (a:=s) _ hs0
    have hC := mul_le_mul_of_nonneg_right hsp (show 0≤2*δ*u by positivity)
    rw [hh]
    dsimp [η]
    nlinarith only [hD,hC]
  have hC : η+2*(1+η)*w≤3*δ*u := by
    have hh := mul_le_mul_of_nonneg_right (show 1+η≤2 by linarith) hw
    dsimp [η] at hh ⊢
    nlinarith only [hwU,hh,mul_nonneg hδ.le hu.le]
  have hSmall : η+2*(1+η)*w≤α/8 := by
    have h := mul_le_mul_of_nonneg_right hδU hu.le
    exact hC.trans (by dsimp [α]; linarith only [hGapL,h,hu])
  have hα8 : 0≤α/8 := by positivity
  have hZero : |s*p-(1-α)|=0 := by
    have he : s*p-(1-α)=0 := by dsimp [α]; ring
    rw [he,abs_zero]
  obtain ⟨hErr,hL,hU⟩ := forest_late_expected_offspring_margin s n p d lam α η w
    hs hn hp hα hη hw hBase hTop (hZero.trans_le hα8)
    hSmall
  rw [div_mul_eq_mul_div] at hErr hL hU
  have hErrU := (mul_le_mul_of_nonneg_right hspU
    (show 0≤η+2*(1+η)*w by positivity)).trans (by simpa only [one_mul] using hC)
  exact ⟨hErr.trans hErrU,by dsimp [α] at hL; linarith only [hL,hGapL],
    by dsimp [α] at hU; linarith only [hU,hGapU]⟩

set_option maxHeartbeats 2400000 in
theorem native_tuned_stopped_hole_perron
    (a t ε M : ℝ) (ha : (3/4:ℝ)≤a) (ha' : a<4/5) (hε : 0<ε) (hM : 0≤M) :
    ∀ᶠ n : ℕ in atTop, ∀ z : OriginalRank n,
    let R := √(n:ℝ)
    let G := terminalSampleHost n z
    let r := nativeDensityTunedSize n z t
    let T := nativeDensityTunedHorizon n a
    let q := nativeActualTerminalQ n z
    terminalHostDegreeBad n z=false → nativeFIFOSpectralBad n z=false →
    nativeActualTerminalEnergy n z≤R^(3+nativeCriticalEnergyTolerance a/4) →
    ∀ (j : ℕ) (hr : r≤(univ : Finset (Fin n)).card), j≤T →
    ∀ w : Path (IntegerAction n×OrderedArrival n (Fin n)) j,
      0<(orderedTrueTape G n j (initCanonical univ r hr)).mass w →
      firstLateEmpty (nativeLateStart T) j (mapPath Prod.fst j w)=some j →
      let F := orderedForwardCursor G n j (initCanonical univ r hr) w
      let H := F.state.unseen
      let d := forestActualMeanDegree H G
      ∀ lam v : ℝ, 0≤v → v≤M*R^(2*(a-1)) → d≤lam → lam≤d*(1+2*v) →
      |(F.quota:ℝ)*lam/(H.card:ℝ)-(F.quota:ℝ)*q|≤ε*R^(a-1) ∧
      R^(a-1)/128≤1-(F.quota:ℝ)*lam/(H.card:ℝ) ∧
      1-(F.quota:ℝ)*lam/(H.card:ℝ)≤(9/2)*R^(a-1) := by
  let δ := min (ε/3) (1/8192)
  have hδ : 0<δ := lt_min (by positivity) (by norm_num)
  have hδU : δ≤1/8192 := min_le_right _ _
  have hδe : δ≤ε/3 := min_le_left _ _
  have hc := native_sqrt_negative_power_tendsto (a-1) (by linarith)
  have ev := hc.eventually (eventually_le_nhds (show (0:ℝ)<1/6 by norm_num))
  have ev' := hc.eventually (eventually_le_nhds (show (0:ℝ)<δ/(8*(M+1)) by positivity))
  filter_upwards [native_tuned_stopped_hole_density a t δ ha ha' hδ,ev,ev',
    eventually_ge_atTop (1:ℕ)] with n hDensity huU hvSmall hn
  intro z
  dsimp only
  intro hG hSpec hEnergy j hr hj w hw hStop lam v hv hvU hl hu
  let R := √(n:ℝ)
  let G := terminalSampleHost n z
  let r := nativeDensityTunedSize n z t
  let F := orderedForwardCursor G n j (initCanonical univ r hr) w
  let H := F.state.unseen
  let p := nativeActualTerminalQ n z
  obtain ⟨_,hH,hL,hU,hD⟩ := hDensity z hG hSpec hEnergy j hr hj w hw hStop
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hH0 : 0<(H.card:ℝ) := by
    change (n:ℝ)/2≤(H.card:ℝ) at hH
    linarith only [hH,hn0]
  have hR := Real.sqrt_pos.mpr hn0
  have hv' : v≤δ*R^(a-1)/8 := by
    have he : R^(2*(a-1))=R^(a-1)*R^(a-1) := by
      rw [←Real.rpow_add hR]
      congr 1
      ring
    change v≤M*R^(2*(a-1)) at hvU
    rw [he] at hvU
    have hs : (M+1)*R^(a-1)≤δ/8 := by
      rw [mul_comm]
      apply (le_div_iff₀ (show 0<M+1 by positivity)).mp
      calc
        R^(a-1)≤δ/(8*(M+1)) := hvSmall
        _ = (δ/8)/(M+1) := by rw [div_div]
    have hS := mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hR.le (a-1))
    nlinarith only [hvU,hS,sq_nonneg (R^(a-1))]
  obtain ⟨hE,hLL,hUU⟩ := native_physical_perron_margin (u:=R^(a-1)) (s:=(F.quota:ℝ))
    (p:=p) (n:=(H.card:ℝ)) (Real.rpow_pos_of_pos hR _) huU (Nat.cast_nonneg _)
    hH0 hδ hδU hL hU hD ⟨hl,hu⟩ hv hv'
  refine ⟨hE.trans ?_,hLL,hUU⟩
  have hn := mul_le_mul_of_nonneg_right hδe (Real.rpow_nonneg hR.le (a-1))
  linarith only [hn]

#print axioms native_physical_perron_margin
#print axioms native_tuned_stopped_hole_perron
end
end JSP960.CriticalQuery.FixedSample
