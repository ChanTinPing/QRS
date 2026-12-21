module

public import ERReportTypedNamed
public import ERReportLatePin
@[expose] public section

/-! Concrete uniform numerical hypotheses for D2 along the actual late
shortened macro rows. These are the source floors, not a limit through
arbitrarily chosen stages. -/
open scoped Classical Topology
open Filter Real Response.ER Response.ER.Profile Response.ER.Probe
open Response.ERLower.Macro
noncomputable section
namespace Response.ERLower.ReportFixed

def reportLateRate (i : ℕ) := 2*((host i:ℝ)^(1/20:ℝ))⁻¹

theorem reportLateRate_zero : Tendsto reportLateRate atTop (𝓝 0) := by
  unfold reportLateRate
  have h := (tendsto_inv_atTop_zero.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/20)).comp host_top)).const_mul (2:ℝ)
  simpa only [mul_zero,Function.comp_apply] using h

def reportStageEpsBound (l K : ℕ) (p₀ : ℝ) (i : ℕ) :=
  (4/p₀)*tolerance i + (2*((K:ℝ)*(2+2*(B l:ℝ)+K)/p₀))*reportLateRate i

theorem reportStageEps_zero (l K : ℕ) (p₀ : ℝ) :
    Tendsto (reportStageEpsBound l K p₀) atTop (𝓝 0) := by
  unfold reportStageEpsBound
  simpa only [mul_zero,add_zero] using (tolerance_limit.const_mul (4/p₀)).add
    (reportLateRate_zero.const_mul (2*((K:ℝ)*(2+2*(B l:ℝ)+K)/p₀)))

set_option maxHeartbeats 700000 in
theorem actual_late_typed_geometry (l K : ℕ) {p₀ : ℝ} (hp : 0 < p₀) :
    ∀ᶠ i in atTop, ∀ j t : ℕ, earlyPairs l i ≤ j*B l → t ≤ K →
      let S := j*B l
      let H := hiddenPairs l i + B l
      let n := S-H-t
      let L := (S:ℝ)*p₀
      0 < H ∧ 0 < n ∧ n+t = S-H ∧ 0 < L ∧
      L+1+radius i ≤ ((2*S:ℕ):ℝ)*p₀ ∧
      2*(t:ℝ)+radius i ≤ ((2*(n+t):ℕ):ℝ)*p₀ ∧
      reportSlotTol l j (radius i) < p₀ ∧
      reportBufferEps l j H t (radius i) p₀ L ≤ reportStageEpsBound l K p₀ i ∧
      reportStageEpsBound l K p₀ i ≤ 1/2 := by
  have hgeom0 : Tendsto (fun i => (1+(B l:ℝ)+K)*reportLateRate i) atTop (𝓝 0) := by
    simpa only [mul_zero] using reportLateRate_zero.const_mul (1+(B l:ℝ)+K)
  have hmass0 : Tendsto (fun i => (1+2*(K:ℝ))*reportLateRate i+tolerance i) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_add] using (reportLateRate_zero.const_mul (1+2*(K:ℝ))).add tolerance_limit
  have hgeom := hgeom0.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))
  have hmass := hmass0.eventually (gt_mem_nhds hp)
  filter_upwards [hgeom,hmass,tolerance_limit.eventually (gt_mem_nhds (half_pos hp)),
      (reportStageEps_zero l K p₀).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))]
    with i gi mi ti ready
  intro j t hj ht
  let S := j*B l
  let H := hiddenPairs l i+B l
  let n := S-H-t
  let L := (S:ℝ)*p₀
  let a := radius i
  let B₀ := (B l:ℝ)
  let K₀ := (K:ℝ)
  let H₀ := (hiddenPairs l i:ℝ)
  let c := reportLateRate i
  let v := tolerance i
  have hz : 1 ≤ H₀ := by
    change (1:ℝ) ≤ (hiddenPairs l i:ℝ)
    exact_mod_cast (hidden_pos l i : 1 ≤ hiddenPairs l i)
  have hs : 0 < (S:ℝ) := by exact_mod_cast (hidden_pos l i).trans_le ((window_sizes l i).1.trans hj)
  have hL : 0 < L := mul_pos hs hp
  have hc : 0 ≤ c := by unfold c reportLateRate; positivity
  have hv : 0 ≤ v := by unfold v tolerance; positivity
  have tb : (t:ℝ) ≤ K₀ := by
    change (t:ℝ) ≤ (K:ℝ)
    exact_mod_cast ht
  have coarse : H₀/(S:ℝ) ≤ c := report_outward_scale_bound l i j hj
  have coarse' := (div_le_iff₀ hs).mp coarse
  have Hcast : (H:ℝ) = H₀+B₀ := by unfold H H₀ B₀; exact Nat.cast_add _ _
  have hH : 0 < H := (hidden_pos l i).trans_le (Nat.le_add_right _ _)
  have rab : H₀ ≤ (H:ℝ) := by rw [Hcast]; exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have cal : a ≤ H₀*v := tolerance_bound l i
  have over : (H:ℝ)+t ≤ (1+B₀+K₀)*H₀ := by
    rw [Hcast]
    have h₁ := mul_le_mul_of_nonneg_left hz (show 0 ≤ B₀ from Nat.cast_nonneg _)
    have h₂ := mul_le_mul_of_nonneg_left hz (show 0 ≤ K₀ from Nat.cast_nonneg _)
    nlinarith only [tb,h₁,h₂]
  have gs : (1+B₀+K₀)*c ≤ 1/2 := gi.le
  have hcut : (H:ℝ)+t ≤ (S:ℝ)/2 := by
    refine over.trans ((mul_le_mul_of_nonneg_left coarse' (by positivity)).trans ?_)
    nlinarith only [mul_le_mul_of_nonneg_right gs hs.le]
  have hnat : H+t < S := by
    have hh : (H:ℝ)+t < S := hcut.trans_lt (half_lt_self hs)
    exact_mod_cast hh
  have hlen : n+t = S-H := by dsimp [n]; omega
  have hn : 0 < n := by dsimp [n]; omega
  have lowM : (S:ℝ) ≤ ((2*(n+t):ℕ):ℝ) := by
    have ch : ((2*(H+t):ℕ):ℝ) ≤ (S:ℝ) := by
      push_cast
      linarith only [hcut]
    have chN : 2*(H+t) ≤ S := by exact_mod_cast ch
    exact_mod_cast (show S ≤ 2*(n+t) by omega)
  have hso : 1+2*(t:ℝ)+a ≤ (S:ℝ)*p₀ := by
    have hh : 1+2*(t:ℝ) ≤ (1+2*K₀)*H₀ := by
      have e := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ (2:ℝ)*K₀)
      nlinarith only [hz,tb,e]
    have hiS : H₀ ≤ (S:ℝ) := by
      change (hiddenPairs l i:ℝ) ≤ ((j*B l:ℕ):ℝ)
      exact_mod_cast ((window_sizes l i).1.trans hj)
    have av : a ≤ (S:ℝ)*v := cal.trans (mul_le_mul_of_nonneg_right hiS hv)
    have hr : (1+2*K₀)*c+v ≤ p₀ := mi.le
    nlinarith only [hh.trans (mul_le_mul_of_nonneg_left coarse' (by positivity)),
      av,mul_le_mul_of_nonneg_right hr hs.le]
  have slot : L+1+a ≤ ((2*S:ℕ):ℝ)*p₀ := by
    push_cast
    dsimp only [L]
    nlinarith only [hso,Nat.cast_nonneg (α := ℝ) t]
  have dem : 2*(t:ℝ)+a ≤ ((2*(n+t):ℕ):ℝ)*p₀ := by
    linarith only [hso,mul_le_mul_of_nonneg_right lowM hp.le]
  have sTol : reportSlotTol l j a ≤ v := by
    unfold reportSlotTol
    apply (div_le_iff₀ (by positivity : 0 < 2*(S:ℝ))).mpr
    rw [mul_comm v]
    have q : H₀≤(S:ℝ) := by
      change (hiddenPairs l i:ℝ) ≤ ((j*B l:ℕ):ℝ)
      exact_mod_cast ((window_sizes l i).1.trans hj)
    exact cal.trans (mul_le_mul_of_nonneg_right (show H₀≤2*(S:ℝ) by linarith only [q,hs]) hv)
  have rTol : reportRemainderTol H a ≤ v := by
    unfold reportRemainderTol
    exact (div_le_iff₀ (by positivity : 0 < (H:ℝ))).2
      (cal.trans (by simpa only [mul_comm v] using mul_le_mul_of_nonneg_right rab hv))
  have a0 : 0 ≤ a := by unfold a radius; positivity
  have s0 : 0 ≤ reportSlotTol l j a := by unfold reportSlotTol; positivity
  have r0 : 0 ≤ reportRemainderTol H a := by unfold reportRemainderTol; positivity
  have half : v < p₀/2 := ti
  have D0 : 0 < p₀-reportSlotTol l j a := by linarith only [sTol,half,hp]
  let δ := (reportRemainderTol H a+reportSlotTol l j a)/(p₀-reportSlotTol l j a)
  have d0 : 0 ≤ δ := div_nonneg (add_nonneg r0 s0) D0.le
  have db : δ ≤ (4/p₀)*v := by
    unfold δ
    apply (div_le_iff₀ D0).2
    have y := mul_le_mul_of_nonneg_left (show p₀/2 ≤ p₀-reportSlotTol l j a from by
      linarith only [sTol,half]) (by positivity : 0 ≤ (4/p₀)*v)
    have e : (4/p₀)*v*(p₀/2) = 2*v := by field_simp; ring
    linarith only [rTol,sTol,y,e]
  have rdy : reportStageEpsBound l K p₀ i ≤ 1/2 := ready.le
  let C := (K₀*(2+2*B₀+K₀))/p₀
  have C0 : 0 ≤ C := by unfold C; positivity
  have d1 : δ ≤ 1 := by
    have h₁ : 0 ≤ (2*C)*c := by positivity
    have h₂ : (4/p₀)*v+(2*C)*c ≤ 1/2 := rdy
    linarith only [db,h₁,h₂]
  have tau0 : 0 ≤ (t:ℝ)*(((2*H+t:ℕ):ℝ)/L) := by positivity
  have tau : (t:ℝ)*(((2*H+t:ℕ):ℝ)/L) ≤ C*c := by
    have up : (2*H:ℝ)+t ≤ (2+2*B₀+K₀)*H₀ := by
      rw [Hcast]
      have h₁ := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ (2:ℝ)*B₀)
      have h₂ := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ K₀)
      nlinarith only [tb,h₁,h₂]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hL).2
    push_cast
    refine (mul_le_mul tb up (by positivity) (by positivity)).trans ?_
    unfold C L
    rw [show (K₀*(2+2*B₀+K₀))/p₀*c*((S:ℝ)*p₀) = K₀*(2+2*B₀+K₀)*(c*(S:ℝ)) by
      field_simp]
    nlinarith only [mul_le_mul_of_nonneg_left coarse' (by positivity : 0 ≤ K₀*(2+2*B₀+K₀))]
  have ep : reportBufferEps l j H t a p₀ L ≤ reportStageEpsBound l K p₀ i := by
    change δ+(1+δ)*((t:ℝ)*(((2*H+t:ℕ):ℝ)/L)) ≤ (4/p₀)*v+(2*C)*c
    apply add_le_add db
    exact (mul_le_mul (by linarith only [d1] : 1+δ≤2) tau tau0 (by norm_num)).trans_eq (by ring)
  exact ⟨hH,hn,hlen,hL,slot,dem,sTol.trans_lt (half.trans (half_lt_self hp)),ep,rdy⟩

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.actual_late_typed_geometry
