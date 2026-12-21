module

public import CriticalQueryActualLateNativeStoppedPhysicalHole
public import CriticalQueryActualLateNativeEmptyWindow
@[expose] public section

/-! All successful native production stops have quota in a definite
moving subcritical window for the same-q reference. The hole itself is
the actual closed neighborhood of the processed physical labels. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable Poissonization FIFO JSP960.BookJointSurvival.Timeline
open scoped Topology
noncomputable section

set_option maxHeartbeats 1750000 in
theorem native_subcritical_quota_at_late_stop
    (a η : ℝ) (ha : (3/4:ℝ)≤a) (ha' : a<4/5) (hη : 0≤η) (hη' : η≤1/1000) :
    ∀ᶠ n : ℕ in atTop,∀ r T j k : ℕ,∀ q : ℝ,
      let R := √(n:ℝ)
      R≤(r:ℝ) → (r:ℝ)≤2*R → R^a/2≤(T:ℝ) → (T:ℝ)≤R^a →
      1/(2*R)≤q → q≤2/R → |(r:ℝ)*q-1|≤R^(-1/3+η) →
      nativeLateStart T≤j → j≤T → j+k=r →
      R^(a-1)/64 ≤ 1-(k:ℝ)*q ∧ 1-(k:ℝ)*q≤3*R^(a-1) := by
  have h0 := native_late_empty_window_arithmetic a η ha ha' hη hη'
  have hC := eventual_const_rpow_absorption (c:=16) (show 0<a/2 by linarith)
  filter_upwards [h0,hC,eventually_ge_atTop (4:ℕ)] with n h0 hC hn
  intro r T j k q
  dsimp only
  intro hrL hrU hTL hTU hqL hqU hCrit hjL hjU he
  let R := √(n:ℝ)
  let δ := |(r:ℝ)*q-1|
  let K := nativeLateStart T
  have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hR0 : 0<R := Real.sqrt_pos.mpr hN
  have hq : 0<q := (by positivity : 0<1/(2*R)).trans_le hqL
  have hLarge : 16≤R^a := by
    rw [native_sqrt_power_to_population]
    simpa only [Real.rpow_zero,mul_one] using hC
  have hT : (T:ℝ)≤4*(K:ℝ)+3 := by
    exact_mod_cast (show T≤4*K+3 by unfold K nativeLateStart; omega)
  have hK : R^a/16≤(K:ℝ) := by linarith only [hLarge,hT,hTL]
  have hK1 : K≤T := by unfold K nativeLateStart; omega
  obtain ⟨_,_,_,_,_,_,hD,_,_,_⟩ := h0 r T q δ hrL hrU hTL hTU hqL hqU (abs_nonneg _) hCrit
  change 4*δ≤q*(K:ℝ) at hD
  have hJL : (K:ℝ)≤j := by exact_mod_cast hjL
  have hJU : (j:ℝ)≤T := by exact_mod_cast hjU
  have hKT : (K:ℝ)≤T := by exact_mod_cast hK1
  have hDLo : R^(a-1)/32≤q*(K:ℝ) := by
    apply (le_of_eq ?_).trans (mul_le_mul hqL hK (by positivity) hq.le)
    rw [Real.rpow_sub hR0,Real.rpow_one]
    ring
  have hQTop : (T:ℝ)*q≤2*R^(a-1) := by
    have h := mul_le_mul hTU hqU hq.le (Real.rpow_nonneg hR0.le _)
    exact h.trans_eq (by rw [Real.rpow_sub hR0,Real.rpow_one]; ring)
  have hDev := abs_le.mp (show |(r:ℝ)*q-1|≤δ from le_rfl)
  have hE : (j:ℝ)+(k:ℝ)=r := by exact_mod_cast he
  have hShift : 1-(k:ℝ)*q=1-(r:ℝ)*q+(j:ℝ)*q := by rw [←hE]; ring
  have hLo := mul_le_mul_of_nonneg_right hJL hq.le
  have hHi := mul_le_mul_of_nonneg_right hJU hq.le
  have hHi' := mul_le_mul_of_nonneg_right hKT hq.le
  have hPower := Real.rpow_nonneg hR0.le (a-1)
  rw [hShift]
  constructor <;> linarith only [hDLo,hD,hQTop,hDev.1,hDev.2,hLo,hHi,hHi',hPower]

set_option maxHeartbeats 1750000 in
theorem native_actual_stopped_residual_calibrated
    (a η : ℝ) (ha : (3/4:ℝ)≤a) (ha' : a<4/5) (hη : 0≤η) (hη' : η≤1/1000) :
    ∀ᶠ n : ℕ in atTop,∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (r T j : ℕ) (hr : r≤(univ : Finset (Fin n)).card) (_d : Fin n) (q : ℝ),
      let R := √(n:ℝ)
      R≤(r:ℝ) → (r:ℝ)≤2*R → R^a/2≤(T:ℝ) → (T:ℝ)≤R^a →
      1/(2*R)≤q → q≤2/R → |(r:ℝ)*q-1|≤R^(-1/3+η) →
      j≤T → ∀ w : Path (IntegerAction n×OrderedArrival n (Fin n)) j,
      0<(orderedTrueTape G n j (initCanonical univ r hr)).mass w →
      firstLateEmpty (nativeLateStart T) j (mapPath Prod.fst j w)=some j →
      let F := orderedForwardCursor G n j (initCanonical univ r hr) w
      F.state.unseen=residualClosedHole G univ F.state.processed ∧
        F.state.processed.card+F.quota=r ∧
        R^(a-1)/64≤1-(F.quota:ℝ)*q ∧ 1-(F.quota:ℝ)*q≤3*R^(a-1) := by
  filter_upwards [native_subcritical_quota_at_late_stop a η ha ha' hη hη',
    eventually_ge_atTop (1:ℕ)] with n hWindow hn
  intro G _ r T j hr d q
  dsimp only
  intro hrL hrU hTL hTU hqL hqU hCrit hj w hw hStop
  let R := √(n:ℝ)
  let F := orderedForwardCursor G n j (initCanonical univ r hr) w
  have hR : 1≤R := by
    have h₁ : (1:ℝ)≤(n:ℝ) := by exact_mod_cast hn
    simpa only [R,Real.sqrt_one] using Real.sqrt_le_sqrt h₁
  have hTr : T≤r := by
    have h := hTU.trans ((Real.rpow_le_rpow_of_exponent_le hR (by linarith : a≤1)).trans_eq (Real.rpow_one R))
    exact_mod_cast h.trans hrL
  have hCap (x : Fin n) : (hostHits G x (univ : Finset (Fin n))).card≤n+2 := by
    have h := card_le_card (subset_univ (hostHits G x (univ : Finset (Fin n))))
    rw [card_univ,Fintype.card_fin] at h
    omega
  obtain ⟨_,hHole,hL,hU,hE⟩ := native_actual_late_stop_is_closed_physical_hole G n r
    (nativeLateStart T) j hr (hj.trans hTr) d hCap w hw hStop
  exact ⟨hHole,hE,hWindow r T F.state.processed.card F.quota q hrL hrU hTL hTU
    hqL hqU hCrit hL (hU.trans hj) hE⟩

#print axioms native_subcritical_quota_at_late_stop
#print axioms native_actual_stopped_residual_calibrated
end
end JSP960.CriticalQuery.FixedSample
