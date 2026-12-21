module

public import CriticalQueryActualLateNativeProductionPrefix
public import CriticalQueryActualLateNativeEmptyWindow
public import CriticalQueryActualLateStoppedGraphAssembler
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable Poissonization Reference JSP960.TerminalDegreeAdaptive
open scoped Topology
noncomputable section

def nativeCriticalLateMissErr (a : ℝ) (n : ℕ) : ℝ :=
  let R := √(n:ℝ)
  2*Real.exp ((4:ℝ)^3/3)*R^a*Real.exp (-(R^(3*a-2)/1048576))

theorem native_critical_late_empty_error_tendsto (a : ℝ) (ha : 2/3<a) :
    Tendsto (nativeCriticalLateMissErr a) atTop (𝓝 0) := by
  let b := 3*a-2
  have hb : 0<b := by unfold b; linarith
  have hx : Tendsto (fun n : ℕ=>(√(n:ℝ))^b) atTop atTop := by
    simp_rw [native_sqrt_power_to_population]
    exact (tendsto_rpow_atTop (show 0<b/2 by positivity)).comp tendsto_natCast_atTop_atTop
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a/b) (1/1048576) (by norm_num)).comp hx
  have hMain := hh.const_mul (2*Real.exp ((4:ℝ)^3/3))
  have hE : (fun n : ℕ=>2*Real.exp ((4:ℝ)^3/3)*
      (((√(n:ℝ))^b)^(a/b)*Real.exp (-(1/1048576:ℝ)*(√(n:ℝ))^b))) =
      nativeCriticalLateMissErr a := by
    funext n
    unfold nativeCriticalLateMissErr
    rw [←Real.rpow_mul (Real.sqrt_nonneg _),show b*(a/b)=a by field_simp [hb.ne']]
    unfold b
    ring_nf
  simpa only [Function.comp_def,mul_zero,hE] using hMain

theorem native_terminal_critical_q_corridor :
    ∀ᶠ n : ℕ in atTop,∀ z : OriginalRank n, terminalHostDegreeBad n z=false →
      let G := terminalSampleHost n z
      let R := √(n:ℝ)
      let D := FixedRawHostWindow.mean G
      let q := D/((n:ℝ)-1)
      1/(2*R)≤q ∧ q≤2/R := by
  filter_upwards [eventually_ge_atTop (4:ℕ),terminal_host_degree_radius_small (1/4) (by norm_num)] with n hn hκ
  intro z hz
  dsimp only
  let R := √(n:ℝ)
  let D := FixedRawHostWindow.mean (terminalSampleHost n z)
  let q := D/((n:ℝ)-1)
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hn1 : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hR0 : 0<R := Real.sqrt_pos.mpr hn0
  have hR : 2≤R := by
    have h := Real.sqrt_le_sqrt (show (4:ℝ)≤n by exact_mod_cast hn)
    have h4 : √(4:ℝ)=2 := by convert Real.sqrt_sq (show 0≤(2:ℝ) by norm_num) using 1; norm_num
    rwa [h4] at h
  have hRS : R^2=(n:ℝ) := Real.sq_sqrt hn0.le
  have hκ0 : 0≤terminalHostDegreeRadius n := by unfold terminalHostDegreeRadius; positivity
  have h0 := native_fifo_nominal_degree_room n hκ0 hκ
  obtain ⟨hD,hD',_⟩ := terminal_host_degree_gate_extract (by omega) z hz hκ
  have hDL : R/2≤D := h0.1.trans hD
  have hDU : D≤R := hD'.trans h0.2
  have h := (native_integer_reference_rate_bounds R D 0 hR ((half_pos hR0).le.trans hDL) hDU (by norm_num) (by positivity)).2.1
  rw [hRS] at h
  refine ⟨?_,h⟩
  change _≤q
  unfold q
  apply (le_div_iff₀ (sub_pos.mpr hn1)).mpr
  refine le_trans ?_ hDL
  rw [one_div_mul_eq_div]
  apply (div_le_iff₀ (show 0<2*R by positivity)).mpr
  nlinarith only [hRS]

set_option maxHeartbeats 2500000 in
theorem native_true_critical_closed_component_prefix (a : ℝ) (ha : (3/4:ℝ)≤a) (ha' : a<4/5) :
    ∃ η ξ : ℝ,∃ E : ℕ→ℝ,η=nativeCriticalEnergyTolerance a ∧ 0<η ∧ η≤1/1000 ∧ 0<ξ ∧ Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,∀ z : OriginalRank n,
      nativeFIFOHostBad n (nativeFIFOCap n ξ) z=false →
      ∀ r T : ℕ,∀ hr : r≤(univ : Finset (Fin n)).card,∀ d : Fin n,∀ dR : Fin r,
      let G := terminalSampleHost n z
      let R := √(n:ℝ)
      let D := FixedRawHostWindow.mean G
      let q := D/((n:ℝ)-1)
      R≤(r:ℝ) → (r:ℝ)≤2*R → R^a/2≤(T:ℝ) → (T:ℝ)≤R^a →
      |(r:ℝ)*q-1|≤R^(-1/3+η) →
      (euclid (fun x=>degreeReal G x-D))^2≤R^(3+η/4) →
      ∃ hq : 0<q,∃ hq' : q<1,
      let K := nativeLateStart T
      let C := initCanonical (univ : Finset (Fin n)) r hr
      let S : Finset (Fin r) := univ
      let hS : S.card=r := by rw [card_univ,Fintype.card_fin]
      let P := bitField (E:=Finset (Fin r)) q hq.le hq'.le
      let f := fun x=>(refMacroCountPath S n T x,refMacroExactMarkPath S n T dR x)
      let marks := actualLateMaskMarkSet G n r 0 0 d
      let A := mapLaw (pathLaw (orderedTrueKernel G C n) [] T)
        (chronologicalMarkedReadout marks T [])
      let Q := pushMass (criticalExactPrefixCast n T hS) (pushMass f (tiltedMass P (vetoWeight (erTriangleFree S))))
      let g := stoppedClosedGraphReadout n K T r
      EventTVBound A.mass Q (E n) ∧
      EventTVBound (pushMass g A.mass) (pushMass g Q) (E n) ∧
      probability A (fun w=>firstLateEmpty K T w.1=none)≤E n+nativeCriticalLateMissErr a n := by
  obtain ⟨η,ξ,E,hηe,hη,hηL,hξ,hE,hPre⟩ := native_true_exact_critical_prefix a ha ha'
  refine ⟨η,ξ,E,hηe,hη,hηL,hξ,hE,?_⟩
  filter_upwards [hPre,native_late_empty_miss_power_from_prefix a η ha ha' hη.le hηL,
    native_terminal_critical_q_corridor] with n hPre hEmpty hQ
  intro z hG r T hr d dR
  dsimp only
  intro hrL hrU hTL hTU hWin hEnergy
  let D := FixedRawHostWindow.mean (terminalSampleHost n z)
  let q := D/((n:ℝ)-1)
  let δ := |(r:ℝ)*q-1|
  obtain ⟨hq,hq',hTV⟩ := hPre z hG r T hr d dR hrL hrU hTL hTU hWin hEnergy
  obtain ⟨hQL,hQU⟩ := hQ z (native_fifo_host_gate_extract z hG).1
  have hrW : r≤n+2 := by
    have hh : r≤n := by simpa only [card_univ,Fintype.card_fin] using hr
    omega
  have hBad := hEmpty r T n dR q δ (E n) hq hq' hrL hrU hTL hTU hrW hQL hQU (abs_nonneg _) hWin le_rfl _ hTV
  exact ⟨hq,hq',hTV,exact_tape_tv_contracts_to_closed_graph _ _ _ hTV,hBad⟩

#print axioms native_true_critical_closed_component_prefix
end
end JSP960.CriticalQuery.FixedSample
