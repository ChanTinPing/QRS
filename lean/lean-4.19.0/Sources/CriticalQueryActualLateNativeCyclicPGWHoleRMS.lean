module

public import CriticalQueryActualLateNativeCyclicPhysicalPerronGate
public import CriticalQueryActualLateNativeCyclicHoleReadout
public import CriticalQueryTrueHostRWEndpoint
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Filter Finset Predictable FIFO Reference Poissonization
open JSP960.RemovalProcess JSP960.BookPrivateCavity.SameM
open scoped Classical Topology
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem native_cyclic_hole_degree_comap (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (x : ↥H) :
    degreeReal (G.comap (Subtype.val : ↥H→V)) x =
      forestHostDegree H (forestAdjMatrix G) x.val := by
  rw [←degreeReal_eq_forest_univ_degree]
  unfold forestHostDegree
  change (∑ y : ↥H,forestAdjMatrix G x.val y.val)=∑ y ∈ H,forestAdjMatrix G x.val y
  exact sum_attach H (fun y=>forestAdjMatrix G x.val y)

omit [Fintype V] [DecidableEq V] in
theorem native_cyclic_hole_relative_degree_field (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) (D : ℝ) (hD : 0<D) (v : ℝ)
    (h : (∑ x∈H,(forestHostDegree H (forestAdjMatrix G) x-D)^2)≤(H.card:ℝ)*D^2*v) :
    (∑ x : ↥H,(degreeReal (G.comap (Subtype.val : ↥H→V)) x/D-1)^2)≤(H.card:ℝ)*v := by
  simp_rw [native_cyclic_hole_degree_comap]
  have hEqAttach : (∑ x : ↥H,(forestHostDegree H (forestAdjMatrix G) x.val/D-1)^2)=
        ∑ x∈H,(forestHostDegree H (forestAdjMatrix G) x/D-1)^2 :=
    sum_attach H (fun x=>(forestHostDegree H (forestAdjMatrix G) x/D-1)^2)
  rw [hEqAttach]
  have hEq (x : V) : (forestHostDegree H (forestAdjMatrix G) x/D-1)^2=
      (forestHostDegree H (forestAdjMatrix G) x-D)^2/D^2 := by
    field_simp
  simp_rw [hEq,←sum_div]
  apply (div_le_iff₀ (by positivity : 0<D^2)).mpr
  exact h.trans_eq (by ring)

set_option maxHeartbeats 5400000 in
theorem native_0795_actual_cyclic_pgw_hole_rows (t η : ℝ) (hη : 0<η) :
    ∀ᶠ n : ℕ in atTop,∀ z : OriginalRank n,
    let R := √(n:ℝ)
    let a := (159/200:ℝ)
    let G := terminalSampleHost n z
    let r := nativeDensityTunedSize n z t
    let T := nativeDensityTunedHorizon n a
    nativeRMSHostBad n η z=false → terminalHostP3Bad n 1 z=false →
    nativeActualTerminalEnergy n z≤R^(3+nativeCriticalEnergyTolerance a/4) →
    ∀ (j : ℕ) (hr : r≤(univ : Finset (Fin n)).card), j≤T →
    ∀ w : Path (IntegerAction n×OrderedArrival n (Fin n)) j,
      0<(orderedTrueTape G n j (initCanonical univ r hr)).mass w →
      firstLateEmpty (nativeLateStart T) j (mapPath Prod.fst j w)=some j →
      let F := orderedForwardCursor G n j (initCanonical univ r hr) w
      let H := F.state.unseen
      let G₀ := G.comap (Subtype.val : ↥H→Fin n)
      let D := forestActualMeanDegree H G
      let μ := (F.quota:ℝ)*nativeActualTerminalQ n z
      0<D ∧ D≤2*R ∧ 1/64≤μ ∧ μ<1 ∧
      |((F.quota:ℝ)/H.card)*D-μ|≤η*R^(-41/200:ℝ) ∧
      (∀ x : ↥H,R/8≤degreeReal G₀ x∧degreeReal G₀ x≤2*R) ∧
      (∑ x : ↥H,(degreeReal G₀ x/D-1)^2)≤(H.card:ℝ)*η*R^(-41/100:ℝ) := by
  have hSmall := (native_sqrt_negative_power_tendsto (-41/200) (by norm_num)).eventually
    (eventually_le_nhds (show (0:ℝ)<1/4 by norm_num))
  filter_upwards [native_0795_stopped_cyclic_production_bounds t η hη,
    native_tuned_stopped_hole_density (159/200) t η (by norm_num) (by norm_num) hη,
    native_tuned_stopped_hole_variance_0795_gate t η hη,
    native_physical_closed_hole_rows (159/200) (1/2) (by norm_num) (by norm_num) (by norm_num),
    native_tuned_horizon_eventually (159/200) (by norm_num),
    native_density_tuned_window_eventually t (1/1000) (by norm_num),hSmall,
    eventually_ge_atTop (1:ℕ)] with n hCyc hDen hVar hRows hT hTune hSmall hn
  intro z R a G r T hGate hP3 hU j hr hj w hw hStop
  dsimp only
  let F := orderedForwardCursor G n j (initCanonical univ r hr) w
  let H := F.state.unseen
  let G₀ := G.comap (Subtype.val : ↥H→Fin n)
  let D := forestActualMeanDegree H G
  let μ := (F.quota:ℝ)*nativeActualTerminalQ n z
  obtain ⟨hHlo,_,hQuo,_,hDG,_⟩ := hCyc z hGate hP3 hU j hr hj w hw hStop
  have hG := (Bool.or_eq_false_iff.mp hGate).1
  obtain ⟨hDeg,hSpec,_⟩ := native_fifo_host_gate_extract z hG
  obtain ⟨hHole,_,hLow,hHigh,hDiff⟩ := hDen z hDeg hSpec hU j hr hj w hw hStop
  obtain ⟨v,hv,hvU,hvSq⟩ := hVar z hGate hU j hr hj w hw hStop
  have hn' : 0<n := by omega
  have hR0 : 0<R := Real.sqrt_pos.mpr (by exact_mod_cast hn')
  have hR1 : 1≤R := by
    unfold R
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1:ℝ)≤n by exact_mod_cast hn)
  have hjT : T≤r := by
    have h'T : (T:ℝ)≤R^(159/200:ℝ) := hT.2
    have hTR : (T:ℝ)≤R := h'T.trans ((Real.rpow_le_rpow_of_exponent_le hR1
      (show (159/200:ℝ)≤1 by norm_num)).trans_eq (Real.rpow_one R))
    have hRbound : R≤(r:ℝ) := (hTune z hDeg).1
    exact Nat.cast_le.mp (hTR.trans hRbound)
  have hCap (x : Fin n) : (hostHits G x (univ : Finset (Fin n))).card≤n+2 := by
    have Hx := card_le_card (subset_univ (hostHits G x (univ : Finset (Fin n))))
    rw [card_univ,Fintype.card_fin] at Hx
    omega
  obtain ⟨_,_,_,hProc,_⟩ := native_actual_late_stop_is_closed_physical_hole G n r (nativeLateStart T) j
    hr (hj.trans hjT) ⟨0,hn'⟩ hCap w hw hStop
  have hProcU : ((F.state.processed.card:ℕ):ℝ)≤R^a := by
    exact (Nat.cast_le.mpr (hProc.trans hj)).trans hT.2
  have hGate' := native_fifo_host_gate_exponent_mono hn z
    (by norm_num : (1/4000:ℝ)≤(1-(159/200:ℝ))/4) hG
  obtain ⟨_,hDL,hRow⟩ := hRows z F.state.processed hGate' hProcU
  change H=residualClosedHole G univ F.state.processed at hHole
  rw [←hHole] at hDL hRow
  have hD : 0<D := (show 0<R/4 by positivity).trans_le hDL
  have hDG₀ (x : ↥H) : degreeReal G₀ x≤2*R :=
    (Nat.cast_le.mpr ((native_cyclic_induced_degrees_codegrees_mono G H).1 x)).trans (hDG x.val)
  have hDU : D≤2*R := by
    have hH0 : 0<(H.card:ℝ) := (show 0<R^2/2 by positivity).trans_le hHlo
    apply (mul_le_mul_iff_right₀ hH0).mp
    rw [←forest_actual_mean_degree_eq H G hH0]
    calc
      _ ≤ ∑ x∈H,2*R := sum_le_sum fun x hx=>by
        rw [←native_cyclic_hole_degree_comap G H ⟨x,hx⟩]
        exact hDG₀ ⟨x,hx⟩
      _ = _ := by simp [mul_comm]
  have hF : (∑ x : ↥H,(degreeReal G₀ x/D-1)^2)≤(H.card:ℝ)*η*R^(-41/100:ℝ) := by
    refine (native_cyclic_hole_relative_degree_field G H D hD v hvSq).trans ?_
    have hh := mul_le_mul_of_nonneg_left hvU (show (0:ℝ)≤H.card by positivity)
    convert hh using 1
    norm_num [a]
    ring
  have ha : a-1=(-41/200:ℝ) := by norm_num [a]
  change 1-μ≤3*R^(a-1) at hHigh
  change R^(a-1)/64≤1-μ at hLow
  change R^(-41/200:ℝ)≤1/4 at hSmall
  rw [ha] at hHigh
  have hμ : 1/64≤μ := by linarith only [hHigh,hSmall]
  have hμ' : μ<1 := by linarith only [hLow,show 0<R^(a-1)/64 by positivity]
  have hDen : |((F.quota:ℝ)/H.card)*D-μ|≤η*R^(-41/200:ℝ) := by
    change |(F.quota:ℝ)*D/(H.card:ℝ)-μ|≤η*R^(a-1) at hDiff
    rw [ha,mul_div_right_comm] at hDiff
    exact hDiff
  refine ⟨hD,hDU,hμ,hμ',hDen,fun x=>⟨?_,hDG₀ x⟩,hF⟩
  rw [native_cyclic_hole_degree_comap]
  have hh := (hRow x.val x.property).1
  linarith only [hDL,hh]

#print axioms native_cyclic_hole_relative_degree_field
#print axioms native_0795_actual_cyclic_pgw_hole_rows
end
end JSP960.CriticalQuery.FixedSample

