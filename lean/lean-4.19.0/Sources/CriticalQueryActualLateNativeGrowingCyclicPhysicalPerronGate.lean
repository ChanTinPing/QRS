module

public import CriticalQueryActualLateNativeCyclicTerminalA3
public import CriticalQueryActualLateNativeCyclicVetoNumbers0795
public import CriticalQueryActualLateNativeGrowingStoppedModeGate
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Filter Finset Real FIFO Predictable Poissonization JSP960.BookJointSurvival.Timeline
open JSP960.TerminalDegreeAdaptive JSP960.CodegreeMomentAssembly
open scoped Topology Classical
noncomputable section

set_option maxHeartbeats 3800000 in
theorem native_0795_stopped_cyclic_production_bounds_raw_roster (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,∀ (z : OriginalRank n) (r : ℕ),
    let R := √(n:ℝ)
    let a := (159/200:ℝ)
    let G := terminalSampleHost n z
    let T := nativeDensityTunedHorizon n a
    (R≤(r:ℝ) ∧ (r:ℝ)≤2*R ∧ r≤n ∧
      |(r:ℝ)*nativeActualTerminalQ n z-1|≤R^(-1/3+nativeCriticalEnergyTolerance a)) →
    nativeRMSHostBad n ε z=false → terminalHostP3Bad n 1 z=false →
    nativeActualTerminalEnergy n z≤R^(3+nativeCriticalEnergyTolerance a/4) →
    ∀ (j : ℕ) (hr : r≤(univ : Finset (Fin n)).card), j≤T →
    ∀ w : Path (IntegerAction n×OrderedArrival n (Fin n)) j,
      0<(orderedTrueTape G n j (initCanonical univ r hr)).mass w →
      firstLateEmpty (nativeLateStart T) j (mapPath Prod.fst j w)=some j →
      let F := orderedForwardCursor G n j (initCanonical univ r hr) w
      let H := F.state.unseen
      let q := (F.quota:ℝ)/H.card
      let A := fun (x y : H)=>forestAdjMatrix G x y
      R^2/2≤(H.card:ℝ) ∧ (H.card:ℝ)≤R^2 ∧ R/2≤(F.quota:ℝ) ∧ (F.quota:ℝ)≤2*R ∧
      (∀ x,degreeReal G x≤2*R) ∧
      ∃ lam : ℝ,∃ ψ : H→ℝ,R/8≤lam ∧
        (∀ x,1/2≤ψ x ∧ ψ x≤2) ∧
        (∀ x,(∑ y,A x y*ψ y)=lam*ψ x) ∧
        |q*lam-(F.quota:ℝ)*nativeActualTerminalQ n z|≤ε*R^(a-1) ∧
        R^(a-1)/128≤1-q*lam ∧ 1-q*lam≤(9/2)*R^(a-1) ∧
        ∀ x y : H,∀ l≥3,forestKernelIterate univ (forestPerronTransition A lam ψ)
          (forestPointAtom y) l x≤12288/R^2 := by
  have hs : Tendsto (fun n : ℕ=>√(n:ℝ)) atTop atTop := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).comp tendsto_natCast_atTop_atTop
  have u1 := hs.eventually (native_eventual_power_domination 2 (159/200) 1 (by norm_num))
  have u2 := hs.eventually (native_eventual_power_domination 9 (159/200-1) 0 (by norm_num))
  filter_upwards [native_stopped_mode_0795_raw_roster_gate ε hε,
    native_stopped_hole_density_raw_roster (159/200) ε (by norm_num) (by norm_num) hε,
    native_tuned_horizon_eventually (159/200) (by norm_num),u1,u2,
    terminal_host_degree_radius_small (1/4) (by norm_num),eventually_ge_atTop (1:ℕ)] with n
    hMode hRoom hT hTsmall hVsmall hRad hn
  intro z r
  dsimp only
  intro hRaw hGate hP3 hU j hr hj w hw hStop
  let R := √(n:ℝ)
  let G := terminalSampleHost n z
  let T := nativeDensityTunedHorizon n (159/200)
  let F := orderedForwardCursor G n j (initCanonical univ r hr) w
  let H := F.state.unseen
  let q := (F.quota:ℝ)/H.card
  let A := fun (x y : H)=>forestAdjMatrix G x y
  have hn' : 0<n := Nat.zero_lt_of_lt hn
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn'
  have hR : 0<R := Real.sqrt_pos.mpr hnR
  have hR2 : R^2=(n:ℝ) := Real.sq_sqrt hnR.le
  obtain ⟨hDegree,hSpectral,_⟩ := native_fifo_host_gate_extract z ((Bool.or_eq_false_iff.mp hGate).1)
  obtain ⟨_,hHlo,_,_,_⟩ := hRoom z r hRaw hDegree hSpectral hU j hr hj w hw hStop
  have hHlo' : R^2/2≤(H.card:ℝ) := by rw [hR2]; exact hHlo
  have hHhi : (H.card:ℝ)≤R^2 := by rw [hR2]; exact_mod_cast (show H.card≤n by simpa using (card_le_univ H))
  have hHpos : 0<(H.card:ℝ) := (by positivity : 0<R^2/2).trans_le hHlo'
  have hrL := hRaw.1
  have hrU := hRaw.2.1
  have hThalf : (T:ℝ)≤R/2 := by
    rw [Real.rpow_one] at hTsmall
    linarith only [hT.2,hTsmall]
  have hTr : T≤r := by exact_mod_cast (show (T:ℝ)≤r by linarith only [hrL,hThalf,hR.le])
  have hCap (x : Fin n) : (hostHits G x (univ : Finset (Fin n))).card≤n+2 := by
    have h := card_le_card (subset_univ (hostHits G x (univ : Finset (Fin n))))
    rw [card_univ,Fintype.card_fin] at h
    omega
  obtain ⟨_,_,_,hProc,hQuota⟩ :=
    native_actual_late_stop_is_closed_physical_hole G n r (nativeLateStart T) j hr
      (hj.trans hTr) ⟨0,hn'⟩ hCap w hw hStop
  change F.state.processed.card+F.quota=r at hQuota
  have hProc' : F.state.processed.card≤T := hProc.trans hj
  have hkLo : R/2≤(F.quota:ℝ) := by
    have he : (F.state.processed.card:ℝ)+(F.quota:ℝ)=r := by exact_mod_cast hQuota
    have hp : (F.state.processed.card:ℝ)≤T := by exact_mod_cast hProc'
    linarith only [he,hp,hrL,hThalf]
  have hkHi : (F.quota:ℝ)≤2*R :=
    (Nat.cast_le.mpr (show F.quota≤r by omega)).trans hrU
  have hDeg := (native_terminal_cyclic_degree_and_atom_three hn' z hDegree hRad hP3).1
  refine ⟨hHlo',hHhi,hkLo,hkHi,hDeg,?_⟩
  obtain ⟨v,lam,ψ,hv,hvU,hM,hCal,hLow,hHigh⟩ := hMode z r hRaw hGate hU j hr hj w hw hStop
  rw [Real.rpow_zero] at hVsmall
  have hHf : 1/2≤q*lam := by
    have he : q*lam=(F.quota:ℝ)*lam/(H.card:ℝ) := by unfold q; ring
    rw [he]
    linarith only [hHigh,hVsmall]
  have hql : 0<q := by unfold q; exact div_pos (by linarith only [hkLo,hR]) hHpos
  have hl : 0<lam := by
    have h := (show (0:ℝ)<1/2 by norm_num).trans_le hHf
    exact pos_of_mul_pos_right h hql.le
  have hLam : R/8≤lam := by
    have hQ : q≤4/R := by
      have ha := div_le_div_of_nonneg_right hkHi hHpos.le
      refine ha.trans ((div_le_div_of_nonneg_left (show 0≤2*R by positivity)
        (show 0<R^2/2 by positivity) hHlo').trans_eq ?_)
      field_simp
      ring
    have ht := hHf.trans (mul_le_mul_of_nonneg_right hQ hl.le)
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<8)).mpr
    have hh := (le_div_iff₀ hR).mp (ht.trans_eq (by ring : (4/R)*lam=(4*lam)/R))
    linarith only [hh]
  refine ⟨lam,ψ,hLam,hM.2.2.1,hM.2.2.2.1,?_,?_,?_,?_⟩
  · convert hCal using 2; ring
  · convert hLow using 1; ring
  · convert hHigh using 1; ring
  · intro x y l h3
    have hA (x y : H) : 0≤A x y := by unfold A forestAdjMatrix; split <;> positivity
    have h3A := (native_terminal_cyclic_degree_and_atom_three hn' z hDegree hRad hP3).2
    let P := forestPerronTransition A lam ψ
    have hRet (a b : H) (u : ℕ) :
        forestKernelIterate univ P (forestPointAtom b) (u+3) a≤4*(6*R)/lam^3 := by
      induction u generalizing a with
      | zero =>
        exact forest_hole_perron_three_cap H (forestAdjMatrix G)
          (fun a b=>by unfold forestAdjMatrix; split <;> positivity) lam hl ψ
          hM.2.2.1 (6*R) (by positivity) h3A a b
      | succ u ih =>
        have hP (x y : H) : 0≤P x y := by
          apply div_nonneg
          · exact mul_nonneg (hA _ _) (by linarith only [(hM.2.2.1 y).1])
          · exact mul_nonneg hl.le (by linarith only [(hM.2.2.1 x).1])
        have hSt (x : H) : ∑ y,P x y=1 := by
          unfold P forestPerronTransition A
          rw [←sum_div,hM.2.2.2.1 x]
          exact div_self (mul_ne_zero hl.ne' (by linarith only [(hM.2.2.1 x).1]))
        change (∑ z,P a z*forestKernelIterate univ P (forestPointAtom b) (u+3) z)≤_
        exact (sum_le_sum (fun v _=>mul_le_mul_of_nonneg_left (ih v) (hP a v))).trans_eq
          (by rw [←sum_mul,hSt,one_mul])
    change forestKernelIterate univ P (forestPointAtom y) l x≤_
    have hh : forestKernelIterate univ P (forestPointAtom y) l x≤4*(6*R)/lam^3 := by
      simpa only [Nat.sub_add_cancel h3] using hRet x y (l-3)
    refine hh.trans ?_
    refine (div_le_div_of_nonneg_left (by positivity) (show 0<(R/8)^3 by positivity)
      (pow_le_pow_left₀ (by positivity) hLam 3)).trans_eq ?_
    change 4*(6*R)/(R/8)^3=12288/R^2
    field_simp
    ring

#print axioms native_0795_stopped_cyclic_production_bounds_raw_roster
end
end JSP960.CriticalQuery.FixedSample


