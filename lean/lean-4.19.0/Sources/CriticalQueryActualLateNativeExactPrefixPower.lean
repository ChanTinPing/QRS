module

public import CriticalQueryActualLateNativeGoodCalendar
public import CriticalQueryActualLateNativeVetoPower
public import CriticalQueryActualLateNativeIndependentEnergy
@[expose] public section

/-! Close the exact-rank endpoint layer against literal TF ER with
quantitative size-calibrated data. Only the count-compare inequality
is abstracted here; NativeOrderedCountTV supplies that inequality
for the true signed FIFO. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable Poissonization Reference JSP960.BookJointSurvival.Timeline
open scoped Topology
noncomputable section

set_option linter.unnecessarySeqFocus false in
set_option maxHeartbeats 3000000 in
theorem native_exact_marked_prefix_tv_given_count
    (a : ℝ) (ha : (3/4:ℝ)≤a) (ha' : a<4/5) (s depth radius : ℕ)
    (hDepth0 : 2≤depth) (hDepth : s≤depth) (hRadius : 12*(s+1)≤radius) :
    ∃ σ τ ε : ℝ,ε=(4-5*a)/16 ∧ 0<σ ∧ 0<τ ∧ 0<ε ∧
      ∀ᶠ n : ℕ in atTop,∀ (Z : Type) [Fintype Z] [DecidableEq Z], ∀ z : OriginalRank n,
      ∀ W : FixedRawHostWindow (terminalSampleHost n z),
      ∀ W' : ℕ, ∀ d : Fin n, ∀ hr : W.r≤(univ : Finset (Fin n)).card,
      let G := terminalSampleHost n z
      let R := √(n:ℝ)
      let D := FixedRawHostWindow.mean G
      let q := D/((n:ℝ)-1)
      ∀ hq : 0<q, ∀ hq' : q<1, ∀ J : Finset Z,∀ dJ : Z,
      ∀ hJ : J.card=W.r,
      ∀ η δ ℓ E Ecount : ℝ,
      0≤η → 3*η≤ε → 14≤R^η → a/2+6*η≤1 → 1≤E → E≤R^(ε/16) →
      (euclid (fun x=>degreeReal G x-D))^2≤E^2*R^3 →
      R/2≤D → D≤R → 8≤D →
      (W.r:ℝ)≤2*R → 0<W.K → (W.K:ℝ)≤R^a →
      (W.Δ:ℝ)≤2*R → (W.B:ℝ)≤(n:ℝ)^σ → (W.cap:ℝ)≤(n:ℝ)^σ →
      (W.B:ℝ)≤R^η → (W.cap:ℝ)+1≤R^η → W.cap≤W'+2 → W.r≤W'+2 →
      2*(W.K*(W.cap+1))≤W.r → ((W.K*W.B+W.K:ℕ):ℝ)≤D/4 →
      2*(W.K*W.Δ+W.K)≤n →
      (∀ x,2*(W.K*W.B+W.K+W.cap)≤(neighbors G x).card) →
      FixedRawHostWindow.ω G W≤1 →
      (FixedRawHostWindow.ω G W)^s*(2*(n:ℝ))≤1/√R →
      0≤δ → |(W.r:ℝ)*q-1|≤δ → δ≤R^(-1/3+η) →
      0≤ℓ → ℓ≤(W.K:ℝ) → ℓ≤R^η →
      (W.r:ℝ)*Real.exp ((W.r:ℝ)*q*(Real.exp 1-1)-W.cap)≤R^(-3:ℝ) →
      let T := initCanonical (univ : Finset (Fin n)) W.r hr
      let P := pathLaw (orderedLiftKernel G T W'
        (cappedIntegerReference q hq hq' W.cap (literalReferenceRemaining W.r))) [] W.K
      let S := pathLaw (orderedTrueKernel G T W') [] W.K
      EventTVBound P.mass S.mass Ecount →
      let f := fun x=>(refMacroCountPath J W' W.K x,refMacroExactMarkPath J W' W.K dJ x)
      let Q := bitField (E:=Finset Z) q hq.le hq'.le
      let marks := actualLateMaskMarkSet G W' W.r 0 0 d
      let Ptrue := mapLaw S (chronologicalMarkedReadout marks W.K [])
      EventTVBound Ptrue.mass (pushMass (criticalExactPrefixCast W' W.K hJ)
        (pushMass f (tiltedMass Q (vetoWeight (erTriangleFree J)))))
        (Ecount+6*R^(-τ)+2*((W.K:ℝ)+1)*Real.exp (-ℓ)+
          6784*Real.exp 128*R^(a-1)+R^(-3:ℝ)) := by
  let ε := (4-5*a)/16
  let τ := (4-5*a)/4
  have hτ : 0<τ := by unfold τ; linarith
  have hε : 0<ε := by unfold ε; linarith
  obtain ⟨σ,hσ,hMark⟩ := native_exact_marker_budget_independent_population a (by linarith) ha' s depth radius
  have hVabs := (eventual_const_rpow_absorption (c:=6464/Real.exp (-128))
    (show (a-1)/2<0 by linarith))
  refine ⟨σ,τ,ε,rfl,hσ,hτ,hε,?_⟩
  filter_upwards [hMark,hVabs,eventually_ge_atTop (9:ℕ)] with n hMark hAbs hn
  intro Z _ _ z W W' d hr
  dsimp only
  intro hq hq' J dJ hJ η δ ℓ E Ecount hη hεη h14 hηR hE hEs hEnergy hDL hDU hD8 hrD
    hK hKU hΔ hBs hCs hBη hCη hCW hrW hQuota hFresh hHalf hChild hω hMix hδ hCrit hδU
    hℓ hℓK hℓR hExp hCnt
  let G := terminalSampleHost n z
  let R := √(n:ℝ)
  let D := FixedRawHostWindow.mean G
  let p := D/((n:ℝ)-1)
  let U := nativeLateWidth R a η
  let Jn := nativeLateRestarts R a η
  let β := ((W.cap*U:ℕ):ℝ)*W.B/D
  let α := 1/√R
  let Ecal := (2*((W.K:ℝ)+1))*Real.exp (-ℓ)
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hn9 : (9:ℝ)≤n := by exact_mod_cast hn
  have hR3 : 3≤R := by
    have h := Real.sqrt_le_sqrt hn9
    have hh : √(9:ℝ)=3 := by
      convert Real.sqrt_sq (show 0≤(3:ℝ) by norm_num) using 1; norm_num
    rwa [hh] at h
  have hR : 2≤R := by linarith
  have hR1 : 1≤R := by linarith
  have hR0 : 0<R := by linarith
  have hRS : R^2=(n:ℝ) := Real.sq_sqrt hn0.le
  have hRP (c : ℝ) : R^c=(n:ℝ)^(c/2) := by
    unfold R
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hn0.le]
    congr 1; ring
  have hAbs' : 6464*R^(a-1)≤Real.exp (-128) := by
    have hA : 6464/Real.exp (-128)*R^(a-1)≤1 := by
      rw [hRP]
      simpa only [Real.rpow_zero] using hAbs
    have hh := mul_le_mul_of_nonneg_right hA (Real.exp_nonneg (-128))
    have h := Real.exp_pos (-128)
    convert hh using 1 <;> field_simp [h.ne']
  obtain ⟨_,hp2,_,_⟩ := native_integer_reference_rate_bounds R D W.r hR W.mean_pos.le hDU (Nat.cast_nonneg _) hrD
  rw [hRS] at hp2
  have hKR : W.K≤W.r := by
    calc
      W.K≤W.K*(W.cap+1) := Nat.le_mul_of_pos_right _ (by omega)
      _≤ 2*(W.K*(W.cap+1)) := by omega
      _≤W.r := hQuota
  have hCal := native_reference_good_exploration_calendar R D a η δ ℓ W.r W.K W.cap W' hR ha ha' hη h14
    hDL hDU hrD hK hKU hCW (by omega) hCη hδ hδU hℓ hℓK hℓR
    (by simpa only [hRS] using hq) (by simpa only [hRS] using hq')
    (by simpa only [hRS] using hCrit) (by simpa only [hRS] using hExp)
  dsimp only at hCal
  obtain ⟨hU,hJn,hCalendar⟩ := hCal
  have hRefEq := native_capped_count_parameter_congr W' W.cap W.r (D/(R^2-1)) p
    (by unfold p; rw [hRS]) (by simpa only [hRS] using hq) (by simpa only [hRS] using hq') hq hq'
  rw [hRefEq] at hCalendar
  have hRoom := native_marker_rate_room R D a η W.cap W.B U hR
    ((show (2:ℝ)≤14 by norm_num).trans h14) hηR hDL hDU
    ((show (W.cap:ℝ)≤(W.cap:ℝ)+1 by linarith).trans hCη) hBη hU
  dsimp only at hRoom
  rw [hRS] at hRoom
  have hα0 : 0≤α := by unfold α; positivity
  have hα1 : α≤1 := (div_le_one (Real.sqrt_pos.mpr hR0)).mpr
    (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hR1)
  have hMix' : (FixedRawHostWindow.ω G W)^s*(2*(Fintype.card (Fin n):ℝ))≤α := by
    simpa only [Fintype.card_fin] using hMix
  have hU' : (U:ℝ)≤R^(a/2+ε) := hU.trans (Real.rpow_le_rpow_of_exponent_le hR1 (by linarith))
  have hJn' : (Jn:ℝ)≤R^(2*a-1+ε) := hJn.trans (Real.rpow_le_rpow_of_exponent_le hR1 (by linarith))
  have hMark' := hMark z W W.K U Jn E α hE hα0 le_rfl hDL hDU hΔ rfl hEnergy hBs hCs hEs hKU hU' hJn'
  have hV := native_reference_graph_veto_power R p a W.r W.K hR3 hq.le hp2 hrD (by linarith) hKU hAbs'
  dsimp only at hV
  have hVR :
      let c := (1-p^3)^J.card.choose 3
      let E := (J.card.choose 3:ℝ)*(3*(J.card:ℝ))*(p^5+p^6)
      let D := p^3*((W.K:ℝ)*(1+J.card*p))*(J.card.choose 2:ℝ)
      E+D<c := by simpa only [hJ] using hV.1
  have hTail : (W.K:ℝ)*Real.exp ((J.card:ℝ)*p*(Real.exp 1-1)-1*W.cap)≤R^(-3:ℝ) := by
    rw [hJ,one_mul]
    apply le_trans ?_ hExp
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hKR) (Real.exp_nonneg _)
  have hqEq : p=D/((Fintype.card (Fin n):ℝ)-1) := by unfold p; rw [Fintype.card_fin]
  have ht := actual_critical_exact_prefix_vs_TF G W W' d hr W.K U Jn s depth radius le_rfl hDepth0 hDepth hRadius
    (by simpa only [Fintype.card_fin] using hHalf) hChild hD8 hFresh p hq hq' hqEq hRoom.1
    α β hα0 hRoom.2.1 hRoom.2.2 le_rfl hω hMix' (hMix'.trans hα1)
    Ecount Ecal hCnt hCalendar J dJ hJ (by simpa only [hJ] using hrW)
    (by simpa only [hJ] using hKR) 1 (by norm_num) hVR
  have hVle : exactGraphVetoBudget J.card W.K p≤6784*Real.exp 128*R^(a-1) := by
    simpa only [hJ] using hV.2
  dsimp only at ht
  intro EV
  refine (ht EV).trans ?_
  have hm : canonicalFullMarkerBudget G W W.K U Jn s depth radius p α β≤6*R^(-τ) := hMark'
  change Ecount + canonicalFullMarkerBudget G W W.K U Jn s depth radius p α β + Ecal +
    (exactGraphVetoBudget J.card W.K p + (W.K:ℝ)*Real.exp ((J.card:ℝ)*p*(Real.exp 1-1)-1*W.cap))
    ≤Ecount+6*R^(-τ)+Ecal+6784*Real.exp 128*R^(a-1)+R^(-3:ℝ)
  linarith only [hm,hTail,hVle]

#print axioms native_exact_marked_prefix_tv_given_count
end
end JSP960.CriticalQuery.FixedSample
