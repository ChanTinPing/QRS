module

public import CriticalQueryActualLateNativeEnergyMarkov
public import CriticalQueryActualLateNativeOldTail
public import CriticalQueryActualLateNativeFixedMixing
@[expose] public section

/-! Conditional on the stated host energy, an exact TV bound on the
literal, host-labeled, ordered FIFO count transcript and its reference
lift. No stochastic bounds are assumed for the adaptive trajectories. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable JSP960.BookJointSurvival.Timeline
open scoped Topology
noncomputable section

theorem native_capped_count_parameter_congr (W C r : ℕ) (p q : ℝ) (h : p=q)
    (hp : 0<p) (hp' : p<1) (hq : 0<q) (hq' : q<1) :
    cappedIntegerReference (W:=W) p hp hp' C (literalReferenceRemaining r)=
      cappedIntegerReference (W:=W) q hq hq' C (literalReferenceRemaining r) := by subst q; rfl

set_option linter.unnecessarySeqFocus false in
set_option maxHeartbeats 3000000 in
theorem native_ordered_count_tv_power (a : ℝ) (ha : (3/4:ℝ)≤a) (ha' : a<4/5) (m : ℕ)
    (η : ℝ) (hη : 0<η) :
    ∃ γ τ : ℝ,0<γ ∧ 0<τ ∧
      ∀ᶠ n : ℕ in atTop, ∀ z : OriginalRank n,
      ∀ W : FixedRawHostWindow (terminalSampleHost n z),
      ∀ W' : ℕ, ∀ _d : Fin n,∀ hr : W.r≤(univ : Finset (Fin n)).card,
      let G := terminalSampleHost n z
      let R := √(n:ℝ)
      let D := FixedRawHostWindow.mean G
      let q := D/((n:ℝ)-1)
      ∀ hq : 0<q, ∀ hq' : q<1,
      ∀ φ : Fin n→ℝ, ∀ s : ℕ, ∀ b e A δ ℓ : ℝ,
      let U := (euclid (fun x=>degreeReal G x-D))^2
      R≤W.r → (W.r:ℝ)≤2*R → R/2≤D → D≤R →
      0<W.K → (W.K:ℝ)≤R^a → 0<W.cap → ((W.cap:ℝ)+2)≤R^γ →
      (W.B:ℝ)≤R^γ → (W.B:ℝ)+1≤R^η → (W.cap:ℝ)+1≤R^(η/4) → (W.Δ:ℝ)≤2*R →
      W.Δ≤W'+2 → W.cap≤W'+2 →
      ((W.K*W.B+W.K:ℕ):ℝ)≤D/4 → 2*(W.K*(W.cap+1))≤W.r →
      2*(W.K*W.Δ+W.K)≤n → 4*W.Δ≤n →
      (∀ x,2*(W.K*W.B+W.K+W.cap)≤(neighbors G x).card) →
      (FixedRawHostWindow.ω G W)^m*(2*(n:ℝ))≤1 →
      U≤R^(3+η/4) →
      (∑ x,(φ x-1)^2)≤16*(U/D^2) →
      (∑ y,(coeff (fun x=>codegreeOff G x y) φ-D^2/(n:ℝ))^2)≤876*(U/D^2)+12 →
      0<b → b≤R^η → 0≤e → e≤R^(-2:ℝ) → 0≤A → A≤R^η →
      (∀ x y,|finitePotential G ((W.r:ℝ)/(n:ℝ)) (codegreeResidual G φ x) s y|≤b) →
      (∀ x y,|(hostStep G ((W.r:ℝ)/(n:ℝ)))^[s] (codegreeResidual G φ x) y|≤e) →
      (∀ y,|coeff (fun x=>codegreeOff G x y) φ|≤A) →
      0≤δ → |(W.r:ℝ)*q-1|≤δ → δ≤R^(-1/3+η) →
      0≤ℓ → ℓ≤(W.K:ℝ) → ℓ≤R^η →
      (W.r:ℝ)*Real.exp ((W.r:ℝ)*q*(Real.exp 1-1)-W.cap)≤R^(-3:ℝ) →
      let T := initCanonical univ W.r hr
      let P := pathLaw (orderedLiftKernel G T W'
        (cappedIntegerReference q hq hq' W.cap (literalReferenceRemaining W.r))) [] W.K
      let S := pathLaw (orderedTrueKernel G T W') [] W.K
      EventTVBound P.mass S.mass
        (√(804*R^(a-1)+7168*(22*R^(5*a-4+16*η)+R^(-τ)))+
          (3*(((2:ℝ)^m*4)^(10*(m+1))))*R^(-τ)+
          (2*((n:ℝ)+1)*((W.K:ℝ)+1))*Real.exp (-ℓ)+3581*R^(-η/4)) := by
  obtain ⟨γ,τ,hγ,hτ,hOld⟩ := native_old_square_power_tail a ha ha' m
  have hAbs := eventual_const_rpow_absorption (c:=40) (show (0:ℝ)<η/2 by positivity)
  have hScale := eventual_const_rpow_absorption (c:=oneOrdinalScoreFactor m)
    (show (0:ℝ)<(η/4)/2 by positivity)
  refine ⟨γ,τ,hγ,hτ,?_⟩
  filter_upwards [hOld,hAbs,hScale,eventually_ge_atTop (4:ℕ)] with n hOld hAbs hScale hn
  intro z W W' d hr
  dsimp only
  intro hq hq' φ s b e A δ ℓ hrL hrU hDL hDU hK hKU hC hCγ hBγ hBη hCη hΔ
    hBW hCW hFresh hQuota hHalf hQuarter hChild hMix hU hPhi hCol hb hbη he heR hA hAη
    hPot hRem hCoeff hδ hCrit hδU hℓ hℓK hℓR hExp
  let G := terminalSampleHost n z
  let R := √(n:ℝ)
  let D := FixedRawHostWindow.mean G
  let p := D/((n:ℝ)-1)
  let M := ⌈δ/p⌉₊
  let F := R^(a+1+η)
  let L := R^(a-1+η)
  let O := R^(2-τ)
  let Eo := (3*(((2:ℝ)^m*4)^(10*(m+1))))*R^(-τ)
  let E := 804*R^(a-1)+7168*(22*R^(5*a-4+16*η)+R^(-τ))
  let U := (euclid (fun x=>degreeReal G x-D))^2
  have hn4 : (4:ℝ)≤n := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := by linarith
  have hR : 2≤R := by
    have h := Real.sqrt_le_sqrt hn4
    have hh : √(4:ℝ)=2 := by
      convert Real.sqrt_sq (show 0≤(2:ℝ) by norm_num) using 1; norm_num
    rwa [hh] at h
  have hR0 : 0<R := by linarith
  have hR1 : 1≤R := by linarith
  have hRS : R^2=(n:ℝ) := Real.sq_sqrt hn0.le
  have hRP (c : ℝ) : R^c=(n:ℝ)^(c/2) := by
    unfold R
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hn0.le]
    congr 1; ring
  have h40 : 40≤R^η := by rw [hRP]; simpa only [Real.rpow_zero,mul_one] using hAbs
  have hS : oneOrdinalScoreFactor m≤R^(η/4) := by rw [hRP]; simpa only [Real.rpow_zero,mul_one] using hScale
  have hD : 0<D := W.mean_pos
  have hRDN : (1:ℝ)/32≤(W.r:ℝ)*D/(8*(n:ℝ)) := by
    apply (le_div_iff₀ (show 0<8*(n:ℝ) by positivity)).mpr
    have h := mul_le_mul hrL hDL (by positivity : 0≤R/2) (show 0≤(W.r:ℝ) by positivity)
    nlinarith only [h,hRS,hn0]
  have hr1 : 1≤W.r := by
    have hh : (1:ℝ)≤W.r := hR1.trans hrL
    exact_mod_cast hh
  have hM := native_fifo_critical_root_budget R D δ hR hDL hδ
  dsimp only at hM
  rw [hRS] at hM
  change δ≤(M:ℝ)*p ∧ (M:ℝ)≤1+2*R*δ at hM
  have hT : (W.r:ℝ)*Real.exp ((W.r:ℝ)*(D/(R^2-1))*(Real.exp 1-1)-(W.cap:ℝ))≤R^(-3:ℝ) := by
    rw [hRS]
    exact hExp
  have hCη' : (W.cap:ℝ)+1≤R^η := hCη.trans (Real.rpow_le_rpow_of_exponent_le hR1 (by linarith))
  have hCash := native_closed_calendar_cash R D 1 b e A δ ℓ O τ a η W.r W.K W.Δ W.cap W.B M
    hR ha ha' hη.le h40 hD.le hDU hr1 hrU hK hKU hΔ hCη' hBη hb.le hbη he heR
    hA hAη hδ hδU hℓ hℓR hM.2 (by unfold O; positivity) le_rfl (by simpa only [one_mul] using hT)
  dsimp only at hCash
  rw [hRS] at hCash
  have hN : (1:ℝ)<Fintype.card (Fin n) := by rw [Fintype.card_fin]; linarith
  have hRDN' : (1:ℝ)/32≤(W.r:ℝ)*D/(8*(Fintype.card (Fin n):ℝ)) := by simpa only [Fintype.card_fin] using hRDN
  have hHalf' : 2*(W.K*W.Δ+W.K)≤Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hHalf
  have hQ' : 4*W.Δ≤Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hQuarter
  have hPot' : ∀ x y,|finitePotential G ((W.r:ℝ)/Fintype.card (Fin n)) (codegreeResidual G φ x) s y|≤b := by
    simpa only [Fintype.card_fin] using hPot
  have hRem' : ∀ x y,|(hostStep G ((W.r:ℝ)/Fintype.card (Fin n)))^[s] (codegreeResidual G φ x) y|≤e := by
    simpa only [Fintype.card_fin] using hRem
  have hMix' : (FixedRawHostWindow.ω G W)^m*(2*(Fintype.card (Fin n):ℝ))≤1 := by simpa only [Fintype.card_fin] using hMix
  have hq0 : 0<D/((Fintype.card (Fin n):ℝ)-1) := by simpa only [Fintype.card_fin] using hq
  have hq1 : D/((Fintype.card (Fin n):ℝ)-1)<1 := by simpa only [Fintype.card_fin] using hq'
  have hCrt : |(W.r:ℝ)*(D/((Fintype.card (Fin n):ℝ)-1))-1|≤δ := by simpa only [Fintype.card_fin] using hCrit
  have hMR : δ≤(M:ℝ)*(D/((Fintype.card (Fin n):ℝ)-1)) := by simpa only [Fintype.card_fin] using hM.1
  have hOldR' := hOld z W W' d hr
    (cappedIntegerReference (W:=W') (D/((Fintype.card (Fin n):ℝ)-1)) hq0 hq1 W.cap
      (literalReferenceRemaining W.r))
    hKU hCγ hBγ hΔ hHalf hChild hMix
  have hRefEq := native_capped_count_parameter_congr W' W.cap W.r (D/((Fintype.card (Fin n):ℝ)-1)) p
    (by unfold p; rw [Fintype.card_fin]) hq0 hq1 hq hq'
  have hhCash := hCash
  have hTV := terminal_late_joint_tail_to_tv G W W' d hr hBW hCW hC D (1/32) 1 b e hN hD
    (by norm_num) (by norm_num) hb he hq0 hq1 hRDN' W.mean_min hFresh hQuota hHalf' hQ'
    φ s hPot' hRem' A hCoeff M δ ℓ hδ hℓ hℓK hK hCrt hMR m hMix' hChild
    F L L O Eo E (by unfold F; positivity) (by unfold L; positivity) (by unfold L; positivity) (by unfold E; positivity)
    hOldR' (by simpa only [Fintype.card_fin] using hhCash)
  have hCol' : (∑ y,(coeff (fun x=>codegreeOff G x y) φ-D^2/R^2)^2)≤876*(U/D^2)+12 := by
    rw [hRS]
    exact hCol
  have hMark := native_closed_fifo_energy_markov R D U _ _ W.K W.cap a η m hR hDL
    (by unfold U; positivity) hU hPhi hCol' (Nat.cast_nonneg _) hKU (Nat.cast_nonneg _) hCη hη.le hS
  dsimp only at hMark
  rw [hRS] at hMark
  have hUeq : U=∑ x,(degreeReal G x-D)^2 := by unfold U euclid; rw [Real.sq_sqrt (by positivity)]
  rw [hUeq] at hMark
  dsimp only at hTV
  rw [hRefEq,Fintype.card_fin] at hTV
  intro T
  exact (hTV T).trans (add_le_add_right hMark _)

#print axioms native_ordered_count_tv_power
end
end JSP960.CriticalQuery.FixedSample
