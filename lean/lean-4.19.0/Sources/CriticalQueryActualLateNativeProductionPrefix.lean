module

public import CriticalQueryActualLateNativeExactPrefixPower
public import CriticalQueryActualLateNativeLogScale
@[expose] public section

/-! Real-window production wrapper: all auxiliary algorithmic scales
are selected inside the theorem. The sharp degree population energy
and the calibrated query-size window remain explicit inputs. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable Poissonization Reference JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival.Timeline
open scoped Topology
noncomputable section

def nativeCriticalEnergyTolerance (a : ℝ) : ℝ := min (1/1000) ((4-5*a)/128)

theorem native_critical_energy_gate_at_three_quarters (n : ℕ) :
    (√(n:ℝ))^(3+nativeCriticalEnergyTolerance (3/4)/4)=(n:ℝ)^((3/2:ℝ)+1/8000) := by
  rw [native_sqrt_power_to_population]
  norm_num [nativeCriticalEnergyTolerance]

def nativeCriticalPrefixErr (a η τ₀ τ : ℝ) (m n : ℕ) : ℝ :=
  let R := √(n:ℝ)
  √(804*R^(a-1)+7168*(22*R^(5*a-4+16*η)+R^(-τ₀)))+
    (3*(((2:ℝ)^m*4)^(10*(m+1))))*R^(-τ₀)+32*(n:ℝ)^(-6:ℝ)+3581*R^(-η/4)+
      6*R^(-τ)+6784*Real.exp 128*R^(a-1)+R^(-3:ℝ)

theorem native_sqrt_negative_power_tendsto (c : ℝ) (hc : c<0) :
    Tendsto (fun n : ℕ=> (√(n:ℝ))^c) atTop (𝓝 0) := by
  simp_rw [native_sqrt_power_to_population,show c/2= -(-c/2) by ring]
  exact (tendsto_rpow_neg_atTop (show 0< -c/2 by linarith)).comp tendsto_natCast_atTop_atTop

theorem native_critical_prefix_error_tendsto (a η τ₀ τ : ℝ) (m : ℕ)
    (_ha : a<1) (hη : 0<η) (hGap : 5*a-4+16*η<0) (hτ₀ : 0<τ₀) (hτ : 0<τ) :
    Tendsto (nativeCriticalPrefixErr a η τ₀ τ m) atTop (𝓝 0) := by
  have hA := (native_sqrt_negative_power_tendsto (a-1) (by linarith)).const_mul (804:ℝ)
  have hB := (native_sqrt_negative_power_tendsto (5*a-4+16*η) hGap).const_mul (22:ℝ)
  have hC := native_sqrt_negative_power_tendsto (-τ₀) (by linarith)
  have hD := (native_sqrt_negative_power_tendsto (-η/4) (by linarith)).const_mul (3581:ℝ)
  have hE := (native_sqrt_negative_power_tendsto (-τ) (by linarith)).const_mul (6:ℝ)
  have hF := (native_sqrt_negative_power_tendsto (a-1) (by linarith)).const_mul (6784*Real.exp 128)
  have hG := native_sqrt_negative_power_tendsto (-3) (by norm_num)
  have hH := ((tendsto_rpow_neg_atTop (show (0:ℝ)<6 by norm_num)).comp tendsto_natCast_atTop_atTop).const_mul (32:ℝ)
  have hI := hC.const_mul (3*(((2:ℝ)^m*4)^(10*(m+1))))
  have hh := (hA.add ((hB.add hC).const_mul (7168:ℝ))).sqrt
  simpa only [nativeCriticalPrefixErr,Pi.add_apply,Function.comp_def,mul_zero,add_zero,Real.sqrt_zero] using
    ((((((hh.add hI).add hH).add hD).add hE).add hF).add hG)

set_option linter.unnecessarySeqFocus false in
set_option maxHeartbeats 4200000 in
theorem native_true_exact_critical_prefix
    (a : ℝ) (ha : (3/4:ℝ)≤a) (ha' : a<4/5) :
    ∃ η ξ : ℝ, ∃ E : ℕ→ℝ,η=nativeCriticalEnergyTolerance a ∧ 0<η ∧ η≤1/1000 ∧ 0<ξ ∧
      Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ z : OriginalRank n,
      nativeFIFOHostBad n (nativeFIFOCap n ξ) z=false →
      ∀ r K : ℕ,∀ hr : r≤(univ : Finset (Fin n)).card,∀ d : Fin n,∀ dR : Fin r,
      let G := terminalSampleHost n z
      let R := √(n:ℝ)
      let D := FixedRawHostWindow.mean G
      let q := D/((n:ℝ)-1)
      R≤(r:ℝ) → (r:ℝ)≤2*R → R^a/2≤(K:ℝ) → (K:ℝ)≤R^a →
      |(r:ℝ)*q-1|≤R^(-1/3+η) →
      (euclid (fun x=>degreeReal G x-D))^2≤R^(3+η/4) →
      ∃ hq : 0<q,∃ hq' : q<1,
      let T := initCanonical (univ : Finset (Fin n)) r hr
      let S : Finset (Fin r) := univ
      let hS : S.card=r := by rw [Finset.card_univ,Fintype.card_fin]
      let P := bitField (E:=Finset (Fin r)) q hq.le hq'.le
      let f := fun x=>(refMacroCountPath S n K x,refMacroExactMarkPath S n K dR x)
      let marks := actualLateMaskMarkSet G n r 0 0 d
      EventTVBound (mapLaw (pathLaw (orderedTrueKernel G T n) [] K)
        (chronologicalMarkedReadout marks K [])).mass
        (pushMass (criticalExactPrefixCast n K hS) (pushMass f (tiltedMass P (vetoWeight (erTriangleFree S)))))
        (E n) := by
  obtain ⟨m,hWalk⟩ := native_fifo_fixed_walk_mixing 1
  obtain ⟨s,hSigned⟩ := native_signed_fifo_data_eventually 2 (by norm_num)
  let dep := m+2
  let rad := 12*(m+1)
  obtain ⟨σ,τ,ε,hεe,hσ,hτ,hε,hMarked⟩ := native_exact_marked_prefix_tv_given_count a ha ha' m dep rad
    (by unfold dep; omega) (by unfold dep; omega) le_rfl
  let η := nativeCriticalEnergyTolerance a
  have hη : 0<η := lt_min (by norm_num) (by linarith)
  have hηL : η≤1/1000 := min_le_left _ _
  have hηg : η≤(4-5*a)/128 := min_le_right _ _
  have hηε : η≤ε/8 := by rw [hεe]; linarith
  have hGap : 5*a-4+16*η<0 := by linarith
  obtain ⟨γ,τ₀,hγ,hτ₀,hCount⟩ := native_ordered_count_tv_power a ha ha' m η hη
  let ξ := min (γ/8) (min (η/16) (σ/4))
  have hξ : 0<ξ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hξγ : ξ≤γ/8 := min_le_left _ _
  have hξη : ξ≤η/16 := (min_le_right _ _).trans (min_le_left _ _)
  have hξσ : ξ≤σ/4 := (min_le_right _ _).trans (min_le_right _ _)
  have hξcap : ξ≤1/100 := by linarith
  have hSize := native_fifo_size_corridor ξ hξ.le hξcap
  have hScales := native_fifo_signed_tests_in_small_power η hη s
  have hLog := native_critical_log_debts a η (by linarith) (by linarith) hη
  have hCap := native_critical_small_roster_and_cap ξ hξ
  have hMix := native_fifo_window_mix_decay
  have h14 := eventual_const_rpow_absorption (c:=14) (show 0<η/2 by positivity)
  refine ⟨η,ξ,nativeCriticalPrefixErr a η τ₀ τ m,rfl,hη,hηL,hξ,
    native_critical_prefix_error_tendsto a η τ₀ τ m (by linarith) hη hGap hτ₀ hτ,?_⟩
  filter_upwards [hWalk,hSigned,hMarked,hCount,hSize,hScales,hLog,hCap,hMix,h14,eventually_ge_atTop (4:ℕ)] with
    n hWalk hSigned hMarked hCount hSize hScales hLog hCap hMix h14 hn
  intro z hGood r K hr d dR
  dsimp only
  intro hrL hrU hKL hKU hδ hEnergy
  let R := √(n:ℝ)
  let G := terminalSampleHost n z
  let D := FixedRawHostWindow.mean G
  let q := D/((n:ℝ)-1)
  let δ := |(r:ℝ)*q-1|
  let ℓ := 8*Real.log (n:ℝ)
  let C := nativeLateChildCap n 2
  let B := nativeFIFOCap n ξ
  let X := R^(η/8)
  have hn4 : (4:ℝ)≤n := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := by linarith
  have hn1 : (1:ℝ)≤n := by linarith
  have hR0 : 0<R := Real.sqrt_pos.mpr hn0
  have hR : 2≤R := by
    have h := Real.sqrt_le_sqrt hn4
    have h4 : √(4:ℝ)=2 := by convert Real.sqrt_sq (show 0≤(2:ℝ) by norm_num) using 1; norm_num
    rwa [h4] at h
  have hR1 : 1≤R := by linarith
  have hRS : R^2=(n:ℝ) := Real.sq_sqrt hn0.le
  have hRpow (u : ℝ) : R^u=(n:ℝ)^(u/2) := native_sqrt_power_to_population n u
  have hKa : (K:ℝ)≤(n:ℝ)^(2/5:ℝ) := hKU.trans (by
    rw [hRpow]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
  have hK : 0<K := by
    have hk : (0:ℝ)<K := (half_pos (Real.rpow_pos_of_pos hR0 a)).trans_le hKL
    exact_mod_cast hk
  have hC : 0<C := hCap.1
  have hCabs : (C:ℝ)+2≤(n:ℝ)^(2*ξ) := hCap.2.2.1
  have hBabs : (B:ℝ)+2≤(n:ℝ)^(2*ξ) := hCap.2.1
  have hRC : (C:ℝ)+2≤R^(4*ξ) := by rw [hRpow,show 4*ξ/2=2*ξ by ring]; exact hCabs
  have hRB : (B:ℝ)+2≤R^(4*ξ) := by rw [hRpow,show 4*ξ/2=2*ξ by ring]; exact hBabs
  have hCa : (C:ℝ)≤(n:ℝ)^(1/100:ℝ) := (show (C:ℝ)≤(C:ℝ)+2 by linarith).trans
    (hCabs.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)))
  have hbr : (1:ℝ)≤r := hR1.trans hrL
  obtain ⟨W,Wr,WC,WK,hΔ,WB,WS,hQuota,hHalf,hQuarter,hChild,hDL,hDU,hD8,hFresh,⟨hq,hq'⟩,hpD⟩ :=
    hSize z hGood r C K hrL hrU hKa hCa
  have hQ2 : q≤2/R := by
    have h := (native_integer_reference_rate_bounds R D r hR W.mean_pos.le hDU (Nat.cast_nonneg _) hrU).2.1
    rw [hRS] at h
    exact h
  have hRq : (r:ℝ)*q≤4 := by
    have h := mul_le_mul hrU hQ2 hq.le (show (0:ℝ)≤2*R by positivity)
    exact h.trans_eq (by field_simp [hR0.ne'] <;> ring)
  have hExp : (r:ℝ)*Real.exp ((r:ℝ)*q*(Real.exp 1-1)-(C:ℝ))≤R^(-3:ℝ) :=
    hCap.2.2.2 r q hbr hrU hq.le hRq
  have hDG := (native_fifo_host_gate_extract z hGood).1
  have hSig : Nonempty (NativeSignedFIFOData z W s 2) := hSigned z hDG W WS
    (by rwa [Wr])
  obtain ⟨F⟩ := hSig
  have hThin : (W.B:ℝ)≤R^(η/2) := by
    rw [WB]
    exact (show (B:ℝ)≤(B:ℝ)+2 by linarith).trans
      (hRB.trans (Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)))
  have hThin' : (W.B:ℝ)≤R := hThin.trans ((Real.rpow_le_rpow_of_exponent_le hR1 (by linarith : η/2≤1)).trans_eq (Real.rpow_one R))
  obtain ⟨b,e,A,hb,hbη,he,heR,hA,hAη,hPot,hRem,hCoeff⟩ := hScales z W F hThin hThin'
  have hWalk' := hWalk z hDG W WS
  have hMix' : (FixedRawHostWindow.ω G W)^m*(2*(n:ℝ))≤1/√R := by
    apply hWalk'.trans
    change (n:ℝ)^(-1:ℝ)≤1/√R
    have hnR : R^(-2:ℝ)=(n:ℝ)^(-1:ℝ) := by rw [hRpow]; norm_num
    rw [←hnR,Real.sqrt_eq_rpow,Real.rpow_neg hR0.le,Real.rpow_two,one_div]
    exact inv_anti₀ (Real.rpow_pos_of_pos hR0 _) ((Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num : (1/2:ℝ)≤2)).trans_eq (Real.rpow_two R))
  have hMix1 : (FixedRawHostWindow.ω G W)^m*(2*(n:ℝ))≤1 :=
    hMix'.trans ((div_le_one (Real.sqrt_pos.mpr hR0)).mpr
      (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hR1))
  have hω : FixedRawHostWindow.ω G W≤1 := (hMix z hDG W WS).trans
    (Real.rpow_le_one_of_one_le_of_nonpos hn1 (neg_nonpos.mpr nativeFIFOMixExponent_pos.le))
  have hCγ : (W.cap:ℝ)+2≤R^γ := by
    rw [WC]
    exact hRC.trans
      (Real.rpow_le_rpow_of_exponent_le hR1 (by linarith))
  have hBγ : (W.B:ℝ)≤R^γ := by
    rw [WB]
    exact (show (B:ℝ)≤(B:ℝ)+2 by linarith).trans
      (hRB.trans (Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)))
  have hBη : (W.B:ℝ)+1≤R^η := by
    rw [WB]
    exact (show (B:ℝ)+1≤(B:ℝ)+2 by linarith).trans
      (hRB.trans (Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)))
  have hCη : (W.cap:ℝ)+1≤R^(η/4) := by
    rw [WC]
    exact (show (C:ℝ)+1≤(C:ℝ)+2 by linarith).trans
      (hRC.trans (Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)))
  have hBσ : (W.B:ℝ)≤(n:ℝ)^σ := by
    rw [WB]
    exact (show (B:ℝ)≤(B:ℝ)+2 by linarith).trans
      (hBabs.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)))
  have hCσ : (W.cap:ℝ)≤(n:ℝ)^σ := by
    rw [WC]
    exact (show (C:ℝ)≤(C:ℝ)+2 by linarith).trans
      (hCabs.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)))
  have hBW : W.Δ≤n+2 := by omega
  have hCW : W.cap≤n+2 := by
    rw [WC]
    have h := Nat.mul_le_mul_right (C+1) (show 1≤K by omega)
    have hRr : r≤n := by simpa only [Finset.card_univ,Fintype.card_fin] using hr
    simp only [one_mul] at h
    omega
  have hrW : W.r≤n+2 := by
    rw [Wr]
    have h : r≤n := by simpa only [Finset.card_univ,Fintype.card_fin] using hr
    omega
  have hr' : W.r≤(univ : Finset (Fin n)).card := by rwa [Wr]
  have hX : 1≤X := Real.one_le_rpow hR1 (by positivity)
  have hXε : X≤R^(ε/16) := by
    unfold X
    exact Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
  have hEnergy' : (euclid (fun x=>degreeReal G x-D))^2≤X^2*R^3 := by
    refine hEnergy.trans_eq ?_
    unfold X
    rw [←Real.rpow_mul_natCast hR0.le,←Real.rpow_natCast R 3,←Real.rpow_add hR0]
    congr 1
    norm_num
    ring
  have hL : ℓ≤(K:ℝ) := hLog.2.2.1.trans hKL
  have h14' : 14≤R^η := by rw [hRpow]; simpa only [Real.rpow_zero,mul_one] using h14
  have hδ0 : 0≤δ := abs_nonneg _
  have hCnt := hCount z W n d hr' hq hq' F.φ s b e A δ ℓ
    (by rwa [Wr]) (by rwa [Wr]) hDL hDU (by rwa [WK]) (by rwa [WK]) (by rwa [WC])
    hCγ hBγ hBη hCη hΔ hBW hCW (by rwa [WK]) (by rwa [Wr,WK,WC]) (by rwa [WK]) hQuarter
    (by rwa [WK,WC]) hMix1 hEnergy F.perronDebt.1 F.shapeDebt hb hbη he heR hA hAη
    hPot hRem hCoeff hδ0 (by rw [Wr]) hδ hLog.1
    (by rwa [WK]) hLog.2.1 (by rwa [Wr,WC])
  let Ecount := √(804*R^(a-1)+7168*(22*R^(5*a-4+16*η)+R^(-τ₀)))+
    (3*(((2:ℝ)^m*4)^(10*(m+1))))*R^(-τ₀)+
      (2*((n:ℝ)+1)*((W.K:ℝ)+1))*Real.exp (-ℓ)+3581*R^(-η/4)
  let S : Finset (Fin r) := univ
  have hS : S.card=W.r := by rw [Wr]; simp [S]
  have hTv := hMarked (Fin r) z W n d hr' hq hq' S dR hS η δ ℓ X Ecount
    hη.le (by linarith) h14' (by linarith) hX hXε hEnergy' hDL hDU hD8
    (by rwa [Wr]) (by rwa [WK]) (by rwa [WK]) hΔ hBσ hCσ
    ((show (W.B:ℝ)≤(W.B:ℝ)+1 by linarith).trans hBη)
    (hCη.trans (Real.rpow_le_rpow_of_exponent_le hR1 (by linarith))) hCW hrW
    (by rwa [Wr,WK,WC]) (by rwa [WK]) (by rwa [WK]) (by rwa [WK,WC]) hω hMix'
    hδ0 (by rw [Wr]) hδ hLog.1 (by rwa [WK]) hLog.2.1 (by rwa [Wr,WC]) hCnt
  dsimp only at hTv
  refine ⟨hq,hq',?_⟩
  dsimp only
  have hN1 := hLog.2.2.2 K hKU
  have hN2 : 2*((K:ℝ)+1)*Real.exp (-ℓ)≤16*(n:ℝ)^(-6:ℝ) := by
    have j := mul_le_mul_of_nonneg_right (show (1:ℝ)≤(n:ℝ)+1 by linarith) (show 0≤2*((K:ℝ)+1)*Real.exp (-ℓ) by positivity)
    exact (show 2*((K:ℝ)+1)*Real.exp (-ℓ)≤2*((n:ℝ)+1)*((K:ℝ)+1)*Real.exp (-ℓ) by nlinarith only [j]).trans hN1
  have hEBound :
      Ecount+6*R^(-τ)+2*((W.K:ℝ)+1)*Real.exp (-ℓ)+6784*Real.exp 128*R^(a-1)+R^(-3:ℝ)
        ≤nativeCriticalPrefixErr a η τ₀ τ m n := by
    unfold Ecount nativeCriticalPrefixErr
    rw [WK]
    linarith only [hN1,hN2]
  have final := fun T=>(hTv T).trans hEBound
  subst r
  subst K
  exact final

#print axioms native_true_exact_critical_prefix
end
end JSP960.CriticalQuery.FixedSample
