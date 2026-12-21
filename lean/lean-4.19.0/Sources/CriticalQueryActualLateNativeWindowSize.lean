module

public import CriticalQueryActualLateNativeJointGate
@[expose] public section

/-! Deterministic width, quota and fresh-row room following from the
literal high-probability rank event. Scale r between sqrt n and
2 sqrt n; this does not itself assert a critical density. -/
namespace JSP960.CriticalQuery.FixedSample
open Filter Finset JSP960.TerminalDegreeAdaptive JSP960.BookJointSurvival.Timeline
open scoped Topology
noncomputable section

theorem native_fifo_nominal_degree_room (n : ℕ) {κ : ℝ} (_hκ : 0≤κ) (hκ' : κ≤1/4) :
    Real.sqrt (n:ℝ)/2≤(1-κ)*nativeDegreeScale n ∧
    (1+κ)*nativeDegreeScale n≤Real.sqrt (n:ℝ) := by
  let u := Real.sqrt (n:ℝ)
  let v := nativeDegreeScale n
  have hU : 0≤u := Real.sqrt_nonneg _
  have hV : 0≤v := Real.sqrt_nonneg _
  have hs : u^2=(n:ℝ) := Real.sq_sqrt (by positivity)
  have ht : v^2=(n:ℝ)/2 := Real.sq_sqrt (by positivity)
  have h1 : u/2≤(3/4:ℝ)*v := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [div_pow,mul_pow,hs,ht]
    nlinarith only [Nat.cast_nonneg (α:=ℝ) n]
  have h2 : (5/4:ℝ)*v≤u := by
    apply (sq_le_sq₀ (by positivity) hU).mp
    rw [mul_pow,hs,ht]
    nlinarith only [Nat.cast_nonneg (α:=ℝ) n]
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right (by linarith) hV),
    (mul_le_mul_of_nonneg_right (by linarith) hV).trans h2⟩

theorem native_fifo_size_corridor (C : ℝ) (hC0 : 0≤C) (hC1 : C≤1/100) :
    ∀ᶠ n : ℕ in atTop, ∀ z : OriginalRank n,
      nativeFIFOHostBad n (nativeFIFOCap n C) z=false →
      ∀ r cap K : ℕ, √(n:ℝ)≤(r:ℝ) → (r:ℝ)≤2*√(n:ℝ) →
        (K:ℝ)≤(n:ℝ)^(2/5:ℝ) → (cap:ℝ)≤(n:ℝ)^(1/100:ℝ) →
        ∃ W : FixedRawHostWindow (terminalSampleHost n z),
          W.r=r ∧ W.cap=cap ∧ W.K=K ∧ (W.Δ:ℝ)≤2*√(n:ℝ) ∧
          W.B=nativeFIFOCap n C ∧ W.spectral=nativeFIFOSpectralScale n ∧
          2*(K*(cap+1))≤r ∧
          2*(K*W.Δ+K)≤n ∧ 4*W.Δ≤n ∧
          (∀ x,2*(K*W.B+K+cap)≤(neighbors (terminalSampleHost n z) x).card) ∧
          let D := FixedRawHostWindow.mean (terminalSampleHost n z)
          √(n:ℝ)/2≤D ∧ D≤√(n:ℝ) ∧ 8≤D ∧ (↑(K*W.B+K):ℝ)≤D/4 ∧
          (0<D/((n:ℝ)-1) ∧ D/((n:ℝ)-1)<1) ∧ ((r:ℝ)/(n:ℝ))*D≤2 := by
  have hA := eventual_const_rpow_absorption (c:=32) (show (41/100:ℝ)<1/2 by norm_num)
  have hB := eventual_const_rpow_absorption (c:=32) (show (9/10:ℝ)<1 by norm_num)
  have hD8 := eventual_const_rpow_absorption (c:=16) (show (0:ℝ)<1/2 by norm_num)
  filter_upwards [eventually_ge_atTop (9:ℕ),hA,hB,hD8,
    terminal_host_degree_radius_small (1/4) (by norm_num)] with n hn hA hB hD8 hκ'
  intro z hG r cap K hR0 hR hK hCap
  let N := (n:ℝ)
  let u := Real.sqrt N
  let D := FixedRawHostWindow.mean (terminalSampleHost n z)
  let B := nativeFIFOCap n C
  let Δ : ℕ := ⌈u⌉₊
  let G := terminalSampleHost n z
  have hn0 : 0<N := by
    change (0:ℝ)<(n:ℝ)
    exact_mod_cast (show 0<n by omega)
  have hn1 : 1≤N := by
    change (1:ℝ)≤(n:ℝ)
    exact_mod_cast (show 1≤n by omega)
  have hu : 0≤u := Real.sqrt_nonneg _
  have hu1 : 1≤u := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hn1
  have hu' : u=N^(1/2:ℝ) := Real.sqrt_eq_rpow _
  have hDpos : 16≤u := by
    rw [hu']
    simpa only [Real.rpow_zero,mul_one] using hD8
  have hΔ : (Δ:ℝ)≤2*u := by
    have h := Nat.ceil_lt_add_one hu
    change (Δ:ℝ)<u+1 at h
    linarith only [h,hu1]
  have hδ0 : 0≤terminalHostDegreeRadius n := by unfold terminalHostDegreeRadius; positivity
  obtain ⟨hd,hs,hC⟩ := native_fifo_host_gate_extract z hG
  have hRbounds := native_fifo_nominal_degree_room n hδ0 hκ'
  obtain ⟨hMean,hMean',_,_⟩ := terminal_host_degree_gate_extract (by omega) z hd hκ'
  have hDL : u/2≤D := hRbounds.1.trans hMean
  have hDU : D≤u := hMean'.trans hRbounds.2
  have hRup : (r:ℝ)≤2*u := hR
  let x := N^C
  have hx : 1≤x := Real.one_le_rpow hn1 hC0
  have hBc : (B:ℝ)≤2*x := by
    have h := Nat.ceil_lt_add_one (show 0≤x by linarith)
    change (B:ℝ)<x+1 at h
    linarith
  have hKx : (K:ℝ)*x≤N^(41/100:ℝ) := by
    have hh := mul_le_mul_of_nonneg_right hK (show 0≤x by linarith)
    have hEq : N^(2/5:ℝ)*x=N^((2/5:ℝ)+C) := by unfold x; rw [←Real.rpow_add hn0]
    exact (hh.trans_eq hEq).trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
  have hX : x≤N^(41/100:ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hKu : (K:ℝ)*u≤N^(9/10:ℝ) := by
    have hh := mul_le_mul_of_nonneg_right hK hu
    have hEq : N^(2/5:ℝ)*u=N^(9/10:ℝ) := by rw [hu',←Real.rpow_add hn0]; norm_num
    exact hh.trans_eq hEq
  have huN : u≤N^(9/10:ℝ) := by rw [hu']; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hKw : (K:ℝ)≤N^(9/10:ℝ) := hK.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
  have hKa : (K:ℝ)≤N^(41/100:ℝ) := hK.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
  have hNbad : 0<(n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<n by omega))
  have hNcmp : u<(n:ℝ)-1 := by
    have hN9 : (9:ℝ)≤N := by
      change (9:ℝ)≤(n:ℝ)
      exact_mod_cast hn
    have h : u^2=N := Real.sq_sqrt hn0.le
    nlinarith only [h,hN9,hu1]
  have pBase : ((r:ℝ)/N)*D≤2 := by
    have hM := mul_le_mul hRup hDU (show 0≤D by linarith) (by positivity)
    have hh : u^2=N := Real.sq_sqrt hn0.le
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hn0).mpr
    nlinarith only [hM,hh]
  have hOld : ((K*B+K:ℕ):ℝ)≤u/8 := by
    have hKB := mul_le_mul_of_nonneg_left hBc (Nat.cast_nonneg (α:=ℝ) K)
    change (K:ℝ)*(B:ℝ)≤(K:ℝ)*(2*x) at hKB
    have hA' : 32*N^(41/100:ℝ)≤u := by rw [hu']; exact hA
    push_cast
    nlinarith only [hKB,hKx,hKa,hA']
  have hFresh : ((2*(K*B+K+cap):ℕ):ℝ)≤u/2 := by
    have hA' : 32*N^(41/100:ℝ)≤u := by rw [hu']; exact hA
    have hCap' : (cap:ℝ)≤N^(41/100:ℝ):=
      hCap.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
    push_cast at hOld ⊢
    linarith only [hOld,hA',hCap']
  have hHalf : 2*(K*Δ+K)≤n := by
    have hKΔ := mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg (α:=ℝ) K)
    have hB' : 32*N^(9/10:ℝ)≤N := by simpa only [Real.rpow_one] using hB
    have h : (2:ℝ)*((K:ℝ)*(Δ:ℝ)+(K:ℝ))≤N := by nlinarith only [hKΔ,hKu,hKw,hB']
    dsimp only [N] at h
    exact_mod_cast h
  have hQ : 2*(K*(cap+1))≤r := by
    have hA' : 32*N^(41/100:ℝ)≤u := by rw [hu']; exact hA
    have hKC : (K:ℝ)*(cap:ℝ)≤N^(41/100:ℝ) := by
      have hh := mul_le_mul hK hCap (Nat.cast_nonneg _) (Real.rpow_nonneg hn0.le _)
      change (K:ℝ)*(cap:ℝ)≤N^(2/5:ℝ)*N^(1/100:ℝ) at hh
      rw [←Real.rpow_add hn0] at hh
      norm_num at hh ⊢
      exact hh
    have h : (2:ℝ)*((K:ℝ)*((cap:ℝ)+1))≤r := by
      change u≤(r:ℝ) at hR0
      nlinarith only [hA',hKC,hKx,hKa,hR0]
    exact_mod_cast h
  have hQuarter : 4*Δ≤n := by
    have hB' : 32*N^(9/10:ℝ)≤N := by simpa only [Real.rpow_one] using hB
    have h : (4:ℝ)*(Δ:ℝ)≤N := by linarith only [hΔ,hB',huN]
    dsimp only [N] at h
    exact_mod_cast h
  have hRoom : r+(K*Δ+K)+Δ≤n := by
    have hB' : 32*N^(9/10:ℝ)≤N := by simpa only [Real.rpow_one] using hB
    have hKΔ := mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg (α:=ℝ) K)
    have h : (r:ℝ)+((K:ℝ)*(Δ:ℝ)+(K:ℝ))+(Δ:ℝ)≤N := by
      nlinarith only [hB',hKΔ,hRup,hΔ,huN,hKu,hKw]
    dsimp only [N] at h
    exact_mod_cast h
  have hDegree (v : Fin n) : (1-terminalHostDegreeRadius n)*nativeDegreeScale n≤degreeReal G v ∧
      degreeReal G v≤(1+terminalHostDegreeRadius n)*nativeDegreeScale n := by
    have ht : ¬ terminalHostDegreeRadius n*nativeDegreeScale n < |degreeReal G v-nativeDegreeScale n| := by
      intro he
      have hz : terminalHostDegreeBad n z=true := (JSP960.BookPrivateCavity.SameM.t4ClassicalBit_iff _).mpr ⟨v,he⟩
      simp [hd] at hz
    obtain ⟨hl,hu⟩ := abs_le.mp (not_lt.mp ht)
    constructor <;> linarith only [hl,hu]
  have hChild (v : Fin n) : 2*(K*B+K+cap)≤(neighbors G v).card := by
    have hh := hFresh.trans (hRbounds.1.trans (hDegree v).1)
    change ((2*(K*B+K+cap):ℕ):ℝ)≤((neighbors G v).card:ℝ) at hh
    exact_mod_cast hh
  have hD0 : 0<D := (half_pos (lt_of_lt_of_le (by norm_num) hDpos)).trans_le hDL
  have hBounds : ∀ x,D/2≤degreeReal G x ∧ degreeReal G x≤2*D :=
    (terminal_host_degree_gate_extract (by omega) z hd hκ').2.2.2.1
  let W : FixedRawHostWindow G := {
    r:=r, cap:=cap, K:=K, Δ:=Δ, B:=B, spectral:=nativeFIFOSpectralScale n
    spectral_nonneg:=nativeFIFOSpectralScale_nonneg n
    spectral_bound:=native_fifo_spectral_gate_extract z hs
    card_gt_one:=by rw [Fintype.card_fin]; exact_mod_cast (show 1<n by omega)
    nonemptyRow:=fun x=>card_pos.mp (by
      have hh := (half_pos hD0).trans_le (hBounds x).1
      change (0:ℝ)<((neighbors G x).card:ℝ) at hh
      exact_mod_cast hh)
    mean_pos:=hD0
    mean_min:=fun x=>(hBounds x).1
    mean_max:=fun x=>(hBounds x).2
    quota:=by omega
    codegrees:=fun x y _=>hC x y
    degrees:=fun x=>by
      have hx := (hDegree x).2.trans (hRbounds.2.trans (Nat.le_ceil u))
      change ((neighbors G x).card:ℝ)≤(Δ:ℝ) at hx
      exact_mod_cast hx
    enoughFresh:=fun x=>by have hh := hChild x; omega
    hostSize:=by rwa [Fintype.card_fin]
  }
  refine ⟨W,rfl,rfl,rfl,hΔ,rfl,rfl,hQ,hHalf,hQuarter,hChild,hDL,hDU,?_,?_,?_,pBase⟩
  · linarith only [hDpos,hDL]
  · linarith only [hOld,hDL]
  · exact ⟨div_pos (by linarith only [hDpos,hDL]) hNbad,(div_lt_one hNbad).mpr (hDU.trans_lt hNcmp)⟩

#print axioms native_fifo_size_corridor
end
end JSP960.CriticalQuery.FixedSample
