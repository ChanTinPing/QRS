module

public import TerminalDegreeNativePredictorGridExtension
public import TerminalDegreeLateEnergyThinActualGuard
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalDegreeAdaptive
open Real Finset Filter JSP960.BookPrivateCavity JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookJointSurvival.Timeline
open scoped BigOperators Topology
noncomputable section

def thinDegreeGridStripe (n : ℕ) : ℝ :=
  bflSignedWeight lateDegreeThinM 1 0 * (n:ℝ)^(1/(lateDegreeThinM:ℝ)-lateDegreeThinGamma)

def thinDegreeGridDrift (n i : ℕ) (C : ℝ) : ℝ :=
  if i<nativeDegreeGridEarly n then C/((n:ℝ)^2*(sharedBFLp n i)^3)
  else C*√(thinDegreeGridStripe n)/((n:ℝ)*√(√(n:ℝ))*sharedBFLp n i)

def thinDegreeGridBudget (n : ℕ) (C : ℝ) : ℝ :=
  3*((∑ i∈range ((JSP960.BookSingleSurvival.IntegerCut.actualCut lateDegreeThinEta n)),nativeDegreeGridNoise n i C)+
    (∑ i∈range ((JSP960.BookSingleSurvival.IntegerCut.actualCut lateDegreeThinEta n)),thinDegreeGridDrift n i C)^2)

private theorem thin_grid_cut_density {n : ℕ} (hn : 12≤n) {η : ℝ}
    (hη : 0≤η) (hη' : η≤1/2) :
    (n:ℝ)^(η-1/2)≤sharedBFLp n (actualCut η n) :=
  (integer_cut_polynomial_corridor hη hη' hn).1

private theorem thin_grid_split_sum (E H : ℕ) (f g : ℕ→ℝ)
    (hf : ∀ i < E,0≤f i) (hg : ∀ i < H,0≤g i) :
    (∑ i∈range H,if i<E then f i else g i)≤(∑ i∈range E,f i)+(∑ i∈range H,g i) := by
  have ht (i : ℕ) (hi : i∈range H) : (if i<E then f i else g i)≤
      (if i<E then f i else 0)+g i := by
    by_cases he : i<E
    · simpa only [ite_eq_left he,le_add_iff_nonneg_right] using hg i (mem_range.mp hi)
    · simp only [ite_eq_right he,zero_add,le_rfl]
  refine (sum_le_sum ht).trans ?_
  rw [sum_add_distrib,←sum_filter]
  apply add_le_add_left
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx
    exact mem_range.mpr (mem_filter.mp hx).2
  · intro x hx _
    exact hf x (mem_range.mp hx)

set_option maxRecDepth 1500 in
set_option maxHeartbeats 6500000 in
theorem thin_degree_grid_sums (n : ℕ) (hn : 12≤n) (c ν : ℝ)
    (hc : 0≤c) (hν : ν≤1/100000000000000000) :
    let N := (n:ℝ)
    let C := c*N^ν
    let H := (JSP960.BookSingleSurvival.IntegerCut.actualCut lateDegreeThinEta n)
    let w := bflSignedWeight lateDegreeThinM 1 0
    (∑ i∈range H,nativeDegreeGridNoise n i C)≤c*N^((3:ℝ)/2+1/10000000000000000) ∧
    0≤(∑ i∈range H,thinDegreeGridDrift n i C) ∧
    (∑ i∈range H,thinDegreeGridDrift n i C)≤
      (c+100000000000000000*c*√w)*N^((3:ℝ)/4+1/10000000000000000) := by
  intro N C H w
  let E := nativeDegreeGridEarly n
  let M := (n.choose 2:ℝ)
  let p := sharedBFLp n
  let κ := 1/(lateDegreeThinM:ℝ)-lateDegreeThinGamma
  have hN12 : 12≤N := by unfold N; exact_mod_cast hn
  have hN1 : 1≤N := by linarith only [hN12]
  have hN : 0<N := by linarith only [hN12]
  have hML : N≤M := by
    unfold M N
    rw [Nat.cast_choose_two]
    nlinarith only [hN12,show 0≤N*(N-3) from mul_nonneg hN.le (by linarith only [hN12])]
  have hM : 0<M := hN.trans_le hML
  have hM' : M≤N^2 := by
    unfold M N
    rw [Nat.cast_choose_two]
    nlinarith only [hN,show 0≤N^2 from sq_nonneg N]
  have hC : 0≤C := by unfold C; positivity
  have hw : 0≤w := by unfold w bflSignedWeight; positivity
  have hκ : κ≤(1/100000000000000000:ℝ) := by norm_num [κ,lateDegreeThinM,lateDegreeThinGamma]
  have hEpow : N^(-(5:ℝ)/14)≤p E := by
    have h := thin_grid_cut_density hn (show (0:ℝ)≤1/7 by norm_num) (by norm_num : (1:ℝ)/7≤1/2)
    convert h using 1
    congr 1
    norm_num
    rfl
  have hHpow : N^(lateDegreeThinEta-1/2)≤p H :=
    thin_grid_cut_density hn (by norm_num [lateDegreeThinEta]) (by norm_num [lateDegreeThinEta])
  have hEp : 0<p E := (Real.rpow_pos_of_pos hN _).trans_le hEpow
  have hHp : 0<p H := (Real.rpow_pos_of_pos hN _).trans_le hHpow
  have hE' : 0<M-3*(E:ℝ) := by simpa only [zero_mul] using (lt_div_iff₀ hM).mp hEp
  have hH' : 0<M-3*(H:ℝ) := by simpa only [zero_mul] using (lt_div_iff₀ hM).mp hHp
  have hPos (i j : ℕ) (hij : i≤j) (hj : 0<M-3*(j:ℝ)) : 0<p i := by
    have hh : (i:ℝ)≤j := by exact_mod_cast hij
    apply div_pos _ hM
    linarith only [hh,hj]
  have hStripe : 0≤thinDegreeGridStripe n :=
    mul_nonneg hw (Real.rpow_nonneg hN.le _)
  have hSqrt : 0≤√(thinDegreeGridStripe n) := Real.sqrt_nonneg _
  have hCS : 0≤C*√(thinDegreeGridStripe n) := mul_nonneg hC hSqrt
  let F := fun i : ℕ=>C/(N^2*(p i)^3)
  let S := fun i : ℕ=>C*√(thinDegreeGridStripe n)/(N*√(√N)*p i)
  have hF0 (i : ℕ) (hi : i<E) : 0≤F i := by
    have ht := hPos i E hi.le hE'
    exact div_nonneg hC (mul_nonneg (sq_nonneg N) (pow_nonneg ht.le _))
  have hS0 (i : ℕ) (hi : i<H) : 0≤S i := by
    have ht := hPos i H hi.le hH'
    exact div_nonneg hCS (mul_nonneg (mul_nonneg hN.le (Real.sqrt_nonneg _)) ht.le)
  have hNoise := degree_gate_prefix_grid_scaled_noise N M C H hN hM hM' hC hH'
  have hEarly := degree_gate_prefix_grid_scaled_early N M C E hN hM hM' hC hE'
  have hLate := degree_gate_prefix_grid_scaled_harmonic N M (C*√(thinDegreeGridStripe n)) H
    hN hM hM' hCS hH'
  have hMleft : 1≤M-3*(H:ℝ) := by
    have hp : N^(-1:ℝ)≤p H := (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [lateDegreeThinEta])).trans hHpow
    rw [Real.rpow_neg_one] at hp
    have h₁ : (1:ℝ)≤N*p H := by
      have h := mul_le_mul_of_nonneg_left hp hN.le
      rwa [mul_inv_cancel₀ hN.ne'] at h
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_right hML hHp.le)
    change 1≤M*((M-3*(H:ℝ))/M) at h₂
    rwa [mul_comm M,div_mul_cancel₀ _ hM.ne'] at h₂
  have hLog : (Real.log M-Real.log (M-3*(H:ℝ)))/3≤(N^(1/100000000000000000:ℝ))*100000000000000000 := by
    have hA := Real.log_nonneg hMleft
    have hB := Real.log_le_log hM hM'
    have hC := Real.log_le_rpow_div hN.le (show (0:ℝ)<1/100000000000000000 by norm_num)
    rw [Real.log_pow] at hB
    norm_num at hB
    have hC' : log N≤100000000000000000*N^(1/100000000000000000:ℝ) := hC.trans_eq (by ring)
    have hNpow : 0≤N^(1/100000000000000000:ℝ) := by positivity
    linarith only [hA,hB,hC',hNpow]
  have hRootN : √(√N)=N^(1/4:ℝ) := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul hN.le]
    congr 1
    norm_num
  have hRootS : √(thinDegreeGridStripe n)=√w*N^(κ/2) := by
    change √(w*N^κ)=_
    have h : √(N^κ)=N^(κ/2) := by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul hN.le]
      congr 1
      ring
    rw [Real.sqrt_mul hw,h]
  have hCNoise : C*N/(3*p H)≤c*N^((3:ℝ)/2+1/10000000000000000) := by
    have h := div_le_div_of_nonneg_left (show 0≤C*N by positivity)
      (show 0<3*N^(lateDegreeThinEta-1/2) by positivity)
      (mul_le_mul_of_nonneg_left hHpow (show (0:ℝ)≤3 by norm_num))
    refine h.trans ?_
    have hPow : N^(ν+1-(lateDegreeThinEta-1/2))≤N^((3:ℝ)/2+1/10000000000000000) := by
      apply Real.rpow_le_rpow_of_exponent_le hN1
      linarith only [hν, show (0:ℝ)≤lateDegreeThinEta by norm_num [lateDegreeThinEta]]
    calc
      _ = (c/3)*N^(ν+1-(lateDegreeThinEta-1/2)) := by
        unfold C
        rw [Real.rpow_sub hN (ν+1) (lateDegreeThinEta-1/2),Real.rpow_add hN ν 1,Real.rpow_one]
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hN (lateDegreeThinEta-1/2))]
      _ ≤ (c/3)*N^((3:ℝ)/2+1/10000000000000000) := mul_le_mul_of_nonneg_left hPow (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hc]) (by positivity)
  have hCEarly : C/(6*(p E)^2)≤c*N^((3:ℝ)/4+1/10000000000000000) := by
    have hd := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (show 0≤N^(-(5:ℝ)/14) by positivity) hEpow 2) (show (0:ℝ)≤6 by norm_num)
    refine (div_le_div_of_nonneg_left hC (show 0<6*(N^(-(5:ℝ)/14))^2 by positivity) hd).trans ?_
    have hPow : N^(ν-(-(5:ℝ)/14)*2)≤N^((3:ℝ)/4+1/10000000000000000) := by
      apply Real.rpow_le_rpow_of_exponent_le hN1
      linarith only [hν]
    calc
      _ = (c/6)*N^(ν-(-(5:ℝ)/14)*2) := by
        unfold C
        rw [Real.rpow_sub hN ν ((-(5:ℝ)/14)*2)]
        have e : ((N^(-(5:ℝ)/14))^2)=N^((-(5:ℝ)/14)*2) := by
          rw [←Real.rpow_mul_natCast hN.le]
          norm_num
        rw [e]
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hN ((-(5:ℝ)/14)*2))]
      _ ≤ (c/6)*N^((3:ℝ)/4+1/10000000000000000) := mul_le_mul_of_nonneg_left hPow (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hc]) (by positivity)
  have hSLate : (∑ i∈range H,S i)≤(100000000000000000*c*√w)*N^((3:ℝ)/4+1/10000000000000000) := by
    refine hLate.trans ?_
    refine (mul_le_mul_of_nonneg_left hLog (div_nonneg (mul_nonneg hCS hN.le) (Real.sqrt_nonneg _))).trans ?_
    have hExpo : ν+κ/2+1-1/4+1/100000000000000000≤(3:ℝ)/4+1/10000000000000000 := by linarith only [hν,hκ]
    rw [hRootS,hRootN]
    calc
      _ = (100000000000000000*c*√w)*N^(ν+κ/2+1-1/4+1/100000000000000000) := by
        unfold C
        rw [Real.rpow_add hN (ν+κ/2+1-1/4) (1/100000000000000000),
          Real.rpow_sub hN (ν+κ/2+1) (1/4),
          Real.rpow_add hN (ν+κ/2) 1, Real.rpow_one, Real.rpow_add hN ν (κ/2)]
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hN (1/4))]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 hExpo)
        (mul_nonneg (mul_nonneg (by norm_num) hc) (Real.sqrt_nonneg _))
  refine ⟨hNoise.trans hCNoise,?_,?_⟩
  · apply sum_nonneg
    intro i hi
    unfold thinDegreeGridDrift
    by_cases he : i<E
    · exact (ite_eq_left he : _=F i).symm ▸ hF0 i he
    · exact (ite_eq_right he : _=S i).symm ▸ hS0 i (mem_range.mp hi)
  · change (∑ i∈range H,if i<E then F i else S i)≤_
    calc
      _ ≤ (∑ i∈range E,F i)+(∑ i∈range H,S i) := thin_grid_split_sum E H F S hF0 hS0
      _ ≤ c*N^((3:ℝ)/4+1/10000000000000000)+(100000000000000000*c*√w)*N^((3:ℝ)/4+1/10000000000000000) :=
        add_le_add (hEarly.trans hCEarly) hSLate
      _ = _ := by ring

set_option maxRecDepth 1500 in
set_option maxHeartbeats 4000000 in
theorem thin_degree_grid_budget_small (c ν : ℝ) (hc : 0≤c) (hν : ν≤1/100000000000000000) :
    Tendsto (fun n : ℕ=>thinDegreeGridBudget n (c*(n:ℝ)^ν)/
      (n:ℝ)^((3:ℝ)/2+lateDegreeThinDelta)) atTop (𝓝 0) := by
  let w := bflSignedWeight lateDegreeThinM 1 0
  let d := c+100000000000000000*c*√w
  let D := 3*(c+d^2)
  let β : ℝ := lateDegreeThinDelta-1/5000000000000000
  have hβ : 0<β := by norm_num [β,lateDegreeThinDelta]
  have h := ((tendsto_rpow_neg_atTop hβ).comp tendsto_natCast_atTop_atTop).const_mul D
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · exact Eventually.of_forall fun n=>by
      have hC : 0≤c*(n:ℝ)^ν := mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      unfold thinDegreeGridBudget nativeDegreeGridNoise
      positivity
  · filter_upwards [eventually_ge_atTop (12:ℕ)] with n hn
    let N := (n:ℝ)
    let C := c*N^ν
    have hN12 : 12≤N := by unfold N; exact_mod_cast hn
    have hN0 : 0<N := by linarith only [hN12]
    have hN1 : 1≤N := by linarith only [hN12]
    obtain ⟨hM,hB0,hB⟩ := thin_degree_grid_sums n hn c ν hc hν
    have hBS := pow_le_pow_left₀ hB0 hB 2
    change _≤(d*N^((3:ℝ)/4+1/10000000000000000))^2 at hBS
    rw [mul_pow,←Real.rpow_mul_natCast hN0.le] at hBS
    have hExp : ((3:ℝ)/4+1/10000000000000000)*(2:ℕ)=3/2+1/5000000000000000 := by norm_num
    rw [hExp] at hBS
    have hM' := hM.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN1
        (show (3:ℝ)/2+1/10000000000000000≤3/2+1/5000000000000000 by norm_num)) hc)
    have hRaw : thinDegreeGridBudget n C≤D*N^((3:ℝ)/2+1/5000000000000000) := by
      unfold thinDegreeGridBudget
      exact (mul_le_mul_of_nonneg_left (add_le_add hM' hBS) (show (0:ℝ)≤3 by norm_num)).trans_eq
        (by unfold D; ring)
    change thinDegreeGridBudget n C/N^((3:ℝ)/2+lateDegreeThinDelta)≤D*N^(-β)
    refine (div_le_div_of_nonneg_right hRaw (Real.rpow_nonneg hN0.le _)).trans_eq ?_
    rw [show -β=((3:ℝ)/2+1/5000000000000000)-(3/2+lateDegreeThinDelta) by unfold β; ring,Real.rpow_sub hN0]
    ring

#print axioms thin_degree_grid_budget_small
#print axioms thin_degree_grid_sums
def thinDegreeGridDriftExtended (n i : ℕ) (C : ℝ) : ℝ :=
  if i<(JSP960.BookSingleSurvival.IntegerCut.actualCut lateDegreeThinEta n) then thinDegreeGridDrift n i C else 1

theorem thin_degree_grid_p_pos {n i : ℕ} (hn : 12≤n) (hi : i≤(JSP960.BookSingleSurvival.IntegerCut.actualCut lateDegreeThinEta n)) :
    0<sharedBFLp n i := by
  let M := (n.choose 2:ℝ)
  let H := (JSP960.BookSingleSurvival.IntegerCut.actualCut lateDegreeThinEta n)
  have hm : 0<M := by unfold M; exact_mod_cast Nat.choose_pos (by omega : 2≤n)
  have hN : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have h := (integer_cut_polynomial_corridor
    (show 0≤lateDegreeThinEta by norm_num [lateDegreeThinEta])
    (show lateDegreeThinEta≤1/2 by norm_num [lateDegreeThinEta]) hn).1
  have hH : 0<((M-3*(H:ℝ))/M) := (Real.rpow_pos_of_pos hN _).trans_le h
  have hH' : 0<M-3*(H:ℝ) := by simpa only [zero_mul] using (lt_div_iff₀ hm).mp hH
  change 0<(M-3*(i:ℝ))/M
  apply div_pos _ hm
  have hi' : (i:ℝ)≤H := by exact_mod_cast hi
  linarith only [hH',hi']

theorem thin_degree_grid_noise_nonneg (n i : ℕ) (C : ℝ) (hC : 0≤C) :
    0≤nativeDegreeGridNoise n i C :=
  div_nonneg hC (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

theorem thin_degree_grid_drift_extended_pos {n : ℕ} (hn : 12≤n) (C : ℝ) (hC : 0<C) (i : ℕ) :
    0<thinDegreeGridDriftExtended n i C := by
  by_cases hi : i<(JSP960.BookSingleSurvival.IntegerCut.actualCut lateDegreeThinEta n)
  · rw [thinDegreeGridDriftExtended,ite_eq_left hi,thinDegreeGridDrift]
    have hp := thin_degree_grid_p_pos hn hi.le
    have hN : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
    by_cases he : i<nativeDegreeGridEarly n
    · rw [ite_eq_left he]
      exact div_pos hC (mul_pos (pow_pos hN _) (pow_pos hp _))
    · rw [ite_eq_right he]
      have hW : 0<bflSignedWeight lateDegreeThinM 1 0 := by unfold bflSignedWeight; positivity
      have hs : 0<thinDegreeGridStripe n := mul_pos hW (Real.rpow_pos_of_pos hN _)
      exact div_pos (mul_pos hC (Real.sqrt_pos.mpr hs))
        (mul_pos (mul_pos hN (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hN))) hp)
  · simp [thinDegreeGridDriftExtended,hi]

theorem thin_degree_grid_drift_extended_sum (n : ℕ) (C : ℝ) :
    (∑ i∈range ((JSP960.BookSingleSurvival.IntegerCut.actualCut lateDegreeThinEta n)),thinDegreeGridDriftExtended n i C)=
      ∑ i∈range ((JSP960.BookSingleSurvival.IntegerCut.actualCut lateDegreeThinEta n)),thinDegreeGridDrift n i C := by
  apply sum_congr rfl
  intro i hi
  exact ite_eq_left (mem_range.mp hi)

#print axioms thin_degree_grid_drift_extended_pos
#print axioms thin_degree_grid_drift_extended_sum
#print axioms thin_degree_grid_budget_small
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
