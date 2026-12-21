module

public import TrueFourCycleIndependentOffFreshGridRateSmall
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Finset Filter JSP960.TerminalDegreeAdaptive
open JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.BookPrivateCavity
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open scoped Classical BigOperators Topology
noncomputable section

/-- True K_n accepted grid, through the same fixed physical integer
cut used by the same-M comparison. The larger BFL parameter only
changes the width; it does not move the cutoff. -/
theorem off_fresh_actual_cut_width_bound
    (n : ℕ) (hn : 12≤n) (K : ℝ) (hK : 0≤K) :
    let J := actualCut offDeepEta n
    let H i := sharedBFLD n i
    (∑ i∈range J,(K/(H i*√(H i))+K^2/(H i)))≤
      K/2*(n:ℝ)^(3/2-2*offDeepEta)+K^2*(n:ℝ)^(3/2-offDeepEta) := by
  intro J H
  let N := (n:ℝ)
  let M := (n.choose 2:ℝ)
  let p := sharedBFLp n
  have hN12 : 12≤N := by unfold N; exact_mod_cast hn
  have hN : 0<N := by linarith
  have hML : N≤M := by
    unfold M N
    rw [Nat.cast_choose_two]
    nlinarith only [hN12,show 0≤N*(N-3) from mul_nonneg hN.le (by linarith only [hN12])]
  have hM : 0<M := hN.trans_le hML
  have hM' : M≤N^2 := by
    unfold M N
    rw [Nat.cast_choose_two]
    nlinarith only [hN,show 0≤N^2 from sq_nonneg N]
  have hPC : N^(offDeepEta-1/2)≤p J :=
    (integer_cut_polynomial_corridor (show 0≤offDeepEta by norm_num [offDeepEta])
      (show offDeepEta≤1/2 by norm_num [offDeepEta]) hn).1
  have hpJ : 0<p J := (Real.rpow_pos_of_pos hN _).trans_le hPC
  have hJ : 0<M-3*(J:ℝ) := by
    simpa only [zero_mul] using (lt_div_iff₀ hM).mp hpJ
  have hp (i : ℕ) (hi : i≤J) : 0<p i := by
    have h := (show (i:ℝ)≤J by exact_mod_cast hi)
    change 0<(M-3*(i:ℝ))/M
    apply div_pos _ hM
    linarith only [h,hJ]
  have hStep (i : ℕ) (_hi : i<J) : p (i+1)=p i-3/M := by
    change (M-3*((i+1:ℕ):ℝ))/M=(M-3*(i:ℝ))/M-3/M
    push_cast
    ring
  have hFloor : 1/N^2≤3/M := by
    refine (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) hM hM').trans ?_
    exact div_le_div_of_nonneg_right (by norm_num) hM.le
  have hEnd : N^(-1/2+offDeepEta)≤p J := by
    rw [show (-1/2+offDeepEta:ℝ)=offDeepEta-1/2 by ring]
    exact hPC
  exact off_fresh_grid_width_payment p J (3/M) N offDeepEta K (by positivity) hN hK
    hFloor hp hStep hEnd

#print axioms off_fresh_actual_cut_width_bound
end
end JSP960.TrueFourCycle
