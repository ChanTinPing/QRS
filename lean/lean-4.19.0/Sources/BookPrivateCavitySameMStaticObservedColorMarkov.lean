module


public import BookPrivateCavitySameMStaticPhysicalSeparation
public import BookPrivateCavitySameMStaticObservedLeadingL2
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem staticCommon_color_window_bad_by_markov {k : ℕ} (P : StaticParityGraphType V k→ℝ)
    (hP : ∀ G,0≤P G) (kept : StaticParityGraphType V k→Bool)
    (N b : ℝ) (hN : 0<N) (hb : 0<b)
    (F S : StaticParityGraphType V k→ℝ)
    (hF : ∀ G,F G=|physicalFullColor G.1/N-b^5|)
    (hS : ∀ G,S G=|2*physicalC4BridgeScale G.1/N-b^5|) :
    weightedTest (staticCommonMass P) (fun G=>c4StaticWindowBad G.1)≤
      weightedTest (staticCommonMass P) (fun G=> !kept G)+
      (64/b^5)*(staticCommonGatedMoment P kept F+staticCommonGatedMoment P kept S) := by
  classical
  have hB : 0<b^5 := pow_pos hb _
  have hNotBad (G : StaticParityGraphType V k) (hFS : F G+S G<b^5/64) :
      c4StaticWindowBad G.1=false := by
    rw [hF,hS] at hFS
    let T := physicalC4BridgeScale G.1
    let C := physicalFullColor G.1
    have hC : |C/N-b^5| < b^5/64 :=
      lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) hFS
    have hT : |2*T/N-b^5| < b^5/64 :=
      lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg _)) hFS
    have hT' : b^5-b^5/64<2*T/N := by linarith [(abs_lt.mp hT).1]
    have hT0 : 0<T := by
      have h₁ : 0<2*T/N := by linarith
      have h₂ := (lt_div_iff₀ hN).mp h₁
      linarith
    have hGap : |C-2*T|/N < b^5/64 := by
      rw [←abs_of_pos hN,←abs_div,sub_div]
      have he : C/N-2*T/N=(C/N-b^5)-(2*T/N-b^5) := by ring
      rw [he]
      have hh : |C/N-b^5-(2*T/N-b^5)|≤|C/N-b^5| + |2*T/N-b^5| := by
        simpa only [sub_eq_add_neg,abs_neg] using! abs_add_le (C/N-b^5) (-(2*T/N-b^5))
      exact hh.trans_lt hFS
    have hGood : |C-2*T|<T/8 := by
      apply (div_lt_div_iff_of_pos_right hN).mp
      have hh : b^5/64<(T/8)/N := by
        rw [div_right_comm]
        rw [mul_div_assoc] at hT'
        linarith
      exact hGap.trans hh
    simp [c4StaticWindowBad,hT0,hGood,T,C]
  unfold weightedTest
  rw [←staticCommonGatedMoment_add,←staticCommonGatedMoment_mul]
  unfold staticCommonGatedMoment
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro G _
  have hM : 0≤staticCommonMass P G := le_min (hP G) (uniformMatchingSection_nonneg staticGraphEdgeCount P hP _)
  have hFS0 : 0≤F G+S G := by rw [hF,hS]; positivity
  cases hg : kept G
  · cases hb : c4StaticWindowBad G.1 <;> simp [hg,hb,hM]
  · simp only [hg,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,zero_add]
    by_cases hc : c4StaticWindowBad G.1=true
    · rw [ite_eq_left hc]
      have hG : b^5/64≤F G+S G := le_of_not_gt (fun h=>Bool.noConfusion (hc.symm.trans (hNotBad G h)))
      have h1 : 1≤(64/b^5)*(F G+S G) := by
        have hs : (64/b^5)*(b^5/64)=1 := by field_simp [hB.ne']
        rw [←hs]
        exact mul_le_mul_of_nonneg_left hG (by positivity)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 hM
    · rw [ite_eq_right hc]
      exact mul_nonneg hM (mul_nonneg (by positivity) hFS0)

end JSP960.BookPrivateCavity.SameM

