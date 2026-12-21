module

public import SATDotRayHighQuote
@[expose] public section

noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom.Markov.Schur
open PackBill Finset MeasureTheory
open Response.SAT Response.SATSign.DotMoment
open Response.SATModel.Boundary (prior rate)
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

private theorem mixed_mono (ν : ChannelLaw) {s t a b : ℕ} (hs : a ≤ s) (ht : b ≤ t) :
    mixed ν s t ≤ mixed ν a b := by
  unfold mixed mono
  apply integral_mono
  · exact compact_int (by fun_prop)
  · exact compact_int (by fun_prop)
  · intro x
    exact mul_le_mul (pow_le_pow_of_le_one x.2.property.1 x.2.property.2 hs)
      (pow_le_pow_of_le_one x.1.property.1 x.1.property.2 ht)
      (pow_nonneg x.1.property.1 _) (pow_nonneg x.2.property.1 _)

private theorem prior_power {ν : ChannelLaw} (hc : Calibrated prior ν) (t : ℕ) :
    mixed ν 1 t = gramOldMoment prior (t+1) := by
  have he := (hc (fun x => x.val^t) (by fun_prop)).2
  simpa only [mixed,mono,gramOldMoment,pow_one,pow_succ',pow_zero,mul_one] using he


theorem m_old {k n : ℕ} (h : k ≤ n) : gramOldMoment prior n ≤ gramOldMoment prior k := by
  unfold gramOldMoment
  exact integral_mono (compact_int (by fun_prop)) (compact_int (by fun_prop))
    (fun x => pow_le_pow_of_le_one x.property.1 x.property.2 h)

theorem first_le (s : ℕ) : first (group (s+2)) ≤ s+2 := by
  unfold group
  split_ifs
  · change 2 ≤ _;omega
  · change 4 ≤ _;omega
  · change 8 ≤ _;omega
  · change 15 ≤ _;omega
  · change 26 ≤ _;omega
  · change 40 ≤ _;omega
  · change 62 ≤ _;omega
  · change 98 ≤ _;omega

theorem first_range {j : ℕ} (hj : j < 8) : 2 ≤ first j ∧ first j ≤ 98 := by
  have h : (List.range 8).all fun i => decide (2 ≤ first i ∧ first i ≤ 98) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h j (List.mem_range.mpr hj))

def extra (_s t : ℕ) : ℕ := if t < 26 then 114 else 97

theorem sample_live (h : tests (∑ i, hpack i)) {s t : ℕ} (hO : ¬kept (s,t)) :
    sample (∑ i, hpack i) (group (s+2)) (min t 26) (extra s t) := by
  have hp := Bool.and_eq_true_iff.mp h
  change ¬(s<96 ∧ t<26) at hO
  by_cases ht : t<26
  · have hg : group (s+2) = 7 := by unfold group; split_ifs <;> omega
    rw [hg,min_eq_left ht.le,extra,ite_eq_left ht]
    exact List.all_eq_true.mp hp.1 t (List.mem_range.mpr ht)
  · rw [min_eq_right (by omega),extra,ite_eq_right ht]
    exact List.all_eq_true.mp hp.2 _ (List.mem_range.mpr (Nat.lt_succ_of_le (group_le _)))

theorem pay {ν : ChannelLaw} (hc : Calibrated prior ν)
    (hκ : 0.74 ≤ physicalKappa rate ν) (hM : mixed ν 2 0 ≤ 0.393)
    (h : tests (∑ i, hpack i)) {s t : ℕ} (hO : ¬kept (s,t)) :
    scaleEta * (diagonal (s,t) + (extra s t:ℝ)/1000) * (jointDefect prior ν s t)^2 ≤
      loss rayR (mixed ν (s+2) t) (gramOldMoment prior (s+2+t)) := by
  have hj := Nat.lt_succ_of_le (group_le (s+2))
  have ht := Nat.lt_succ_of_le (min_le_right t 26)
  have hr := first_range hj
  have hs := first_le s
  have hnN : gramOldMoment prior (s+2+t) ≤ (upper (group (s+2)) (min t 26):ℝ) / 10^10 := by
    unfold upper
    exact (m_old (Nat.add_le_add hs (min_le_left _ _))).trans (chord (by omega) (by omega))
  have hm : mixed ν (s+2) t ≤ (cap124 (1+min t 26):ℝ)/10^10 := by
    rw [add_comm 1]
    have u := mixed_mono (s:=s+2) (t:=t) (a:=1) (b:=min t 26) ν (by omega) (min_le_left _ _)
    rw [prior_power hc] at u
    exact u.trans (chord (by omega) (by omega))
  have hmB : mixed ν (s+2) t ≤ (capped (min t 26):ℝ)/10^10 := by
    rw [capped,Nat.cast_min,le_div_iff₀ (by positivity),le_min_iff]
    refine ⟨?_,(le_div_iff₀ (by positivity)).mp hm⟩
    by_cases ht' : 26 ≤ t
    · rw [min_eq_right ht'] at hm
      have h₁ : cap124 (1+26) ≤ 3610000000 := by decide +kernel
      have h₂ : (cap124 (1+26):ℝ) ≤ (3610000000:ℕ) := by exact_mod_cast h₁
      linarith only [hm,h₂]
    · have he : ¬(s<96 ∧ t<26) := hO
      have h5 := (selected_middle_padded_inputs hc hκ hM).1 (s+2) t (by omega)
      norm_num
      linarith only [h5]
  have he := point hj ht (sample_live h hO) hs (min_le_left _ _) rfl rfl
    (gramOldMoment_nonneg _ _) (calibrated_gram_moment hc (s+2) t) hnN hmB
  rw [jointDefect,diagonal,ite_eq_right hO,loss,sq_sub_sq,mul_pow,←mul_assoc] 
  exact mul_le_mul_of_nonneg_right he (sq_nonneg _)

#print axioms pay
end Response.SATSign.Middle.NorthFinite.Atom.Markov.Schur

