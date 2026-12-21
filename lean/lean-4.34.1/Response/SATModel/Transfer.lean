module

public import Response.SATModel.Delay
@[expose] public section

/-!
A finite conversion from minimum violation count to satisfiability at a
strictly lower density. The argument does not require any description of
the limiting threshold or any assumption of sharpness.
-/
noncomputable section
namespace Response.SATModel
open Finset Walk Real Filter
open scoped BigOperators Topology

variable {n m M r : ℕ}

theorem erase_bad (F : Formula n M) (h : opt F ≤ r) : (survivors r F).Nonempty := by
  obtain ⟨σ, hσ⟩ := exists_opt F
  let I := univ.filter fun i => ∀ j : Fin 3, σ (F i j).1 ≠ (F i j).2
  let J := I.image fun i => (F i 0).1
  let τ : Partial n := fun x => if x ∈ J then none else some (σ x)
  have hJ : erased τ ⊆ J := by
    intro x he
    by_contra hx
    simpa [τ,hx] using (mem_erased τ x).mp he
  refine ⟨τ, (card_le_card hJ).trans (card_image_le.trans (hσ.ge.trans h)), ?_⟩
  intro i
  by_cases hi : i ∈ I
  · have hz : (F i 0).1 ∈ J := mem_image_of_mem _ hi
    exact ⟨0,by simp [passes,τ,hz]⟩
  · simp only [I,mem_filter,mem_univ,true_and,not_forall,not_not] at hi
    obtain ⟨j,hj⟩ := hi
    refine ⟨j,?_⟩
    by_cases hx : (F i j).1 ∈ J <;> simp [passes,τ,hx,hj]

theorem zero_survivors (F : Formula n M) : (survivors 0 F).Nonempty ↔ opt F = 0 := by
  refine ⟨?_,fun h => erase_bad F h.le⟩
  rintro ⟨τ,hτ,hF⟩
  have he : erased τ = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hτ)
  apply (opt_eq_zero_iff F).mpr
  refine ⟨fun x => (τ x).getD false,?_⟩
  intro i
  obtain ⟨j,hj⟩ := hF i
  have ha : τ (F i j).1 ≠ none := by simp [← mem_erased,he]
  refine ⟨j,?_⟩
  unfold passes at hj
  cases hz : τ (F i j).1 <;> cases heq : (F i j).2 <;> simp_all

theorem alive_zero [NeZero n] (m : ℕ) : aliveProb n 0 m = fixedSat n m := by
  unfold fixedSat aliveProb
  rw [run_formula]
  apply expect_congr rfl
  intro F _
  change live (survivors 0 F) = _
  split
  · exact live_eq ((zero_survivors F).mpr ‹_›)
  · rw [Set.not_nonempty_iff_eq_empty.mp (mt (zero_survivors F).mp ‹_›),live_empty]

theorem alive_prev [NeZero n] (M r : ℕ) :
    ((r:ℝ)+1) * (1 - aliveProb n r M) ≤ fixedMean n M := by
  unfold fixedMean aliveProb
  rw [run_live,sub_sub_cancel,run_formula,mul_expect]
  apply expect_le_expect
  intro F _
  change _ * dead (survivors r F) ≤ _
  by_cases h : opt F ≤ r
  · simp [dead_eq (erase_bad F h)]
  · have h' : r+1 ≤ opt F := Nat.lt_of_not_ge h
    calc
      _ ≤ ((r:ℝ)+1)*1 := mul_le_mul_of_nonneg_left (dead_mem _).2 (by positivity)
      _ ≤ _ := by rw [mul_one]; exact_mod_cast h'

theorem survival_window [NeZero n] (h : m ≤ M) (r : ℕ) :
    ((M:ℝ)-m) * (aliveProb n r M - fixedSat n m) ≤ area n r M - area n 0 M := by
  rw [← alive_zero]
  let q := fun i => aliveProb n r i - aliveProb n 0 i
  have hp : Ico m M ⊆ range (M+1) := fun _ hi => mem_range.mpr (Nat.lt_succ_of_le (mem_Ico.mp hi).2.le)
  have hn : ∀ i, 0 ≤ q i := fun i => sub_nonneg.mpr (alive_mono i (Nat.zero_le r))
  have he : ((Ico m M).card : ℝ) = (M:ℝ)-m := by
    rw [Nat.card_Ico, Nat.cast_sub h]
  calc
    _ = ∑ _i ∈ Ico m M, (aliveProb n r M - aliveProb n 0 m) := by rw [sum_const,nsmul_eq_mul,he]
    _ ≤ ∑ i ∈ Ico m M, q i := sum_le_sum fun i hi =>
      sub_le_sub (alive_antitone _ (mem_Ico.mp hi).2.le) (alive_antitone _ (mem_Ico.mp hi).1)
    _ ≤ ∑ i ∈ range (M+1), q i := sum_le_sum_of_subset_of_nonneg hp (fun _ _ _ => hn _)
    _ = _ := by simp [area,q,sum_sub_distrib]

theorem fixedSat_mem [NeZero n] (m : ℕ) : fixedSat n m ∈ Set.Icc (0:ℝ) 1 :=
  by rw [← alive_zero]; exact alive_mem 0 m

/-- Quantitative dilution for the fixed number model; u is the denser
model's expected minimum number of violations per variable. -/
theorem dilute (hn : 0 < n) (h : m ≤ M) (hM : M ≤ 8*n)
    {u : ℝ} (hu : u = fixedMean n M / n) (hu' : u ≤ 1) :
    ((M:ℝ)/n-m/n) * (1-fixedSat n m) ≤ 8*√u + 40000000032*fourth (√u) := by
  let : NeZero n := ⟨hn.ne'⟩
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h0 : 0 ≤ u := hu.symm ▸ div_nonneg (fixedMean_nonneg n M) hp.le
  let r := ⌊√u*n⌋₊
  have hr : (r:ℝ) ≤ √u*n := Nat.floor_le (by positivity)
  have hr' : r ≤ n := by
    have hs : √u ≤ 1 := sqrt_le_one.mpr hu'
    exact Nat.cast_le.mp (hr.trans (mul_le_of_le_one_left hp.le hs))
  have hprev : 1 - aliveProb n r M ≤ √u := by
    by_contra! hb
    have hr1 : √u*n < (r:ℝ)+1 := Nat.lt_floor_add_one _
    have hf := (mul_le_mul_of_nonneg_right hr1.le (sqrt_nonneg u)).trans_lt (mul_lt_mul_of_pos_left hb (by positivity))
    have he : (√u*n)*√u = fixedMean n M := by
      rw [mul_right_comm,mul_self_sqrt h0,hu,div_mul_cancel₀ _ hp.ne']
    exact (he ▸ hf).not_ge (alive_prev M r)
  have ha : area n r M - area n 0 M ≤ 40000000032 * fourth (√u) * n := by
    have h' : fourth (√u*n) = fourth (√u) * fourth n := by
      unfold fourth
      rw [sqrt_mul (sqrt_nonneg _),sqrt_mul (sqrt_nonneg _)]
    apply (area_difference hr' hM).trans
    refine (mul_le_mul_of_nonneg_left (fourth_mono hr) ?_).trans_eq ?_
    · have hh := fourth_nn n; positivity
    · rw [h']
      have hh := fourth_pow hp.le
      linear_combination 40000000032 * fourth (√u) * hh
  have hw := (survival_window (n := n) h r).trans ha
  have h8 : (M:ℝ) ≤ 8*n := by exact_mod_cast hM
  rw [← sub_div,div_mul_eq_mul_div]
  apply (div_le_iff₀ hp).mpr
  have hnm : (m:ℝ) ≤ M := by exact_mod_cast h
  have h1 := mul_le_mul_of_nonneg_left hprev (sub_nonneg.mpr hnm)
  have h2 := mul_le_mul_of_nonneg_right (show (M:ℝ)-m ≤ 8*n by linarith) (sqrt_nonneg u)
  linarith only [h1,h2,hw]

theorem dilute_limit {N M m : ℕ → ℕ} {a b : ℝ} (h : a < b) (hb : b < 8)
    (hN : Tendsto N atTop atTop) (hm : Tendsto (fun i => (m i:ℝ) / N i) atTop (𝓝 a))
    (hM : Tendsto (fun i => (M i:ℝ) / N i) atTop (𝓝 b))
    (hu : Tendsto (fun i => fixedMean (N i) (M i) / N i) atTop (𝓝 0)) :
    Tendsto (fun i => fixedSat (N i) (m i)) atTop (𝓝 1) := by
  let u := fun i => fixedMean (N i) (M i) / N i
  have h0 : Tendsto (fun i => 8*√(u i)+40000000032*fourth (√(u i))) atTop (𝓝 0) := by
    simpa [u,fourth] using ((hu.sqrt.const_mul 8).add (hu.sqrt.sqrt.sqrt.const_mul 40000000032))
  have h1 := h0.div (hM.sub hm) (sub_pos.mpr h).ne'
  rw [zero_div] at h1
  have h2 : Tendsto (fun i => 1 - fixedSat (N i) (m i)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    · filter_upwards [hN.eventually (eventually_gt_atTop 0)] with i hi
      let : NeZero (N i) := ⟨hi.ne'⟩
      exact sub_nonneg.mpr (fixedSat_mem (m i)).2
    filter_upwards [hN.eventually (eventually_gt_atTop 0),hu.eventually (gt_mem_nhds zero_lt_one),
      hM.eventually (gt_mem_nhds hb),hm.eventually_lt hM h]
      with i hi hui hmi hgap
    have hp : 0 < (N i:ℝ) := by exact_mod_cast hi
    apply (le_div_iff₀' (sub_pos.mpr hgap)).mpr
    apply dilute hi _ _ rfl hui.le
    · exact_mod_cast ((div_lt_div_iff_of_pos_right hp).mp hgap).le
    · exact_mod_cast ((div_lt_iff₀ hp).mp hmi).le
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub h2

theorem floor_density {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => (⌊a*n⌋₊:ℝ)/n) atTop (𝓝 a) :=
  (tendsto_nat_floor_mul_div_atTop ha).comp tendsto_natCast_atTop_atTop

/-- A vanishing Poisson energy at b implies satisfiability with high
probability along *every* fixed-count sequence at a strictly lower a. -/
theorem strict_lower {m : ℕ → ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < 8)
    (hm : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 a))
    (hz : Tendsto (fun n => energy n b) atTop (𝓝 0)) :
    Tendsto (fun n => fixedSat n (m n)) atTop (𝓝 1) := by
  have h := ha.trans hab.le
  exact dilute_limit hab hb tendsto_id hm (floor_density h)
    ((tendsto_energy_iff h tendsto_id (floor_density h)).mp hz)

#print axioms dilute
#print axioms strict_lower

end Response.SATModel
