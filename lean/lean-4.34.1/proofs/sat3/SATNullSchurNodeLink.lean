module

public import SATNullSchurChart
public import SATNullSchurTwoConvex
public import SATNullSchurThreeInterpolation
@[expose] public section

/-! Join the actual node prices to the two scalar Schur checks. -/

noncomputable section
namespace Response.SATSign
open Set

private def nodeKnot2 (row : SchurNullNodeRow) : ℚ×ℚ :=
  ((row.yUnits:ℚ)/10^6,(row.boundUnits:ℚ)/10^7)

private def nodeKnot3 (row : SchurNullNodeRow) : ℕ := 1000000-row.yUnits

private theorem knots2_match :
    nullSchurNodeRows2.map nodeKnot2 ++ [(1,5)]=firstSchurKnot::schurKnots := by decide +kernel

private theorem knots3_match :
    nullSchurNodeRows3.map nodeKnot3=nullSchurThreeNodes := by decide +kernel

private theorem rows2_position : ∀ row∈nullSchurNodeRows2, row.yUnits≤1000000 := by decide +kernel

private theorem rows3_data : ∀ row∈nullSchurNodeRows3, row.yUnits≤1000000 ∧ row.boundUnits=2700000 := by
  decide +kernel

private theorem row_q_mem {row : SchurNullNodeRow} (h : row.yUnits≤1000000) :
    row.q∈Icc (0:ℝ) 1 := by
  have h' : (row.yUnits:ℝ)≤10^6 := by exact_mod_cast h
  unfold SchurNullNodeRow.q
  exact ⟨sub_nonneg.mpr ((div_le_one (by norm_num)).mpr h'),sub_le_self _ (by positivity)⟩

/-- All that remains for the selected second-order scalar test is the
pointwise polynomial price on each proper node's test square. -/
theorem nullSchurTwo_scalar_of_chart_prices
    (prices : ∀ row∈nullSchurNodeRows2, ∀ s∈Icc (0:ℝ) 1, ∀ x∈Icc (0:ℝ) 1,
      nullSchurChartRead false row.q s x≤row.chartPrice s x)
    {p : ℝ} (hp : p∈Icc (0:ℝ) 1) :
    nullSchurTwoCostOf (fun y=>nullSchurTwoResponse (1-y)) p≤nullSchurTwoP p := by
  apply nullSchurTwoResponse_scalar _ hp
  intro k hk hK
  rw [← knots2_match] at hk
  rcases List.mem_append.mp hk with h | h
  · obtain ⟨row,hr,rfl⟩ := List.mem_map.mp h
    have hh := nullSchurNode_response_of_chart row false (Or.inl hr) (row_q_mem (rows2_position row hr))
      (prices row hr)
    change nullSchurTwoResponse row.q≤_ at hh
    simpa only [nodeKnot2,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_intCast,
      SchurNullNodeRow.q] using hh
  · have he := List.mem_singleton.mp h
    subst k
    norm_num at hK

/-- The same reduction for the cubic comparison uses the certified
39-node grid and the analytic endpoint tail. -/
theorem nullSchurThree_scalar_of_chart_prices
    (prices : ∀ row∈nullSchurNodeRows3, ∀ s∈Icc (0:ℝ) 1, ∀ x∈Icc (0:ℝ) 1,
      nullSchurChartRead true row.q s x≤row.chartPrice s x)
    {q : ℝ} (hq : q∈Icc (0:ℝ) 1) :
    nullSchurThreeResponseCost q≤0.9999*nullSchurP₃ q := by
  apply nullSchurThreeResponse_scalar _ hq
  intro n hn
  rw [← knots3_match] at hn
  obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hn
  obtain ⟨hy,hB⟩ := rows3_data row hr
  have hEq : (nodeKnot3 row:ℝ)/10^6=row.q := by
    unfold nodeKnot3 SchurNullNodeRow.q
    rw [Nat.cast_sub hy]
    norm_num
    ring
  have hh := nullSchurNode_response_of_chart row true (Or.inr hr) (row_q_mem hy) (prices row hr)
  change nullSchurThreeResponse row.q≤_ at hh
  rw [hB] at hh
  rw [hEq]
  linarith only [hh]

end Response.SATSign
