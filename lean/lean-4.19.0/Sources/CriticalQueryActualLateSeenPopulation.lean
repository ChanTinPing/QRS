module

public import CriticalQueryPopulationExposureCap
public import CriticalQueryPhysicalPairReplayLedger
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem actual_late_seen_population_L1
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V)
    (W r C : ℕ) (d : V) (h : List (IntegerAction W×OrderedArrival W V))
    (hLedger : PairReplayLedger G T W d r C h)
    (B μ : ℝ) (hB : 0≤B) (hCode : ∀ x y,x≠y→codegreeOff G y x≤B) :
    let S := orderedFineCursor G T W h
    let j : ℝ := S.state.processed.card
    |(Fintype.card V:ℝ)-S.state.unseen.card-j*μ| ≤
      j^2*B/2+S.state.roots.card+∑ x∈S.state.processed,|degreeReal G x-μ| := by
  dsimp only
  let S := orderedFineCursor G T W h
  let D := S.state.processed
  let R := S.state.roots
  let E := (Fintype.card V:ℝ)-S.state.unseen.card
  let M := ∑ x∈D,degreeReal G x
  have h₁ := finite_neighborhood_union_error G univ D R B hB hCode
  rw [←hLedger.unseen,card_univ,Nat.cast_sub (card_le_univ _)] at h₁
  have h₂ : |M-(D.card:ℝ)*μ|≤∑ x∈D,|degreeReal G x-μ| := by
    unfold M
    rw [←nsmul_eq_mul,←sum_const,←sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  change |E-(D.card:ℝ)*μ|≤_ 
  have hp : |E-(D.card:ℝ)*μ|≤|E-M|+|M-(D.card:ℝ)*μ| := by
    simpa only [sub_add_sub_cancel] using abs_add_le (E-M) (M-(D.card:ℝ)*μ)
  exact hp.trans ((add_le_add h₁ h₂))

theorem real_three_nonneg_sum_square (a b c : ℝ) : (a+b+c)^2≤3*(a^2+b^2+c^2) := by
  nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]

theorem actual_late_seen_population_L2
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V)
    (W r C : ℕ) (d : V) (h : List (IntegerAction W×OrderedArrival W V))
    (hLedger : PairReplayLedger G T W d r C h)
    (B μ : ℝ) (hB : 0≤B) (hCode : ∀ x y,x≠y→codegreeOff G y x≤B) :
    let S := orderedFineCursor G T W h
    let j : ℝ := S.state.processed.card
    ((Fintype.card V:ℝ)-S.state.unseen.card-j*μ)^2≤
      3*((j^2*B/2)^2+(S.state.roots.card:ℝ)^2+j*(∑ x∈S.state.processed,(degreeReal G x-μ)^2)) := by
  dsimp only
  let S := orderedFineCursor G T W h
  let j : ℝ := S.state.processed.card
  let X := (Fintype.card V:ℝ)-S.state.unseen.card-j*μ
  let U := ∑ x∈S.state.processed,|degreeReal G x-μ|
  have h₁ := actual_late_seen_population_L1 G T W r C d h hLedger B μ hB hCode
  change |X|≤j^2*B/2+S.state.roots.card+U at h₁
  have hh := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  rw [sq_abs] at hh
  have h₂ : U^2≤j*(∑ x∈S.state.processed,(degreeReal G x-μ)^2) := by
    have H := Finset.sum_mul_sq_le_sq_mul_sq S.state.processed
      (fun _ : V=>(1:ℝ)) (fun x=>|degreeReal G x-μ|)
    simpa [U,j,sq_abs,pow_two] using H
  refine hh.trans ((real_three_nonneg_sum_square _ _ _).trans ?_)
  exact mul_le_mul_of_nonneg_left (add_le_add_right h₂ _) (by norm_num)

#print axioms actual_late_seen_population_L2
end
end JSP960.CriticalQuery.FixedSample
