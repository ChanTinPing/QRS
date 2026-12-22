module

public import CriticalQueryTrueResidualForestFirstObstruction
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Reference
noncomputable section
universe u
variable {X : Type u} [DecidableEq X] [Fintype X]

theorem forest_local_exact_row_obstruction (H : Finset X) (G : SimpleGraph X) [DecidableRel G.Adj]
    (D Δ B ε : ℝ) (p : Option X) (S : Finset X) (law : FiniteLaw X)
    (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hp : p.elim True (fun x=>x∈H))
    (hmin : ∀ x ∈ H,D/2≤forestHostDegree H (forestAdjMatrix G) x)
    (hDeg : ∀ x,degreeReal G x≤Δ) (hCodeg : ∀ x z,x≠z → codegreeOff G x z≤B)
    (hERoot : (Δ+1)*(3/(H.card:ℝ))≤ε) (hEChild : (B+1)*(6/D)≤ε) (hε : 0≤ε)
    (hLaw : ∀ x ∈ forestAllowed H G p,law.mass x≤3/((forestAllowed H G p).card:ℝ))
    (hSup : ∀ x ∉ forestAllowed H G p,law.mass x=0) :
    eventProb law (forestLocalObstruction G p S) ≤ (S.card:ℝ)*ε := by
  classical
  cases p with
  | none =>
    have hAllowed : forestAllowed H G none = H := by
      apply Finset.filter_eq_self.mpr
      intro x _
      trivial
    rw [hAllowed] at hLaw hSup
    have hDom : ∀ x,law.mass x≤3/(H.card:ℝ) := by
      intro x
      by_cases hx : x∈H
      · exact hLaw x hx
      · rw [hSup x hx]; positivity
    refine (forest_root_row_obstruction G law S (3/(H.card:ℝ)) Δ (by positivity)
      hDom (fun z hz=>hDeg z)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hERoot (Nat.cast_nonneg _)
  | some x =>
    have hx : x∈H := hp
    let F := forestAllowed H G (some x)
    have hDom : ∀ y,G.Adj x y → law.mass y≤6/D := by
      intro y hy
      by_cases hF : y∈F
      · refine (hLaw y hF).trans ?_
        change 3/(F.card:ℝ)≤6/D
        rw [forest_allowed_some_card H G x]
        exact (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤3) (half_pos hD) (hmin x hx)).trans_eq (by ring)
      · rw [hSup y hF]; positivity
    have hZero : ∀ y,¬G.Adj x y → law.mass y=0 := by
      intro y hy
      apply hSup
      unfold forestAllowed
      exact fun hz=>hy (mem_filter.mp hz).2
    have hB : ∀ z∈S.erase x,codegreeOff G x z≤B :=
      fun z hz=>hCodeg x z (ne_of_mem_erase hz).symm
    refine (forest_child_row_obstruction G law x (S.erase x) (by simp) (6/D) B
      (by positivity) hDom hZero hB).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hEChild (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast card_erase_le : ((S.erase x).card:ℝ)≤(S.card:ℝ)) hε)

end
end JSP960.CriticalQuery.FixedSample
