module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostLongCoeff
public import BookPrivateCavitySameMStaticTrueDegreeGateTemporalBudget
@[expose] public section

/-! Source only. Crude tilted clock budget on the complete native
middle atlas, including all repeated or old-alias histories. -/
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Filter Set JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open scoped Classical BigOperators ENNReal Topology
noncomputable section

theorem degree_gate_all_native_long_middle_abs_coarse (N d q J L : ℕ) (G : Graph)
    (s h : ℝ) (a : ℝ≥0∞) [Fact (a≤1)]
    (hs : s∈Set.Icc 0 1) (hh : 0<h) (hL : (L:ℝ)≤3*h)
    (hCal : DegreeGatePhysicalRowCal N q G a h 2)
    (hRow : ∀ x y,((liveProposals (physicalCompleteOffers N) G).filter
      fun t=>canonicalEdge x y∈t.edges).card≤L) :
    degreeGateNativeLongMiddleAbs N d q J G s a.toReal ≤
      16*degreeGateModelQ h s*(N:ℝ)^2*(L:ℝ)*(1/2:ℝ)^J*
        Real.exp (96*degreeGateNormHorizon h) := by
  let A := (range (2*d+1)).filter (fun m=>J < m)
  let C := 8*degreeGateModelQ h s*(N:ℝ)^2*(L:ℝ)
  let F := fun m k l => (12:ℝ)^m*((2:ℝ)^m*h^m*degreeGateForkMass h l (m-k-l) k 1)
  have hQ : 0≤degreeGateModelQ h s := by unfold degreeGateModelQ; positivity
  have hC : 0≤C := by dsimp [C]; positivity
  apply le_trans (b:=C*(∑ m∈A,∑ k∈range (m+1),∑ l∈range (m-k+1),F m k l))
  · unfold degreeGateNativeLongMiddleAbs
    simp only [mul_sum]
    apply sum_le_sum
    intro m hm
    apply sum_le_sum
    intro k hk
    apply sum_le_sum
    intro l hl
    have hkM : k ≤ m := Nat.le_of_lt_succ (mem_range.mp hk)
    have hlM : l ≤ m-k := Nat.le_of_lt_succ (mem_range.mp hl)
    have hFork := degree_gate_fork_mass_pos h hh l (m-k-l) k
    split_ifs with hGood
    · let U := degreeGateNativeMarkedSector N d (k+l) (m-l) k G
      let B := 2*((2:ℝ)^(1+2*m)*degreeGateModelQ h s*degreeGateForkMass h l (m-k-l) k 1)
      have hB : 0≤B := by dsimp [B]; positivity
      have hSum : degreeGateNativeSectorAbs N d (k+l) (m-l) k G s a.toReal≤B*U.card := by
        unfold degreeGateNativeSectorAbs
        calc
          _ ≤ ∑ z∈U,B := by
            apply sum_le_sum
            intro z hz
            have H0 := degree_gate_native_sector_coefficient_bound N d q (k+l) (m-l) k
              G s h 2 a hs hh (by norm_num) hGood.1 hGood.2 hCal z hz
            simpa only [B,show (k+l)+(m-l-k)=m by omega,Nat.add_sub_cancel_left,
              show m-l-k=m-k-l by omega,show k+l+(m-k-l)=m by omega] using H0
          _ = _ := by simp [mul_comm]
      have hCt : (U.card:ℝ)≤(N:ℝ)^2*2^(m+1)*(L:ℝ)^(m+1) := by
        have H0 := degree_gate_native_sector_crude_count N d (k+l) (m-l) k L G (Nat.le_add_right _ _) hRow
        rw [show (k+l)+(m-l-k)=m by omega] at H0
        exact_mod_cast H0
      have hCt' : (U.card:ℝ)≤(N:ℝ)^2*2^(m+1)*((L:ℝ)*(3*h)^m) := by
        refine hCt.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg L) hL _) (Nat.cast_nonneg L)
      refine hSum.trans ((mul_le_mul_of_nonneg_left hCt' hB).trans_eq ?_)
      dsimp [B,F,C]
      rw [pow_add (2:ℝ) 1 (2*m),pow_one,pow_mul (2:ℝ) 2 m,pow_succ (2:ℝ) m,mul_pow]
      rw [show (2:ℝ)^2=4 by norm_num,show (12:ℝ)^m=(4:ℝ)^m*(3:ℝ)^m by rw [←mul_pow]; norm_num]
      ring
    · dsimp [C,F]
      positivity
  · let S := degreeGateNormHorizon h
    have hS : 0≤S := (degree_gate_normal_horizon_pos h hh).le
    have hF :
        (∑ m∈A,∑ k∈range (m+1),∑ l∈range (m-k+1),F m k l)≤
          2*∑ m∈A,(4*(12*S))^m/(m.factorial:ℝ) := by
      rw [mul_sum]
      apply sum_le_sum
      intro m _
      simp only [F,←mul_sum (a:=(12:ℝ)^m)]
      refine (mul_le_mul_of_nonneg_left (degree_gate_fixed_fork_time h hh m)
        (show 0≤(12:ℝ)^m by positivity)).trans_eq ?_
      rw [show 4*(12*S)=12*(4*S) by ring,mul_pow (12:ℝ) (4*S) m]
      unfold S
      ring
    have hT := degree_gate_two_arm_tail A J (12*S) (by positivity)
      (fun m hm=>(mem_filter.mp hm).2.le)
    have H := hF.trans (mul_le_mul_of_nonneg_left hT (by norm_num : (0:ℝ)≤2))
    refine (mul_le_mul_of_nonneg_left H hC).trans_eq ?_
    unfold C
    rw [show 8*(12*S)=96*degreeGateNormHorizon h by unfold S; ring]
    ring

#print axioms degree_gate_all_native_long_middle_abs_coarse
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
