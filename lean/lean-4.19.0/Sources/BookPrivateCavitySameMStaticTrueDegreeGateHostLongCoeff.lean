module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostLongCount
public import BookPrivateCavitySameMStaticTrueDegreeGateHostTemporalDeepSum
public import BookPrivateCavitySameMStaticTrueDegreeGateHostAbsWindow
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Filter Set JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open scoped Classical BigOperators ENNReal Topology
noncomputable section

def degreeGateNativeLongMiddleAbs (N d q J : ℕ) (G : Graph) (s a : ℝ) : ℝ :=
  ∑ m∈(range (2*d+1)).filter (fun m=>J<m), ∑ k∈range (m+1),∑ l∈range (m-k+1),
    if q+(k+l)+1≤d ∧ q+(m-l)+1≤d then
      degreeGateNativeSectorAbs N d (k+l) (m-l) k G s a
    else 0

theorem degree_gate_native_long_middle_abs (N d q J L : ℕ) (G : Graph)
    (s h H ζ η : ℝ) (a : ℝ≥0∞) [Fact (a≤1)]
    (hs : s∈Set.Icc 0 1) (hh : 0<h) (hH : 0≤H)
    (hζ : 0≤ζ) (hη : 0≤η) (hHZ : H^2=1+ζ) (hLη : (L:ℝ)=h*(1+η))
    (hSmall : degreeGateNormHorizon h*(ζ+η+ζ*η)≤1)
    (hCal : DegreeGatePhysicalRowCal N q G a h H)
    (hRow : ∀ x y,((liveProposals (physicalCompleteOffers N) G).filter
      fun t=>canonicalEdge x y∈t.edges).card≤L) :
    degreeGateNativeLongMiddleAbs N d q J G s a.toReal ≤
      16*Real.exp 16*H*degreeGateModelQ h s*(N:ℝ)^2*(L:ℝ)*(1/2:ℝ)^J*(1+2*h)^8 := by
  let A := (range (2*d+1)).filter (fun m=>J<m)
  let C := 4*H*degreeGateModelQ h s*(N:ℝ)^2*(L:ℝ)
  let F := fun m k l => ((1+ζ)*(1+η))^m*((2:ℝ)^m*h^m*degreeGateForkMass h l (m-k-l) k 1)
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
    have hkM : k≤m := Nat.le_of_lt_succ (mem_range.mp hk)
    have hlM : l≤m-k := Nat.le_of_lt_succ (mem_range.mp hl)
    have hFork := degree_gate_fork_mass_pos h hh l (m-k-l) k
    split_ifs with hGood
    · let U := degreeGateNativeMarkedSector N d (k+l) (m-l) k G
      let B := 2*(H^(1+2*m)*degreeGateModelQ h s*degreeGateForkMass h l (m-k-l) k 1)
      have hB : 0≤B := by dsimp [B]; positivity
      have hSum : degreeGateNativeSectorAbs N d (k+l) (m-l) k G s a.toReal≤B*U.card := by
        unfold degreeGateNativeSectorAbs
        calc
          _ ≤ ∑ z∈U,B := by
            apply sum_le_sum
            intro z hz
            have H0 := degree_gate_native_sector_coefficient_bound N d q (k+l) (m-l) k
              G s h H a hs hh hH hGood.1 hGood.2 hCal z hz
            simpa only [B,show (k+l)+(m-l-k)=m by omega,Nat.add_sub_cancel_left,
              show m-l-k=m-k-l by omega,show k+l+(m-k-l)=m by omega] using H0
          _ = _ := by simp [mul_comm]
      have hCt : (U.card:ℝ)≤(N:ℝ)^2 * 2^(m+1)*(L:ℝ)^(m+1) := by
        have H0 := degree_gate_native_sector_crude_count N d (k+l) (m-l) k L G (Nat.le_add_right _ _) hRow
        rw [show (k+l)+(m-l-k)=m by omega] at H0
        exact_mod_cast H0
      refine hSum.trans ((mul_le_mul_of_nonneg_left hCt hB).trans_eq ?_)
      dsimp [B,F,C]
      rw [pow_add H 1 (2*m),pow_one,pow_mul H 2 m,hHZ,pow_succ (L:ℝ),pow_succ (2:ℝ),hLη,mul_pow,mul_pow]
      ring
    · dsimp [C,F]
      positivity
  · have hT := degree_gate_perturbed_fork_time_tail h hh A J
      (fun m hm => (mem_filter.mp hm).2.le) ζ η hζ hη hSmall
    refine (mul_le_mul_of_nonneg_left hT hC).trans_eq ?_
    dsimp [C]
    ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
