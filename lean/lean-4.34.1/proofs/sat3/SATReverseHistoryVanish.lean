module

public import SATReversePaidVolumes
@[expose] public section

/-! The actual vs concealed marked history price vanishes. This
is uniform in the queue's depth, degree guard and finite trace length.
It is a KL statement about the two samplers, *not* an assertion that
the sampled words themselves have lost their parent labels. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory Topology
open MeasureTheory ProbabilityTheory InformationTheory Filter Finset
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def samplerEnvelope (n : ℕ) :=
  (∑' s,signIntensity s) *
    (visibleVariableBill n (remainEven n) (remainOdd n) +
      (visiblePairBase n + 2 * visibleClauseArmBill n (remainEven n) (remainOdd n)))

theorem paidAncestor_total (n : ℕ) :
    (∑' k,∑' t,paidAncestor n k t)≤samplerEnvelope n := by
  rw [(_root_.tsum_comm (α := ENNReal)),(_root_.tsum_prod' (α := ENNReal))]
  have he (s : Bool) :
      (∑' j : VariableLabel n × ClauseLabel n,∑' k,paidAncestor n k (s,j)) =
        signIntensity s * ((∑' a,∑' c,∑' k,directLevel n k a c) +
          (∑' a,∑' c,∑' k,pairLevel n a c k)) := by
    rw [(_root_.tsum_prod' (α := ENNReal))]
    simp only [paidAncestor,ENNReal.tsum_mul_left,(_root_.tsum_add (α := ENNReal))]
  simp_rw [he]
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul' le_rfl (add_le_add (directLevel_total n) (pairLevel_total n))

theorem samplerEnvelope_tendsto : Tendsto samplerEnvelope atTop (𝓝 0) := by
  have he := visibleVariableBill_tendsto remainEven remainOdd
  have hh := visibleClauseArmBill_tendsto remainEven remainOdd
  have hr := ENNReal.Tendsto.const_mul (a:=2) hh (Or.inr (by norm_num))
  have hM : (∑' s,signIntensity s)≠∞ := by
    unfold signIntensity
    rw [ENNReal.tsum_mul_left,countableMass_sum,measure_univ,mul_one]
    exact ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  have h := ENNReal.Tendsto.const_mul (a:=∑' s,signIntensity s)
    (he.add (visiblePairBase_tendsto.add hr)) (Or.inr hM)
  unfold samplerEnvelope
  simpa only [mul_zero,add_zero] using h

def realHistoryPrice (n D R j : ℕ) (s : Bool) :=
  let W := nativeLiteralWordSides n
  let C := physicalWordComparison n s (ancestorCuts n)
  ∑' a,W.portMass a * klDiv (markedTrace (nativeQueueKernel W D ⟨[],R,s,a⟩) j)
        (markedTrace (comparedQueueKernel W C D R s a) j)

theorem realHistoryPrice_le (n D R j : ℕ) (s : Bool) :
    realHistoryPrice n D R j s ≤ samplerEnvelope n := by
  refine (physicalHistory_actualCharge n D R j s (ancestorCuts n)).trans ?_
  refine (sum_le_sum (s:=range (R+1)) fun k _=>actualAddressBill_sum n k s).trans ?_
  exact ((_root_.sum_le_tsum (α := ENNReal)) _).trans (paidAncestor_total n)

theorem realHistoryPrice_vanish (D R j : ℕ→ℕ) (s : ℕ→Bool) :
    Tendsto (fun n=>realHistoryPrice n (D n) (R n) (j n) (s n)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds samplerEnvelope_tendsto
    (fun _=>bot_le) (fun n=>realHistoryPrice_le n (D n) (R n) (j n) (s n))

#print axioms realHistoryPrice_le
#print axioms realHistoryPrice_vanish
end Response.SATModel.ReverseReport
