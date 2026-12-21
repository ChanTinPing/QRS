module

public import SATReverseQueueRouteCredit
public import SATReverseHistoryFibreKL
@[expose] public section

/-! Route-pay the genuine KL history, not merely an abstract nonnegative
queue score. The only substantive remaining input here is a local charge
for the chosen comparison kernel at the original histories. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory BigOperators
open Set Filter MeasureTheory ProbabilityTheory InformationTheory Finset
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport
variable {J : Type} [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]

theorem native_queue_step_kl_of_path (W : ActualWordSides J) (D : ℕ) (root : NativeQueueJob J)
    (L : ∀ j,Kernel (LiveHistory (NativeQueueLetter J) j) (NativeQueueLetter J))
    [∀ j,IsMarkovKernel (L j)] (F : ∀ b,WordPath J root.label b→ℝ≥0∞) (j : ℕ)
    (hLocal : ∀ᵐ h ∂markedTrace (nativeQueueKernel W D root) j,
      klDiv (nativeQueueKernel W D root j h) (L j h) ≤
         nativeHeadCost F (replayNativePathQueue D root j h)) :
    paidHistoryStep (nativeQueueKernel W D root) L j ≤
      ∫⁻ h,nativeHeadCost F (replayNativePathQueue D root j h)
        ∂markedTrace (nativeQueueKernel W D root) j := by
  let K := nativeQueueKernel W D root
  let μ := markedTrace K j
  let f := fun h=>nativeHeadCost F (replayNativePathQueue D root j h)
  change klDiv (μ ⊗ₘ K j) (μ ⊗ₘ L j)≤∫⁻ h,f h ∂μ
  by_cases hTop : (∫⁻ h,f h ∂μ)=∞
  · rw [hTop]
    exact le_top
  · have hFin := ae_lt_top (μ:=μ) (measurable_of_countable f) hTop
    have hAC : ∀ᵐ h ∂μ,K j h ≪ L j h := by
      filter_upwards [hFin,hLocal] with h hh hK
      exact (klDiv_ne_top_iff.mp ((hK.trans_lt hh).ne)).1
    rw [sharedPrefix_kl μ (K j) (L j) hAC]
    exact lintegral_mono_ae hLocal

theorem native_queue_path_KL (W : ActualWordSides J) (D : ℕ) (root : NativeQueueJob J)
    (L : ∀ j,Kernel (LiveHistory (NativeQueueLetter J) j) (NativeQueueLetter J))
    [∀ j,IsMarkovKernel (L j)] (F : ∀ b,WordPath J root.label b→ℝ≥0∞) (n : ℕ)
    (hLocal : ∀ j<n,∀ᵐ h ∂markedTrace (nativeQueueKernel W D root) j,
      klDiv (nativeQueueKernel W D root j h) (L j h) ≤
        nativeHeadCost F (replayNativePathQueue D root j h)) :
    klDiv (markedTrace (nativeQueueKernel W D root) n) (markedTrace L n) ≤
      ∑ j∈range n,∫⁻ h,nativeHeadCost F (replayNativePathQueue D root j h)
        ∂markedTrace (nativeQueueKernel W D root) j := by
  rw [markedTrace_kl_sum]
  exact sum_le_sum (fun j hj=>native_queue_step_kl_of_path W D root L F j (hLocal j (mem_range.1 hj)))

theorem native_queue_aggregate_KL_reverse (W : ActualWordSides J) (D R n : ℕ) (s : Bool)
    (L : J→∀ j,Kernel (LiveHistory (NativeQueueLetter J) j) (NativeQueueLetter J))
    [∀ a j,IsMarkovKernel (L a j)] (F : ∀ a b,WordPath J a b→ℝ≥0∞)
    (hLocal : ∀ a,∀ j<n,∀ᵐ h ∂markedTrace (nativeQueueKernel W D ⟨[],R,s,a⟩) j,
      klDiv (nativeQueueKernel W D ⟨[],R,s,a⟩ j h) (L a j h) ≤
        nativeHeadCost (F a) (replayNativePathQueue D ⟨[],R,s,a⟩ j h)) :
    (∑' a : J,W.portMass a*
      klDiv (markedTrace (nativeQueueKernel W D ⟨[],R,s,a⟩) n) (markedTrace (L a) n)) ≤
    ∑ k∈range (R+1),∑' b : J,W.portMass b*
      actualRouteRead W (nativeAlternating k s).reverse b (fun a q=>F a b q.reverse) :=
  ((_root_.tsum_le_tsum (α := ENNReal)) (fun a=>mul_le_mul_right
    (native_queue_path_KL W D ⟨[],R,s,a⟩ (L a) (F a) n (hLocal a)) _)).trans
  (native_queue_original_root_paid_reverse W D R n s F)

#print axioms native_queue_step_kl_of_path
#print axioms native_queue_aggregate_KL_reverse
end Response.SATModel.ReverseReport
