module

public import CriticalQueryTrueResidualForestActualOriginalNativeEnergyWeighted
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable FIFO Poissonization
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Unnormalised first-empty-stop cost on the same actual original sample. -/
def originalStoppedCost (G : SimpleGraph X) [DecidableRel G.Adj]
    (r W K N : ℕ) (hr : r≤(univ : Finset X).card)
    (guard : (j : ℕ)→Path (IntegerAction W×OrderedArrival W X) j→Prop)
    (f : Finset X→ℝ) : ℝ :=
  let T := initCanonical univ r hr
  ∑ j∈range (N+1),pathMean (orderedTrueTape G W j T)
    (fun w=>if firstLateEmpty K j (mapPath Prod.fst j w)=some j ∧ guard j w then
      let F := orderedForwardCursor G W j T w
      pathMean (retainedSliceLaw F.state.unseen F.quota F.valid)
        (fun S=>f (F.state.processed∪S)) else 0)

theorem original_stopped_cost_mono (G : SimpleGraph X) [DecidableRel G.Adj]
    (r W K N : ℕ) (hr : r≤(univ : Finset X).card)
    (guard : (j : ℕ)→Path (IntegerAction W×OrderedArrival W X) j→Prop)
    (f g : Finset X→ℝ) (hfg : ∀ S,f S≤g S) :
    originalStoppedCost G r W K N hr guard f≤originalStoppedCost G r W K N hr guard g := by
  unfold originalStoppedCost
  apply sum_le_sum
  intro j _
  unfold pathMean
  apply sum_le_sum
  intro w _
  dsimp only
  apply mul_le_mul_of_nonneg_left _ (FiniteLaw.nonneg _ _)
  split_ifs
  · apply sum_le_sum
    intro S _
    exact mul_le_mul_of_nonneg_left (hfg _) (FiniteLaw.nonneg _ _)
  · rfl

theorem original_stopped_cost_smul_add (G : SimpleGraph X) [DecidableRel G.Adj]
    (r W K N : ℕ) (hr : r≤(univ : Finset X).card)
    (guard : (j : ℕ)→Path (IntegerAction W×OrderedArrival W X) j→Prop)
    (c : ℝ) (f g : Finset X→ℝ) :
    originalStoppedCost G r W K N hr guard (fun S=>c*f S+g S)=
      c*originalStoppedCost G r W K N hr guard f+originalStoppedCost G r W K N hr guard g := by
  unfold originalStoppedCost
  rw [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold pathMean
  rw [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro w _
  dsimp only
  split_ifs
  · simp_rw [mul_add,sum_add_distrib,mul_sum]
    rw [mul_add]
    simp_rw [mul_sum]
    congr 1
    apply sum_congr rfl
    intro S _
    ring
  · ring

theorem original_stopped_cost_const_le (G : SimpleGraph X) [DecidableRel G.Adj]
    (r W K N : ℕ) (hr : r≤(univ : Finset X).card) (hN : N≤r) (x₀ : X)
    (hCap : ∀ x,(hostHits G x (univ : Finset X)).card≤W+2)
    (guard : (j : ℕ)→Path (IntegerAction W×OrderedArrival W X) j→Prop)
    (c : ℝ) (hc : 0≤c) :
    originalStoppedCost G r W K N hr guard (fun _=>c)≤c := by
  refine (native_stop_original_uniform_guard_once G r W K N hr hN x₀ hCap guard
    (fun _=>c) (fun _=>hc)).trans ?_
  rw [sliceMean_const _ _ hr]

theorem original_stopped_cost_loopless (G : SimpleGraph X) [DecidableRel G.Adj]
    (r W K N : ℕ) (hr : r≤(univ : Finset X).card) (hN : N≤r) (x₀ : X)
    (hCap : ∀ x,(hostHits G x (univ : Finset X)).card≤W+2)
    (guard : (j : ℕ)→Path (IntegerAction W×OrderedArrival W X) j→Prop)
    (R x : ℝ) (hR : 0≤R) (Q : Finset X→ℝ)
    (ε : ℝ) (hQ : originalStoppedCost G r W K N hr guard (fun S=>R*(Q S)^2)≤ε) :
    originalStoppedCost G r W K N hr guard (fun S=>R*(Q S+x)^2)≤2*ε+2*R*x^2 := by
  have h := original_stopped_cost_mono G r W K N hr guard
    (fun S=>R*(Q S+x)^2) (fun S=>2*(R*(Q S)^2)+2*R*x^2) (by
      intro S
      have h1 : (Q S+x)^2≤2*(Q S)^2+2*x^2 := by nlinarith only [sq_nonneg (Q S-x)]
      exact (mul_le_mul_of_nonneg_left h1 hR).trans_eq (by ring))
  rw [original_stopped_cost_smul_add] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hQ (by norm_num))
    (original_stopped_cost_const_le G r W K N hr hN x₀ hCap guard _ (by positivity)))

#print axioms original_stopped_cost_loopless
end
end JSP960.CriticalQuery.FixedSample


