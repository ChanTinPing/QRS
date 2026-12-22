module

public import TrueFourCycleEffectiveCoreChronology
@[expose] public section

/-! Native chronological one-gate reduction for an endpoint of an
effective path. No future mark is consulted to decide the child:
its tested state is exactly the remaining scheduled core at the
parent mark, with the parent omitted. The strict inequalities also
handle an observation exactly at the parent time. -/
namespace JSP960.TrueFourCycle
open scoped List
noncomputable section
variable {G V : Type*} [DecidableEq V]

def effectiveBareGate (support : G → Finset V)
    (clock sideDeath : G → ℝ) (death : V → ℝ) (g : G) : Bool := by
  classical
  exact decide (clock g < sideDeath g ∧ ∀ v ∈ support g, clock g < death v)

def effectiveChronologicalAlive (support : G → Finset V)
    (clock sideDeath : G → ℝ) (death : V → ℝ) (live : Finset V)
    (order : List G) (r : V) (t : ℝ) : Prop :=
  t < death r ∧ r ∈
    effectiveCoreRun support (effectiveBareGate support clock sideDeath death)
      live (effectiveScheduledBefore clock t order)

theorem effective_native_endpoint_one_gate
    (support : G → Finset V) (clock sideDeath : G → ℝ) (death : V → ℝ)
    (live : Finset V) (before after : List G) (g : G) (root next : V) (t : ℝ)
    (hOrd : (before++g::after).Pairwise (fun f h => clock f < clock h))
    (hSupp : support g = {root,next}) (hRoot : root ∈ live)
    (hBefore : ∀ f ∈ before, root ∉ support f)
    (hAfter : ∀ f ∈ after, root ∉ support f) :
    effectiveChronologicalAlive support clock sideDeath death live
      (before++g::after) root t ↔
      t < death root ∧ ¬ (clock g < t ∧ clock g < sideDeath g ∧
        effectiveChronologicalAlive support clock sideDeath death live (before++after) next (clock g)) := by
  let bare := effectiveBareGate support clock sideDeath death
  have hRootG : root ∈ support g := by rw [hSupp]; simp
  have hNext : effectiveScheduledBefore clock (clock g) (before++after) = before :=
    effectiveChronological_prefix_at_mark clock before after g hOrd
  by_cases hTime : clock g < t
  · unfold effectiveChronologicalAlive
    rw [effectiveChronological_cut_split clock t before after g hTime hOrd,hNext]
    have hAf : ∀ f ∈ effectiveScheduledBefore clock t after, root ∉ support f := by
      intro f hf
      exact hAfter f (List.mem_of_mem_filter hf)
    change (t < death root ∧ root ∈ effectiveCoreRun support bare live
      (before++g::effectiveScheduledBefore clock t after)) ↔
        (t < death root ∧ ¬ (clock g < t ∧ clock g < sideDeath g ∧
          clock g < death next ∧ next ∈ effectiveCoreRun support bare live before))
    rw [effectiveCoreRun_unique_root_gate support bare live before
      (effectiveScheduledBefore clock t after) g root hRootG hBefore hAf]
    have hRootBefore := (effectiveCoreRun_root_untouched support bare live before root hBefore).mpr hRoot
    constructor
    · rintro ⟨hD,_,hNo⟩
      refine ⟨hD,?_⟩
      rintro ⟨_,hS,hN,hL⟩
      apply hNo
      constructor
      · apply decide_eq_true
        refine ⟨hS,?_⟩
        intro v hv
        rw [hSupp] at hv
        rcases Finset.mem_insert.mp hv with rfl|hv
        · exact hTime.trans hD
        · obtain rfl := Finset.mem_singleton.mp hv
          exact hN
      · intro v hv
        rw [hSupp] at hv
        rcases Finset.mem_insert.mp hv with rfl|hv
        · exact hRootBefore
        · obtain rfl := Finset.mem_singleton.mp hv
          exact hL
    · rintro ⟨hD,hNo⟩
      refine ⟨hD,hRoot,?_⟩
      rintro ⟨hB,hS⟩
      have hL : next ∈ effectiveCoreRun support bare live before := hS (by rw [hSupp]; simp)
      have hB' : clock g < sideDeath g ∧ ∀ v ∈ support g, clock g < death v :=
        of_decide_eq_true hB
      exact hNo ⟨hTime,hB'.1,hB'.2 next (by rw [hSupp]; simp),hL⟩
  · have hCut : effectiveScheduledBefore clock t (before++g::after) =
        effectiveScheduledBefore clock t before ++ effectiveScheduledBefore clock t after := by
      unfold effectiveScheduledBefore
      rw [List.filter_append,List.filter_cons,ite_eq_right (by simp [hTime])]
    have hR : ∀ f ∈ (effectiveScheduledBefore clock t before ++
        effectiveScheduledBefore clock t after), root ∉ support f := by
      intro f hf
      rcases List.mem_append.mp hf with hf|hf
      · exact hBefore f (List.mem_of_mem_filter hf)
      · exact hAfter f (List.mem_of_mem_filter hf)
    unfold effectiveChronologicalAlive
    rw [hCut,effectiveCoreRun_root_untouched _ _ _ _ _ hR]
    simp [hRoot,hTime]

end
end JSP960.TrueFourCycle
