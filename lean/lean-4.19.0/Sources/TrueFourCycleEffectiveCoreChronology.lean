module

public import TrueFourCycleEffectiveTetraLifetimeMass
@[expose] public section

/-! Chronological core with deterministic private lifetimes. A gate
removes its resources only if they are still alive both externally
and in the core. This convention works with a genuine removed
prefix and is not a replacement of shared marks by independent
per-query copies. -/
namespace JSP960.TrueFourCycle
open scoped List
noncomputable section

variable {G V : Type*} [DecidableEq V]

def effectiveCoreJump (support : G → Finset V) (bare : G → Bool)
    (live : Finset V) (g : G) : Finset V :=
  if bare g && decide (support g ⊆ live) then live \ support g else live

def effectiveCoreRun (support : G → Finset V) (bare : G → Bool)
    (live : Finset V) (order : List G) : Finset V :=
  order.foldl (effectiveCoreJump support bare) live

theorem effectiveCoreRun_append (support : G → Finset V) (bare : G → Bool)
    (live : Finset V) (X Y : List G) :
    effectiveCoreRun support bare live (X++Y) =
      effectiveCoreRun support bare (effectiveCoreRun support bare live X) Y :=
  List.foldl_append ..

theorem effectiveCoreRun_root_untouched (support : G → Finset V) (bare : G → Bool)
    (live : Finset V) (order : List G) (root : V)
    (h : ∀ g ∈ order, root ∉ support g) :
    root ∈ effectiveCoreRun support bare live order ↔ root ∈ live := by
  induction order generalizing live with
  | nil => rfl
  | cons g gs ih =>
    change root ∈ effectiveCoreRun support bare (effectiveCoreJump support bare live g) gs ↔ _
    rw [ih _ (fun a ha => h a (List.mem_cons_of_mem _ ha))]
    unfold effectiveCoreJump
    split
    · simp [h g List.mem_cons_self]
    · rfl

theorem effectiveCoreRun_unique_root_gate (support : G → Finset V) (bare : G → Bool)
    (live : Finset V) (before after : List G) (g : G) (root : V)
    (hRoot : root ∈ support g)
    (hBefore : ∀ f ∈ before, root ∉ support f)
    (hAfter : ∀ f ∈ after, root ∉ support f) :
    root ∈ effectiveCoreRun support bare live (before++g::after) ↔
      root ∈ live ∧ ¬ (bare g = true ∧ support g ⊆ effectiveCoreRun support bare live before) := by
  rw [effectiveCoreRun_append]
  change root ∈ effectiveCoreRun support bare
    (effectiveCoreJump support bare (effectiveCoreRun support bare live before) g) after ↔ _
  rw [effectiveCoreRun_root_untouched _ _ _ _ _ hAfter]
  unfold effectiveCoreJump
  split
  · rename_i h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    simp [hRoot,h.1,h.2]
  · rename_i h
    have hh : ¬ (bare g = true ∧ support g ⊆ effectiveCoreRun support bare live before) := by
      rintro ⟨hB,hS⟩
      exact h (by simp [hB,hS])
    simp only [hh,not_false_eq_true,and_true]
    exact effectiveCoreRun_root_untouched _ _ _ _ _ hBefore

def effectiveScheduledBefore (clock : G → ℝ) (t : ℝ) (order : List G) : List G :=
  order.filter (fun g => decide (clock g < t))

theorem effectiveChronological_prefix_at_mark (clock : G → ℝ)
    (before after : List G) (g : G)
    (hOrd : (before++g::after).Pairwise (fun f h => clock f < clock h)) :
    effectiveScheduledBefore clock (clock g) (before++after) = before := by
  unfold effectiveScheduledBefore
  rw [List.filter_append]
  have hB : ∀ f ∈ before, decide (clock f < clock g) = true :=
    fun f hf => decide_eq_true ((List.pairwise_append.mp hOrd).2.2 f hf g List.mem_cons_self)
  have hA : ∀ f ∈ after, ¬ decide (clock f < clock g) = true := by
    intro f hf hg
    have hh := (List.pairwise_cons.mp (List.pairwise_append.mp hOrd).2.1).1 f hf
    exact lt_asymm (of_decide_eq_true hg) hh
  rw [List.filter_eq_self.mpr hB,List.filter_eq_nil_iff.mpr hA,List.append_nil]

theorem effectiveChronological_cut_split (clock : G → ℝ) (t : ℝ)
    (before after : List G) (g : G) (hTime : clock g < t)
    (hOrd : (before++g::after).Pairwise (fun f h => clock f < clock h)) :
    effectiveScheduledBefore clock t (before++g::after) =
      before ++ g::effectiveScheduledBefore clock t after := by
  unfold effectiveScheduledBefore
  rw [List.filter_append,List.filter_cons,ite_eq_left (decide_eq_true hTime)]
  rw [List.filter_eq_self.mpr]
  intro f hf
  exact decide_eq_true (((List.pairwise_append.mp hOrd).2.2 f hf g List.mem_cons_self).trans hTime)

end
end JSP960.TrueFourCycle
