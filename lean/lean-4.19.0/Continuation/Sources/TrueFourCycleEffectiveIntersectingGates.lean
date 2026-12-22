module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
@[expose] public section

/-! A finite family of pairwise-intersecting gates subject to
independent (or deterministic) outside port deaths. The statement
is pathwise and requires no probabilistic tie-break. The backward
readout with sufficient depth agrees with the single greedy winner.
This covers the three enabled faces of a tetrahedron. -/
namespace JSP960.TrueFourCycle
noncomputable section

variable {I E : Type*} [Fintype I] [DecidableEq E]

def liveGate (A : I→Finset E) (mark : I→ℝ) (death : E→ℝ) (i : I) : Prop :=
  ∀ e∈A i,mark i<death e

def winsGate (A : I→Finset E) (mark : I→ℝ) (death : E→ℝ) (i : I) : Prop :=
  liveGate A mark death i ∧ ∀ j,liveGate A mark death j→mark i≤mark j

def pastGateCount (mark : I→ℝ) (s : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i=>mark i<s)).card

theorem past_gate_count_strict (mark : I→ℝ) (i : I) {s : ℝ} (ht : mark i<s) :
    pastGateCount mark (mark i)<pastGateCount mark s := by
  classical
  unfold pastGateCount
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_,?_⟩
  · intro j hj
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hj ⊢
    exact hj.trans ht
  · intro h
    have hi : i∈Finset.univ.filter (fun j=>mark j<s) := by simpa using ht
    have hi' : i∈Finset.univ.filter (fun j=>mark j<mark i) := h.symm ▸ hi
    exact (lt_irrefl _) ((Finset.mem_filter.mp hi').2)

omit [DecidableEq E] in
theorem eligible_named_has_winner (A : I→Finset E) (mark : I→ℝ) (death : E→ℝ)
    (i : I) (hi : liveGate A mark death i) :
    ∃ j,winsGate A mark death j ∧ mark j≤mark i := by
  classical
  let S := Finset.univ.filter (liveGate A mark death)
  have hi' : i∈S := by simpa [S] using hi
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image S mark ⟨i,hi'⟩
  exact ⟨j,⟨(Finset.mem_filter.mp hj).2,fun k hk=>hmin k (by simpa [S] using hk)⟩,hmin i hi'⟩

/- The active child reads the candidate's other resources. The
protected focus intersection itself is alive at the queried time,
so it does not have to be reread at the earlier mark. Parent
omission needs no extra flag: the parent mark equals the child
horizon, and the recurrence admits only strict earlier marks. -/
set_option maxHeartbeats 2500000 in
theorem pairwise_intersecting_gate_routed_read
    (A : I→Finset E) (mark : I→ℝ) (death : E→ℝ)
    (hInject : Function.Injective mark)
    (hOverlap : ∀ i j,i≠j→¬Disjoint (A i) (A j))
    (Q : ℕ→Finset E→ℝ→Prop)
    (hStep : ∀ k F t,Q (k+1) F t↔
      (∀ e∈F,t<death e) ∧
      (∀ i,mark i<t→¬Disjoint (A i) F→¬Q k (A i\F) (mark i))) :
    ∀ k F t,pastGateCount mark t<k →
      (Q k F t↔ (∀ e∈F,t<death e) ∧
        ∀ i,winsGate A mark death i→mark i<t→Disjoint (A i) F) := by
  classical
  intro k
  induction k with
  | zero => intro _ _ hk; omega
  | succ k ih =>
    intro F t hDepth
    rw [hStep]
    have hChild (i : I) (ht : mark i<t) :
        Q k (A i\F) (mark i)↔
          (∀ e∈A i\F,mark i<death e) ∧
          ∀ j,winsGate A mark death j→mark j<mark i→Disjoint (A j) (A i\F) :=
      ih _ _ ((past_gate_count_strict mark i ht).trans_le (Nat.le_of_lt_succ hDepth))
    constructor
    · rintro ⟨hAlive,hQ⟩
      refine ⟨hAlive,?_⟩
      intro i hi ht
      apply Classical.byContradiction
      intro hHit
      apply hQ i ht hHit
      apply (hChild i ht).mpr
      exact ⟨fun e he=>hi.1 e (Finset.mem_sdiff.mp he).1,
        fun j hj hLess=>(not_lt_of_ge (hi.2 j hj.1) hLess).elim⟩
    · rintro ⟨hAlive,hFree⟩
      refine ⟨hAlive,?_⟩
      intro i ht hHit hQ
      have hChildTrue := (hChild i ht).mp hQ
      have hi : liveGate A mark death i := by
        intro e he
        by_cases hF : e∈F
        · exact ht.trans (hAlive e hF)
        · exact hChildTrue.1 e (Finset.mem_sdiff.mpr ⟨he,hF⟩)
      obtain ⟨j,hj,hT⟩ := eligible_named_has_winner A mark death i hi
      have hD := hFree j hj (hT.trans_lt ht)
      by_cases hEq : mark j=mark i
      · have he : j=i := hInject hEq
        subst j
        exact hHit hD
      · have hD' := hChildTrue.2 j hj (lt_of_le_of_ne hT hEq)
        have hNe : j≠i := fun he=>hEq (congrArg mark he)
        apply hOverlap j i hNe
        rw [Finset.disjoint_left] at hD hD' ⊢
        intro e he hf
        by_cases hh : e∈F
        · exact hD he hh
        · exact hD' he (Finset.mem_sdiff.mpr ⟨hf,hh⟩)

omit [Fintype I] [DecidableEq E] in
theorem wins_gate_unique (A : I→Finset E) (mark : I→ℝ) (death : E→ℝ)
    (hInj : Function.Injective mark) (i j : I) (hi : winsGate A mark death i)
    (hj : winsGate A mark death j) : i=j :=
  hInj (le_antisymm (hi.2 j hj.1) (hj.2 i hi.1))

end
end JSP960.TrueFourCycle
