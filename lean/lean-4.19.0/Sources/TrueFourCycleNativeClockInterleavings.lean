module

public import TrueFourCycleNativeActualConeClockOrder
public import Mathlib.Data.Fintype.Card
@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators

/-! Relative clock ordering after several actual jobs and the two
effective arms. The chain word records only the source of each
clock; within each source the chronological list is fixed.
Thus the number of global interleavings is at most J^m, not m!. -/
namespace JSP960.TrueFourCycle
noncomputable section
variable {X J : Type*} [DecidableEq J]

def clockColorSlice (p : X→J) (j : J) (xs : List X) : List X :=
  xs.filter (fun x=>decide (p x=j))

theorem same_color_word_and_slices_identify_clock_word
    (p : X→J) {xs ys : List X}
    (hMap : xs.map p=ys.map p)
    (hSlice : ∀ j,clockColorSlice p j xs=clockColorSlice p j ys) :
    xs=ys := by
  induction xs generalizing ys with
  | nil => simpa using hMap
  | cons a xs ih =>
    cases ys with
    | nil => simp at hMap
    | cons b ys =>
      obtain ⟨hC,hTail⟩ := List.cons.inj hMap
      have hHead : a=b := by
        have h := hSlice (p a)
        simp only [clockColorSlice,List.filter_cons,decide_true,if_true,hC.symm] at h
        exact (List.cons.inj h).1
      subst b
      refine congrArg (List.cons a) (ih hTail ?_)
      intro j
      have h := hSlice j
      by_cases hj : p a=j
      · simp only [clockColorSlice,List.filter_cons,hj,decide_true,if_true,List.cons.injEq,true_and] at h
        exact h
      · simp only [clockColorSlice,List.filter_cons,hj,decide_false,if_false] at h
        exact h

def clockInterleavings {m : ℕ} [Fintype J]
    (p : Fin m→J) (word : J→List (Fin m)) :=
  {σ : Equiv.Perm (Fin m) // ∀ j,clockColorSlice p j (List.ofFn (fun i=>σ i))=word j}

theorem actual_clock_interleavings_card_le {m : ℕ} [Fintype J]
    (p : Fin m→J) (word : J→List (Fin m)) :
    Nat.card (clockInterleavings p word)≤(Fintype.card J)^m := by
  classical
  letI : Fintype (clockInterleavings p word) := Subtype.fintype _
  rw [Nat.card_eq_fintype_card]
  calc
    _ ≤ Fintype.card (Fin m→J) := ?_
    _ = _ := by simp [Fintype.card_fun]
  apply Fintype.card_le_of_injective
    (fun σ : clockInterleavings p word=>fun i : Fin m=>p (σ.val i))
  intro a b h
  have hW : (List.ofFn (fun i=>a.val i)).map p=(List.ofFn (fun i=>b.val i)).map p := by
    simp only [List.map_ofFn,Function.comp_def]
    exact congrArg List.ofFn h
  have hS (j : J) : clockColorSlice p j (List.ofFn (fun i=>a.val i))=
      clockColorSlice p j (List.ofFn (fun i=>b.val i)) :=
    (a.property j).trans (b.property j).symm
  have hl := same_color_word_and_slices_identify_clock_word p hW hS
  apply Subtype.ext
  ext i
  have hh := congrArg (fun l : List (Fin m)=>l[i.val]?) hl
  exact congrArg (fun z : Fin m=>z.val) (by simpa using hh : a.val i=b.val i)

theorem measure_clock_interleaving_union_le {Y : Type*} [MeasurableSpace Y]
    {m : ℕ} [Fintype J] (p : Fin m→J) (word : J→List (Fin m))
    (μ : Measure Y) (A : clockInterleavings p word→Set Y)
    (b : ℝ≥0∞) (hA : ∀ σ,μ (A σ)≤b) :
    μ (⋃ σ,A σ)≤((Fintype.card J : ℝ≥0∞)^m)*b := by
  classical
  letI : Fintype (clockInterleavings p word) := Subtype.fintype _
  have hCount : Fintype.card (clockInterleavings p word)≤(Fintype.card J)^m := by
    simpa only [Nat.card_eq_fintype_card] using actual_clock_interleavings_card_le p word
  calc
    _ ≤ ∑ σ,μ (A σ) := measure_iUnion_fintype_le μ A
    _ ≤ ∑ _ : clockInterleavings p word,b := Finset.sum_le_sum (fun σ _=>hA σ)
    _ = (Fintype.card (clockInterleavings p word) : ℝ≥0∞)*b := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul' _ le_rfl
      exact_mod_cast hCount

end
end JSP960.TrueFourCycle

