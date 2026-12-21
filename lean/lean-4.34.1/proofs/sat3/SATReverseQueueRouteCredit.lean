module

public import SATReverseNativeQueuePath
public import SATReverseRouteExchangeCore
@[expose] public section

/-! A true-queue child's weight can be paid by the exact free
onward sum. Each named physical output is charged once, and pruning an
over-sized word can only reduce the nonnegative cost. -/
noncomputable section
open scoped Classical ENNReal BigOperators ProbabilityTheory
open Set Filter MeasureTheory ProbabilityTheory Finset
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def nativeOnwardEquiv {J : Type} (w : AtWordPort J) :
    Fin (onwardsWord w).1 ≃ OtherOccurrence w :=
  Equiv.ofBijective (fun i => ⟨nativeOnwardSlot w i,nativeOnwardSlot_ne w i⟩) (by
    rcases w with ⟨⟨n,w⟩,i⟩
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      constructor
      · intro j k h
        exact Fin.succAbove_right_injective (congrArg Subtype.val h)
      · intro j
        obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq j.property
        exact ⟨k,Subtype.ext hk⟩)

def nativePathFollow {J : Type} {start : J} (p : NativePathJob start) (r : ℕ)
    {b : J} (u : WordTurn J p.raw.label b) : NativePathJob start :=
  ⟨⟨p.raw.addr++[u.exit.val],r,!p.raw.side,b⟩,p.path.map (fun old=>old.snoc u)⟩

theorem nativePathAdd_follow {J : Type} {start : J} (p : NativePathJob start) (w : AtWordPort J)
    (h : atPortLabel w=p.raw.label) (r : ℕ) (i : Fin (onwardsWord w).1) :
    nativePathAdd p w r i = nativePathFollow p r (nativeQueueTurn p.raw w h i) := by
  simp [nativePathAdd,nativePathFollow,h,nativeQueueTurn]

variable {J : Type} [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]

theorem nativeChildren_reads_le {start : J} (W : ActualWordSides J) (D : ℕ)
    (p : NativePathJob start) (r : ℕ) (hr : p.raw.remaining=r+1)
    (F : NativePathJob start→ℝ≥0∞) :
    (∫⁻ w,(List.map F (nativePathChildren D p w)).sum
        ∂markContinuation (W.law p.raw.side) p.raw.label) ≤
      ∑' b : J,∑' t : {u : WordTurn J p.raw.label b // u.side=p.raw.side},
        t.val.conditionalMass W*F (nativePathFollow p r t.val) := by
  rw [← actualWordOnwardTurn_read W p.raw.side (fun _ u=> F (nativePathFollow p r u))]
  apply lintegral_mono_ae
  filter_upwards [markContinuation_retains_entry (W.law p.raw.side) p.raw.label] with w hw
  by_cases hd : (onwardsWord w).1>D
  · simp [nativePathChildren,hr,hd]
  · simp only [nativePathChildren,hr,ite_eq_right hd,← List.ofFn_eq_map,List.map_ofFn,
      Function.comp_def,List.sum_ofFn]
    unfold sendFromWord
    rw [dite_eq_left hw,← (nativeOnwardEquiv w).tsum_eq,tsum_fintype]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i _
    rw [nativePathAdd_follow p w hw r i]
    have he :
        actualTurnAtPort p.raw.side ⟨w,hw⟩ ((nativeOnwardEquiv w) i) =
          ⟨p.raw.side,w.1,w.2,nativeOnwardSlot w i,(nativeOnwardSlot_ne w i).symm,
            hw,rfl⟩ := rfl
    rw [he]
    rcases w with ⟨⟨n,w⟩,j⟩
    cases n with
    | zero => exact Fin.elim0 j
    | succ n => rfl

#print axioms nativeChildren_reads_le
end Response.SATModel.ReverseReport

namespace Response.SATModel.ReverseReport

def WordPath.append {J : Type} {a b c : J} :
    WordPath J a b→WordPath J b c→WordPath J a c
  | .nil _,q => q
  | .cons u p,q => .cons u (p.append q)

theorem WordPath.append_nil {J : Type} {a b : J} (p : WordPath J a b) :
    p.append (.nil b)=p := by
  induction p with
  | nil => rfl
  | cons u p ih => simp [WordPath.append,ih]

theorem WordPath.append_snoc {J : Type} {a b c d : J} (p : WordPath J a b)
    (u : WordTurn J b c) (q : WordPath J c d) :
    (p.snoc u).append q=p.append (.cons u q) := by
  induction p with
  | nil => rfl
  | cons v p ih => simp [WordPath.snoc,WordPath.append,ih]

def nativeAlternating : ℕ→Bool→List Bool
  | 0,_ => []
  | n+1,s => s::nativeAlternating n (!s)

variable {J : Type} [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]

def nativeRoutedPotential {start : J} (W : ActualWordSides J)
    (f : ∀ b,WordPath J start b→ℝ≥0∞) :
    (r : ℕ)→(side : Bool)→{b : J}→WordPath J start b→ℝ≥0∞
  | 0,_,_,p => f _ p
  | r+1,s,b,p => f b p +
    ∑' c : J,∑' t : {u : WordTurn J b c // u.side=s},
      t.val.conditionalMass W * nativeRoutedPotential W f r (!s) (p.snoc t.val)

theorem nativeRoutedPotential_sum {start b : J} (W : ActualWordSides J)
    (f : ∀ c,WordPath J start c→ℝ≥0∞) (n : ℕ) (s : Bool) (p : WordPath J start b) :
    nativeRoutedPotential W f n s p =
      ∑ k∈range (n+1),actualRouteRead W (nativeAlternating k s) b
        (fun c q=>f c (p.append q)) := by
  induction n generalizing b s with
  | zero => simp [nativeRoutedPotential,nativeAlternating,actualRouteRead,WordPath.append_nil]
  | succ n ih =>
    rw [nativeRoutedPotential,sum_range_succ']
    simp only [nativeAlternating, actualRouteRead,WordPath.append_nil]
    rw [add_comm]
    congr 1
    simp_rw [ih,WordPath.append_snoc,Finset.mul_sum]
    simp_rw [Summable.tsum_finsetSum (f := fun _ _ => _) (fun _ _ => (CompleteLattice.summable (α := ℝ≥0∞)))]
    simp_rw [actualWordOnwardTurn_read]

def nativePathCost {start : J} (f : ∀ b,WordPath J start b→ℝ≥0∞) (p : NativePathJob start) :
    ℝ≥0∞ := p.path.elim 0 (f p.raw.label)

def nativePathCredit {start : J} (W : ActualWordSides J) (f : ∀ b,WordPath J start b→ℝ≥0∞)
    (p : NativePathJob start) : ℝ≥0∞ :=
  p.path.elim 0 (nativeRoutedPotential W f p.raw.remaining p.raw.side)

theorem nativePathCredit_zero {start : J} (W : ActualWordSides J)
    (f : ∀ b,WordPath J start b→ℝ≥0∞) (p : NativePathJob start)
    (h : p.raw.remaining=0) : nativePathCredit W f p=nativePathCost f p := by
  unfold nativePathCredit nativePathCost
  rw [h]
  cases p.path <;> rfl

theorem nativePathCredit_succ {start : J} (W : ActualWordSides J)
    (f : ∀ b,WordPath J start b→ℝ≥0∞) (p : NativePathJob start)
    (n : ℕ) (h : p.raw.remaining=n+1) :
    nativePathCredit W f p = nativePathCost f p +
      ∑' b : J,∑' t : {u : WordTurn J p.raw.label b // u.side=p.raw.side},
        t.val.conditionalMass W * nativePathCredit W f (nativePathFollow p n t.val) := by
  unfold nativePathCredit nativePathCost
  rw [h]
  cases hp : p.path with
  | none => simp [nativePathFollow,hp,Option.elim]
  | some path => simp [nativePathFollow,hp,Option.elim,nativeRoutedPotential]

#print axioms nativeRoutedPotential_sum
#print axioms nativePathCredit_succ
end Response.SATModel.ReverseReport

namespace Response.SATModel.ReverseReport

variable {J : Type} [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]

def nativeListCredit {start : J} (W : ActualWordSides J) (f : ∀ b,WordPath J start b→ℝ≥0∞)
    (q : List (NativePathJob start)) : ℝ≥0∞ :=
  (q.map (nativePathCredit W f)).sum

def nativeHeadCost {start : J} (f : ∀ b,WordPath J start b→ℝ≥0∞)
    (q : List (NativePathJob start)) : ℝ≥0∞ :=
  q.head?.elim 0 (nativePathCost f)

theorem nativeListCredit_step {start : J} (W : ActualWordSides J)
    (f : ∀ b,WordPath J start b→ℝ≥0∞) (D : ℕ) (q : List (NativePathJob start)) :
    nativeHeadCost f q +
      (∫⁻ x,nativeListCredit W f (nativePathStep D q x)
        ∂nativeQueueNextLaw W (q.map NativePathJob.raw)) ≤ nativeListCredit W f q := by
  cases q with
  | nil => simp [nativeHeadCost,nativePathStep,nativeListCredit]
  | cons p t =>
    simp only [nativeHeadCost,List.head?_cons,Option.elim,List.map_cons,nativeListCredit,List.sum_cons]
    cases hp : p.raw.remaining with
    | zero =>
      simp only [nativeQueueNextLaw,hp,ite_true]
      rw [lintegral_dirac]
      exact le_of_eq (by rw [nativePathCredit_zero W f p hp]; rfl)
    | succ n =>
      simp only [nativeQueueNextLaw,hp,Nat.succ_ne_zero,ite_false]
      rw [lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
      change nativePathCost f p +
        (∫⁻ x,(List.map (nativePathCredit W f) (nativePathChildren D p x++t)).sum
          ∂markContinuation (W.law p.raw.side) p.raw.label)≤_
      simp only [List.map_append,List.sum_append]
      rw [lintegral_add_right _ measurable_const]
      have hf : IsFiniteMeasure (wordSocketLaw (W.law p.raw.side)) :=
        (W.same p.raw.side).symm ▸ W.finitePorts
      let _ : IsProbabilityMeasure (markContinuation (W.law p.raw.side) p.raw.label) :=
        markContinuation_probability (W.law p.raw.side) p.raw.label
      rw [lintegral_const,measure_univ,mul_one,← add_assoc,nativePathCredit_succ W f p n hp]
      exact add_le_add (add_le_add le_rfl (nativeChildren_reads_le W D p n hp (nativePathCredit W f))) le_rfl

theorem native_queue_original_path_pay (W : ActualWordSides J) (D : ℕ) (root : NativeQueueJob J)
    (f : ∀ b,WordPath J root.label b→ℝ≥0∞) (n : ℕ) :
    (∑ j∈range n,∫⁻ h,nativeHeadCost f (replayNativePathQueue D root j h)
      ∂markedTrace (nativeQueueKernel W D root) j) ≤
       ∑ k∈range (root.remaining+1),
         actualRouteRead W (nativeAlternating k root.side) root.label f := by
  let pay := fun j h => nativeHeadCost f (replayNativePathQueue D root j h)
  let credit := fun j h => nativeListCredit W f (replayNativePathQueue D root j h)
  have hL (j : ℕ) (h : LiveHistory (NativeQueueLetter J) j) :
      pay j h + (∫⁻ x,credit (j+1) (h,x) ∂nativeQueueKernel W D root j h)≤credit j h := by
    have hs := nativeListCredit_step W f D (replayNativePathQueue D root j h)
    rw [replayNativePathQueue_raw] at hs
    exact hs
  have hB := native_queue_original_bill W D root pay credit hL n
  change _ ≤ nativeRoutedPotential W f root.remaining root.side (.nil root.label) + 0 at hB
  rw [add_zero,nativeRoutedPotential_sum] at hB
  exact hB

theorem native_queue_original_root_paid_reverse (W : ActualWordSides J) (D R n : ℕ) (s : Bool)
    (F : ∀ a b,WordPath J a b→ℝ≥0∞) :
    (∑' a : J,W.portMass a *(∑ j∈range n,∫⁻ h,
      nativeHeadCost (F a) (replayNativePathQueue D ⟨[],R,s,a⟩ j h)
      ∂markedTrace (nativeQueueKernel W D ⟨[],R,s,a⟩) j)) ≤
    ∑ k∈range (R+1),∑' b : J,W.portMass b*
      actualRouteRead W (nativeAlternating k s).reverse b (fun a q=>F a b q.reverse) := by
  calc
    _ ≤ ∑' a : J,W.portMass a * ∑ k∈range (R+1),
        actualRouteRead W (nativeAlternating k s) a (F a) := by
      exact (_root_.tsum_le_tsum (α := ENNReal)) (fun a=>mul_le_mul_right (native_queue_original_path_pay
        W D ⟨[],R,s,a⟩ (F a) n) _)
    _ = _ := by
      simp_rw [Finset.mul_sum]
      rw [Summable.tsum_finsetSum (fun _ _=>(CompleteLattice.summable (α := ℝ≥0∞)))]
      exact Finset.sum_congr rfl (fun k _=>actualRouteRead_paid_reversal W (nativeAlternating k s) F)

#print axioms native_queue_original_path_pay
#print axioms native_queue_original_root_paid_reverse
end Response.SATModel.ReverseReport
