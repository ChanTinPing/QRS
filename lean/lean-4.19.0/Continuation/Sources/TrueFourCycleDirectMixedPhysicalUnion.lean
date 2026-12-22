module

public import TrueFourCycleDirectMixedScanBudget
public import TrueFourCycleDirectEnabledGate
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity MeasureTheory Set
open scoped ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

/-- Exact physical mixed-time events on a shared ambient clock tape.
The environment may contain other unused clock coordinates. -/
def directMixedOnClock {X : Type*} (g : Graph)
    (os : List Offer) (get : X→Offer→ℝ) (s : ℝ) (e f d : Edge) : Set X :=
  {x | physicalMixedBit g (openedOrder os (get x) 1) (openedOrder os (get x) s) e f d=true}

def directChangeOnClock {X : Type*} (g : Graph) (on off : List Offer)
    (get : X→Offer→ℝ) (s : ℝ) (e : Edge) : Set X :=
  {x | physicalEdgeBit g (openedOrder on (get x) s) e ≠
    physicalEdgeBit g (openedOrder off (get x) s) e}

/-- The four canonical single-nuisance changes pay the actual physical
mixed-time cover. No loss when a nuisance is absent on the prefix. -/
theorem direct_mixed_physical_clock_cover
    {X : Type*} (g : Graph) (os : List Offer) (get : X→Offer→ℝ)
    (s : ℝ) (hs : s≤1) (hG : g.Nodup) (hO : os.Nodup)
    (A B : Offer) (hne : A≠B) (opp e f d : Edge)
    (ha : opp∈A.edges) (hb : opp∈B.edges) (hA : f∈A.edges) (hB : d∈B.edges) :
    let oneA := os.filter fun T=>decide (T≠B)
    let oneB := os.filter fun T=>decide (T≠A)
    let off := os.filter fun T=>decide (T≠A ∧ T≠B)
    ∀ x,Set.InjOn (get x) {T | T∈os} →
      x∈directMixedOnClock g os get s e f d →
      x∈(directMixedOnClock g off get s e f d ∪
        (directChangeOnClock g oneA off get 1 e ∪ directChangeOnClock g oneA off get s d)) ∪
        (directChangeOnClock g oneB off get 1 e ∪ directChangeOnClock g oneB off get s f) := by
  classical
  intro oneA oneB off x hI hx
  let full := openedOrder os (get x) 1
  let pre := openedOrder os (get x) s
  let tail := full.filter fun T=>decide (s<get x T)
  have hEq : full=pre++tail := openedOrder_prefix hO (get x) hI hs
  have h := direct_two_nuisance_mixed_scan_budget g full pre tail hEq
    hG A B hne opp e f d ha hb hA hB
  have hC : probabilityBit (physicalMixedBit g full pre e f d) = 1 := by
    have h' : physicalMixedBit g full pre e f d=true := hx
    simp [probabilityBit,h']
  rw [hC] at h
  apply Classical.byContradiction
  intro hNo
  have hN : ¬(physicalMixedBit g (openedOrder off (get x) 1)
      (openedOrder off (get x) s) e f d=true) ∧
    ¬(physicalEdgeBit g (openedOrder oneA (get x) 1) e ≠
      physicalEdgeBit g (openedOrder off (get x) 1) e) ∧
    ¬(physicalEdgeBit g (openedOrder oneA (get x) s) d ≠
      physicalEdgeBit g (openedOrder off (get x) s) d) ∧
    ¬(physicalEdgeBit g (openedOrder oneB (get x) 1) e ≠
      physicalEdgeBit g (openedOrder off (get x) 1) e) ∧
    ¬(physicalEdgeBit g (openedOrder oneB (get x) s) f ≠
      physicalEdgeBit g (openedOrder off (get x) s) f) := by
    simp only [Set.mem_union,not_or,directMixedOnClock,directChangeOnClock,
      Set.mem_ofPred_eq] at hNo
    tauto
  have hFilter (T : Offer→Bool) (r : ℝ) :
      openedOrder (os.filter T) (get x) r=(openedOrder os (get x) r).filter T :=
    openedOrder_filter_roster os (get x) r T hO hI
  simp only [oneA,oneB,off,hFilter] at hN
  dsimp only [full,pre] at h
  simp only [probabilityBit, decide_eq_true_eq, ite_eq_right hN.1, ite_eq_right hN.2.1,
    ite_eq_right hN.2.2.1, ite_eq_right hN.2.2.2.1, ite_eq_right hN.2.2.2.2, add_zero] at h
  exact (not_le_of_gt (zero_lt_one : (0 : ℝ) < 1)) h

theorem direct_mixed_physical_measure_budget
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (g : Graph) (os : List Offer) (get : X→Offer→ℝ)
    (s : ℝ) (hs : s≤1) (hG : g.Nodup) (hO : os.Nodup)
    (A B : Offer) (hne : A≠B) (opp e f d : Edge)
    (ha : opp∈A.edges) (hb : opp∈B.edges) (hA : f∈A.edges) (hB : d∈B.edges)
    (hI : ∀ᵐ x ∂μ,Set.InjOn (get x) {T | T∈os}) :
    let oneA := os.filter fun T=>decide (T≠B)
    let oneB := os.filter fun T=>decide (T≠A)
    let off := os.filter fun T=>decide (T≠A ∧ T≠B)
    (μ (directMixedOnClock g os get s e f d)).toReal ≤
      (μ (directMixedOnClock g off get s e f d)).toReal+
      ((μ (directChangeOnClock g oneA off get 1 e)).toReal+
       (μ (directChangeOnClock g oneA off get s d)).toReal)+
      ((μ (directChangeOnClock g oneB off get 1 e)).toReal+
       (μ (directChangeOnClock g oneB off get s f)).toReal) := by
  intro oneA oneB off
  let P := directMixedOnClock g off get s e f d
  let U := directChangeOnClock g oneA off get 1 e
  let V := directChangeOnClock g oneA off get s d
  let W := directChangeOnClock g oneB off get 1 e
  let Z := directChangeOnClock g oneB off get s f
  have hCover : directMixedOnClock g os get s e f d ≤ᵐ[μ] (((P∪(U∪V))∪(W∪Z)) : Set X) :=
    hI.mono fun x hx=>direct_mixed_physical_clock_cover g os get s hs hG hO A B hne opp e f d
      ha hb hA hB x hx
  have h := weighted_mixed_event_three_cover μ _ P (U∪V) (W∪Z) hCover
  exact h.trans (add_le_add (add_le_add_right (nonincident_two_face_outer_cost μ _ U V subset_rfl) _)
    (nonincident_two_face_outer_cost μ _ W Z subset_rfl))

end
end JSP960.TrueFourCycle
