module

public import TrueFourCycleIndependentOffNativeSharedUnequalForcedClockSum
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def offNativeUnequalDecodedMarks {N s : ℕ} (T A : Finset Offer) (l r k : ℕ)
    (D : ℕ→Bool) (b : Bool) (Z : List ℕ)
    (I : DegreeGatePlanLabels N s) (O : List ℕ) : Finset Offer :=
  let E := degreeGateCountDecodedEnds A l r k D b Z I O
  let e := canonicalEdge E.1.1 E.1.2
  let f := canonicalEdge E.2.1 E.2.2
  if e≠f then T.filter (fun τ=>e∈τ.edges ∧ f∈τ.edges) else ∅

theorem off_native_unequal_decoded_marks_cap {N s : ℕ} (T A : Finset Offer) (l r k : ℕ)
    (D : ℕ→Bool) (b : Bool) (Z : List ℕ) (I : DegreeGatePlanLabels N s) (O : List ℕ) :
    (offNativeUnequalDecodedMarks T A l r k D b Z I O).card≤1 := by
  unfold offNativeUnequalDecodedMarks
  dsimp only
  split
  · simpa only [mem_faceEdges] using off_native_actual_distinct_focus_marker_cap T _ _ ‹_›
  · simp

def offNativeUnequalRepeatedSectorImage (N : ℕ) (A : Finset Offer) (G : Graph)
    (l r k j₁ j₂ q : ℕ) (D : DegreeGateForkPlanCode k (l-k) (r-k)) : Finset DegreeGateHostMarkedObject :=
  let R := degreeGateEarlierForkSlots l j₁ j₂ k
  let s := R.card
  let Z := degreeGateRepeatSchedule (l+(r-k)) q R
  let P := degreeGateReindexPlan (degreeGateForkPlan k (l-k) (r-k) D) Z
  (degreeGateHostChordSlots s P).biUnion fun x =>
    (offNativeNestedPaidInventory N s A (degreeGateHostRepeatedTail (l+(r-k)-s-1)) P x
      (degreeGateCountReplayParent P) degreeGateCountPrefix
      (offNativeUnequalDecodedMarks A A l r k (degreeGateForkBit D) D.2 Z) G).image
        fun (I,O,τ)=>degreeGateCountDecode A l r k (degreeGateForkBit D) D.2 Z I O τ

theorem off_native_unequal_repeated_sector_image_mem
    (N : ℕ) (A : Finset Offer) (G : Graph)
    (e : Edge) (l r k j₁ j₂ q : ℕ) (hk : k≤l) (D : DegreeGateForkPlanCode k (l-k) (r-k))
    (O : List ℕ) (τ : Offer) (V W : DegreeGateWord) :
    let R := degreeGateEarlierForkSlots l j₁ j₂ k
    let Z := degreeGateRepeatSchedule (l+(r-k)) q R
    q<l+(r-k) → R⊆range (l+(r-k)) →
    degreeGateForkMatches A e l r k (degreeGateForkBit D) D.2 Z O (V,W) →
    DegreeGateCountedRepeat N A G e l r k j₁ j₂ q D O τ →
    degreeGateWordEnd (degreeGateOrderedState e) V≠
      degreeGateWordEnd (degreeGateOrderedState e) W →
    (e,(V,W),τ)∈offNativeUnequalRepeatedSectorImage N A G l r k j₁ j₂ q D := by
  intro R Z hq hR h hCount hDistinct
  obtain ⟨x,I,hx,hxN,hAbsent,hRt,hM⟩ := hCount
  let s := R.card
  let P := degreeGateReindexPlan (degreeGateForkPlan k (l-k) (r-k) D) Z
  let Q := degreeGateHostRepeatedTail (l+(r-k)-s-1)
  let mark := offNativeUnequalDecodedMarks (N:=N) (s:=s) A A l r k (degreeGateForkBit D) D.2 Z
  have hAll : ∀ i<l+(r-k),i∈Z :=
    fun i hi=>(degree_gate_repeat_schedule_mem _ _ _ hq hR i).mpr hi
  have hMatch : degreeGateForkMatches A (degreeGateCountRoot I) l r k
      (degreeGateForkBit D) D.2 Z O (V,W) := by rwa [hRt]
  have hDec := degree_gate_count_decoded_ends_exact A l r k hk (degreeGateForkBit D) D.2
      q R hq hR O I V W hMatch
  change degreeGateCountDecodedEnds A l r k (degreeGateForkBit D) D.2 Z I O=_ at hDec
  rw [hRt] at hDec
  have hV := degree_gate_terminal_word_end_canonical A e none V h.2.2.1
  have hW := degree_gate_terminal_word_end_canonical A e none W h.2.2.2.1
  have hDifferent :
      let E := degreeGateCountDecodedEnds A l r k (degreeGateForkBit D) D.2 Z I O
      canonicalEdge E.1.1 E.1.2≠canonicalEdge E.2.1 E.2.2 := by
    rw [hDec]
    change canonicalEdge (degreeGateWordEnd (degreeGateOrderedState e) V).1
          (degreeGateWordEnd (degreeGateOrderedState e) V).2 ≠
        canonicalEdge (degreeGateWordEnd (degreeGateOrderedState e) W).1
          (degreeGateWordEnd (degreeGateOrderedState e) W).2
    -- The strict word recognizer has canonical physical ends.
    rw [hV, hW]
    exact hDistinct
  have hNarrow : (I,O,τ)∈offNativeNestedPaidInventory N s A Q P x
      (degreeGateCountReplayParent P) degreeGateCountPrefix mark G := by
    unfold degreeGateHostActualRepeatedInventory degreeGatePaidMarkerCompletions at hM
    obtain ⟨I',hI,hM⟩ := mem_biUnion.mp hM
    obtain ⟨O',hO,hM⟩ := mem_biUnion.mp hM
    obtain ⟨τ',hMark,heq⟩ := mem_image.mp hM
    cases heq
    have hMark' : τ∈mark I O := by
      unfold mark offNativeUnequalDecodedMarks
      dsimp only
      rw [ite_eq_left hDifferent]
      obtain ⟨hLive,hEnds⟩ := Finset.mem_filter.mp hMark
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hLive).1,hEnds⟩
    unfold offNativeNestedPaidInventory degreeGatePaidMarkerCompletions
    exact mem_biUnion.mpr ⟨I,hI,mem_biUnion.mpr ⟨O,hO,mem_image.mpr ⟨τ,hMark',rfl⟩⟩⟩
  unfold offNativeUnequalRepeatedSectorImage
  exact mem_biUnion.mpr ⟨x,(degree_gate_host_chord_slots_mem _ _ _).mpr ⟨hx,hxN,hAbsent⟩,
    mem_image.mpr ⟨(I,O,τ),hNarrow,
      (degree_gate_count_decode_exact A l r k hk _ _ Z hAll O I τ V W hMatch).trans
        (congrArg (fun e : Edge=>(e,(V,W),τ)) hRt)⟩⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
