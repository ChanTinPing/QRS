module

public import TrueFourCycleIndependentOffNativeNestedOneMarkPaid
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def offNativeNestedLeftRepeatedSectorImage (N : ℕ) (A : Finset Offer) (G : Graph)
    (l r k j₁ j₂ q : ℕ) (D : DegreeGateForkPlanCode k (l-k) (r-k)) (dummy : Offer) : Finset DegreeGateHostMarkedObject :=
  let R := degreeGateEarlierForkSlots l j₁ j₂ k
  let s := R.card
  let Z := degreeGateRepeatSchedule (l+(r-k)) q R
  let P := degreeGateReindexPlan (degreeGateForkPlan k (l-k) (r-k) D) Z
  (degreeGateHostChordSlots s P).biUnion fun x =>
    (offNativeNestedPaidInventory N s A
      (degreeGateHostRepeatedTail (l+(r-k)-s-1)) P x (degreeGateCountReplayParent P)
      degreeGateCountPrefix (offNativeNestedLeftMark A l r k (degreeGateForkBit D) D.2 Z dummy) G).image
      fun (I,L,t) => degreeGateCountDecode A l r k (degreeGateForkBit D) D.2 Z I L t


/-- Use exactly the first-repeat paid raw chart of the existing
repeated-sector decoder, but record the mark read at the nested
positive ancestor. No extra label/offer selection is added. -/
theorem off_native_nested_left_repeated_sector_image_mem
    (N : ℕ) (A : Finset Offer) (G : Graph) (dummy : Offer)
    (e : Edge) (l r k j₁ j₂ q : ℕ) (hk : k≤l) (D : DegreeGateForkPlanCode k (l-k) (r-k))
    (O : List ℕ) (τ : Offer) (V W : DegreeGateWord) (f : Edge) :
    let R := degreeGateEarlierForkSlots l j₁ j₂ k
    let Z := degreeGateRepeatSchedule (l+(r-k)) q R
    q<l+(r-k) → R⊆range (l+(r-k)) →
    degreeGateForkMatches A e l r k (degreeGateForkBit D) D.2 Z O (V,W) →
    DegreeGateCountedRepeat N A G e l r k j₁ j₂ q D O τ →
    W[l]?=some (τ,f) →
    (e,(V,W),τ)∈offNativeNestedLeftRepeatedSectorImage N A G l r k j₁ j₂ q D dummy := by
  intro R Z hq hR h hCount hAt
  obtain ⟨x,I,hx,hxN,hAbsent,hRt,hM⟩ := hCount
  let s := R.card
  let P := degreeGateReindexPlan (degreeGateForkPlan k (l-k) (r-k) D) Z
  let Q := degreeGateHostRepeatedTail (l+(r-k)-s-1)
  let mark := offNativeNestedLeftMark (N:=N) (s:=s) A l r k (degreeGateForkBit D) D.2 Z dummy
  have hAll : ∀ i<l+(r-k),i∈Z :=
    fun i hi=>(degree_gate_repeat_schedule_mem _ _ _ hq hR i).mpr hi
  have hMatch : degreeGateForkMatches A (degreeGateCountRoot I) l r k
      (degreeGateForkBit D) D.2 Z O (V,W) := by rwa [hRt]
  have hMark := off_native_nested_left_mark_mem_of_exact_decode A l r k hk
    (degreeGateForkBit D) D.2 Z hAll dummy I O V W τ f hMatch hAt
  have hNarrow : (I,O,τ)∈offNativeNestedPaidInventory N s A Q P x
      (degreeGateCountReplayParent P) degreeGateCountPrefix mark G := by
    unfold degreeGateHostActualRepeatedInventory degreeGatePaidMarkerCompletions at hM
    obtain ⟨I',hI,hM⟩ := mem_biUnion.mp hM
    obtain ⟨O',hO,hM⟩ := mem_biUnion.mp hM
    obtain ⟨τ',_,heq⟩ := mem_image.mp hM
    cases heq
    unfold offNativeNestedPaidInventory degreeGatePaidMarkerCompletions
    exact mem_biUnion.mpr ⟨I,hI,mem_biUnion.mpr ⟨O,hO,mem_image.mpr ⟨τ,hMark,rfl⟩⟩⟩
  unfold offNativeNestedLeftRepeatedSectorImage
  exact mem_biUnion.mpr ⟨x,(degree_gate_host_chord_slots_mem _ _ _).mpr ⟨hx,hxN,hAbsent⟩,
    mem_image.mpr ⟨(I,O,τ),hNarrow,
      (degree_gate_count_decode_exact A l r k hk _ _ Z hAll O I τ V W hMatch).trans
        (congrArg (fun e : Edge=>(e,(V,W),τ)) hRt)⟩⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
