module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostInventoryDecode
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def degreeGateHostChordSlots (s : ℕ) (P : ℕ → Option (ℕ×Bool)) : Finset Edge :=
  ((range (s+2)).product (range (s+2))).filter fun x =>
    x.1 < x.2 ∧ x∉degreeGateSlotTemplate (degreeGateSymbolicParents P s)

theorem degree_gate_host_chord_slots_mem (s : ℕ) (P : ℕ → Option (ℕ×Bool)) (x : Edge) :
    x∈degreeGateHostChordSlots s P ↔
      x.1<x.2 ∧ x.2<s+2 ∧ x∉degreeGateSlotTemplate (degreeGateSymbolicParents P s) := by
  obtain ⟨a,b⟩ := x
  simp only [degreeGateHostChordSlots,mem_filter,Finset.product_eq_sprod,mem_product,mem_range]
  constructor
  · rintro ⟨⟨_,h₂⟩,h₁,h₃⟩
    exact ⟨h₁,h₂,h₃⟩
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨⟨h₁.trans h₂,h₂⟩,h₁,h₃⟩

theorem degree_gate_host_chord_slots_card (s : ℕ) (P : ℕ → Option (ℕ×Bool)) :
    (degreeGateHostChordSlots s P).card ≤ (s+2)^2 := by
  exact (card_filter_le _ _).trans_eq (by simp [pow_two])

def degreeGateInjectiveSectorImage (N : ℕ) (A : Finset Offer) (G : Graph)
    (l r k : ℕ) (D : DegreeGateForkPlanCode k (l-k) (r-k)) : Finset DegreeGateHostMarkedObject :=
  let s := k+(l-k)+(r-k)
  let P := degreeGateForkPlan k (l-k) (r-k) D
  let Z := List.range (l+(r-k))
  let E := fun I : DegreeGatePlanLabels N s =>
    degreeGateCountDecodedEnds A l r k (degreeGateForkBit D) D.2 Z I (degreeGateCountPrefix I)
  (degreeGateHostChordSlots s P).biUnion fun x =>
    (degreeGateHostInjectiveInventory N s A P x E G).image fun (I,t) =>
      degreeGateCountDecode A l r k (degreeGateForkBit D) D.2 Z I (degreeGateCountPrefix I) t

def degreeGateRepeatedSectorImage (N : ℕ) (A : Finset Offer) (G : Graph)
    (l r k j₁ j₂ q : ℕ) (D : DegreeGateForkPlanCode k (l-k) (r-k)) : Finset DegreeGateHostMarkedObject :=
  let R := degreeGateEarlierForkSlots l j₁ j₂ k
  let s := R.card
  let Z := degreeGateRepeatSchedule (l+(r-k)) q R
  let P := degreeGateReindexPlan (degreeGateForkPlan k (l-k) (r-k) D) Z
  (degreeGateHostChordSlots s P).biUnion fun x =>
    (degreeGateHostActualRepeatedInventory N s A
      (degreeGateHostRepeatedTail (l+(r-k)-s-1)) P x (degreeGateCountReplayParent P)
      degreeGateCountPrefix (degreeGateCountDecodedEnds A l r k (degreeGateForkBit D) D.2 Z) G).image
      fun (I,L,t) => degreeGateCountDecode A l r k (degreeGateForkBit D) D.2 Z I L t

theorem degree_gate_injective_sector_image_mem (N : ℕ) (A : Finset Offer) (G : Graph)
    (e : ℕ×ℕ) (l r k : ℕ) (hk : k≤l) (D : DegreeGateForkPlanCode k (l-k) (r-k)) (O : List ℕ)
    (t : Offer) (V W : DegreeGateWord)
    (h : degreeGateForkMatches A e l r k (degreeGateForkBit D) D.2 (List.range (l+(r-k))) O (V,W))
    (hCount : DegreeGateCountedInjective N A G e l r k D O t) :
    (e,(V,W),t) ∈ degreeGateInjectiveSectorImage N A G l r k D := by
  obtain ⟨x,I,hx,hxN,hAbsent,hRt,hPr,hM⟩ := hCount
  apply mem_biUnion.mpr
  refine ⟨x,(degree_gate_host_chord_slots_mem _ _ _).mpr ⟨hx,hxN,hAbsent⟩,?_⟩
  apply mem_image.mpr
  refine ⟨(I,t),hM,?_⟩
  have h' : degreeGateForkMatches A (degreeGateCountRoot I) l r k (degreeGateForkBit D) D.2
      (List.range (l+(r-k))) (degreeGateCountPrefix I) (V,W) := by rwa [hRt,hPr]
  dsimp only
  rw [degree_gate_count_decode_exact A l r k hk _ _ _ (fun i hi=>List.mem_range.mpr hi) _ I t V W h',hRt]

theorem degree_gate_repeated_sector_image_mem (N : ℕ) (A : Finset Offer) (G : Graph)
    (e : ℕ×ℕ) (l r k j₁ j₂ q : ℕ) (hk : k≤l) (D : DegreeGateForkPlanCode k (l-k) (r-k))
    (O : List ℕ) (t : Offer) (V W : DegreeGateWord) :
    let R := degreeGateEarlierForkSlots l j₁ j₂ k
    let Z := degreeGateRepeatSchedule (l+(r-k)) q R
    q < l+(r-k) → R⊆range (l+(r-k)) →
    degreeGateForkMatches A e l r k (degreeGateForkBit D) D.2 Z O (V,W) →
    DegreeGateCountedRepeat N A G e l r k j₁ j₂ q D O t →
    (e,(V,W),t) ∈ degreeGateRepeatedSectorImage N A G l r k j₁ j₂ q D := by
  intro R Z hq hR h hCount
  obtain ⟨x,I,hx,hxN,hAbsent,hRt,hM⟩ := hCount
  apply mem_biUnion.mpr
  refine ⟨x,(degree_gate_host_chord_slots_mem _ _ _).mpr ⟨hx,hxN,hAbsent⟩,?_⟩
  apply mem_image.mpr
  refine ⟨(I,O,t),hM,?_⟩
  have h' : degreeGateForkMatches A (degreeGateCountRoot I) l r k (degreeGateForkBit D) D.2 Z O (V,W) := by
    rwa [hRt]
  dsimp only
  rw [degree_gate_count_decode_exact A l r k hk _ _ Z
    (fun i hi=>(degree_gate_repeat_schedule_mem _ _ _ hq hR i).mpr hi) _ I t V W h',hRt]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
