module

public import BookPrivateCavitySameMStaticTrueDegreeGateInitialInfluence
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open MeasureTheory Set
open scoped BigOperators ENNReal Classical
noncomputable section

/-- Clock probability of an actual long causal path, independent of
which pre-deletion or mask discrepancy caused it. -/
theorem degree_gate_physical_path_tail (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (s : DegreeGateCoverChart) (T : Finset Offer) (hs : degreeGateTyped s T)
    (j d : ℕ) (e : Edge) :
    let c := degreeGateLayers T s j
    let I := {u : Offer // u∈c.roster}
    JSP960.PriorityClockLaw.clockMeasure μ
      {x : I→ℝ | ∃ A : List I,A.Pairwise (fun t u=>x t<x u) ∧
        ∃ P : List Offer,P.Sublist (A.map Subtype.val) ∧ P.IsChain degreeGateShare ∧
          d<P.length ∧ ∃ t∈P.getLast?,e∈t.edges} ≤
      ((T.card*(3*T.card)^d:ℕ):ℝ≥0∞)*((d+1).factorial:ℝ≥0∞)⁻¹ := by
  intro c I
  let R : Finset I := univ.filter fun t=>e∈t.1.edges
  let adj (t : I) : Finset I := univ.filter fun u=>degreeGateShare u.1 t.1
  have hc := degree_gate_layers_typed s T hs j
  have hR : R.card≤T.card := by
    rw [←card_image_of_injective R Subtype.val_injective]
    apply (card_le_card (t:=degreeGateIncidence c e) ?_).trans
      (degree_gate_incidence_bound c T hc e)
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    exact mem_filter.mpr ⟨v.2,(mem_filter.mp hv).2⟩
  have hAdj (t : I) : (adj t).card≤3*T.card := by
    rw [←card_image_of_injective (adj t) Subtype.val_injective]
    apply (card_le_card (t:=degreeGateNeighbours c t.1) ?_).trans
      (degree_gate_neighbours_bound c T hc t.1)
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    obtain ⟨f,hf1,hf2⟩ := (mem_filter.mp hv).2
    exact (degree_gate_neighbours_iff c t.1 v.1).mpr ⟨v.2,f,hf2,hf1⟩
  have hIncl : {x : I→ℝ | ∃ A : List I,A.Pairwise (fun t u=>x t<x u) ∧
      ∃ P : List Offer,P.Sublist (A.map Subtype.val) ∧ P.IsChain degreeGateShare ∧
        d<P.length ∧ ∃ t∈P.getLast?,e∈t.edges} ⊆
      {x : I→ℝ | ∃ P∈degreeGateEndingWalks adj R d,StrictMono (x ∘ P.get)} := by
    intro x hx
    obtain ⟨A,hSort,P,hSub,hChain,hLen,hEnd⟩ := hx
    obtain ⟨Q,hQA,rfl⟩ := List.sublist_map_iff.mp hSub
    let k := Q.length-(d+1)
    let U := Q.drop k
    have hLen' : d<Q.length := by simpa only [List.length_map] using hLen
    have hU : U.length=d+1 := by dsimp [U,k]; rw [List.length_drop]; omega
    have hUn : U≠[] := by intro h; rw [h,List.length_nil] at hU; omega
    have hLast : Q.getLast?=U.getLast? := by
      calc
        _ = ((Q.take k)++U).getLast? := by simp only [U,List.take_append_drop]
        _ = _ := List.getLast?_append_of_ne_nil _ hUn
    have hUend : ∃ t∈U.getLast?,t∈R := by
      obtain ⟨t,ht,hInc⟩ := hEnd
      rw [List.getLast?_map,hLast] at ht
      cases h : U.getLast? with
      | none => simp [h] at ht
      | some u =>
        have hh : u.1=t := by simpa [h] using ht
        exact ⟨u,by simp,mem_filter.mpr ⟨mem_univ _,hh.symm ▸ hInc⟩⟩
    have hQchain : Q.IsChain (fun u v : I=>u∈adj v) := by
      have hc := (List.isChain_map Subtype.val).mp hChain
      refine hc.imp ?_
      intro u v huv
      exact mem_filter.mpr ⟨mem_univ u,huv⟩
    have hUadj : U.IsChain (fun u v : I=>u∈adj v) := hQchain.drop k
    have hUwalk := degree_gate_endingwalk_complete adj R U d hU hUadj hUend
    have hUord := List.Pairwise.sublist ((List.drop_sublist k Q).trans hQA) hSort
    exact ⟨U,hUwalk,(List.pairwise_iff_get.mp hUord)⟩
  calc
    _ ≤ _ := measure_mono hIncl
    _ ≤ ((R.card*(3*T.card)^d:ℕ):ℝ≥0∞)*((d+1).factorial:ℝ≥0∞)⁻¹ :=
      degree_gate_walk_raw_union μ adj R (3*T.card) hAdj d
    _ ≤ _ := mul_le_mul_left (by exact_mod_cast Nat.mul_le_mul_right _ hR) _
theorem degree_gate_physical_initial_tail (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (s : DegreeGateCoverChart) (T : Finset Offer) (hs : degreeGateTyped s T)
    (j d : ℕ) (G H : Finset Edge) (e : Edge) (he : e∈s.graph) (l r : Offer→Bool)
    (hAgree : ∀ u∈(degreeGateLayers T s d).roster,l u=r u)
    (hInit : ∀ u∈(degreeGateLayers T s d).graph,u∈G↔u∈H) :
    let c := degreeGateLayers T s j
    let I := {u : Offer // u∈c.roster}
    JSP960.PriorityClockLaw.clockMeasure μ
      {x : I→ℝ | ∃ A : List I,A.Pairwise (fun t u=>x t<x u) ∧
        ¬(e∈degreeGateSetScan l (A.map Subtype.val) G ↔ e∈degreeGateSetScan r (A.map Subtype.val) H)} ≤
      ((T.card*(3*T.card)^d:ℕ):ℝ≥0∞)*((d+1).factorial:ℝ≥0∞)⁻¹ := by
  intro c I
  refine (measure_mono ?_).trans (degree_gate_physical_path_tail μ s T hs j d e)
  intro x hx
  obtain ⟨A,hS,hD⟩ := hx
  have hA (t : Offer) (ht : t∈A.map Subtype.val) : t∈c.roster := by
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
    exact u.2
  exact ⟨A,hS,degree_gate_initial_scan_depth_disagreement s T hs j d G H e he _ hA l r hAgree hInit hD⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
