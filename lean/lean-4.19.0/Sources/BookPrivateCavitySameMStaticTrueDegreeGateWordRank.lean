module

public import BookPrivateCavitySameMStaticTrueDegreeGateWordScan
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.CodegreeMomentAssembly
open scoped BigOperators Classical
noncomputable section

theorem degree_gate_rank_reindex {I J : Type*} [Fintype I] [Fintype J] (f : I≃J)
    (P : List J→Bool) :
    prob (rankOutcomeLaw (Fintype.equivFin I).symm) (fun ρ=>P (List.ofFn (f ∘ ρ))) =
      prob (rankOutcomeLaw (Fintype.equivFin J).symm) (fun ρ=>P (List.ofFn ρ)) := by
  have hCard := Fintype.card_congr f
  let g := Equiv.equivCongr (finCongr hCard) f
  unfold prob
  change (∑ ρ : Fin (Fintype.card I)≃I, ((Fintype.card I).factorial:ℝ)⁻¹*bit (P (List.ofFn (f ∘ ρ)))) =
    ∑ ρ : Fin (Fintype.card J)≃J, ((Fintype.card J).factorial:ℝ)⁻¹*bit (P (List.ofFn ρ))
  apply Fintype.sum_equiv g
  intro ρ
  have hL : List.ofFn (f ∘ ρ)=List.ofFn (g ρ) := List.ofFn_congr hCard _
  rw [hL]
  exact congrArg (fun n : ℕ=>((n.factorial:ℝ)⁻¹)*bit (P (List.ofFn (g ρ)))) hCard

def degreeGateResourceCode (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s) (e : Edge) :
    DegreeGateWord := if he : e∈s.graph then degreeGateResourceAddress s hs e he else []

def degreeGateCandidateCode (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s) (t : Offer) :
    DegreeGateWord×Offer := if ht : t∈s.roster then degreeGateOfferAddress s hs t ht else ([],t)

theorem degree_gate_resource_code_inj (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s) :
    Set.InjOn (degreeGateResourceCode s hs) ↑s.graph.toFinset := by
  intro e he f hf h
  have he' := List.mem_toFinset.mp he
  have hf' := List.mem_toFinset.mp hf
  exact degree_gate_resource_address_injective s hs e f he' hf'
    (by simpa only [degreeGateResourceCode,dite_eq_left he',dite_eq_left hf'] using h)

theorem degree_gate_candidate_code_inj (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s) :
    Set.InjOn (degreeGateCandidateCode s hs) ↑s.roster := by
  intro t ht u hu h
  have ht' : t∈s.roster := ht
  have hu' : u∈s.roster := hu
  exact degree_gate_offer_address_injective s hs t u ht' hu'
    (by simpa only [degreeGateCandidateCode,dite_eq_left ht',dite_eq_left hu'] using h)

theorem degree_gate_code_incidence (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s)
    (t : Offer) (ht : t∈s.roster) :
    t.edges.toFinset.image (degreeGateResourceCode s hs) =
      degreeGateOfferWordProfile (degreeGatePaintEdge s.φ (0,1))
        (degreeGateCandidateCode s hs t).1 (degreeGateCandidateCode s hs t).2 := by
  rw [degreeGateCandidateCode,dite_eq_left ht,←degree_gate_offer_word_profile s hs t ht]
  apply Finset.Subset.antisymm
  · intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    have hG := eligible_iff_edges.mp (s.live t ht) e (List.mem_toFinset.mp he)
    exact mem_image.mpr ⟨⟨e,he⟩,mem_attach _ _,by rw [degreeGateResourceCode,dite_eq_left hG]⟩
  · intro x hx
    obtain ⟨⟨e,he⟩,_,rfl⟩ := mem_image.mp hx
    have hG := eligible_iff_edges.mp (s.live t ht) e (List.mem_toFinset.mp he)
    exact mem_image.mpr ⟨e,he,by rw [degreeGateResourceCode,dite_eq_left hG]⟩

def degreeGateWordRankMass (root : Edge) (A : Finset (DegreeGateWord×Offer))
    (G : Finset DegreeGateWord) (e : DegreeGateWord) : ℝ :=
  let I := {t // t∈A}
  prob (rankOutcomeLaw (Fintype.equivFin I).symm)
    (fun ρ=>decide (e∈degreeGateWordScan root (List.ofFn fun i=>(ρ i).1) G))

theorem degree_gate_setscan_subset (mask : Offer→Bool) (A : List Offer) (G : Finset Edge) :
    degreeGateSetScan mask A G⊆G := by
  induction A generalizing G with
  | nil => exact Subset.rfl
  | cons t A ih => exact (ih _).trans (degree_gate_setstep_subset _ _ _)

/-- Canonical-address reindexing preserves the actual rank-law root
survival probability on any subset of the cover roster/resources. -/
theorem degree_gate_rank_word_transport (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s)
    (R : Finset Offer) (hR : R⊆s.roster) (G : Finset Edge) (hG : G⊆s.graph.toFinset)
    (e : Edge) (he : e∈s.graph) :
    degreeGateRankMass R G e (fun _=>true)=
      degreeGateWordRankMass (degreeGatePaintEdge s.φ (0,1))
        (R.image (degreeGateCandidateCode s hs)) (G.image (degreeGateResourceCode s hs))
        (degreeGateResourceCode s hs e) := by
  let I := {t // t∈R}
  let c := degreeGateCandidateCode s hs
  let f := degreeGateResourceCode s hs
  let A := R.image c
  let J := {t // t∈A}
  let toJ (t : I) : J := ⟨c t.1,mem_image_of_mem _ t.2⟩
  have hBij : Function.Bijective toJ := by
    refine ⟨?_,?_⟩
    · intro a b h
      exact Subtype.ext (degree_gate_candidate_code_inj s hs (hR a.2) (hR b.2) (congrArg Subtype.val h))
    · intro a
      obtain ⟨t,ht,hA⟩ := mem_image.mp a.2
      exact ⟨⟨t,ht⟩,Subtype.ext hA⟩
  let eqv : I≃J := Equiv.ofBijective toJ hBij
  let P : List J→Bool := fun L=>
    decide (f e∈degreeGateWordScan (degreeGatePaintEdge s.φ (0,1)) (L.map Subtype.val) (G.image f))
  have hJ : prob (rankOutcomeLaw (Fintype.equivFin J).symm) (fun ρ=>P (List.ofFn ρ)) =
      degreeGateWordRankMass (degreeGatePaintEdge s.φ (0,1)) A (G.image f) (f e) := by
    simp only [P,List.map_ofFn,Function.comp_def,degreeGateWordRankMass]
    rfl
  rw [←hJ,←degree_gate_rank_reindex eqv P]
  change prob (rankOutcomeLaw (Fintype.equivFin I).symm) (degreeGateRankProbe Subtype.val G e (fun _=>true)) = _
  apply congrArg (prob (rankOutcomeLaw (Fintype.equivFin I).symm))
  funext ρ
  apply Bool.eq_iff_iff.mpr
  simp only [degreeGateRankProbe,P,decide_eq_true_eq,List.map_ofFn,Function.comp_def]
  let L := List.ofFn (fun i=>(ρ i).1)
  have hL (t : Offer) (ht : t∈L) : t∈s.roster := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    exact hR (ρ i).2
  have hT := degree_gate_wordscan_transport f c (degreeGatePaintEdge s.φ (0,1)) L s.graph.toFinset G
    (degree_gate_resource_code_inj s hs) hG (fun t ht=>⟨by
      intro r hr
      exact List.mem_toFinset.mpr (eligible_iff_edges.mp (s.live t (hL t ht)) r (List.mem_toFinset.mp hr)),
      degree_gate_code_incidence s hs t (hL t ht)⟩)
  change e∈degreeGateSetScan (fun _=>true) L G ↔
    f e∈degreeGateWordScan (degreeGatePaintEdge s.φ (0,1)) (List.ofFn fun i=>c (ρ i).1) (G.image f)
  have hList : L.map c=List.ofFn (fun i=>c (ρ i).1) := by simp only [L,List.map_ofFn,Function.comp_def]
  rw [←hList,←hT]
  refine ⟨mem_image_of_mem f,?_⟩
  intro h
  obtain ⟨r,hr,heq⟩ := mem_image.mp h
  have hRG : r∈s.graph.toFinset := hG (degree_gate_setscan_subset _ _ _ hr)
  exact (degree_gate_resource_code_inj s hs hRG (List.mem_toFinset.mpr he) heq) ▸ hr
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
