module

public import BookPrivateCavitySameMStaticTrueDegreeAuxThree
public import BookPrivateCavitySameMStaticPositiveT4SeedLower
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.CodegreeMomentAssembly
open scoped BigOperators Classical
noncomputable section

structure DegreeAuxState where
  graph : Graph
  switched : Bool

abbrev DegreeAuxMove := Offer ⊕ Finset Edge

def degreeAuxTrue (T : Finset Offer) (good : ℕ→Graph→Prop) (i : ℕ) (z : DegreeAuxState) : Prop :=
  z.switched=false ∧ good i z.graph ∧ (liveProposals T z.graph).Nonempty

def degreeAuxRoster (T : Finset Offer) (good : ℕ→Graph→Prop) (i : ℕ) (z : DegreeAuxState) :
    Finset DegreeAuxMove :=
  if degreeAuxTrue T good i z then (liveProposals T z.graph).map Function.Embedding.inl
  else (uniformThreeRoster z.graph).map Function.Embedding.inr

def degreeAuxAdvance (z : DegreeAuxState) : DegreeAuxMove→DegreeAuxState
  | .inl t => ⟨removeOffer z.graph t,false⟩
  | .inr s => ⟨uniformThreeDelete z.graph s,true⟩

def degreeAuxMean (T : Finset Offer) (good : ℕ→Graph→Prop) (pay : Graph→ℝ) :
    ℕ→ℕ→DegreeAuxState→ℝ
  | 0,_,z=>pay z.graph
  | h+1,i,z=>
    let A := degreeAuxRoster T good i z
    (∑ t∈A,degreeAuxMean T good pay h (i+1) (degreeAuxAdvance z t))/(A.card:ℝ)

def degreeAuxSeedStay (T : Finset Offer) (good : ℕ→Graph→Prop) (F : Finset Edge)
    (i : ℕ) (z : DegreeAuxState) : ℝ :=
  let A := degreeAuxRoster T good i z
  ((A.filter (fun t => F⊆(degreeAuxAdvance z t).graph.toFinset)).card:ℝ)/(A.card:ℝ)

theorem degree_aux_advance_subset (z : DegreeAuxState) (t : DegreeAuxMove) :
    (degreeAuxAdvance z t).graph.toFinset⊆z.graph.toFinset := by
  intro e he
  cases t with
  | inl u =>
    let : BEq Edge := instBEqEdge_removalProcess
    exact List.mem_toFinset.mpr (List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_toFinset.mp he))))
  | inr U =>
    change e∈(uniformThreeDelete z.graph U).toFinset at he
    rw [uniform_three_delete_set] at he
    exact (mem_sdiff.mp he).1

theorem degree_aux_fallback_core (T : Finset Offer) (good : ℕ→Graph→Prop) (F : Finset Edge)
    (i : ℕ) (z : DegreeAuxState) (hF : F⊆z.graph.toFinset)
    (hz : ¬degreeAuxTrue T good i z) :
    degreeAuxSeedStay T good F i z =
      (((z.graph.toFinset.card-F.card).choose 3):ℝ)/(z.graph.toFinset.card.choose 3:ℝ) := by
  unfold degreeAuxSeedStay degreeAuxRoster
  rw [ite_eq_right hz]
  dsimp only
  rw [filter_map,card_map,card_map]
  exact uniform_three_seed_survival_exact z.graph F hF

theorem degree_aux_true_core (T : Finset Offer) (good : ℕ→Graph→Prop) (F : Finset Edge)
    (i : ℕ) (z : DegreeAuxState) (hF : F⊆z.graph.toFinset)
    (hz : degreeAuxTrue T good i z) (hND : z.graph.Nodup) :
    degreeAuxSeedStay T good F i z =
      1-((seedHitChoices T F z.graph).card:ℝ)/((liveProposals T z.graph).card:ℝ) := by
  let A := liveProposals T z.graph
  let K := seedHitChoices T F z.graph
  have hA0 : 0<(A.card:ℝ) := by exact_mod_cast card_pos.mpr hz.2.2
  have hK : K⊆A := filter_subset _ _
  have hE : A.filter (fun t=>F⊆(removeOffer z.graph t).toFinset)=A\K := by
    ext t
    constructor
    · intro ht
      refine mem_sdiff.mpr ⟨(mem_filter.mp ht).1,?_⟩
      intro hk
      exact seedHitKills T F z.graph hND t hk (fun e he=>List.mem_toFinset.mp ((mem_filter.mp ht).2 he))
    · intro ht
      obtain ⟨ha,hk⟩ := mem_sdiff.mp ht
      refine mem_filter.mpr ⟨ha,?_⟩
      intro e he
      apply List.mem_toFinset.mpr
      apply remove_preserves_untouched (List.mem_toFinset.mp (hF he))
      intro h
      exact hk (mem_filter.mpr ⟨ha,touches_iff.mpr ⟨e,h,mem_toList.mpr he⟩⟩)
  unfold degreeAuxSeedStay degreeAuxRoster
  rw [ite_eq_left hz]
  dsimp only
  rw [filter_map,card_map,card_map]
  change ((A.filter (fun t=>F⊆(removeOffer z.graph t).toFinset)).card:ℝ)/A.card=1-(K.card:ℝ)/A.card
  rw [hE,card_sdiff_of_subset hK,Nat.cast_sub (card_le_card hK),sub_div,div_self hA0.ne']

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
