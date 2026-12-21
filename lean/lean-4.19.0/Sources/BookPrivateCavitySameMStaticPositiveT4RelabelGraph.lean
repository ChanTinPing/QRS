module

public import BookPrivateCavitySameMStaticPositiveT4RelabelOffer
public import BookSingleSurvivalRankPermutation
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookSingleSurvival.HistoryExpectation Finset
noncomputable section
local instance : BEq Edge := instBEqOfDecidableEq

def t4GraphsRelabel (σ : Equiv.Perm ℕ) (g h : Graph) : Prop :=
  g.Nodup ∧ h.Nodup ∧ ∀ x y,edge x y∈g ↔ edge (σ x) (σ y)∈h

theorem t4_mem_remove_iff (g : Graph) (hg : g.Nodup) (t : Offer) (e : Edge) :
    e∈removeOffer g t ↔ e∈g ∧ e∉faceEdges t := by
  constructor
  · intro hm
    exact ⟨mem_of_mem_remove hm,fun he=>not_mem_remove_of_touched hg (mem_faceEdges.mp he) hm⟩
  · rintro ⟨hm,hn⟩
    simp only [mem_faceEdges,Offer.edges,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
    exact (List.mem_erase_of_ne hn.2.2).mpr
      ((List.mem_erase_of_ne hn.2.1).mpr ((List.mem_erase_of_ne hn.1).mpr hm))

theorem t4_relabel_step (σ : Equiv.Perm ℕ) (g h : Graph) (gg : t4GraphsRelabel σ g h) (t : Offer) :
    t4GraphsRelabel σ (removeOffer g t) (removeOffer h (t4RelabelOffer σ t)) := by
  refine ⟨remove_nodup gg.1 _,remove_nodup gg.2.1 _,?_⟩
  intro x y
  rw [t4_mem_remove_iff _ gg.1,t4_mem_remove_iff _ gg.2.1,gg.2.2,t4_relabel_offer_edge]

theorem t4_eligible_relabel (σ : Equiv.Perm ℕ) (g h : Graph) (gg : t4GraphsRelabel σ g h) (t : Offer) :
    Eligible g t ↔ Eligible h (t4RelabelOffer σ t) := by
  classical
  have hEq := (physical_offer_on_three (σ t.a) (σ t.b) (σ t.c)
    (σ.injective.ne t.ab.ne) (σ.injective.ne (t.ab.trans t.bc).ne)
    (σ.injective.ne t.bc.ne)).choose_spec.2
  change faceEdges (t4RelabelOffer σ t)=_ at hEq
  rw [eligible_iff_edges,eligible_iff_edges]
  simp only [←mem_faceEdges,hEq,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro hi e he
    rcases he with rfl|rfl|rfl
    · exact (gg.2.2 _ _).mp (hi _ (edge_mem_faceEdges_iff.mpr ⟨by simp,by simp,t.ab.ne⟩))
    · exact (gg.2.2 _ _).mp (hi _ (edge_mem_faceEdges_iff.mpr ⟨by simp,by simp,(t.ab.trans t.bc).ne⟩))
    · exact (gg.2.2 _ _).mp (hi _ (edge_mem_faceEdges_iff.mpr ⟨by simp,by simp,t.bc.ne⟩))
  · intro hi e he
    have hh := mem_faceEdges.mp he
    simp only [Offer.edges,List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with rfl|rfl|rfl
    · rw [←edge_of_le t.ab.le]; exact (gg.2.2 _ _).mpr (hi _ (by simp))
    · rw [←edge_of_le t.bc.le]; exact (gg.2.2 _ _).mpr (hi _ (by simp))
    · rw [←edge_of_le (t.ab.trans t.bc).le]; exact (gg.2.2 _ _).mpr (hi _ (by simp))

theorem t4_greedy_relabel_physical (n : ℕ) (σ : Equiv.Perm ℕ)
    (hσ : ∀ x,x<n ↔ σ x<n) (q u : Graph→ℝ)
    (hQ : ∀ g h,t4GraphsRelabel σ g h → q g=u h)
    (fuel : ℕ) (g h : Graph) (hh : t4GraphsRelabel σ g h) :
    greedyMean (physicalCompleteOffers n) q fuel g =
      greedyMean (physicalCompleteOffers n) u fuel h := by
  classical
  apply t4_greedy_mean_relabel _ _ (t4RelabelOfferEquiv σ).toEmbedding (t4GraphsRelabel σ) _ _ hQ
    ?_ (fun g h hg t _ => t4_relabel_step σ g h hg t) fuel g h hh
  intro a b hab
  ext t
  let e := t4RelabelOfferEquiv σ
  have ht : t=e (e.symm t) := (e.apply_symm_apply t).symm
  rw [ht]
  change e (e.symm t) ∈ (liveProposals (physicalCompleteOffers n) a).map e.toEmbedding ↔ _
  rw [Finset.mem_map_equiv]
  simp only [Equiv.symm_apply_apply,liveProposals,mem_filter]
  exact and_congr (t4_relabel_offer_complete n σ hσ _).symm
    (t4_eligible_relabel σ a b hab _)
end
end JSP960.BookPrivateCavity.SameM
