module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostRepeatedEnds
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_allowed_word_monotone (T A : Finset Offer) (hSub : T ⊆ A)
    (e : Edge) (p : Option Offer) (W : DegreeGateWord)
    (hW : degreeGateAllowedWord T e p W) : degreeGateAllowedWord A e p W := by
  induction W generalizing e p with
  | nil => trivial
  | cons z W ih =>
    obtain ⟨ht,hp,he,hr,hn,hW⟩ := hW
    exact ⟨hSub ht,hp,he,hr,hn,ih z.2 (some z.1) hW⟩

theorem degree_gate_terminal_word_end_canonical (A : Finset Offer) (e : ℕ×ℕ)
    (p : Option Offer) (W : DegreeGateWord)
    (hW : degreeGateAllowedWord A (degreeGateOrderedState e) p W) :
    let F := degreeGateWordEnd (degreeGateOrderedState e) W
    canonicalEdge F.1 F.2=F := by
  intro F
  dsimp only [F]
  rw [← degree_gate_oriented_end_sound A e p W hW]
  simp only [degreeGateOrderedState,canonicalEdge,min_eq_left (min_le_max),max_eq_right (min_le_max)]

theorem degree_gate_count_repeated_certificate
    (N : ℕ) (A : Finset Offer) (G : Graph) (root : ℕ×ℕ)
    (l r k : ℕ) (hk : k ≤ l) (D : ℕ→Bool) (b : Bool) (q : ℕ) (R : Finset ℕ)
    (hq : q < l+(r-k)) (hqR : q ∉ R) (hR : R ⊆ range (l+(r-k)))
    (P : ℕ→Option (ℕ×Bool)) (U : Finset ℕ) (label : ℕ)
    (V W : DegreeGateWord)
    (hV : degreeGateAllowedWord (liveProposals A G) (degreeGateOrderedState root) none V)
    (hW : degreeGateAllowedWord (liveProposals A G) (degreeGateOrderedState root) none W)
    (t : Offer) (ht : t∈liveProposals A G)
    (hte : degreeGateWordEnd (degreeGateOrderedState root) V∈t.edges)
    (htf : degreeGateWordEnd (degreeGateOrderedState root) W∈t.edges) :
    let Z := degreeGateRepeatSchedule (l+(r-k)) q R
    let F := degreeGatePhysicalForkMergedTrace root V W k
    let J := degreeGateReindexTrace F Z
    let O := J.map Prod.snd
    degreeGateForkMatches A root l r k D b Z O (V,W) →
    DegreeGateActualPaidResult N R.card (degreeGateReindexPlan P Z) G U J root label →
    degreeGateHostPlanReplay root (degreeGateReindexPlan P Z) O=J →
    ∃ x : Edge, ∃ I : DegreeGatePlanLabels N R.card,
      x.1<x.2 ∧ x.2<R.card+2 ∧
      x∉degreeGateSlotTemplate (degreeGateSymbolicParents (degreeGateReindexPlan P Z) R.card) ∧
      degreeGateCountRoot I=root ∧
      (I,O,t)∈degreeGateHostActualRepeatedInventory N R.card A
        (degreeGateHostRepeatedTail (l+(r-k)-R.card-1)) (degreeGateReindexPlan P Z) x
        (degreeGateCountReplayParent (degreeGateReindexPlan P Z)) degreeGateCountPrefix
        (degreeGateCountDecodedEnds A l r k D b Z) G := by
  intro Z F J O hMatch hPaid hReplay
  have hLen := hMatch
  change V.length=l ∧ W.length=r ∧ _ at hLen
  have hF : F.length=l+(r-k) := by
    simp [F,degreeGatePhysicalForkMergedTrace,degree_gate_oriented_trace_length,hLen.1,hLen.2.1]
  have hJ : J.length=l+(r-k) := by
    change (degreeGateReindexTrace F Z).length=l+(r-k)
    rw [degreeGateReindexTrace,List.length_map]
    have hSet : Z.toFinset=range (l+(r-k)) := by
      ext i
      rw [List.mem_toFinset,mem_range]
      exact degree_gate_repeat_schedule_mem _ _ _ hq hR i
    rw [←Finset.card_range (n:=(l+(r-k))),←hSet]
    exact (List.toFinset_card_of_nodup (degree_gate_repeat_schedule_nodup _ _ _ hqR)).symm
  have hBirth := degree_gate_merged_reindex_live_birth_options (liveProposals A G)
    root none V W k hV hW Z (fun i hi => hF.symm ▸ (degree_gate_repeat_schedule_mem _ _ _ hq hR i).mp hi)
  have hEnds (I : DegreeGatePlanLabels N R.card) (hI : degreeGateCountRoot I=root) :
      let E := degreeGateCountDecodedEnds A l r k D b Z I O
      canonicalEdge E.1.1 E.1.2∈t.edges ∧ canonicalEdge E.2.1 E.2.2∈t.edges := by
    have hM : degreeGateForkMatches A (degreeGateCountRoot I) l r k D b Z O (V,W) := hI.symm ▸ hMatch
    have hE := degree_gate_count_decoded_ends_exact A l r k hk D b q R hq hR O I V W hM
    change degreeGateCountDecodedEnds A l r k D b Z I O=_ at hE
    dsimp only
    rw [hE,hI]
    exact ⟨by rwa [degree_gate_terminal_word_end_canonical _ _ _ _ hV],
      by rwa [degree_gate_terminal_word_end_canonical _ _ _ _ hW]⟩
  have H := degree_gate_actual_inventory_contains_replayed_paid N R.card A G
    (degreeGateReindexPlan P Z) root J U label t
    (degreeGateCountDecodedEnds A l r k D b Z) hPaid hReplay hBirth ht hEnds
  rwa [hJ] at H

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
