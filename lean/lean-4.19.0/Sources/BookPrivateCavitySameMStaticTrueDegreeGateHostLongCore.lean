module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostFreshReplay
public import BookPrivateCavitySameMStaticTrueDegreeGateHostSectorImages
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open scoped Classical BigOperators
noncomputable section

def degreeGateFixedRootDecode (A : Finset Offer) (e : ℕ×ℕ) (l r k : ℕ)
    (D : ℕ→Bool) (b : Bool) (O : List ℕ) : DegreeGateWord×DegreeGateWord :=
  let Z := List.range (l+(r-k))
  if h : ∃ pair, degreeGateForkMatches A e l r k D b Z O pair then h.choose else ([],[])

theorem degree_gate_fixed_root_decode_exact (A : Finset Offer) (e : ℕ×ℕ)
    (l r k : ℕ) (hk : k≤l) (D : ℕ→Bool) (b : Bool) (O : List ℕ) (V W : DegreeGateWord)
    (h : degreeGateForkMatches A e l r k D b (List.range (l+(r-k))) O (V,W)) :
    degreeGateFixedRootDecode A e l r k D b O=(V,W) := by
  unfold degreeGateFixedRootDecode
  dsimp only
  let H : ∃ pair, degreeGateForkMatches A e l r k D b (List.range (l+(r-k))) O pair := ⟨(V,W),h⟩
  rw [dif_pos H]
  have hEq := degree_gate_fork_generic_match_unique A e l r k hk D b _ (fun i hi=>List.mem_range.mpr hi) O
    H.choose.1 H.choose.2 V W (by simpa only [Prod.eta] using H.choose_spec) h
  exact Prod.ext hEq.1 hEq.2

def degreeGateLongCoreInventory (A T : Finset Offer) (e : ℕ×ℕ) (l r k : ℕ)
    (D : DegreeGateForkPlanCode k (l-k) (r-k)) : Finset DegreeGateHostMarkedObject :=
  let u := l+(r-k)
  let P := degreeGateForkPlan k (l-k) (r-k) D
  let next := fun W => degreeGateHostPlanParent e P (degreeGateHostPlanReplay e P W)
  let F := degreeGateCompletionWords (degreeGateHostNext T next ∅) (List.replicate u .fresh) []
  F.biUnion fun O =>
    let w := degreeGateFixedRootDecode A e l r k (degreeGateForkBit D) D.2 O
    let edge := degreeGateWordEnd (degreeGateOrderedState e) w.1
    (T.filter fun t=>canonicalEdge edge.1 edge.2∈t.edges).image fun t=>(e,w,t)

theorem degree_gate_long_core_inventory_card (A T : Finset Offer) (e : ℕ×ℕ) (l r k L : ℕ)
    (D : DegreeGateForkPlanCode k (l-k) (r-k))
    (hRow : ∀ x y,(T.filter fun t=>canonicalEdge x y∈t.edges).card≤L) :
    (degreeGateLongCoreInventory A T e l r k D).card ≤ L^(l+(r-k)+1) := by
  let u := l+(r-k)
  let P := degreeGateForkPlan k (l-k) (r-k) D
  let next := fun W => degreeGateHostPlanParent e P (degreeGateHostPlanReplay e P W)
  let F := degreeGateCompletionWords (degreeGateHostNext T next ∅) (List.replicate u .fresh) []
  let J := fun O =>
    let w := degreeGateFixedRootDecode A e l r k (degreeGateForkBit D) D.2 O
    let edge := degreeGateWordEnd (degreeGateOrderedState e) w.1
    (T.filter fun t=>canonicalEdge edge.1 edge.2 ∈ t.edges).image fun t => ((e,w,t):DegreeGateHostMarkedObject)
  have H : (F.biUnion J).card≤∑ _∈F,L := (card_biUnion_le (s:=F) (t:=J)).trans
    (sum_le_sum fun _ _ => card_image_le.trans (hRow _ _))
  refine H.trans ?_
  rw [sum_const,nsmul_eq_mul,pow_succ]
  exact Nat.mul_le_mul_right L (degree_gate_host_fresh_roster_card T P e u L hRow)

theorem degree_gate_long_core_inventory_mem (A T : Finset Offer) (hSub : T⊆A)
    (e : ℕ×ℕ) (V W : DegreeGateWord) (k : ℕ)
    (hKV : k≤V.length) (hKW : k≤W.length) (hS : ∀ i<k,DegreeGateSharedIndex V W i)
    (hV : degreeGateAllowedWord T (degreeGateOrderedState e) none V)
    (hW : degreeGateAllowedWord T (degreeGateOrderedState e) none W)
    (t : Offer) (ht : t∈T) (hT : degreeGateWordEnd (degreeGateOrderedState e) V∈t.edges) :
    let D := degreeGatePhysicalForkCode e V W k hKV
    (e,(V,W),t) ∈ degreeGateLongCoreInventory A T e V.length W.length k D := by
  intro D
  let F := degreeGatePhysicalForkMergedTrace e V W k
  let O := F.map Prod.snd
  let Z := List.range (V.length+(W.length-k))
  let P := degreeGateForkPlan k (V.length-k) (W.length-k) D
  have hFL : F.length=V.length+(W.length-k) := by
    simp [F,degreeGatePhysicalForkMergedTrace,degree_gate_oriented_trace_length,degreeGateRealWordTrace]
  have hZ : degreeGateReindexTrace F Z=F := by
    unfold Z
    rw [←hFL,degree_gate_reindex_trace_range]
  have hReplay : degreeGateHostPlanReplay e P O=F := by
    have H := degree_gate_physical_fork_replay_exact e V W k hKV hKW hS
    rw [show O = (degreeGatePhysicalForkMergedLabels e V W k).map Prod.fst from degree_gate_fork_trace_map_labels e V W k]
    exact H
  have hBirth : ∀ z ∈ F,z.2∈degreeGateHostBirthOptions T z.1.1 z.1.2 := by
    intro z hz
    rcases List.mem_append.mp hz with hz|hz
    · exact degree_gate_real_word_birth_options T e none V hV z hz
    · exact degree_gate_real_word_birth_options T e none W hW z (List.mem_of_mem_drop hz)
  have hM := degree_gate_actual_fork_matches A e V W k hKV
    (degree_gate_allowed_word_monotone T A hSub _ _ _ hV)
    (degree_gate_allowed_word_monotone T A hSub _ _ _ hW) hS Z
  change degreeGateForkMatches A e V.length W.length k (degreeGateForkBit D) D.2 Z
    ((degreeGateReindexTrace F Z).map Prod.snd) (V,W) at hM
  rw [hZ] at hM
  have hPair : degreeGateFixedRootDecode A e V.length W.length k (degreeGateForkBit D) D.2 O=(V,W) :=
    degree_gate_fixed_root_decode_exact A e V.length W.length k hKV _ _ _ _ _ hM
  apply mem_biUnion.mpr
  refine ⟨O,?_,?_⟩
  · have H := degree_gate_host_fresh_replay_mem T P e F hReplay hBirth
    change O∈degreeGateCompletionWords
      (degreeGateHostNext T (fun y=>degreeGateHostPlanParent e P (degreeGateHostPlanReplay e P y)) ∅)
      (List.replicate F.length .fresh) [] at H
    rwa [hFL] at H
  · simp only [hPair]
    refine mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,?_⟩,rfl⟩
    rwa [degree_gate_terminal_word_end_canonical T e none V hV]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
