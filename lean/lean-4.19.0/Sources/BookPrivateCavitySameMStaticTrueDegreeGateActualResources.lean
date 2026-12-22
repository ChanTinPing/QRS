module

public import BookPrivateCavitySameMStaticTrueDegreeGateDirectPrivate
public import BookPrivateCavitySameMStaticTrueDegreeGateWordRank
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_direct_resource_spec (T : Finset Offer) (d : ℕ) (e : Edge)
    (p : Option Offer) (w : DegreeGateWord) :
    w∈degreeGateDirectResources T d e p ↔ degreeGateAllowedWord T e p w ∧ w.length≤d := by
  constructor
  · intro h
    rcases mem_insert.mp h with rfl|h
    · simp [degreeGateAllowedWord]
    · obtain ⟨q,hq,hw⟩ := mem_biUnion.mp h
      obtain ⟨v,t⟩ := q
      obtain ⟨hv,hd,ht,hpt,he⟩ := (degree_gate_direct_roster_spec T d e p v t).mp hq
      rcases mem_insert.mp hw with rfl|hw
      · exact ⟨hv,hd.le⟩
      · obtain ⟨r,hr,rfl⟩ := mem_image.mp hw
        obtain ⟨hne,hm⟩ := mem_erase.mp hr
        exact ⟨(degree_gate_allowed_word_snoc T v e p t r).mpr
          ⟨hv,ht,hpt,he,List.mem_toFinset.mp hm,hne⟩,by simpa using hd⟩
  · intro h
    induction w using List.reverseRecOn with
    | nil => exact mem_insert_self _ _
    | append_singleton v z _ =>
      obtain ⟨t,r⟩ := z
      obtain ⟨hAllowed,hLen⟩ := h
      obtain ⟨hv,ht,hpt,he,hr,hne⟩ := (degree_gate_allowed_word_snoc T v e p t r).mp hAllowed
      have hd : v.length<d := by simpa using hLen
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨(v,t),
        (degree_gate_direct_roster_spec T d e p v t).mpr ⟨hv,hd,ht,hpt,he⟩,
        mem_insert_of_mem (mem_image.mpr ⟨r,mem_erase.mpr ⟨hne,List.mem_toFinset.mpr hr⟩,rfl⟩)⟩)

theorem degree_gate_actual_full_resources (u v : ℕ) (s0 : Offer) (T : Finset Offer) (d : ℕ) :
    let c := degreeGateLayers T (degreeGateCoverStart u v s0) d
    let hc := degree_gate_tree_layers T _ (degree_gate_tree_start u v s0) d
    c.graph.toFinset.image (degreeGateResourceCode c hc) =
      degreeGateDirectResources T d (canonicalEdge u v) none := by
  intro c hc
  ext w
  have hh := degree_gate_physical_ball_words u v s0 T d w
  dsimp only at hh
  rw [degree_gate_direct_resource_spec,←hh]
  constructor
  · intro h
    obtain ⟨e,he,hw⟩ := mem_image.mp h
    have he' : e∈c.graph := List.mem_toFinset.mp he
    exact ⟨e,he',by simpa [degreeGateResourceCode,he'] using hw⟩
  · rintro ⟨e,he,h⟩
    refine mem_image.mpr ⟨e,List.mem_toFinset.mpr he,?_⟩
    rw [degreeGateResourceCode,dite_eq_left (show e∈c.graph from he)]
    exact h
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
