module

public import BookPrivateCavitySameMStaticTrueDegreeGatePositiveGeometry
public import BookPrivateCavitySameMStaticTrueDegreeAuxRootedPhysical
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

def degreeGateUniqueBirthTop (s : DegreeGateCoverChart) : Prop :=
  ∀ t∈s.roster,∀ u∈s.roster,t.c=u.c→t=u

theorem degree_gate_unique_top_birth (s : DegreeGateCoverChart) (hs : degreeGateUniqueBirthTop s)
    (e : Edge) (he : e∈s.graph) (w : ℕ) (T : Offer)
    (hLabel : (degreeGateSyntheticOffer s e he).edges.toFinset.image
      (degreeGatePaintEdge (Function.update s.φ s.next w))=T.edges.toFinset)
    (hUnused : ∀ t∈s.roster,e∈t.edges→s.physical t≠T) :
    degreeGateUniqueBirthTop (degreeGateCoverBirth s e he w T hLabel hUnused) := by
  intro t ht u hu h
  let Q := degreeGateSyntheticOffer s e he
  change t∈insert Q s.roster at ht
  change u∈insert Q s.roster at hu
  rcases mem_insert.mp ht with rfl|ht <;> rcases mem_insert.mp hu with rfl|hu
  · rfl
  · have hu' := (s.ord _ (s.live u hu).2.1).2
    change s.next=u.c at h
    exact False.elim (Nat.lt_irrefl _ (h ▸ hu'))
  · have ht' := (s.ord _ (s.live t ht).2.1).2
    change t.c=s.next at h
    exact False.elim (Nat.lt_irrefl _ (h.symm ▸ ht'))
  · exact hs t ht u hu h

theorem degree_gate_unique_top_ensure (s : DegreeGateCoverChart) (hs : degreeGateUniqueBirthTop s)
    (e : Edge) (t : Offer) : degreeGateUniqueBirthTop (degreeGateEnsure s e t) := by
  unfold degreeGateEnsure
  split
  · split
    · split
      · exact degree_gate_unique_top_birth s hs _ _ _ _ _ _
      · exact hs
    · exact hs
  · exact hs

theorem degree_gate_unique_top_fill (A : List (Edge×Offer)) (s : DegreeGateCoverChart)
    (hs : degreeGateUniqueBirthTop s) : degreeGateUniqueBirthTop (degreeGateFill A s) := by
  induction A generalizing s with
  | nil => exact hs
  | cons t A ih => exact ih _ (degree_gate_unique_top_ensure s hs t.1 t.2)

theorem degree_gate_unique_top_layers (T : Finset Offer) (u v : ℕ) (s0 : Offer) (d : ℕ) :
    degreeGateUniqueBirthTop (degreeGateLayers T (degreeGateCoverStart u v s0) d) := by
  induction d with
  | zero => intro t ht; have h : t∈(∅:Finset Offer) := ht; simp at h
  | succ d ih => exact degree_gate_unique_top_fill _ _ ih

theorem degree_gate_positive_incoming_cap (s : DegreeGateCoverChart) (hs : degreeGateUniqueBirthTop s)
    (X : Finset Offer) (hX : X⊆s.roster) (j : ℕ) :
    (degreeAuxIncoming (degreeGatePositiveSupport X) j).card≤2 := by
  let F := degreeGatePositiveSupport X
  have hTop (t : Offer) (ht : t∈X) : j=t.c →
      degreeAuxIncoming F j ⊆ ({(t.a,t.c),(t.b,t.c)} : Finset Edge) := by
    intro hj r hr
    obtain ⟨hr',hrj⟩ := mem_filter.mp hr
    rcases mem_insert.mp hr' with hR|hR
    · have hu := t.ab
      have hv := t.bc
      rw [hR] at hrj
      change 1=j at hrj
      omega
    · obtain ⟨v,hv,hV⟩ := mem_biUnion.mp hR
      have hrV : r.2=v.c := by
        rcases mem_insert.mp hV with rfl|hV
        · rfl
        · rw [mem_singleton] at hV
          rw [hV]
      have hv' : v=t := hs v (hX hv) t (hX ht) (hrV.symm.trans (hrj.trans hj))
      rwa [hv'] at hV
  by_cases hE : ∃ t∈X,j=t.c
  · obtain ⟨t,ht,hj⟩ := hE
    exact (card_le_card (hTop t ht hj)).trans (by simpa using card_insert_le (s:=({(t.b,t.c)}:Finset Edge)) (t.a,t.c))
  · have hSub : degreeAuxIncoming F j⊆({(0,1)}:Finset Edge) := by
      intro r hr
      obtain ⟨hr',hrj⟩ := mem_filter.mp hr
      rcases mem_insert.mp hr' with hR|hR
      · exact mem_singleton.mpr hR
      · obtain ⟨t,ht,hT⟩ := mem_biUnion.mp hR
        have hrT : r.2=t.c := by
          rcases mem_insert.mp hT with rfl|hT
          · rfl
          · rw [mem_singleton] at hT
            rw [hT]
        exact (hE ⟨t,ht,hrj.symm.trans hrT⟩).elim
    exact (card_le_card hSub).trans (by simp)
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
