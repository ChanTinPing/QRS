module

public import TrueFourCycleIndependentOffFreshFormalPathExhaustsReverse
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

private theorem off_fresh_ancestor_nodup_of_read {A B : Type*} (f : A→B) (L : List A)
    (h : (L.map f).Nodup) : L.Nodup := by
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨h₀,h₁⟩ := List.nodup_cons.mp h
    exact List.nodup_cons.mpr ⟨fun hx=>h₀ (List.mem_map.mpr ⟨x,hx,rfl⟩),ih h₁⟩

theorem off_fresh_actual_ancestor_births_nodup (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (e : Edge) (he : e∈S.graph) : (degreeGateAncestralBirths S hs e he).Nodup := by
  apply off_fresh_ancestor_nodup_of_read (fun u=>(degreeGateCandidateCode S hs u).1.length)
  rw [off_fresh_actual_ancestor_heights S hs e he]
  exact List.nodup_range

/-- One copy of the canonical chronological trunk, followed by the
two disjoint formal outward birth lists, gives an injective birth
list before painting. The two meeting copies are still two
different formal vertices. -/
theorem off_fresh_actual_merged_formal_birth_list_nodup
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (e f : Edge) (he : e∈S.graph) (hf : f∈S.graph) (k : ℕ)
    (hkE : k≤(degreeGateResourceAddress S hs e he).length)
    (hkF : k≤(degreeGateResourceAddress S hs f hf).length)
    (hCut : ∀ i, DegreeGateSharedIndex (degreeGateResourceAddress S hs e he)
      (degreeGateResourceAddress S hs f hf) i ↔ i<k) :
    let L := degreeGateAncestralBirths S hs e he
    let R := degreeGateAncestralBirths S hs f hf
    (L++R.drop k).Nodup := by
  intro L R
  have hN₁ : L.Nodup := off_fresh_actual_ancestor_births_nodup S hs e he
  have hN₂ : R.Nodup := off_fresh_actual_ancestor_births_nodup S hs f hf
  have hTrunk : L.take k=R.take k := off_fresh_actual_ancestor_take_of_shared S hs e f he hf k
    (fun i hi=>(hCut i).mpr hi) hkE hkF
  have hArms : (L.drop k).Disjoint (R.drop k) :=
    off_fresh_actual_outward_birth_lists_disjoint S hs e f he hf k hCut
  have hSplit : (R.take k).Nodup ∧ (R.drop k).Nodup ∧ (R.take k).Disjoint (R.drop k) :=
    List.nodup_append'.mp (by rw [List.take_append_drop]; exact hN₂)
  refine List.nodup_append'.mpr ⟨hN₁,hSplit.2.1,?_⟩
  apply List.disjoint_left.mpr
  intro t ht hr
  have hL : t∈L.take k++L.drop k := by rwa [List.take_append_drop]
  rcases List.mem_append.mp hL with h|h
  · rw [hTrunk] at h
    exact List.disjoint_left.mp hSplit.2.2 h hr
  · exact List.disjoint_left.mp hArms h hr

#print axioms off_fresh_actual_merged_formal_birth_list_nodup
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
