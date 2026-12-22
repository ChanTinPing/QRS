module

public import TrueFourCycleIndependentOffShortActualWholeLeadingSigmaReadout
public import TrueFourCycleIndependentOffShortActualSameRootSignedBound
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def offShortActualAllRootRoster
    (N d B L J : ℕ) (G : Graph) (base : Offer) : Finset DegreeGateHostMarkedObject :=
  if hSort : ∀ f : CutEdge G,f.val.1≤f.val.2 then
    G.toFinset.attach.biUnion (fun e=>offShortActualRootRoster N d B L J G base e hSort)
  else ∅

theorem off_short_actual_global_filter_is_root
    (N d B L J : ℕ) (G : Graph) (base : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2) :
    (offShortActualAllRootRoster N d B L J G base).filter (fun z=>z.1=e.val) =
      offShortActualRootRoster N d B L J G base e hSort := by
  unfold offShortActualAllRootRoster
  rw [dite_eq_left hSort]
  ext z
  constructor
  · intro h
    obtain ⟨hZ,hE⟩ := Finset.mem_filter.mp h
    obtain ⟨f,_,hf⟩ := Finset.mem_biUnion.mp hZ
    obtain ⟨τ,hτ,hτ'⟩ := Finset.mem_biUnion.mp hf
    obtain ⟨k,hk,hk'⟩ := Finset.mem_biUnion.mp hτ'
    have hKey := (off_short_native_one_cell_keys N d k B L J G base τ f hSort hk').1
    have he : f=e := Subtype.ext (hKey.symm.trans hE)
    exact he ▸ hf
  · intro h
    have hZ : z∈G.toFinset.attach.biUnion
        (fun f=>offShortActualRootRoster N d B L J G base f hSort) :=
      Finset.mem_biUnion.mpr ⟨e,Finset.mem_attach _ _,h⟩
    obtain ⟨τ,_,hτ⟩ := Finset.mem_biUnion.mp h
    obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp hτ
    exact Finset.mem_filter.mpr ⟨hZ,(off_short_native_one_cell_keys N d k B L J G base τ e hSort hk).1⟩

theorem off_short_actual_global_row_is_original
    (N d B L J : ℕ) (G : Graph) (base : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2) (dial : ℝ) :
    (∑ z∈(offShortActualAllRootRoster N d B L J G base).filter (fun z=>z.1=e.val),
       degreeGateNativeMarkedCoefficient N d G 1 dial z) =
      offShortActualOneOrientedRow N d B L J G base e hSort dial := by
  rw [off_short_actual_global_filter_is_root N d B L J G base e hSort]
  exact off_short_actual_root_roster_sum N d B L J G base e hSort dial

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
