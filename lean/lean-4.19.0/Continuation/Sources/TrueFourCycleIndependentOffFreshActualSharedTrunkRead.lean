module

public import TrueFourCycleIndependentOffFreshNativeAncestorHeights
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- The chronological formal birth at index i decodes to the
actual i-th native positive candidate, including the last common
candidate just before distinct child choices. -/
theorem off_fresh_actual_indexed_ancestor_code
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (e : Edge) (he : e∈S.graph) :
    let L := degreeGateAncestralBirths S hs e he
    let W := degreeGateResourceAddress S hs e he
    ∀ (i : ℕ) (hi : i<L.length) (hiW : i<W.length),
      degreeGateCandidateCode S hs L[i] = degreeGateAncestorAt W ⟨i,hiW⟩ := by
  intro L W i hi hiW
  let t := L[i]
  let q := degreeGateCandidateCode S hs t
  have hMem : t∈L.toFinset := List.mem_toFinset.mpr (List.getElem_mem hi)
  have hStrict : DegreeGateStrictCone q W :=
    (degree_gate_ancestral_code_atlas S hs e he q).mp (Finset.mem_image_of_mem _ hMem)
  obtain ⟨j,hj⟩ := (degree_gate_ancestor_at_all W q).mp hStrict
  have hHeight := off_fresh_actual_ancestor_heights S hs e he
  change L.map (fun t => (degreeGateCandidateCode S hs t).1.length)=List.range W.length at hHeight
  have hiL : i<(L.map (fun t => (degreeGateCandidateCode S hs t).1.length)).length := by
    simpa only [List.length_map] using hi
  have hiR : i<(List.range W.length).length := by simpa only [List.length_range] using hiW
  have hVal : (L.map (fun t => (degreeGateCandidateCode S hs t).1.length))[i]'hiL =
      (List.range W.length)[i]'hiR := by simp only [hHeight]
  have hEq : q.1.length=i := by simpa only [List.getElem_map,List.getElem_range] using hVal
  have hj' : j.1=i := by rw [←degree_gate_ancestor_at_length W j,hj,hEq]
  have hIdx : j=(⟨i,hiW⟩ : Fin W.length) := Fin.ext hj'
  change q=degreeGateAncestorAt W ⟨i,hiW⟩
  rw [←hIdx]
  exact hj.symm

/-- Raw shared-cut candidates lift to an equal finite formal trunk
in chronological order, even when their following child is not
shared. -/
theorem off_fresh_actual_ancestor_take_of_shared
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (e f : Edge) (he : e∈S.graph) (hf : f∈S.graph) (k : ℕ)
    (hShare : ∀ i<k, DegreeGateSharedIndex (degreeGateResourceAddress S hs e he)
      (degreeGateResourceAddress S hs f hf) i)
    (hkE : k≤(degreeGateResourceAddress S hs e he).length)
    (hkF : k≤(degreeGateResourceAddress S hs f hf).length) :
    (degreeGateAncestralBirths S hs e he).take k =
      (degreeGateAncestralBirths S hs f hf).take k := by
  let L := degreeGateAncestralBirths S hs e he
  let R := degreeGateAncestralBirths S hs f hf
  let V := degreeGateResourceAddress S hs e he
  let W := degreeGateResourceAddress S hs f hf
  have hL : L.length=V.length := off_fresh_actual_ancestor_length_eq_word S hs e he
  have hR : R.length=W.length := off_fresh_actual_ancestor_length_eq_word S hs f hf
  have hkL : k≤L.length := hL.symm ▸ hkE
  have hkR : k≤R.length := hR.symm ▸ hkF
  apply List.ext_getElem
  · change (L.take k).length = (R.take k).length
    simp only [List.length_take,Nat.min_eq_left hkL,Nat.min_eq_left hkR]
  · intro i hi hj
    have hi' : i<k := by
      change i<(L.take k).length at hi
      simpa only [List.length_take,Nat.min_eq_left hkL] using hi
    obtain ⟨hiV,hiW,hEq⟩ := hShare i hi'
    have hiL : i<L.length := hi'.trans_le hkL
    have hiR : i<R.length := hi'.trans_le hkR
    have hV := off_fresh_actual_indexed_ancestor_code S hs e he i hiL hiV
    have hW := off_fresh_actual_indexed_ancestor_code S hs f hf i hiR hiW
    have hCode : degreeGateCandidateCode S hs L[i]=degreeGateCandidateCode S hs R[i] :=
      hV.trans (hEq.trans hW.symm)
    have ht : L[i]∈S.roster := (degree_gate_ancestral_births_geom S hs e he).1
      (List.mem_toFinset.mpr (List.getElem_mem hiL))
    have hu : R[i]∈S.roster := (degree_gate_ancestral_births_geom S hs f hf).1
      (List.mem_toFinset.mpr (List.getElem_mem hiR))
    have hFormal : L[i]=R[i] := by
      apply degree_gate_offer_address_injective S hs _ _ ht hu
      simpa only [degreeGateCandidateCode,dite_eq_left ht,dite_eq_left hu] using hCode
    simpa only [List.getElem_take] using hFormal

#print axioms off_fresh_actual_indexed_ancestor_code
#print axioms off_fresh_actual_ancestor_take_of_shared
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
