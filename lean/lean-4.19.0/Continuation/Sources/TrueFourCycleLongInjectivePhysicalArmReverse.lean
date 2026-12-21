module

public import TrueFourCycleLongInjectiveActualLocalFootprint
public import BookPrivateCavityWheelTraceBridge
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

def longInjectiveRawBirths (e : Edge) (W : DegreeGateWord) : List ℕ :=
  (degreeGatePhysicalWordLabels e W).map Prod.fst

theorem longInjective_endpoint_edge_iff (a b u : ℕ) :
    endpointOf (edge a b) u↔u=a∨u=b := by
  rcases le_total a b with hab|hba
  · rw [edge_of_le hab]
    simp [endpointOf,eq_comm]
  · rw [edge_comm a b,edge_of_le hba]
    simp [endpointOf,eq_comm,or_comm]

/-- Endpoint support, without assuming a common anchor a priori:
every endpoint at the final call is either initially present or
a genuinely enrolled birth in the actual word. -/
theorem longInjective_word_end_endpoint_support
    (T : Finset Offer) (W : DegreeGateWord) (e : Edge) (p : Option Offer)
    (hW : degreeGateAllowedWord T e p W) (u : ℕ)
    (hu : endpointOf (degreeGateWordEnd e W) u) :
    endpointOf e u ∨ u∈longInjectiveRawBirths e W := by
  induction W generalizing e p with
  | nil => exact Or.inl hu
  | cons z W ih =>
    obtain ⟨τ,f⟩ := z
    obtain ⟨ht,hp,he,hf,hne,hTail⟩ := hW
    have hEnd : degreeGateWordEnd e ((τ,f)::W)=degreeGateWordEnd f W :=
      degree_gate_word_end_append e [(τ,f)] W
    rw [hEnd] at hu
    have H := ih f (some τ) hTail hu
    rcases H with hfU|hBirth
    · have hChild : f∈τ.edges.toFinset.erase e :=
        Finset.mem_erase.mpr ⟨hne,List.mem_toFinset.mpr hf⟩
      rw [(degree_gate_third_desc e τ he).2.2] at hChild
      change f∈({edge e.1 (degreeGateThird e τ),edge e.2 (degreeGateThird e τ)}:Finset Edge) at hChild
      simp only [mem_insert,mem_singleton] at hChild
      rcases hChild with rfl|rfl
      · rcases (longInjective_endpoint_edge_iff _ _ _).mp hfU with h|h
        · exact Or.inl (Or.inl h.symm)
        · exact Or.inr (by simp [longInjectiveRawBirths,degreeGatePhysicalWordLabels,
            degreeGatePhysicalWordLabel,h])
      · rcases (longInjective_endpoint_edge_iff _ _ _).mp hfU with h|h
        · exact Or.inl (Or.inr h.symm)
        · exact Or.inr (by simp [longInjectiveRawBirths,degreeGatePhysicalWordLabels,
            degreeGatePhysicalWordLabel,h])
    · exact Or.inr (by
        change u∈degreeGateThird e τ::longInjectiveRawBirths f W
        exact List.mem_cons_of_mem _ hBirth)

/-- Reverse of the actual arm decoder. When the closing endpoint u
already exists in the first face and is not born on this arm, the
word cannot lose u and later regain it. Hence its actual child
choices are forced by the list of enrolled physical labels. -/
theorem longInjective_actual_arm_read_of_old_endpoint
    (T : Finset Offer) (W : DegreeGateWord) (u x : ℕ) (p : Option Offer)
    (hW : degreeGateAllowedWord T (edge u x) p W)
    (hEnd : endpointOf (degreeGateWordEnd (edge u x) W) u)
    (hOld : u∉longInjectiveRawBirths (edge u x) W) :
    longInjectiveArmRead u x (longInjectiveRawBirths (edge u x) W) W := by
  induction W generalizing x p with
  | nil => exact True.intro
  | cons z W ih =>
    obtain ⟨τ,f⟩ := z
    let e := edge u x
    let y := degreeGateThird e τ
    obtain ⟨ht,hp,he,hf,hne,hTail⟩ := hW
    have hEnd' : endpointOf (degreeGateWordEnd f W) u := by
      have hEq : degreeGateWordEnd (edge u x) ((τ,f)::W)=degreeGateWordEnd f W :=
        degree_gate_word_end_append (edge u x) [(τ,f)] W
      rwa [hEq] at hEnd
    have hOld' : u∉longInjectiveRawBirths f W :=
      fun H=>hOld (by
        change u∈y::longInjectiveRawBirths f W
        exact List.mem_cons_of_mem _ H)
    have hy : u≠y := fun h=>hOld (by
      change u∈y::longInjectiveRawBirths f W
      simp [h])
    have huChild : endpointOf f u :=
      (longInjective_word_end_endpoint_support T W f (some τ) hTail u hEnd').resolve_right hOld'
    have hChild : f∈τ.edges.toFinset.erase e :=
      Finset.mem_erase.mpr ⟨hne,List.mem_toFinset.mpr hf⟩
    rw [(degree_gate_third_desc e τ he).2.2] at hChild
    change f∈({edge e.1 y,edge e.2 y}:Finset Edge) at hChild
    have hChildEq : f=edge u y := by
      simp only [mem_insert,mem_singleton] at hChild
      rcases hChild with h|h
      · rw [h] at huChild
        have huEq := ((longInjective_endpoint_edge_iff _ _ _).mp huChild).resolve_right hy
        rw [h,huEq]
      · rw [h] at huChild
        have huEq := ((longInjective_endpoint_edge_iff _ _ _).mp huChild).resolve_right hy
        rw [h,huEq]
    have hFace' := off_faceVerts_eq_endpoints_third τ e he
    have hFace : faceVerts τ={u,x,y} := by
      rw [hFace']
      dsimp only [y,e]
      rcases le_total u x with h|h
      · rw [edge_of_le h]
      · rw [edge_comm u x,edge_of_le h]
        ext v
        simp [or_comm,or_left_comm,or_assoc]
    change longInjectiveArmRead u x (y::longInjectiveRawBirths f W) ((τ,f)::W)
    subst f
    exact ⟨hFace,rfl,ih y (some τ) hTail hEnd' hOld'⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
