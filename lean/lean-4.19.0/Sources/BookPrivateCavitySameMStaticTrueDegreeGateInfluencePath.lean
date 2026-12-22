module

public import BookPrivateCavitySameMStaticTrueDegreeGateInfluence
public import Mathlib.Data.List.Chain
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

theorem degree_gate_influence_path {bad : Offer→Prop} {A : List Offer} {t : Offer}
    (h : DegreeGateInfluence bad A t) :
    ∃ P : List Offer,P.Sublist A ∧ P.IsChain degreeGateShare ∧
      (∃ f∈P.head?,bad f) ∧ P.getLast?=some t := by
  induction h with
  | @start A t ht =>
    exact ⟨[t],by simp,by simp,
      ⟨t,by simp,ht⟩,rfl⟩
  | @relay A u t h hShare ih =>
    obtain ⟨P,hSub,hChain,⟨f,hHead,hBad⟩,hLast⟩ := ih
    have hP : P≠[] := by intro hn; simp [hn] at hLast
    refine ⟨P++[t],hSub.append (List.Sublist.refl _),hChain.append (by simp) ?_,?_,by simp⟩
    · intro x hx y hy
      rw [hLast] at hx
      have hxu : x=u := (show u=x by simpa using hx).symm
      have hyt : y=t := (show t=y by simpa using hy).symm
      simpa [hxu,hyt] using hShare
    · have hPH : (P++[t]).head?=P.head? := by cases P with
        | nil => contradiction
        | cons y P => rfl
      exact ⟨f,hPH.symm ▸ hHead,hBad⟩
  | @skip A u t _ ih =>
    obtain ⟨P,hSub,hChain,hHead,hLast⟩ := ih
    exact ⟨P,hSub.trans (List.sublist_append_left A [t]),hChain,hHead,hLast⟩

theorem degree_gate_scan_difference_path (l r : Offer→Bool) (A : List Offer)
    (G : Finset Edge) (e : Edge)
    (h : ¬(e∈degreeGateSetScan l A G ↔ e∈degreeGateSetScan r A G)) :
    ∃ P : List Offer,P.Sublist A ∧ P.IsChain degreeGateShare ∧
      (∃ f∈P.head?,l f≠r f) ∧ ∃ t∈P.getLast?,e∈t.edges := by
  obtain ⟨t,ht,w⟩ := degree_gate_scan_difference_has_chronological_witness l r A G e h
  obtain ⟨P,hs,hc,hh,hl⟩ := degree_gate_influence_path w
  exact ⟨P,hs,hc,hh,t,by simp [hl],ht⟩
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
