module

public import TrueFourCycleActualTwoActivePaths
@[expose] public section

/-! Both active ancestry paths live in the same actual combined
birth log. Hence one genuine scaffold can pay both, while preserving
their common true pivot. The passive root reserve is part of the
same chronology; its reads are not dropped from the host support. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem BracePairedInJobs.enrolled
    {O C : Type*} {g : Graph} {os : List Offer} (P : Presentation O C g os)
    (k : ℕ) (T : Offer) (Js : List (MixedJob O C ℝ)) (a : C) (s : ℝ)
    (h : BracePairedInJobs P k T Js a s)
    (seen : Finset ℕ) (hSeen : ∀ J ∈ Js, coversFocus seen (P.data J.root).focus)
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (seed : Finset Edge)
    (hSeed : seed ⊆ within seen g.toFinset) (hEnabled : ∀ T ∈ os, enabled seed T = true) :
    let L := (mixedTrace_chronology P k Js seen hSeen).birthLog P hHost hCanon hSeed
    ∃ left right path, MixedJob.mk left a s ∈ Js ∧ MixedJob.mk right a s ∈ Js ∧
      PairedPivotPath (P.catalog ∘ P.next) P.kind T k left right s (P.catalog a) path ∧
      ∀ o ∈ path, L.asEnrollment.admitted (P.kind o) := by
  intro L
  obtain ⟨left,right,hL,hR,path,hP⟩ := h
  exact ⟨left,right,path,hL,hR,hP,
    pairedPivotPath_enrolled_in_mixed_trace P k Js left right a s hL hR T path hP
      seen hSeen hHost hCanon seed hSeed hEnabled⟩

theorem actual_six_brace_two_active_enrolled
    {O C : Type*} {g : Graph} {os : List Offer} (P : Presentation O C g os)
    {d : ℕ} (label : Fin d ≃ OfferType os) (i : Fin d) (X : OfferType os × Fin 2 → ℝ)
    (k : ℕ) (a b c : C) (s t u : ℝ)
    (h : activePassiveBrace i (braceScanRoot P label k a s)
      (braceScanRoot P label k b t) (braceScanRoot P label k c u) (braceTape label X) ≠ 0)
    (seen : Finset ℕ) (ha : coversFocus seen (P.data a).focus)
    (hb : coversFocus seen (P.data b).focus) (hc : coversFocus seen (P.data c).focus)
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (seed : Finset Edge)
    (hSeed : seed ⊆ within seen g.toFinset) (hEnabled : ∀ T ∈ os, enabled seed T = true) :
    let x := braceTape label X
    let Js := mixedActualBraceJobs P label i x a b c s t u
    let hCh := (actual_brace_trace_chronological_causal P label i x a b c s t u seen k ha hb hc).1
    let L := hCh.birthLog P hHost hCanon hSeed
    ∃ (z : C) (v : ℝ), (z = b ∧ v = t ∨ z = c ∧ v = u) ∧
      ∃ left right p left' right' q,
        MixedJob.mk left a s ∈ Js ∧ MixedJob.mk right a s ∈ Js ∧
        MixedJob.mk left' z v ∈ Js ∧ MixedJob.mk right' z v ∈ Js ∧
        PairedPivotPath (P.catalog ∘ P.next) P.kind (label i).val k left right s (P.catalog a) p ∧
        PairedPivotPath (P.catalog ∘ P.next) P.kind (label i).val k left' right' v (P.catalog z) q ∧
        ∀ o ∈ p ++ q, L.asEnrollment.admitted (P.kind o) := by
  intro x Js hCh L
  have hSeen : ∀ J ∈ Js, coversFocus seen (P.data J.root).focus := by
    intro J hJ
    simp only [Js,mixedActualBraceJobs,List.mem_cons,List.not_mem_nil,or_false] at hJ
    rcases hJ with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨hA,hBC⟩ := actual_six_brace_nonzero_two_active_paths P label i X k a b c s t u h
  obtain ⟨left,right,p,hL,hR,hP,hP'⟩ :=
    hA.enrolled P k _ Js a s seen hSeen hHost hCanon seed hSeed hEnabled
  obtain ⟨z,v,hz,hQ⟩ : ∃ z v, (z = b ∧ v = t ∨ z = c ∧ v = u) ∧
      BracePairedInJobs P k (label i).val Js z v :=
    hBC.elim (fun h => ⟨b,t,Or.inl ⟨rfl,rfl⟩,h⟩) (fun h => ⟨c,u,Or.inr ⟨rfl,rfl⟩,h⟩)
  obtain ⟨left',right',q,hL',hR',hQ,hQ'⟩ :=
    hQ.enrolled P k _ Js z v seen hSeen hHost hCanon seed hSeed hEnabled
  refine ⟨z,v,hz,left,right,p,left',right',q,hL,hR,hL',hR',hP,hQ,?_⟩
  intro o ho
  exact (List.mem_append.mp ho).elim (hP' o) (hQ' o)

end
end JSP960.TrueFourCycle
