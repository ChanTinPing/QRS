module

public import TrueFourCycleActualTwoActiveEnrollment
public import TrueFourCycleCrossColourPivot
@[expose] public section

/-! For the real six-job trace, zero geometric excess means the
polarized coefficient is identically zero for distinct contacted
seed resources, not merely small after annealing. If no extra was
registered, both entered paths must keep their own seed colour, but
their genuine raw pivot type is the same. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem actual_six_brace_zero_excess_cancels
    {O C : Type*} {g : Graph} {os : List Offer} (P : Presentation O C g os)
    {d : ℕ} (label : Fin d ≃ OfferType os) (i : Fin d) (X : OfferType os × Fin 2 → ℝ)
    (k : ℕ) (a b c : C) (s t u : ℝ)
    (seen : Finset ℕ) (ha : coversFocus seen (P.data a).focus)
    (hb : coversFocus seen (P.data b).focus) (hc : coversFocus seen (P.data c).focus)
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (seed : Finset Edge)
    (hSeed : seed ⊆ within seen g.toFinset) (hEnabled : ∀ T ∈ os, enabled seed T = true)
    (qa qb qc : SeedTag seed) (hab : qa ≠ qb) (hac : qa ≠ qc)
    (hqa : (P.data a).focus = {qa.val}) (hqb : (P.data b).focus = {qb.val})
    (hqc : (P.data c).focus = {qc.val}) :
    let x := braceTape label X
    let hCh := (actual_brace_trace_chronological_causal P label i x a b c s t u seen k ha hb hc).1
    let L := hCh.birthLog P hHost hCanon hSeed
    L.extra = ∅ →
      activePassiveBrace i (braceScanRoot P label k a s)
        (braceScanRoot P label k b t) (braceScanRoot P label k c u) x = 0 := by
  intro x hCh L h0
  by_contra hn
  obtain ⟨z,v,hz,left,right,p,left',right',q,_,_,_,_,hP,hQ,hAd⟩ :=
    actual_six_brace_two_active_enrolled P label i X k a b c s t u hn seen ha hb hc
      hHost hCanon seed hSeed hEnabled
  have hBorn := pivotResource_ordinary L h0
  have hh : ∃ qz : SeedTag L.seed, qa ≠ qz ∧ (P.data z).focus = {qz.val} := by
    rcases hz with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact ⟨qb,hab,hqb⟩
    · exact ⟨qc,hac,hqc⟩
  obtain ⟨qz,hNe,hqz⟩ := hh
  obtain ⟨_,_,f,_,hf⟩ :=
    distinct_seed_pairedPivots_force_registered_extra P L hBorn qa qa qz hNe hEnabled
      (label i).val hqa hqz hP hQ hAd
  rw [h0] at hf
  exact Finset.not_mem_empty f hf

end
end JSP960.TrueFourCycle
