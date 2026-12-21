module

public import TrueFourCycleNativeVariableOldCalls
public import TrueFourCycleNativeOldResetCalibration
@[expose] public section

/-! The real old catalogue may have disabled physical factors
from the beginning (the planted T, or the rim control types).
The row price is calibrated using the *full* reachable host
catalogue and pays those prior omissions in addition to retained
descendant prohibitions. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookSingleSurvival.OffPathEnvelope
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity

open MeasureTheory Set Filter
open scoped List ENNReal Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

set_option maxHeartbeats 3200000 in
theorem eventually_old_retained_pair_calibrated_with_prior_disables
    {a : ℝ} (ha : 0<a) (haε : a≤2*(1/10000000000:ℝ)) (K J₀ J₁ : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (g : Graph) (full os : List Offer) (_hw : ∀ T∈full.toFinset,Eligible g T),
      os.toFinset⊆full.toFinset →
      (∀ e : CutEdge g,(incidence (full.toFinset\os.toFinset) e.val).card≤J₁) →
      let x := (N:ℝ)
      let H := actualCut (1/10000000000:ℝ) N
      let m₀ := (N.choose 2:ℝ)
      let D := wheelCutDensity N m₀ H
      (∀ T,Eligible g T→T∈full.toFinset) →
      (∀ e∈g.toFinset,e.1<e.2) → (∀ e∈g.toFinset,e.2<N) →
      (∀ e∈g.toFinset,|((edgeHitChoices full.toFinset e).card:ℝ)-D|≤x^(-a)*D) →
      wheelGuard N H (2^(33+1)-3) m₀ (x^(-a/4)) H g →
      ∀ {m : ℕ} (L : BirthLog m) (M : Finset Edge),M.card≤K→L.extra=∅→
      within L.initial L.host=L.seed →
      ∀ (birthType : Fin m→Offer), (∀ i,faceVerts (birthType i)=L.birthVertices i) →
      (∀ e : CutEdge g,(incidence (namedOldCoreTypes L.seed os.toFinset) e.val).card≤J₀) →
      ∀ ban : Finset Offer,
        (∀ T∈os,T∈ban↔faceEdges T⊆preplantRetainedPairs L (L.retainedBirths M)) →
      ∀ (Root : Type*) (B₁ B₂ n : ℕ),8*Real.exp 1*D≤n→n≤B₂ →
      ∀ (c : Call Root g os B₁) (e f : CutEdge g) (p : OfferType os),
        e≠f→c.focus={e,f}→c.parent=some p→p.val∈ban→
        e.val∈faceEdges p.val→f.val∈faceEdges p.val→
      ∀ s∈Icc (0:ℝ) 1,
        (callMass (trimPhysicalReset ban B₂ c) n s).toReal≤(1+3*x^(-a/4))^2*weight D s := by
  let J : ℝ := J₁+J₀+2+2*K
  have hJ : ∀ᶠ N : ℕ in atTop,J≤(N:ℝ)^(a/4) :=
    (tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_atTop (show 0<a/4 by linarith)).eventually_ge_atTop J))
  filter_upwards [hJ,eventually_sharedIntegerCut_banned_pair ha haε] with N hJN hPair
  intro g full os hw hActive hDisable
  dsimp only
  intro hPool hSort hBound hRow hWheel m L M hM hClean hInd birthType hType
    hCore ban hBan Root B₁ B₂ n hDep hCap c e f p hNe hF hPar hp he hf s hs
  let sub := trimOffers os ban
  have hSub : sub.toFinset⊆os.toFinset := by
    intro T hT
    exact List.mem_toFinset.mpr ((mem_trim_iff os ban T).mp (List.mem_toFinset.mp hT)).1
  have hHwS : ∀ T∈sub.toFinset,Eligible g T := fun T hT=>hw T (hActive (hSub hT))
  have hRm (e : CutEdge g) : ((incidence (full.toFinset\sub.toFinset) e.val).card:ℝ)≤J := by
    have hCore' := enlarged_clean_old_trim_incidence_uses_actual_core_rows L M hClean hInd birthType hType
      os ban hBan e.val
    have hn : (incidence (os.toFinset\sub.toFinset) e.val).card≤J₀+2+2*K := by
      change (incidence (os.toFinset\sub.toFinset) e.val).card≤_ at hCore'
      have hR := hCore e
      omega
    have hU : incidence (full.toFinset\sub.toFinset) e.val⊆
        incidence (full.toFinset\os.toFinset) e.val∪incidence (os.toFinset\sub.toFinset) e.val := by
      intro T hT
      obtain ⟨hF,hE⟩ := Finset.mem_filter.mp hT
      obtain ⟨hF,hS⟩ := Finset.mem_sdiff.mp hF
      by_cases hA : T∈os.toFinset
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hA,hS⟩,hE⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hF,hA⟩,hE⟩)
    have hC := (Finset.card_le_card hU).trans (Finset.card_union_le _ _)
    have hPre := hDisable e
    unfold J
    exact_mod_cast (show (incidence (full.toFinset\sub.toFinset) e.val).card≤J₁+J₀+2+2*K by omega)
  let d := trimPhysicalReset ban B₂ c
  have hDF : d.focus={e,f} := hF
  have hDP : d.parent=none := by simp [d,trimPhysicalReset,trimPhysicalParent,hPar,hp]
  have hPCap : n=0∨d.history.back.length+(n-1)≤B₂ := Or.inr (by
    change 0+(n-1)≤B₂
    omega)
  have hpGone : p.val∉sub.toFinset := fun h=>
    ((mem_trim_iff os ban p.val).mp (List.mem_toFinset.mp h)).2 hp
  exact (hPair g full sub hw hHwS (hSub.trans hActive) hPool hSort hBound hRow hWheel e J
    (by unfold J; positivity) hJN hRm Unit B₂ n hDep d e f hNe hDF hDP hPCap
    p.val hpGone he hf s hs).2

end
end JSP960.TrueFourCycle


