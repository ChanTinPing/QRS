module

public import TrueFourCycleThinPositiveTicketCarrier
public import BookPrivateCavityBookRelativeError
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

theorem off_thin_trunk_rim_labels
    {N : ℕ} {G : Graph} {e : Edge} {k m : ℕ}
    (hSort : ∀ f∈G.toFinset,f.1<f.2) (hm : 0< m)
    (c : OffThinActualTrunk N G e k) (p : ↥(offThinTrunkPorts N G e k c))
    (R : ↥(offThinTrunkPortRims N G e k m hSort c p)) :
    R.val.length=m ∧ (p.val.2.1::R.val).IsChain (OffThinPhysicalLink G p.val.1) ∧
      R.val.getLast?.getD p.val.2.1=p.val.2.2 ∧
      (∀ (i j : ℕ) (hi : i<(p.val.2.1::R.val).length)
        (hj : j<(p.val.2.1::R.val).length), i<j →
        ¬(i=0 ∧ j=R.val.length) → (p.val.2.1::R.val)[i]≠(p.val.2.1::R.val)[j]) ∧
      (∀ (j : ℕ) (hj : j<(p.val.2.1::R.val).length), 0<j → j<R.val.length →
        (p.val.2.1::R.val)[j]∉offThinActualTrunkBan c) := by
  let A := offThinTrunkPhysicalPort N G e k hSort c p
  have hR : R.val∈offThinPhysicalRimListRoster G A.x hSort m A.s A.t
      (offThinActualTrunkBan c) := R.property
  obtain ⟨w,_,hW⟩ := Finset.mem_image.mp hR
  have hLen : R.val.length=m := by
    rw [←hW,List.length_map,off_fresh_tape_reached_length]
  have hMasks := (off_thin_physical_rim_list_mem_iff G A.x hSort m hm A.s A.t
    (offThinActualTrunkBan c) R.val hLen).mp hR
  obtain ⟨hx,hs,ht⟩ := off_thin_trunk_physical_port_labels N G e k hSort c p
  change A.x.val=p.val.1 at hx
  change offThinSpokeLabel G A.x hSort A.s=p.val.2.1 at hs
  change offThinSpokeLabel G A.x hSort A.t=p.val.2.2 at ht
  exact ⟨hLen,by simpa only [hx,hs,ht] using hMasks⟩

theorem off_thin_actual_rim_fresh_tip_width
    (N i : ℕ) (hN : 12≤N) (G : Graph) (hG : G.Sublist (physicalCompleteGraph N))
    (hSharp : sharedBFLBeforeStrips N canonicalBFLM longInjectiveGamma i G)
    (e : Edge) (he : e.1≠e.2) (k a m : ℕ) (hm : 0< m) (ha : a≤ m)
    (hSort : ∀ f∈G.toFinset,f.1<f.2)
    (c : OffThinActualTrunk N G e k) (p : ↥(offThinTrunkPorts N G e k c))
    (R : ↥(offThinTrunkPortRims N G e k m hSort c p)) :
    let h := sharedBFLD N i
    let δ := longInjectiveDelta N i
    |((offThinTrunkRimFreshTips c p.val.1 p.val.2.1 a R.val).card:ℝ)-h|≤
      δ*h+((k+m+2:ℕ):ℝ) := by
  intro h δ
  obtain ⟨hR,hChain,_,_,_⟩ := off_thin_trunk_rim_labels hSort hm c p R
  let U := p.val.2.1::R.val
  have hLen : U.length=m+1 := by simp [U,hR]
  have hA : a<U.length := by omega
  let y := U[a]
  have hY : U[a]?.getD p.val.2.1=y := by simp [y,List.getElem?_eq_getElem hA]
  have hYN := off_thin_chain_actual_neighbors G p.val.1 U (by omega) hChain y
    (List.getElem_mem (l:=U) (n:=a) hA)
  let f : CutEdge G := ⟨edge p.val.1 y,hYN.2⟩
  let B := offThinActualTrunkBan c∪R.val.dropLast.toFinset
  have hB : B.card≤k+m+2 := by
    have h₁ := off_thin_actual_trunk_ban_card he c
    have h₂ : R.val.dropLast.toFinset.card≤ m-1 := by
      exact (List.toFinset_card_le (l:=R.val.dropLast)).trans (by rw [List.length_dropLast,hR])
    have H := Finset.card_union_le (offThinActualTrunkBan c) R.val.dropLast.toFinset
    change B.card≤_ at H
    omega
  have hPrice := (off_thin_actual_tip_width N i hN G hG hSharp f B).1
  unfold offThinTrunkRimFreshTips
  change |((offFreshIncidentOffers _ (edge p.val.1 (U[a]?.getD p.val.2.1)).1
    (edge p.val.1 (U[a]?.getD p.val.2.1)).2).filter (fun τ=>degreeGateThird
      (canonicalEdge (edge p.val.1 (U[a]?.getD p.val.2.1)).1
        (edge p.val.1 (U[a]?.getD p.val.2.1)).2) τ∉B)).card- h|≤_
  rw [hY]
  exact hPrice.trans ((add_le_add_right (by exact_mod_cast hB) _))

theorem off_thin_actual_fresh_ticket_port_schedule (r : ℕ) :
    ∃ q : ℕ,∀ᶠ N : ℕ in atTop,∀ i G,offLongRootJointGuard r N i G →
      ∀ e k a b (_he : e.1≠e.2) (hSort : ∀ f∈G.toFinset,f.1<f.2),
        2*(q+1)≤a+b → k+1+a+b≤longInjectiveMiddleLogCut N 10 →
      ∀ (c : OffThinActualTrunk N G e k) (p : ↥(offThinTrunkPorts N G e k c)),
      let h := sharedBFLD N i
      let d := (N:ℝ)*sharedBFLp N i
      let δ := longInjectiveDelta N i
      let W := offThinTrunkPortRims N G e k (a+b) hSort c p
      let ξ := longInjectiveLinkWindowError N i q (longInjectiveMiddleLogCut N 11)
      |(W.card:ℝ)-h^(a+b)/d|≤
        (ξ+4*((a+b+1:ℕ):ℝ)*(((a+b+1:ℕ):ℝ)+((3+k:ℕ):ℝ))/h)*(h^(a+b)/d) ∧
      ∀ R : ↥W,|((offThinTrunkRimFreshTips c p.val.1 p.val.2.1 a R.val).card:ℝ)-h|≤
        δ*h+((k+a+b+2:ℕ):ℝ) := by
  obtain ⟨q,hSchedule⟩ := off_thin_actual_spoke_rim_count_schedule r
  refine ⟨q,?_⟩
  filter_upwards [hSchedule,eventually_ge_atTop (12:ℕ)] with N hC hN
  intro i G hg e k a b he hSort hLong hJ c p h d δ W ξ
  let A := offThinTrunkPhysicalPort N G e k hSort c p
  have h := hC i G hg A.x A.s A.t (a+b) (offThinActualTrunkBan c) hSort hLong (by omega)
  have hB := off_thin_actual_trunk_ban_card he c
  rw [hB] at h
  refine ⟨h,?_⟩
  intro R
  have hTip := off_thin_actual_rim_fresh_tip_width N i hN G hg.1.2.2 hg.2.1.1
    e he k a (a+b) (by omega) (by omega) hSort c p R
  simpa only [Nat.add_assoc] using hTip

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
