module

public import TrueFourCycleLongInjectiveActualFramePrice
public import TrueFourCycleLongInjectiveActualShapeCount
public import TrueFourCycleLongInjectiveActualTrunkRelative
public import TrueFourCycleLongInjectiveActualLinkWindow
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Concrete two-arm and trunk composition on one accepted state.
This counts the original all-type ordered shape, not a copy of it on
an unrestricted walk model. q is the first usable flat link power. -/
theorem longInjective_actual_shape_price
    (N d k B L J a b q : ℕ) (hn : 12≤N) (z : TrackingState) (hi : z.index≤sharedBFLH N)
    (hz : physicalCompleteStateOK N z) (hStripe : longInjectiveStripe N z)
    (hComp : z.graph.toFinset⊆(physicalCompleteGraph N).toFinset)
    (base : Offer) (e : CutEdge z.graph)
    (hB : B≤k) (hJ : k+1+a+b≤J) (hD : J<d) (hOut : L<a∨L<b)
    (hLong : 2≤a+b) (hq : 2*q≤a+b+1)
    (hδ : 0≤longInjectiveDelta N z.index)
    (hTrunkSmall : let h := sharedBFLD N z.index
      ((k+1:ℕ):ℝ)*(longInjectiveDelta N z.index+((k+3:ℕ):ℝ)/h)≤1/2)
    (ξ : ℝ) (hξ : 0≤ξ)
    (hLink : let h := sharedBFLD N z.index
      let Deg := (N:ℝ)*sharedBFLp N z.index
      ∀ u : GraphVertex z.graph,
        let K := effectivePhysicalLink z.graph u h
        (∀ r>0,r≤J→∀ s t,(K^r) s t≤2/h) ∧
        (∀ r≥q,r≤J→∀ s t,(K^r) s t≤2/Deg) ∧
        ∀ r≥q,r≤J→∀ s t,|(K^r) s t-1/Deg|≤ξ/Deg) :
    let h := sharedBFLD N z.index
    let Deg := (N:ℝ)*sharedBFLp N z.index
    let S := longInjectiveActualAllTypeShape N d k B L J a b z.graph base e
      (fun f=>(hz.2.2 f.val (List.mem_toFinset.mp f.property)).1.le)
    let M := longInjectivePhaseCountPrediction h Deg k a b
    let ε := 2*((k+1:ℕ):ℝ)*(longInjectiveDelta N z.index+((k+3:ℕ):ℝ)/h)
    let η := ξ+4*(((a+b:ℕ):ℝ)^2+((a+b:ℕ):ℝ)*(k+3:ℕ))/h
    |(S.card:ℝ)-M|≤(ε+η*(1+ε))*M := by
  classical
  intro h Deg S M ε η
  have hN : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hP := longInjective_density_pos hn hi
  have hh : 0<h := by unfold h sharedBFLD; positivity
  have hDeg : 0<Deg := by unfold Deg; positivity
  have hSort (f : Edge) (hf : f∈z.graph.toFinset) : f.1<f.2 :=
    (hz.2.2 f (List.mem_toFinset.mp hf)).1
  have hLabel (f : Edge) (hf : f∈z.graph.toFinset) : f.2<N :=
    (hz.2.2 f (List.mem_toFinset.mp hf)).2
  have hE := longInjective_actual_trunk_count_relative N hn z hi hz hStripe hδ
    e.val (List.mem_toFinset.mp e.property) k hTrunkSmall
  let T := LongInjectivePhysicalCountedTrunk N k z.graph e
  have hF (t : T) (r : ↥(longInjectiveActualForkRoles t.pivot.val t.birth.val)) :
      ∃ fin : Fintype {P : List ℕ×List ℕ // (t.frame hComp hSort r).Paths a b P},
      |(@Fintype.card _ fin:ℝ)-h^(a+b+1)/Deg|≤η*(h^(a+b+1)/Deg) := by
    have hs : a+b+1≤J := by omega
    obtain ⟨fi,hfi⟩ := longInjective_actual_frame_price (t.frame hComp hSort r) d a b hLong
      (by omega) (by omega) hSort hLabel h Deg hh hDeg q hq (2/h) (2/Deg) ξ
      (by positivity) (by positivity) hξ
      (fun u r hr hb => (hLink u).1 r hr (hb.trans hs))
      (fun u r hr hb => (hLink u).2.1 r hr (hb.trans hs))
      (fun u => (hLink u).2.2 (a+b+1) (by omega) hs)
    have hCoeff : (2/h)*(2/Deg)*Deg=4/h := by field_simp [hh.ne',hDeg.ne']; ring
    refine ⟨fi,?_⟩
    unfold η
    convert hfi using 1
    symm
    calc
      _ = (ξ+(((a+b:ℕ):ℝ)^2+((a+b:ℕ):ℝ)*(k+3:ℕ))*((2/h)*(2/Deg)*Deg)) *
          (h^(a+b+1)/Deg) := by ring
      _ = _ := by rw [hCoeff]; ring
  let fini (t : T) (r : ↥(longInjectiveActualForkRoles t.pivot.val t.birth.val)) :=
    (hF t r).choose
  have hE' :
      |((longInjectiveLastBirthRoster (liveProposals (physicalCompleteOffers N) z.graph)
          k e.val none (longInjectiveEdgeEnds e.val)).card:ℝ)-h*(2*h)^k|≤ε*(h*(2*h)^k) := hE
  exact longInjective_actual_shape_count_relative N d k B L J a b z.graph base e
    hComp hSort hB hJ hD hOut hLong h Deg ε η hh hDeg
    (by unfold ε; positivity) (by unfold η; positivity) hE' fini
    (fun t r => (hF t r).choose_spec)
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
