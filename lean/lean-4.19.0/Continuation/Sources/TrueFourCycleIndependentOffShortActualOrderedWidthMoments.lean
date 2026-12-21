module

public import TrueFourCycleIndependentOffShortActualTransportTailMoments
public import TrueFourCycleIndependentOffShortActualRelativeAllRoots
public import TrueFourCycleIndependentOffShortActualStoppedCalibratedPorts
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival.Timeline JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- The very same width used by the transport and exponential tail is
the ordered (a,b) total of the priced relative and relaxation columns. -/
theorem off_short_release_port_width_ordered (N L : ℕ) (h : ℝ) :
    offShortReleasePortWidth N L h =
      ∑ a∈range (L+1),∑ b∈range (L+1),
        ((a+b).choose a:ℝ)*(degreeGateNormHorizon h)^(1+a+b)*
          (offShortReleaseLocalWidth a b*((N:ℝ)*h)) := by
  unfold offShortReleasePortWidth
  let S := degreeGateNormHorizon h
  let w (a b : ℕ) := ((a+b).choose a:ℝ)*S^(1+a+b)*
    (offShortReleaseLocalWidth a b*((N:ℝ)*h))
  rw [←off_short_sum_ordered_split_by_total L w]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro a ha
  have hm : a≤ m := (Finset.mem_filter.mp ha).2.1
  unfold w
  rw [Nat.add_sub_of_le hm,show 1+a+(m-a)=m+1 by omega]

/-- The relaxation cost on the exact actual accepted law, now with
the fixed shared port width and one scalar rejection multiplier. -/
theorem off_short_release_actual_relaxation_moment
    (N i d B L J M : ℕ) (base : Offer) (dial h ζ : ℝ)
    (hEq : h=wheelCutDensity N (lowerCommonM₀ N) i) (hD : J<d)
    (good : ℕ→Graph→Prop) (hWheel : ∀ G,good i G→ offDeepWheelGood N i G)
    (hGeom : ∀ G,good i G→G.toFinset⊆(physicalCompleteGraph N).toFinset ∧
      ∀ f : CutEdge G,f.val.1≤f.val.2)
    (hh : 1≤h) (hζ : 0≤ζ) (hSmall : ζ*degreeGateNormHorizon h≤1)
    (hClock : 2*degreeGateNormHorizon h=Real.log (1+2*h))
    (hq : 0≤degreeGateModelQ h 1)
    (hδ : (N:ℝ)^(-offDeepA)≤1)
    (hSmall' : 2*(N:ℝ)^(-offDeepA)*degreeGateNormHorizon h≤1)
    (hCap : ∀ G,good i G→∀ a≤L,∀ b≤L,
      ∀ p : degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G,
      (offShortActualLocalStart N d a b G p).2.card+J≤M)
    (hRow : ∀ G,good i G→let T := liveProposals (physicalCompleteOffers N) G
      let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
      ∀ e : CutEdge G, h⁻¹*(∑ τ : CutFace T,∑ j : CutEdge G,
        if e∈physicalFace G T hw τ ∧ j∈physicalFace G T hw τ ∧ j≠e
        then (1:ℝ) else 0) ≤ 2*(1+ζ))
    (hWidth : ∀ a≤L,∀ b≤L,
      guardedHostMean (physicalCompleteOffers N) good
        (fun G=>h⁻¹^(a+1+b)*((degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G).card:ℝ))
        i 0 (physicalCompleteGraph N)≤offShortReleaseLocalWidth a b*((N:ℝ)*h)) :
    let S := degreeGateNormHorizon h
    let x := S*(2*(1+ζ))
    guardedHostMean (physicalCompleteOffers N) good
      (offShortActualHostDebt N i d B L J base dial 1) i 0 (physicalCompleteGraph N) ≤
      (degreeGateModelQ h 1*offShortReleasePortWidth N L h)*
        ((B:ℝ)*(max 1 x)^B+(2:ℝ)⁻¹^(J-2*L)*(9*Real.exp 4)*h^2+
          (12*Real.exp 1)*(M:ℝ)*S) := by
  intro S x
  let C := (B:ℝ)*(max 1 x)^B+(2:ℝ)⁻¹^(J-2*L)*(9*Real.exp 4)*h^2+
    (12*Real.exp 1)*(M:ℝ)*S
  let q := degreeGateModelQ h 1
  let p (a b : ℕ) := (q*((a+b).choose a:ℝ)*S^(1+a+b))*
    (offShortReleaseLocalWidth a b*((N:ℝ)*h))*C
  refine (off_short_actual_second_moment_on_guard N i d B L J base dial h (by linarith)
    hEq hD hq good hGeom p (fun a ha b hb=>?_)).trans_eq ?_
  · have ha' : a≤L := by have := Finset.mem_range.mp ha; omega
    have hb' : b≤L := by have := Finset.mem_range.mp hb; omega
    exact off_short_actual_stopped_rejected_port_full_price N i d B L J a b M ha' hb'
      good hWheel h ζ (offShortReleaseLocalWidth a b*((N:ℝ)*h)) hEq hh hζ hSmall hClock
      hq hδ hSmall' (fun G hg=>hCap G hg a ha' b hb') hRow
      (by simpa only [Nat.add_comm a 1] using hWidth a ha' b hb')
  · rw [off_short_release_port_width_ordered]
    unfold p q
    simp only [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
