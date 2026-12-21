module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshPositivePortWidth
public import TrueFourCycleIndependentOffShortActualRowsFromPortIdentity
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory NormedSpace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw
open JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators Topology Interval
noncomputable section

def offShortFreshFixedForcing
    (N d L a b : ℕ) (G : Graph) (base : Offer) (shared : Bool) (h : ℝ)
    (m : ℕ) (f : CutEdge G) : ℝ :=
  if m=a+b then h*h⁻¹^(1+a+b)*((a+b).choose a:ℝ)/((a+b).factorial:ℝ)*
      ((offShortFreshActualPortsAtPivot N d L a b G base shared f).card:ℝ) else 0

def offShortFreshFixedInfiniteRoot
    (N d L a b : ℕ) (G : Graph) (base : Offer) (shared : Bool) (h : ℝ)
    (e : CutEdge G) : ℝ :=
  let T := liveProposals (physicalCompleteOffers N) G
  let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
  let S := degreeGateNormHorizon h
  Neg.neg (degreeGateModelQ h 1 *
    ∫ u in (0:ℝ)..S, ∑ f : CutEdge G,
      (exp ℝ ((-(S-u)) • physicalTransition G T hw h)) (Pi.single f 1) e *
        (∑ m∈range (a+b+1),(-u)^m*offShortFreshFixedForcing N d L a b G base shared h m f))

/-- No new matrix norm estimate for fresh. Apply the literal
arbitrary-field common-prefix negative-trunk bound to its actual
one-degree local forcing. The pivot weight h occurs once. -/
theorem off_short_fresh_actual_infinite_root_l1 {v : ℝ} (hv : 0<v)
    (a b : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ i G,offDeepWheelGood N i G →
    let h := wheelCutDensity N (lowerCommonM₀ N) i
    let S := degreeGateNormHorizon h
    let q := degreeGateModelQ h 1
    ∀ d L : ℕ,∀ base : Offer,∀ shared : Bool,0≤S→0≤q→
      (∑ e : CutEdge G,|offShortFreshFixedInfiniteRoot N d L a b G base shared h e|)≤
        q*((N:ℝ)^v*S*(∑ m∈range (a+b+1),S^m*
          (∑ f : CutEdge G,|offShortFreshFixedForcing N d L a b G base shared h m f|))) := by
  filter_upwards [off_short_actual_signed_field_join hv] with N hN
  intro i G hg h S q d L base shared hS hq
  let K := offShortFreshFixedForcing N d L a b G base shared h
  have hBound := hN i G hg (a+b+1) (fun _ _=>0) K (fun _=>0)
    (offShortFreshFixedInfiniteRoot N d L a b G base shared h)
    q 0 hS hq (by simp)
  have hRead := hBound (fun e=>by
    simp [offShortFreshFixedInfiniteRoot,K,S,q,h,sub_eq_add_neg,mul_neg])
  simpa [K] using hRead

/-- Every real local port has a single incoming physical pivot.
Summing the local cardinal field over all pivots never replicates
a path once per original root. -/
theorem off_short_fresh_ports_sum_pivot
    (N d L a b : ℕ) (G : Graph) (base : Offer) (shared : Bool) :
    (∑ f : CutEdge G,(offShortFreshActualPortsAtPivot N d L a b G base shared f).card) =
      (offShortFreshActualUnmarkedPorts N d L a b G base shared).card := by
  let P := offShortFreshActualUnmarkedPorts N d L a b G base shared
  have hRoot : ∀ p∈P,p.1∈G.toFinset := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨w,hw,he⟩ := Finset.mem_map.mp hz
    change w.val=z at he
    subst z
    obtain ⟨e,he,hX⟩ := Finset.mem_biUnion.mp w.property
    obtain ⟨_,_,hObj⟩ := Finset.mem_image.mp hX
    have hEq := congrArg Prod.fst hObj
    exact List.mem_toFinset.mpr (hEq ▸ (Finset.mem_filter.mp he).2)
  have hSum := Finset.sum_fiberwise_of_maps_to hRoot (fun _=>1 : (Edge×(DegreeGateWord×DegreeGateWord))→ℕ)
  rw [←Finset.sum_attach] at hSum
  simpa [offShortFreshActualPortsAtPivot,P] using hSum

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
