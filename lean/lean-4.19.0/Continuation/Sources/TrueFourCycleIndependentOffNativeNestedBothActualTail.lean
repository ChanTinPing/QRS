module

public import TrueFourCycleIndependentOffNativeNestedLeftActualTail
public import TrueFourCycleIndependentOffNativeCoefficientSwap
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.CodegreeMomentAssembly JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology Interval
noncomputable section

private theorem off_native_nested_swap_native (N d l r k : ℕ) (G : Graph)
    (z : DegreeGateHostMarkedObject) (hz : z∈degreeGateNativeMarkedSector N d l r k G) :
    offNativeSwapMarks z∈degreeGateNativeMarkedSector N d r l k G := by
  obtain ⟨e,he,hX⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨⟨m,n⟩,hmn,rfl⟩ := Finset.mem_image.mp hX
  obtain ⟨hPair,hNe,hType,hL,hR,hCut⟩ := Finset.mem_filter.mp hmn
  obtain ⟨hm,hn⟩ := Finset.mem_product.mp hPair
  refine Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_image.mpr ⟨(n,m),?_ ,?_⟩⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hn,hm⟩,hNe.symm,hType.symm,hR,hL,
      fun j=>⟨fun ⟨hr,hl,h⟩=>(hCut j).mp ⟨hl,hr,h.symm⟩,
        fun h=>by obtain ⟨hl,hr,h⟩ := (hCut j).mpr h; exact ⟨hr,hl,h.symm⟩⟩⟩
  · change (e,(n.1,m.1),n.2)=(e,(n.1,m.1),m.2)
    rw [hType]

def offNativeNestedRightRoster (N d l r k : ℕ) (G : Graph) : Finset DegreeGateHostMarkedObject :=
  (degreeGateNativeMarkedSector N d r l k G).filter
    (fun z=>∃ f R,z.2.1.1=z.2.1.2++(z.2.2,f)::R)

theorem off_native_nested_right_roster_is_swap (N d l r k : ℕ) (G : Graph) :
    offNativeNestedRightRoster N d l r k G=
      (offNativeNestedLeftRoster N d l r k G).map offNativeSwapMarks.toEmbedding := by
  ext z
  constructor
  · intro hz
    obtain ⟨hNative,hCone⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_map.mpr ⟨offNativeSwapMarks z,Finset.mem_filter.mpr ⟨?_,hCone⟩,?_⟩
    · exact off_native_nested_swap_native N d r l k G z hNative
    · rcases z with ⟨_,⟨_,_⟩,_⟩
      rfl
  · rintro h
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp h
    obtain ⟨hNative,hCone⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨off_native_nested_swap_native N d l r k G w hNative,hCone⟩

theorem off_native_nested_right_score_eq (N d l r k : ℕ) (G : Graph) (K : Edge→ℝ) (dial : ℝ) :
    offNativeRetainedDialScore N d G (offNativeNestedRightRoster N d l r k G) K dial=
    offNativeRetainedDialScore N d G (offNativeNestedLeftRoster N d l r k G) K dial := by
  unfold offNativeRetainedDialScore
  rw [off_native_nested_right_roster_is_swap,Finset.sum_map]
  congr 2
  apply Finset.sum_congr rfl
  intro z _
  change K (offNativeSwapMarks z).1 * degreeGateNativeMarkedCoefficient N d G 1 dial (offNativeSwapMarks z)
    = K z.1 * degreeGateNativeMarkedCoefficient N d G 1 dial z
  rw [off_native_marked_coefficient_swap]
  rfl

/-- Sum both raw orientations once. The one-orientation readout
already built in the native factor two, so the average of the
two doubled readouts is the actual ordered coefficient sum. -/
def offNativeNestedBothActualScore (L : ℕ) (base : Offer) (N i : ℕ)
    (G : Graph) (dial : ℝ) : ℝ :=
  let d := offNativeNestedLeftDepth L N i
  ∑ r∈range (offShortReleaseCutoff L N+1),∑ l∈range r,
    (offNativeRetainedDialScore N d G (offNativeNestedLeftRoster N d l r l G)
      (offShortReleaseActualGradient N base G) dial+
     offNativeRetainedDialScore N d G (offNativeNestedRightRoster N d l r l G)
      (offShortReleaseActualGradient N base G) dial)/2

theorem off_native_nested_both_score_eq (L : ℕ) (base : Offer) (N i : ℕ)
    (G : Graph) (dial : ℝ) :
    offNativeNestedBothActualScore L base N i G dial=offNativeNestedLeftActualScore L base N i G dial := by
  unfold offNativeNestedBothActualScore offNativeNestedLeftActualScore
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro l _
  rw [off_native_nested_right_score_eq]
  ring

theorem off_native_nested_both_actual_absolute_tail
    (L : ℕ) (base : Offer) (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun N=>prob (independentOffPrefixLaw N) (fun z=>decide
      (ε*(N:ℝ)^(3/2:ℝ) <
        |∑ i∈range (lowerCommonSteps N),∫ dial in (0:ℝ)..1,
          (1-dial)*offNativeNestedBothActualScore L base N i
            (offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) z) dial|))) atTop (𝓝 0) := by
  simp only [off_native_nested_both_score_eq]
  exact off_native_nested_left_actual_absolute_tail L base ε hε

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
