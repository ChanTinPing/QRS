module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkNominalCleanCount
public import TrueFourCycleIndependentOffNativeTrueLongRootForkLiveFibreSum
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Instantiates the rooted relative tape count on every actual
directed live edge. No arbitrary choice of star centre remains. -/
theorem off_long_root_actual_direction_count
    (N : ℕ) (hN : 12≤N) (z : TrackingState) (hi : z.index≤sharedBFLH N)
    (hG : z.graph.Sublist (physicalCompleteGraph N))
    (q J l r : ℕ) (hMin : 2≤l+r) (hLong : 2*(q+1)≤l+r+1) (hClip : l+r≤J)
    (ξ : ℝ) :
    let h := sharedBFLD N z.index
    let p := sharedBFLp N z.index
    let d := (N:ℝ)*p
    (∀ x : GraphVertex z.graph,
      let P := effectivePhysicalLink z.graph x h
      (∀ j>0,j≤J+1→∀ u v,(P^j) u v≤2/h) ∧
      (∀ j≥q+1,j≤J+1→∀ u v,(P^j) u v≤2/d) ∧
      (∀ j≥q+1,j≤J+1→∀ u v,|(P^j) u v-1/d|≤ξ/d)) →
    ∀ xs∈offLongRootLiveDirections N z.graph,
      |((offLongRootOrientedFibre N l r z.graph xs.1 xs.2).card:ℝ)/h^(l+r)-p|≤
        p*(ξ+4*((l+r+1:ℕ):ℝ)^2/h) := by
  intro h p d hMix xs hxs
  let e : CutEdge z.graph := ⟨edge xs.1 xs.2,(mem_filter.mp hxs).2⟩
  let x : GraphVertex z.graph := if xs.1≤xs.2 then graphLeft z.graph e else graphRight z.graph e
  have hx : x.val=xs.1 := by
    by_cases h₀ : xs.1≤xs.2
    · simp [x,h₀,graphLeft,e,edge_of_le h₀]
    · have h₁ := le_of_not_ge h₀
      simp [x,h₀,graphRight,e,edge_comm xs.1 xs.2,edge_of_le h₁]
  let s : effectivePhysicalSpoke z.graph x := ⟨e,by rw [hx]; exact spoke_endpoint xs.1 xs.2⟩
  have hs : offLongRootSpokeName s=xs.2 := by
    change offEndpoint x.val (edge xs.1 xs.2)=xs.2
    rw [hx]
    apply off_long_root_neighbor_endpoint
    intro h
    have hOrd := (physicalCompleteGraph_labels N (hG.subset (List.mem_toFinset.mp e.2))).1
    simp [e,h,edge] at hOrd
  obtain ⟨hE,hM,hRet⟩ := hMix x
  have H := off_long_root_clean_count_from_actual_nominal_window N hN z hi hG x s q J l r
    hMin hLong hClip ξ hE hM hRet
  simpa only [hx,hs] using H

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
