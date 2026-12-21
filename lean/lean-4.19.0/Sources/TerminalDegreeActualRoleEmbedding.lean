module

public import TerminalDegreeCanonicalRoleCode
public import TerminalDegreeRootedChartCount
@[expose] public section

/-! This is the literal connector between a bounded retained degree
route and the actual cut's rooted chart counter. Frozen original labels
and the distinguished terminal label are not resampled. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.BookJointSurvival
noncomputable section

theorem degree_role_normalize_order {k m : ℕ} (P : DegreeRolePlan k m) :
    ∀ e∈degreeRoleEdges P,e.1≤e.2 := by
  classical
  intro e he
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp he
  rcases mem_insert.mp hj with rfl|hj
  · exact le_trans (min_le_left ..) (le_max_left ..)
  · have he := mem_singleton.mp hj
    rw [he]
    exact le_trans (min_le_left ..) (le_max_left ..)

theorem degree_actual_chart_get_rooted_embedding
    (g : Graph) (hOrd : ∀ e∈g.toFinset,e.1<e.2)
    (U : Finset ℕ) (last : Option ℕ) (zs : List ℕ) (es : List Edge) (os : List Offer)
    (h : degreeParentChart g U last zs es os) (hFresh : degreeFreshAlong U zs)
    (n : ℕ) (hU : ∀ z∈U.toList++zs,z<n)
    (R : Finset (Fin (U.toList++zs).length)) (ρ : Fin (U.toList++zs).length→Fin n)
    (hPins : ∀ i∈R,(U.toList++zs).get i=(ρ i).val) :
    ∃ (P : DegreeRolePlan (U.toList++zs).length zs.length)
      (f : Fin (U.toList++zs).length→Fin n),
      f∈degreePositiveChartEmbeddings R ρ (degreeRoleEdges P) g ∧
      (∀ e∈degreeRoleEdges P,e.1<e.2) ∧
      os.map faceVerts=degreeRoleDecode P f := by
  classical
  obtain ⟨P,f,hinj,hlabel,hE,hRead⟩:=degree_actual_chart_has_role_code g U last zs es os h hFresh n hU
  refine ⟨P,f,?_,?_,hRead⟩
  · unfold degreePositiveChartEmbeddings liveRootedExtensions
    apply mem_filter.mpr
    refine ⟨?_,?_⟩
    · have hh : Function.Injective f ∧ (∀ i∈R,f i=ρ i) :=
        ⟨hinj,fun i hi=>Fin.ext ((hlabel i).trans (hPins i hi))⟩
      simpa [t4RootedRoster] using hh
    · intro e he
      obtain ⟨v,hv,rfl⟩:=mem_image.mp he
      exact List.mem_toFinset.mp (hE v hv)
  · intro e he
    have hle := degree_role_normalize_order P e he
    apply lt_of_le_of_ne hle
    intro hEq
    have h1 := hOrd _ (hE e he)
    rw [hEq,edge_of_le le_rfl] at h1
    exact (lt_irrefl _ h1)

#print axioms degree_actual_chart_get_rooted_embedding
end
end JSP960.TerminalDegreeAdaptive
