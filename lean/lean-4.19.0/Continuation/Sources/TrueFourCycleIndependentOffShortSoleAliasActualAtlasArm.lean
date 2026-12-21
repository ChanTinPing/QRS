module

public import TrueFourCycleIndependentOffShortSoleAliasAnchorPersists
public import BookPrivateCavitySameMStaticTrueDegreeGateAddress
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- Forward resource steps in the actual synthetic birth tree.
The entry and exiting formal resource are retained, unlike a
physical word alone. -/
inductive OffShortAtlasArm (C : DegreeGateCoverChart) :
    Edge → List (Offer × Edge) → Edge → Prop where
  | empty (e : Edge) : OffShortAtlasArm C e [] e
  | step {t : Offer} {f q : Edge} {w : List (Offer×Edge)}
      (ht : t∈C.roster) (hf : degreeGateBirthChild t f)
      (hTail : OffShortAtlasArm C f w q) :
      OffShortAtlasArm C (degreeGateBirthParent t) ((t,f)::w) q

def offShortAtlasArmEnrolled (W : List (Offer×Edge)) : List (ℕ×Finset ℕ) :=
  W.map (fun t=>(t.1.c,{t.2.1,t.2.2}))

/-- Each actual atlas arm supplies the formal fresh-resource trace of
1515c944. A previously enrolled vertex is bounded by the incoming
formal top; actual child tops strictly increase at every birth. -/
theorem off_short_actual_atlas_arm_fresh_resource_trace
    (C : DegreeGateCoverChart) (e q : Edge) (W : List (Offer×Edge))
    (h : OffShortAtlasArm C e W q)
    (U : Finset ℕ) (hU : ∀ x∈U,x≤e.2) :
    OffShortAliasFreshResourceTrace U {e.1,e.2} (offShortAtlasArmEnrolled W) ∧
    offShortAliasLastResource {e.1,e.2} (offShortAtlasArmEnrolled W)={q.1,q.2} := by
  induction h generalizing U with
  | empty e => exact ⟨trivial,rfl⟩
  | step ht hChild hTail ih =>
    rename_i t f q w
    have hTop := degree_gate_child_top t f hChild
    have hLt : (degreeGateBirthParent t).2<f.2 :=
      (degree_gate_tree_parent_decreases C f t ht hChild).2
    have hNew : t.c∉U := fun h=> (not_le_of_gt hLt) (hTop.symm ▸ hU t.c h)
    have hUf : ∀ x∈insert t.c U,x≤f.2 := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact hTop.symm.le
      · exact (hU x hx).trans hLt.le
    obtain ⟨hTrace,hEnd⟩ := ih (insert t.c U) hUf
    refine ⟨⟨hNew,?_,hTrace⟩,hEnd⟩
    rcases hChild with rfl|rfl
    · simp [degreeGateBirthParent,Finset.insert_subset_iff]
    · simp [degreeGateBirthParent,Finset.insert_subset_iff]

/-- Once a shared local positive birth is passed, a common formal
anchor below its exit top and present at the final mark stays on
every actual exit of the selected branch. -/
theorem off_short_actual_atlas_anchor_persistence
    (C : DegreeGateCoverChart) (e q : Edge) (W : List (Offer×Edge))
    (h : OffShortAtlasArm C e W q) (x : ℕ) (hx : x≤e.2) (hEnd : x∈({q.1,q.2}:Finset ℕ)) :
    x∈({e.1,e.2}:Finset ℕ) ∧ ∀ tf∈W,x∈({tf.2.1,tf.2.2}:Finset ℕ) := by
  let U := Finset.range (e.2+1)
  have hU : ∀ y∈U,y≤e.2 := fun y hy=>by
    have h := Finset.mem_range.mp hy
    omega
  have hxU : x∈U := Finset.mem_range.mpr (by omega)
  obtain ⟨hTrace,hE⟩ := off_short_actual_atlas_arm_fresh_resource_trace C e q W h U hU
  have hp := off_short_alias_formal_anchor_persists x U {e.1,e.2}
    (offShortAtlasArmEnrolled W) hxU hTrace (hE.symm ▸ hEnd)
  exact ⟨hp.1,fun tf ht=>hp.2 _ (List.mem_map_of_mem ht)⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
