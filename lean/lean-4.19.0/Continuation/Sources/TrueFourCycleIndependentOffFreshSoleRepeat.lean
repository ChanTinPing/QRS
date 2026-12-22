module

public import TrueFourCycleIndependentOffFreshSeamlessDecode
public import BookPrivateCavitySameMStaticTrueDegreeGatePhysicalAncestry
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw

/-- Sole formal collision among all positive labels. It is allowed
across the two distinct terminal indices only. This is an isolated
sector hypothesis, not a consequence of first-repeat alone. -/
def OffFreshSolePair {F V : Type*} (paint : F→V) (U : Set F) (b c : F) : Prop :=
  b∈U ∧ c∈U ∧ b≠c ∧ paint b=paint c ∧
    ∀ x∈U,∀ y∈U,paint x=paint y → x=y ∨ (x=b ∧ y=c) ∨ (x=c ∧ y=b)

theorem off_fresh_sole_pair_delete {F V : Type*} {paint : F→V} {U : Set F} {b c : F}
    (h : OffFreshSolePair paint U b c) :
    Set.InjOn paint (U\{c}) := by
  intro x hx y hy he
  rcases h.2.2.2.2 x hx.1 y hy.1 he with hEq | ⟨_,hec⟩ | ⟨hec,_⟩
  · exact hEq
  · exact (hy.2 (hec ▸ Set.mem_singleton c)).elim
  · exact (hx.2 (hec ▸ Set.mem_singleton c)).elim

/-- The full enrolled image is unchanged: any fresh gate tip tested
against it stays fresh after the one redundant formal copy is erased. -/
theorem off_fresh_sole_pair_image_delete {F V : Type*} {paint : F→V} {U : Set F} {b c : F}
    (h : OffFreshSolePair paint U b c) :
    paint '' (U\{c}) = paint '' U := by
  have hSubset : U \ {c} ⊆ U := fun _ hz => hz.1
  apply Set.Subset.antisymm (Set.image_mono hSubset)
  rintro v ⟨x,hU,rfl⟩
  by_cases hx : x=c
  · subst x
    exact ⟨b,⟨h.1,by simpa using h.2.2.1⟩,h.2.2.2.1⟩
  · exact ⟨x,⟨hU,by simpa using hx⟩,rfl⟩

theorem off_fresh_painted_join_nodup {F V : Type*}
    {paint : F→V} {U : Set F} {b c : F}
    (hs : OffFreshSolePair paint U b c) (core : List F)
    (hN : core.Nodup) (hU : ∀ x∈core,x∈U) (hc : c∉core) :
    (core.map paint).Nodup := by
  apply (List.nodup_map_iff_inj_on hN).mpr
  intro x hx y hy he
  apply off_fresh_sole_pair_delete hs
  · exact ⟨hU _ hx,by intro ht; have hEq : x=c := Set.mem_singleton_iff.mp ht; exact hc (hEq ▸ hx)⟩
  · exact ⟨hU _ hy,by intro ht; have hEq : y=c := Set.mem_singleton_iff.mp ht; exact hc (hEq ▸ hy)⟩
  · exact he

/-- Formal incidences with a common anchor, distinct nonanchor slots,
equal physical nonanchor labels, force one physical terminal focus.
No claim about common formal labels follows from equal physical edges. -/
theorem off_fresh_same_focus_from_chart (C : DegreeGateCoverChart)
    (a b c : ℕ) (e f : Edge)
    (hL : e=(a,b) ∨ e=(b,a)) (hR : f=(a,c) ∨ f=(c,a))
    (hEq : C.φ b=C.φ c) :
    degreeGatePaintEdge C.φ e = canonicalEdge (C.φ a) (C.φ b) ∧
    degreeGatePaintEdge C.φ f = canonicalEdge (C.φ a) (C.φ b) := by
  obtain rfl|rfl := hL <;> obtain rfl|rfl := hR <;>
    simp [degreeGatePaintEdge,canonicalEdge,hEq,min_comm,max_comm]

#print axioms off_fresh_sole_pair_delete
#print axioms off_fresh_sole_pair_image_delete
#print axioms off_fresh_painted_join_nodup
#print axioms off_fresh_same_focus_from_chart
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
