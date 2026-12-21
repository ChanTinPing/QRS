module

public import TrueFourCycleEffectiveRelativeDirectedCatalogue
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory Filter JSP960.BookPrivateCavity
open scoped Classical BigOperators Topology
noncomputable section
variable {E T : Type*} [DecidableEq T] [Fintype E] [Fintype T]

omit [DecidableEq T] [Fintype E] [Fintype T] in
theorem effective_directed_core_catalogue_subset (C : Catalog (E:=E) (T:=T))
    (keep : E→Prop) (keepType : T→Prop) (e : E) :
    (effectiveDirectedCoreCatalogue C keep keepType).offers e⊆C.offers e := by
  by_cases he : keep e
  · exact fun t ht=>((effective_directed_core_catalogue_offer he t).mp ht).1
  · rw [effective_directed_core_catalogue_removed he]

theorem effective_directed_core_exists_paired_field (C : Catalog (E:=E) (T:=T))
    (keep : E→Prop) (keepType : T→Prop) {B : ℝ}
    (hB : 0≤B) (hRows : ∀ e,((C.offers e).card:ℝ)≤B) :
    let D := effectiveDirectedCoreCatalogue C keep keepType
    ∃ U V : C(ClockWindow, (E×T)→ℝ), Tendsto C.depthMap atTop (𝓝 U) ∧
      Tendsto D.depthMap atTop (𝓝 V) ∧
      C.pairedOnUnit (extendMap U) ∧ D.pairedOnUnit (extendMap V) := by
  intro D
  have hD : ∀ e,((D.offers e).card:ℝ)≤B := fun e=>
    (by exact_mod_cast Finset.card_le_card (effective_directed_core_catalogue_subset C keep keepType e) :
      ((D.offers e).card:ℝ)≤((C.offers e).card:ℝ)).trans (hRows e)
  obtain ⟨U,hU⟩ := depthMap_exists_limit C hB hRows
  obtain ⟨V,hV⟩ := depthMap_exists_limit D hB hD
  exact ⟨U,V,hU,hV,limit_is_pairedOnUnit C hB hRows U hU,
    limit_is_pairedOnUnit D hB hD V hV⟩

#print axioms effective_directed_core_exists_paired_field
end
end JSP960.TrueFourCycle

