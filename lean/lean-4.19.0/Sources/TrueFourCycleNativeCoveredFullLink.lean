module

public import TrueFourCycleNativeRoutedPivotalInterval
@[expose] public section

/-! A genuine shared pivot from opposite endpoint scans forces
both actual named ancestries, together, to cover the *entire*
preplanted link. The statement uses the explicit occurrence
routing and holds even when the host has a pre-existing extra. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B L : ℕ}

theorem named_cone_offers_distinct
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (τ : Fin L→OfferType os)
    (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ}) :
    Function.Injective τ := by
  intro i j h
  have hMem : coneRim vs i∈faceEdges (τ i).val := by
    rw [coneFace_exact_edges v vs hv _ i (hτ i)]
    simp
  exact (coneRim_incident_gate_iff v vs hv _ i j (hτ j)).mp (h ▸ hMem)

set_option maxHeartbeats 3500000 in
theorem opposite_actual_routed_pivotal_paths_cover_all_named_gates
    (hinit : ∀ T∈os,Eligible g T) (ban : Finset Offer)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (τ : Fin L→OfferType os)
    (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (hBan : ∀ T∈os,T∈ban ↔ ∃ j,(τ j).val=T)
    (s₀ s₁ : Call Root g os B) (hSup₀ : supportedFocus s₀) (hSup₁ : supportedFocus s₁)
    (hF₀ : (physicalCall s₀).focus={coneSpoke v vs 0})
    (hF₁ : (physicalCall s₁).focus={coneSpoke v vs (Fin.last L)})
    (k₀ k₁ : ℕ) (t₀ t₁ : ℝ)
    (l₀ r₀ l₁ r₁ : RealRoutedEffectiveAddress Root g os ban B→ℝ)
    (target : EffectiveScopedBase g os B ban)
    (path₀ path₁ : List (RealRoutedEffectiveAddress Root g os ban B))
    (h₀ : PairedPivotPath (realRoutedEffectiveCatalogue ban∘realRoutedEffectiveNext ban)
      (realRoutedEffectiveKey ban) target k₀ l₀ r₀ t₀ (realRoutedEffectiveCatalogue ban (.inl s₀)) path₀)
    (h₁ : PairedPivotPath (realRoutedEffectiveCatalogue ban∘realRoutedEffectiveNext ban)
      (realRoutedEffectiveKey ban) target k₁ l₁ r₁ t₁ (realRoutedEffectiveCatalogue ban (.inl s₁)) path₁) :
    ∀ j : Fin L,∃ a : Address Root g os B,Sum.inl a∈path₀++path₁ ∧ a.2=τ j := by
  let P := actualPresentation Root g os B hinit
  have e₀ : RoutedConePort P true v vs (fun j=>(τ j).val) s₀ 0 := .endpoint _ hF₀
  have e₁ : RoutedConePort P false v vs (fun j=>(τ j).val) s₁ (Fin.last L) := .endpoint _ hF₁
  obtain ⟨q₀,_,hVisit₀,hEnd₀⟩ := routed_pivotal_link_visits_exact_required_named_interval hinit ban
    v vs hv true τ hτ hBan k₀ s₀ 0 e₀ hSup₀ l₀ r₀ t₀ target path₀ h₀
  obtain ⟨q₁,_,hVisit₁,hEnd₁⟩ := routed_pivotal_link_visits_exact_required_named_interval hinit ban
    v vs hv false τ hτ hBan k₁ s₁ (Fin.last L) e₁ hSup₁ l₁ r₁ t₁ target path₁ h₁
  have hA (j : Fin L) (h : j.val < q₀.val) :
      ∃ a : Address Root g os B,Sum.inl a∈path₀++path₁ ∧ a.2=τ j := by
    obtain ⟨a,hm,hK⟩ := hVisit₀ j (by simp [routedConeProgress,routedNamedRank]) (by simpa [routedConeProgress,routedNamedRank] using h)
    exact ⟨a,List.mem_append_left _ hm,hK⟩
  have hB (j : Fin L) (h : q₁.val≤j.val) :
      ∃ a : Address Root g os B,Sum.inl a∈path₀++path₁ ∧ a.2=τ j := by
    have hRank : routedNamedRank false j < routedConeProgress false q₁ := by
      simp only [routedNamedRank,routedConeProgress,Bool.false_eq_true,ite_false]
      omega
    obtain ⟨a,hm,hK⟩ := hVisit₁ j (by simp [routedConeProgress,routedNamedRank]) hRank
    exact ⟨a,List.mem_append_right _ hm,hK⟩
  intro j
  cases target with
  | inl T =>
    obtain ⟨i,hI,hQi⟩ := hEnd₀
    obtain ⟨i',hI',hQi'⟩ := hEnd₁
    have he : i=i' := named_cone_offers_distinct v vs hv τ hτ (hI.symm.trans hI')
    subst i'
    by_cases h : j.val < i.val+1
    · exact hA j (by simpa [hQi] using h)
    · exact hB j (by simp [hQi']; omega)
  | inr a =>
    obtain ⟨e,b⟩ := a
    have hBoth := (opposite_shared_private_tags_cover_every_named_gate v vs hv q₀ q₁ hEnd₀ hEnd₁).1 j
    exact hBoth.elim (hA j) (hB j)

end
end JSP960.TrueFourCycle

