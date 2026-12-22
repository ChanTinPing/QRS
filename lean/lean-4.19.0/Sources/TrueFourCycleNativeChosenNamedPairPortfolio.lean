module

public import TrueFourCycleNativeRoutedFoci
@[expose] public section

/-! Select one actual leg for each named ordinal. Dropping the
named pivot (if any) and the single turn leaves a disjoint family
of paid physical resource pairs. No loss grows with link length. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B L : ℕ}

set_option maxHeartbeats 4200000 in
theorem opposite_routed_legs_choose_disjoint_nonpivot_named_arrivals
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
    ∃ (keep : Finset (Fin L)) (pick : keep→Bool) (a : keep→Address Root g os B),
      (Finset.univ \ keep).card≤2 ∧
      (∀ j : keep,Sum.inl (a j)∈(if pick j then path₀ else path₁) ∧
        (a j).2=τ j.val ∧ (.inl (a j).2 : EffectiveScopedBase g os B ban)≠target) ∧
      (∀ i j : keep,i≠j→Disjoint (physicalCall (nextCall (a i))).focus (physicalCall (nextCall (a j))).focus) := by
  classical
  let P := actualPresentation Root g os B hinit
  have e₀ : RoutedConePort P true v vs (fun j=>(τ j).val) s₀ 0 := .endpoint _ hF₀
  have e₁ : RoutedConePort P false v vs (fun j=>(τ j).val) s₁ (Fin.last L) := .endpoint _ hF₁
  obtain ⟨q₀,_,hVisit₀,hEnd₀⟩ := routed_pivotal_link_visits_exact_required_named_interval hinit ban
    v vs hv true τ hτ hBan k₀ s₀ 0 e₀ hSup₀ l₀ r₀ t₀ target path₀ h₀
  obtain ⟨q₁,_,hVisit₁,hEnd₁⟩ := routed_pivotal_link_visits_exact_required_named_interval hinit ban
    v vs hv false τ hτ hBan k₁ s₁ (Fin.last L) e₁ hSup₁ l₁ r₁ t₁ target path₁ h₁
  have hC : q₁.val≤q₀.val := by
    cases target with
    | inl T =>
      obtain ⟨i,hI,hi⟩ := hEnd₀
      obtain ⟨j,hJ,hj⟩ := hEnd₁
      have he := named_cone_offers_distinct v vs hv τ hτ (hI.symm.trans hJ)
      subst j
      simp [hi,hj]
    | inr a =>
      obtain ⟨e,b⟩ := a
      have h := opposite_named_frontiers_meet_at_same_spoke_or_rim v vs hv q₀ q₁ hEnd₀ hEnd₁
      rcases h with ⟨h,_⟩|⟨_,h₀',h₁',_⟩ <;> omega
  let dir (j : Fin L) := decide (j.val < q₀.val)
  let S : Finset (Fin L) := Finset.univ.filter (fun j=>(.inl (τ j) : EffectiveScopedBase g os B ban)≠target)
  let keep := S \ coneSeamDrop S dir
  have hPivot : (Finset.univ \ S).card≤1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have hI : (.inl (τ i) : EffectiveScopedBase g os B ban)=target := by
      by_contra h
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    have hJ : (.inl (τ j) : EffectiveScopedBase g os B ban)=target := by
      by_contra h
      exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    exact named_cone_offers_distinct v vs hv τ hτ (Sum.inl.inj (hI.trans hJ.symm))
  have hSeam : (coneSeamDrop S dir).card≤1 := by
    have hF (j : Fin L) (hj : j∈coneSeamDrop S dir) : j.val=q₀.val := by
      obtain ⟨_,i,_,hi,hj',hEq⟩ := Finset.mem_filter.mp hj
      simp [dir] at hi hj'
      omega
    exact Finset.card_le_one.mpr (fun i hi j hj=>Fin.ext ((hF i hi).trans (hF j hj).symm))
  have hMiss : (Finset.univ \ keep).card≤2 := by
    have hIncl : Finset.univ \ keep⊆(Finset.univ \ S)∪coneSeamDrop S dir := by
      intro j hj
      obtain ⟨_,hN⟩ := Finset.mem_sdiff.mp hj
      by_cases h : j∈S
      · exact Finset.mem_union_right _ (by
          by_contra hh
          exact hN (Finset.mem_sdiff.mpr ⟨h,hh⟩))
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩)
    exact ((Finset.card_le_card hIncl).trans (Finset.card_union_le _ _)).trans (by omega)
  have hA (j : keep) : ∃ o : Address Root g os B,Sum.inl o∈(if dir j.val then path₀ else path₁) ∧ o.2=τ j.val := by
    by_cases h : j.val.val < q₀.val
    · have hDir : dir j.val=true := decide_eq_true h
      simp only [hDir,↓reduceIte]
      exact hVisit₀ j.val (by simp [routedConeProgress,routedNamedRank])
        (by simpa [routedConeProgress,routedNamedRank] using h)
    · have hDir : dir j.val=false := decide_eq_false h
      simp only [hDir,Bool.false_eq_true,↓reduceIte]
      apply hVisit₁ j.val (by simp [routedConeProgress,routedNamedRank])
      simp only [routedConeProgress,routedNamedRank,Bool.false_eq_true,ite_false]
      have hOrd := j.val.isLt
      omega
  choose a hPa hT using hA
  have hPair (j : keep) : (physicalCall (nextCall (a j))).focus=coneIncomingCharge v vs (dir j.val) j.val := by
    have hn (T : OfferType os) (hT : T.val∈ban) : ∃ i,T=τ i := by
      obtain ⟨i,hi⟩ := (hBan T.val (List.mem_toFinset.mp T.property)).mp hT
      exact ⟨i,Subtype.ext hi.symm⟩
    have hm := hPa j
    cases hDir : dir j.val with
    | false =>
      simp only [hDir,Bool.false_eq_true,ite_false] at hm
      simpa only [hDir] using every_routed_named_gate_uses_its_actual_directional_resource_pair
        hinit ban v vs hv false τ hτ hn k₁ s₁ (Fin.last L) e₁ hSup₁ l₁ r₁ t₁ target path₁ h₁ (a j) j.val hm (hT j)
    | true =>
      simp only [hDir,ite_true] at hm
      simpa only [hDir] using every_routed_named_gate_uses_its_actual_directional_resource_pair
        hinit ban v vs hv true τ hτ hn k₀ s₀ 0 e₀ hSup₀ l₀ r₀ t₀ target path₀ h₀ (a j) j.val hm (hT j)
  refine ⟨keep,fun j=>dir j.val,a,hMiss,fun j=>⟨hPa j,hT j,?_⟩,?_⟩
  · rw [hT]
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp j.property).1).2
  · intro i j h
    rw [hPair i,hPair j]
    exact retained_cone_incoming_charges_pairwise_disjoint v vs hv S dir i.property j.property
      (fun he=>h (Subtype.ext he))

end
end JSP960.TrueFourCycle

