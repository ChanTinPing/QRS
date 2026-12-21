module

public import TrueFourCycleNativeConeOwnedIntegral
public import TrueFourCycleNativeDistinctRootsNamedGate
public import TrueFourCycleNativeLateTetraNamedCanonicalDisabled
@[expose] public section

/-! Only physically banned named entries can support a nonzero
signed exterior term. All the ordinary keys and only these named
keys are therefore charged by the actual array price estimates. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B m d : ℕ}

theorem nonzero_named_effective_brace_is_banned
    (hinit : ∀ U∈os,Eligible g U) (ban : Finset Offer)
    (x : ScopeKeys g os B ban Bool→ℝ)
    (num : EffectiveScopedBase g os B ban≃Fin d) (w : OfferType os) (q : ℕ)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ) (hr : supportedFocus (r 0))
    (h : activePassiveBrace (num (.inl w))
      (routedBraceScore ban num q (r 0) (t 0))
      (routedBraceScore ban num q (r 1) (t 1))
      (routedBraceScore ban num q (r 2) (t 2))
      (ordinalMasterTape num x)≠0) :
    w.val∈ban := by
  classical
  obtain ⟨j,_,⟨Z,_⟩,_⟩ := actual_three_root_brace_has_two_scoped_active_routes ban x num
    (num (.inl w)) q r t h
  let key := realRoutedEffectiveKey (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  let next := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  have hR : PairedPivotPath (cat∘next) key (.inl w) q
      (masterScoreSelector x Z.sx∘key) (masterScoreSelector x Z.sy∘key)
      (t 0) (cat (.inl (r 0))) Z.path := by
    simpa only [Equiv.symm_apply_apply] using Z.route
  obtain ⟨z,hz,hKey⟩ := causal_paired_pivot_path_contains_its_mark _ _ _ _ _ _ _ _ _ hR
  cases z with
  | inr z => cases hKey
  | inl a =>
    have hw : ∀ U∈os.toFinset,Eligible g U := fun U hU=>hinit U (List.mem_toFinset.mp hU)
    have hB := (routed_pivotal_named_member_has_actual_supported_caller hw ban q (r 0) hr (t 0)
      _ _ (.inl w) Z.path hR a hz).2.2
    change Sum.inl a.2=Sum.inl w at hKey
    simpa only [Sum.inl.inj hKey] using hB

theorem named_effective_exterior_eq_empty_off_ban
    (hinit : ∀ U∈os,Eligible g U)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (phys : OfferType os≃Fin m) (ord : EffectiveScopedBase g os B ban≃Fin d)
    (q : ℕ) (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ) (hr : supportedFocus (r 0))
    (w : OfferType os) (hw : w.val∉ban) :
    namedEffectiveStoppedBraceLoss hinit seed seen ban phys ord q r t w=∅ := by
  apply Set.eq_empty_iff_forall_not_mem.mpr
  intro x hx
  exact hw (nonzero_named_effective_brace_is_banned hinit ban x _ w q r t hr hx.2)

set_option maxHeartbeats 7000000 in
theorem native_effective_exterior_split
    (hinit : ∀ U∈os,Eligible g U)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (phys : OfferType os≃Fin m) (ord : EffectiveScopedBase g os B ban≃Fin d)
    (q : ℕ) (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ) (hr : supportedFocus (r 0)) :
    let μ : Measure (ScopeKeys g os B ban Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    (∑ u, (μ (effectiveCoreExteriorEvent hinit seed seen ban phys ord q r t u)).toReal)≤
    (∑ u, (μ (ordinaryEffectiveStoppedBraceLoss hinit seed seen ban phys ord q r t u)).toReal) +
    (∑ w∈Finset.univ.filter (fun w : OfferType os=>w.val∈ban),
      (μ (namedEffectiveStoppedBraceLoss hinit seed seen ban phys ord q r t w)).toReal) := by
  classical
  intro μ
  let A (u : EffectiveScopedBase g os B ban) :=
    (μ (ordinaryEffectiveStoppedBraceLoss hinit seed seen ban phys ord q r t u)).toReal
  let N (w : OfferType os) :=
    (μ (namedEffectiveStoppedBraceLoss hinit seed seen ban phys ord q r t w)).toReal
  have hS : (∑ w : OfferType os,N w)=∑ w∈Finset.univ.filter (fun w : OfferType os=>w.val∈ban),N w := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : w.val∈ban
    · simp [hw]
    · simp [hw,N,named_effective_exterior_eq_empty_off_ban hinit seed seen ban phys ord q r t hr w hw]
  rw [Fintype.sum_sum_type]
  change (∑ w,N w)+(∑ a,A (.inr a))≤(∑ u,A u)+_
  rw [Fintype.sum_sum_type,hS]
  linarith only [Finset.sum_nonneg (s:=(Finset.univ : Finset (OfferType os)))
    (f:=fun w=>A (.inl w)) (fun _ _=>ENNReal.toReal_nonneg)]

theorem face_edges_in_tetra_seed_imply_vertices_subset {V : Finset ℕ} {T : Offer}
    (h : faceEdges T⊆tetraNamedSeed V) : faceVerts T⊆V := by
  have hAB : (T.a,T.b)∈faceEdges T := by simp [mem_faceEdges,Offer.edges]
  have hBC : (T.b,T.c)∈faceEdges T := by simp [mem_faceEdges,Offer.edges]
  have hab := mem_tetraNamedSeed.mp (h hAB)
  have hbc := mem_tetraNamedSeed.mp (h hBC)
  intro x hx
  simp only [faceVerts,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact hab.1
  · exact hab.2.1
  · exact hbc.2.1

end
end JSP960.TrueFourCycle
