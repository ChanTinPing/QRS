module

public import TrueFourCycleNativeInitialActualChartMembership
@[expose] public section

/-! On the effective open link the third seed resource is the
closure edge. It touches no named gate, and its private tag
cannot be reached by either real directional endpoint.
This remains true in the initially defective cut graphs. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B L : ℕ}

theorem cone_closure_avoids_actual_frontiers
    (v : ℕ) (xs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠xs i) (hL : 2≤L)
    (dir : Bool) (p : Fin (L+1)) :
    conePathClosure xs∉directionalFrontier dir v xs p := by
  cases dir <;> simp only [directionalFrontier,Bool.false_eq_true,ite_false,ite_true,
    coneForwardReach,coneBackwardReach]
  all_goals
    intro h
    rcases Finset.mem_union.mp h with hS|hR
    · apply conePathClosure_not_spoke v xs hv
      exact Finset.mem_image.mpr ⟨p,Finset.mem_univ _,(Finset.mem_singleton.mp hS).symm⟩
    · apply conePathClosure_not_rim xs hL
      obtain ⟨j,_,hJ⟩ := Finset.mem_image.mp hR
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hJ⟩

theorem cone_closure_seed_routed_pivot_is_on_its_own_private_tag
    (hinit : ∀ T∈os,Eligible g T) (ban : Finset Offer)
    (v : ℕ) (xs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠xs i) (hL : 2≤L)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,xs j.castSucc,xs j.succ})
    (hBan : ∀ T∈os,T∈ban ↔ ∃ j,(τ j).val=T)
    (e : HostEdge g) (he : e.val=conePathClosure xs) (R : Root)
    (d : ℕ) (t : ℝ) (l r : RealRoutedEffectiveAddress Root g os ban B→ℝ)
    (target : EffectiveScopedBase g os B ban)
    (path : List (RealRoutedEffectiveAddress Root g os ban B))
    (h : PairedPivotPath (realRoutedEffectiveCatalogue ban∘realRoutedEffectiveNext ban)
      (realRoutedEffectiveKey ban) target d l r t
      (realRoutedEffectiveCatalogue ban (.inl (rootCall R {e}))) path) :
    ∃ a,target=.inr (e,a) := by
  classical
  let c : Call Root g os B := rootCall R {e}
  have hw : ∀ T∈os.toFinset,Eligible g T := fun T hT=>hinit T (List.mem_toFinset.mp hT)
  have hS : supportedFocus c := by change ({e}:Finset (HostEdge g)).card≤1; simp
  cases d with
  | zero => exact h.elim
  | succ k =>
    cases path with
    | nil => exact h.elim
    | cons o rest =>
      obtain ⟨ho,_,_,_,_,_,hMore⟩ := h
      cases routed_catalogue_address_is_named_or_owned_offcore hw ban c hS o ho with
      | inl hN =>
        obtain ⟨o,ho,_,hT⟩ := hN
        obtain ⟨j,hj⟩ := (hBan o.2.val (List.mem_toFinset.mp o.2.property)).mp hT
        obtain ⟨f,hf,hF⟩ := (catalog_mem.mp ho).2.2
        have hF' : f=e.val := by simpa [physicalCall,physicalFocus,c,rootCall] using hf
        have hQ : conePathClosure xs∈faceEdges (τ j).val := by
          rw [hj,←he,←hF']
          exact mem_faceEdges.mpr hF
        rw [coneFace_exact_edges v xs hv (τ j).val j (hτ j)] at hQ
        rcases Finset.mem_insert.mp hQ with q|q
        · exact (conePathClosure_not_spoke v xs hv (Finset.mem_image.mpr
            ⟨j.castSucc,Finset.mem_univ _,q.symm⟩)).elim
        rcases Finset.mem_insert.mp q with q|q
        · exact (conePathClosure_not_spoke v xs hv (Finset.mem_image.mpr
            ⟨j.succ,Finset.mem_univ _,q.symm⟩)).elim
        · exact (conePathClosure_not_rim xs hL (Finset.mem_image.mpr
            ⟨j,Finset.mem_univ _,(Finset.mem_singleton.mp q).symm⟩)).elim
      | inr hP =>
        obtain ⟨f,T,hOff,_,hf,_,rfl⟩ := hP
        have hEq : f=e := by simpa [c,rootCall] using hf
        subst f
        let a := effectiveEntryAddress (B:=B) ban e T hOff
        rcases hMore with ⟨hT,_⟩|⟨_,_,_,hR⟩
        · exact ⟨a,hT.symm⟩
        · obtain ⟨z,hz,hZ⟩ := causal_paired_pivot_path_contains_its_mark _ _ _ k _ _ _ _ _ hR
          obtain ⟨b,hB⟩ := routed_private_pivot_path_has_only_its_initial_tag ban e k (nextCall a)
            (r (.inr (e,a))) r l target rest hR z hz
          exact ⟨b,hZ.symm.trans (congrArg (realRoutedEffectiveKey ban) hB)⟩

theorem actual_endpoint_and_closure_cannot_share_effective_pivot
    (hinit : ∀ T∈os,Eligible g T) (ban : Finset Offer)
    (v : ℕ) (xs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠xs i) (hL : 2≤L)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,xs j.castSucc,xs j.succ})
    (hBan : ∀ T∈os,T∈ban ↔ ∃ j,(τ j).val=T)
    (e : HostEdge g) (he : e.val=conePathClosure xs) (R : Root)
    (d₁ d₂ : ℕ) (t₁ t₂ : ℝ)
    (l₁ r₁ l₂ r₂ : RealRoutedEffectiveAddress Root g os ban B→ℝ)
    (target : EffectiveScopedBase g os B ban)
    (a b : List (RealRoutedEffectiveAddress Root g os ban B))
    (dir : Bool) (c : Call Root g os B) (p : Fin (L+1))
    (hc : RoutedConePort (actualPresentation Root g os B hinit) dir v xs (fun j=>(τ j).val) c p)
    (hSup : supportedFocus c)
    (hA : PairedPivotPath (realRoutedEffectiveCatalogue ban∘realRoutedEffectiveNext ban)
      (realRoutedEffectiveKey ban) target d₁ l₁ r₁ t₁
      (realRoutedEffectiveCatalogue ban (.inl (rootCall R {e}))) a)
    (hB : PairedPivotPath (realRoutedEffectiveCatalogue ban∘realRoutedEffectiveNext ban)
      (realRoutedEffectiveKey ban) target d₂ l₂ r₂ t₂
      (realRoutedEffectiveCatalogue ban (.inl c)) b) : False := by
  obtain ⟨y,rfl⟩ := cone_closure_seed_routed_pivot_is_on_its_own_private_tag hinit ban v xs hv hL
    τ hτ hBan e he R d₁ t₁ l₁ r₁ target a hA
  obtain ⟨q,_,_,hQ⟩ := routed_pivotal_link_visits_exact_required_named_interval hinit ban v xs hv dir
    τ hτ hBan d₂ c p hc hSup l₂ r₂ t₂ (.inr (e,y)) b hB
  exact cone_closure_avoids_actual_frontiers v xs hv hL dir q (he ▸ hQ)

end
end JSP960.TrueFourCycle

