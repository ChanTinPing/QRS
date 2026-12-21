module

public import TrueFourCycleNativeOpenFirstRole
public import TrueFourCycleNativeOpenBraceFiniteLength
@[expose] public section

/-! Forward retention is decided from the original order of six
sweeps. Either secondary slot can contain the opposite active
spoke; no chronological swap is used to prove the length cap. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B d L : ℕ}

set_option maxHeartbeats 12500000 in
theorem nonzero_clean_open_brace_original_order_covers_length
    (hinit : ∀ U∈os,Eligible g U) (ban : Finset Offer)
    (v : ℕ) (xs : Fin (L+1)↪ℕ) (hV : ∀ i,v≠xs i) (hL : 3≤L)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,xs j.castSucc,xs j.succ})
    (hNamed : ∀ U∈os,U∈ban↔∃ j,(τ j).val=U)
    (x : ScopeKeys g os B ban Bool→ℝ)
    (num : EffectiveScopedBase g os B ban≃Fin d) (i : Fin d)
    (q : ℕ) (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (a : Fin 3→HostEdge g) (tag : Fin 3→Root) (hR : ∀ j,r j=rootCall (tag j) {a j})
    (hDistinct : Function.Injective a)
    (hSet : ∀ j,(a j).val∈conePathSeed v xs) :
    let f (j : Fin 3) := routedBraceScore ban num q (r j) (t j)
    activePassiveBrace i (f 0) (f 1) (f 2) (ordinalMasterTape num x)≠0 →
    ((a 0).val=coneSpoke v xs 0 ∨ (a 0).val=coneSpoke v xs (Fin.last L)) ∧ L≤2*q := by
  classical
  intro f h
  have hSp (j : Fin 3) : (a j).val=conePathClosure xs ∨
      (a j).val=coneSpoke v xs 0∨(a j).val=coneSpoke v xs (Fin.last L) := by
    simpa only [conePathSeed,coneSpoke,Finset.mem_insert,Finset.mem_singleton] using hSet j
  have hDiff (j k : Fin 3) (hne : j≠k) : (a j).val≠(a k).val :=
    fun he=>hne (hDistinct (Subtype.ext he))
  have hFoc (j : Fin 3) : (physicalCall (r j)).focus={(a j).val} := by
    rw [hR]
    simp [rootCall,physicalCall,physicalFocus]
  have hSup (j : Fin 3) : supportedFocus (r j) := by
    rw [hR]
    change ({a j}:Finset (HostEdge g)).card≤1
    simp
  have hA : (a 0).val=coneSpoke v xs 0∨(a 0).val=coneSpoke v xs (Fin.last L) := by
    rcases hSp 0 with hC|hS
    · exfalso
      have hOther (j : Fin 3) (hj : j≠0) :
          ∃ b : Bool,(physicalCall (r j)).focus={coneSpoke v xs (if b then 0 else Fin.last L)} := by
        rw [hFoc]
        rcases hSp j with hC'|hS'|hS'
        · exact (hDiff j 0 hj (hC'.trans hC.symm)).elim
        · exact ⟨true,by simpa using congrArg (fun e : Edge=>({e}:Finset Edge)) hS'⟩
        · exact ⟨false,by simpa using congrArg (fun e : Edge=>({e}:Finset Edge)) hS'⟩
      exact h (open_brace_zero_when_first_is_closure hinit ban v xs hV hL τ hτ hNamed
        x num i q r t (a 0) hC (tag 0) (hR 0) hOther hSup)
    · exact hS
  refine ⟨hA,?_⟩
  obtain ⟨j,hj,⟨Z₀,_⟩,⟨Z₁,_⟩⟩ :=
    actual_three_root_brace_has_two_scoped_active_routes ban x num i q r t h
  let key := realRoutedEffectiveKey (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  let nxt := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  have hNotClosure : (a j).val≠conePathClosure xs := by
    intro he
    let P := actualPresentation Root g os B hinit
    have hGeom (b : Bool) (hPort : (a 0).val=coneSpoke v xs (if b then 0 else Fin.last L)) :
        RoutedConePort P b v xs (fun k=>(τ k).val) (r 0) (if b then 0 else Fin.last L) :=
      .endpoint _ ((hFoc 0).trans (congrArg (fun e : Edge=>({e}:Finset Edge)) hPort))
    have hRP := Z₁.route
    change PairedPivotPath (cat∘nxt) key (num.symm i) q _ _ (t j) (cat (.inl (r j))) Z₁.path at hRP
    have hCat : cat (.inl (r j)) = cat (.inl (rootCall (tag j) {a j})) :=
      congrArg (fun c : Call Root g os B => cat (.inl c)) (hR j)
    rw [hCat] at hRP
    rcases hA with hA|hA
    · exact actual_endpoint_and_closure_cannot_share_effective_pivot hinit ban v xs hV (by omega)
        τ hτ hNamed (a j) he (tag j) q q (t j) (t 0) _ _ _ _ (num.symm i) Z₁.path Z₀.path
        true (r 0) 0 (hGeom true hA) (hSup 0) hRP Z₀.route
    · exact actual_endpoint_and_closure_cannot_share_effective_pivot hinit ban v xs hV (by omega)
        τ hτ hNamed (a j) he (tag j) q q (t j) (t 0) _ _ _ _ (num.symm i) Z₁.path Z₀.path
        false (r 0) (Fin.last L) (hGeom false hA) (hSup 0) hRP Z₀.route
  have hB := (hSp j).resolve_left hNotClosure
  have hChoose (p p' : List (RealRoutedEffectiveAddress Root g os ban B))
      (hCover : ∀ k : Fin L,∃ a : Address Root g os B,
        Sum.inl a∈p++p' ∧ a.2=τ k)
      (hp : p.length≤q) (hp' : p'.length≤q) : L≤2*q := by
    let ks := ((p++p').map key).toFinset
    let named (k : Fin L) : EffectiveScopedBase g os B ban := .inl (τ k)
    have hIncl : Finset.univ.image named⊆ks := by
      intro z hz
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨a,ha,he⟩ := hCover k
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨.inl a,ha,congrArg Sum.inl he⟩)
    have hCard : (Finset.univ.image named).card=L := by
      rw [Finset.card_image_of_injective _ (fun _ _ hEq=>
        named_cone_offers_distinct v xs hV τ hτ (Sum.inl.inj hEq))]
      simp
    calc
      L≤ks.card := hCard.symm.trans_le (Finset.card_le_card hIncl)
      _≤((p++p').map key).length := List.toFinset_card_le _
      _≤2*q := by simp; omega
  have hL₀ := paired_pivot_path_length_le_depth _ _ _ q _ _ _ _ _ Z₀.route
  have hL₁ := paired_pivot_path_length_le_depth _ _ _ q _ _ _ _ _ Z₁.route
  rcases hA with h0|h0 <;> rcases hB with hj'|hj'
  · exact (hDiff j 0 hj (hj'.trans h0.symm)).elim
  · exact hChoose Z₀.path Z₁.path
      (opposite_actual_routed_pivotal_paths_cover_all_named_gates hinit ban v xs hV τ hτ hNamed
        (r 0) (r j) (hSup 0) (hSup j) (by rw [hFoc,h0]) (by rw [hFoc,hj'])
        q q (t 0) (t j) _ _ _ _ (num.symm i) Z₀.path Z₁.path Z₀.route Z₁.route) hL₀ hL₁
  · exact hChoose Z₁.path Z₀.path
      (opposite_actual_routed_pivotal_paths_cover_all_named_gates hinit ban v xs hV τ hτ hNamed
        (r j) (r 0) (hSup j) (hSup 0) (by rw [hFoc,hj']) (by rw [hFoc,h0])
        q q (t j) (t 0) _ _ _ _ (num.symm i) Z₁.path Z₀.path Z₁.route Z₀.route) hL₁ hL₀
  · exact (hDiff j 0 hj (hj'.trans h0.symm)).elim

end
end JSP960.TrueFourCycle
