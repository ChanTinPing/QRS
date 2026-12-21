module

public import TrueFourCycleNativeEffectiveCorePortDecompose
public import TrueFourCycleNativeConeDirectedGate
@[expose] public section

/-! Reversing the rim changes no physical bank or clock. The remaining
seed closure is an ordinary singleton bank, separate from every path
spoke and rim side. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.InvocationProgram
open JSP960.BookPrivateCavity
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B L : ℕ}

theorem actual_routed_closure_exact_outside_port
    (hinit : ∀ U∈os,Eligible g U) (ban : Finset Offer) (get : EffectiveScopedBase g os B ban→ℝ)
    (v : ℕ) (xs : Fin (L+1)↪ℕ) (hV : ∀ i,v≠xs i) (hL : 2≤L)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,xs j.castSucc,xs j.succ})
    (hBan : ∀ U∈os,U∈ban↔∃ j,(τ j).val=U)
    (e : HostEdge g) (he : e.val=conePathClosure xs)
    (r : Call Root g os B) (hF : (physicalCall r).focus={e.val})
    (hP : r.parent=none) (hSup : supportedFocus r)
    (q : ℕ) (s : ℝ) :
    (timed (get∘realRoutedEffectiveKey (Root:=Root) ban) (realRoutedEffectiveCatalogue ban)
      (realRoutedEffectiveNext ban) q (.inl r) s).2 = routedOutsideBit ban get q e s := by
  classical
  have hnone : ∀ U,r.parent=some U→U.val∈ban := by
    intro U h
    rw [hP] at h
    cases h
  have hN (U : OfferType os) (hU : (r,U)∈catalog r) (hUB : U.val∈ban) : False := by
    obtain ⟨j,hj⟩ := (hBan U.val (List.mem_toFinset.mp U.property)).mp hUB
    obtain ⟨_,f,hf,hE⟩ := (catalog_mem.mp hU).2
    have hf' : f=e.val := Finset.mem_singleton.mp (hF ▸ hf)
    have hC : conePathClosure xs∈faceEdges (τ j).val := by
      rw [hj,←he,←hf']
      exact mem_faceEdges.mpr hE
    rw [coneFace_exact_edges v xs hV (τ j).val j (hτ j)] at hC
    simp only [Finset.mem_insert,Finset.mem_singleton] at hC
    rcases hC with h|h|h
    · exact conePathClosure_not_spoke v xs hV (Finset.mem_image.mpr ⟨j.castSucc,Finset.mem_univ _,h.symm⟩)
    · exact conePathClosure_not_spoke v xs hV (Finset.mem_image.mpr ⟨j.succ,Finset.mem_univ _,h.symm⟩)
    · exact conePathClosure_not_rim xs hL (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,h.symm⟩)
  have hTyped : r.focus={e} := by
    ext u
    rw [←physicalFocus_mem_iff]
    change u.val∈(physicalCall r).focus ↔ _
    rw [hF,Finset.mem_singleton,Finset.mem_singleton]
    exact ⟨Subtype.ext,congrArg Subtype.val⟩
  cases q with
  | zero => rfl
  | succ q =>
    apply Bool.eq_iff_iff.mpr
    have hRoute := routed_core_bit_eq_named_and_outside_children hinit ban get r hSup hnone q s
    dsimp only at hRoute
    rw [hRoute]
    have hVac : ∀ U : OfferType os,(r,U)∈catalog r→U.val∈ban→
        get (.inl U)<s →
        (timed (get∘realRoutedEffectiveKey (Root:=Root) ban) (realRoutedEffectiveCatalogue ban)
          (realRoutedEffectiveNext ban) q (.inl (nextCall (r,U))) (get (.inl U))).2=false :=
      fun U hU hb _=>(hN U hU hb).elim
    simp only [hTyped,Finset.mem_singleton]
    rw [show (∀ u : HostEdge g,u = e → routedOutsideBit ban get (q+1) u s=true) ↔
      routedOutsideBit ban get (q+1) e s=true from
      ⟨fun h=>h e rfl,fun h u hu=>hu.symm ▸ h⟩]
    exact ⟨fun h=>h.1,fun h=>⟨h,hVac⟩⟩

end
end JSP960.TrueFourCycle
