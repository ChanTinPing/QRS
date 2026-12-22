module

public import TrueFourCycleNativeRoutedNamedPayPair
@[expose] public section

/-! Recover the physical pair of each paid named ordinal from
its true routed caller. Choosing one direction per used gate
then leaves disjoint tags after the single genuine turn. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B L : ℕ}

theorem named_frontier_after_gate_eq_incoming_charge
    (dir : Bool) (v : ℕ) (vs : Fin (L+1)↪ℕ) (j : Fin L) :
    directionalFrontier dir v vs (if dir then j.succ else j.castSucc)=coneIncomingCharge v vs dir j := by
  classical
  cases dir
  · simp only [directionalFrontier,Bool.false_eq_true,ite_false,coneBackwardReach,Fin.val_castSucc,
      coneIncomingCharge,coneChargeSpoke]
    have ht : (Finset.univ.filter (fun i : Fin L=>i.val=j.val))={j} := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      exact Fin.ext_iff.symm
    rw [ht,Finset.image_singleton]
    ext e
    simp
  · simp only [directionalFrontier,ite_true,coneForwardReach,Fin.val_succ,coneIncomingCharge,coneChargeSpoke]
    have ht : (Finset.univ.filter (fun i : Fin L=>i.val+1=j.val+1))={j} := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,Nat.add_right_cancel_iff]
      exact Fin.ext_iff.symm
    rw [ht,Finset.image_singleton]
    ext e
    simp

set_option maxHeartbeats 3500000 in
theorem every_routed_named_gate_uses_its_actual_directional_resource_pair
    (hinit : ∀ T∈os,Eligible g T) (ban : Finset Offer)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i) (dir : Bool)
    (τ : Fin L→OfferType os)
    (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (hNamed : ∀ T : OfferType os,T.val∈ban→∃ j,T=τ j)
    (k : ℕ) (c : Call Root g os B) (p : Fin (L+1))
    (hC : RoutedConePort (actualPresentation Root g os B hinit) dir v vs (fun j=>(τ j).val) c p)
    (hSup : supportedFocus c)
    (l r : RealRoutedEffectiveAddress Root g os ban B→ℝ) (s : ℝ)
    (target : EffectiveScopedBase g os B ban) (path : List (RealRoutedEffectiveAddress Root g os ban B))
    (hPath : PairedPivotPath (realRoutedEffectiveCatalogue ban∘realRoutedEffectiveNext ban)
      (realRoutedEffectiveKey ban) target k l r s (realRoutedEffectiveCatalogue ban (.inl c)) path) :
    ∀ (a : Address Root g os B) (j : Fin L),Sum.inl a∈path→a.2=τ j→
      (physicalCall (nextCall a)).focus=coneIncomingCharge v vs dir j := by
  classical
  let P := actualPresentation Root g os B hinit
  have hw : ∀ T∈os.toFinset,Eligible g T := fun T hT=>hinit T (List.mem_toFinset.mp hT)
  induction k generalizing c p l r s path with
  | zero => exact hPath.elim
  | succ k ih =>
    cases path with
    | nil => exact hPath.elim
    | cons a rest =>
      obtain ⟨ha,_,_,_,_,_,hMore⟩ := hPath
      cases routed_catalogue_address_is_named_or_owned_offcore hw ban c hSup a ha with
      | inl hN =>
        obtain ⟨o,ho,rfl,hO⟩ := hN
        intro b j hb hBj
        rcases List.mem_cons.mp hb with hEq|hRest
        · have hE : b=o := Sum.inl.inj hEq
          subst b
          obtain ⟨_,hNext⟩ := routed_port_next_named_progress P dir v vs hv _ hτ hC ho j
            (congrArg Subtype.val hBj)
          exact (routed_cone_port_focus_eq_frontier P dir v vs _ hNext).trans
            (named_frontier_after_gate_eq_incoming_charge dir v vs j)
        · rcases hMore with ⟨_,rfl⟩|⟨_,_,_,hRec⟩
          · simp at hRest
          · have hbKind : ∃ i : Fin L,o.2=τ i := hNamed _ hO
            obtain ⟨i,hi⟩ := hbKind
            obtain ⟨_,hNext⟩ := routed_port_next_named_progress P dir v vs hv _ hτ hC ho i
              (congrArg Subtype.val hi)
            exact ih (nextCall o) _ hNext (eager_child_supported o.1 o.2) r l (r (.inl o)) _ hRec b j hRest hBj
      | inr hP =>
        obtain ⟨e,T,hOff,_,_,_,rfl⟩ := hP
        let a := effectiveEntryAddress (B:=B) ban e T hOff
        intro b _ hb _
        rcases List.mem_cons.mp hb with hN|hRest
        · cases hN
        · rcases hMore with ⟨_,rfl⟩|⟨_,_,_,hRec⟩
          · simp at hRest
          · obtain ⟨u,hu⟩ := routed_private_pivot_path_has_only_its_initial_tag ban e k (nextCall a)
              (r (.inr (e,a))) r l target rest hRec (.inl b) hRest
            cases hu

end
end JSP960.TrueFourCycle

