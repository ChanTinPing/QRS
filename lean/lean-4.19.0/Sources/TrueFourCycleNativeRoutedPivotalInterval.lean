module

public import TrueFourCycleNativeRoutedConePort
@[expose] public section

/-! Every actual positive routed pivot word traverses an honest
named interval. Its last named gate, or its eventual physical
private tag, specifies the stopping spoke of that interval. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B L : ℕ}

def routedConeProgress (dir : Bool) (p : Fin (L+1)) : ℕ :=
  if dir then p.val else L-p.val

def routedNamedRank (dir : Bool) (j : Fin L) : ℕ :=
  if dir then j.val else L-1-j.val

theorem routedNamedRank_injective (dir : Bool) : Function.Injective (routedNamedRank (L:=L) dir) := by
  intro i j h
  apply Fin.ext
  cases dir <;> simp [routedNamedRank] at h <;> omega

theorem routed_named_gate_progress_eq_rank (dir : Bool) (j : Fin L) :
    routedConeProgress dir (if dir then j.castSucc else j.succ)=routedNamedRank dir j ∧
    routedConeProgress dir (if dir then j.succ else j.castSucc)=routedNamedRank dir j+1 := by
  cases dir <;> simp [routedConeProgress,routedNamedRank]
  all_goals omega

theorem causal_paired_pivot_path_contains_its_mark
    {O A : Type*} (children : O→List O) (kind : O→A) (target : A)
    (k : ℕ) (l r : O→ℝ) (s : ℝ) (row path : List O)
    (h : PairedPivotPath children kind target k l r s row path) :
    ∃ o∈path,kind o=target := by
  induction k generalizing l r s row path with
  | zero => exact False.elim h
  | succ k ih =>
    cases path with
    | nil => exact False.elim h
    | cons o rest =>
      obtain ⟨_,_,_,_,_,_,hMore⟩ := h
      rcases hMore with ⟨hK,_⟩|⟨_,_,_,hRec⟩
      · exact ⟨o,List.mem_cons_self,hK⟩
      · obtain ⟨u,hu,hK⟩ := ih _ _ _ _ _ hRec
        exact ⟨u,List.mem_cons_of_mem _ hu,hK⟩

def RoutedPivotIntervalEnd (ban : Finset Offer) (v : ℕ) (vs : Fin (L+1)↪ℕ) (dir : Bool)
    (τ : Fin L→OfferType os) (target : EffectiveScopedBase g os B ban) (q : Fin (L+1)) : Prop :=
  match target with
  | .inl T => ∃ j,T=τ j ∧ q=(if dir then j.succ else j.castSucc)
  | .inr (e,_) => e.val∈directionalFrontier dir v vs q

set_option maxHeartbeats 4500000 in
theorem routed_pivotal_link_visits_exact_required_named_interval
    (hinit : ∀ T∈os,Eligible g T) (ban : Finset Offer)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i) (dir : Bool)
    (τ : Fin L→OfferType os)
    (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (hBan : ∀ T∈os,T∈ban ↔ ∃ j,(τ j).val=T)
    (k : ℕ) (c : Call Root g os B) (p : Fin (L+1))
    (hC : RoutedConePort (actualPresentation Root g os B hinit) dir v vs (fun j=>(τ j).val) c p)
    (hSup : supportedFocus c)
    (l r : RealRoutedEffectiveAddress Root g os ban B→ℝ) (s : ℝ)
    (target : EffectiveScopedBase g os B ban) (path : List (RealRoutedEffectiveAddress Root g os ban B))
    (hPath : PairedPivotPath (realRoutedEffectiveCatalogue ban∘realRoutedEffectiveNext ban)
      (realRoutedEffectiveKey ban) target k l r s (realRoutedEffectiveCatalogue ban (.inl c)) path) :
    ∃ q : Fin (L+1),routedConeProgress dir p≤routedConeProgress dir q ∧
      (∀ j : Fin L,(routedConeProgress dir p≤routedNamedRank dir j →
        routedNamedRank dir j < routedConeProgress dir q →
        ∃ a : Address Root g os B,Sum.inl a∈path ∧ a.2=τ j)) ∧
      RoutedPivotIntervalEnd ban v vs dir τ target q := by
  classical
  let P := actualPresentation Root g os B hinit
  have hw : ∀ T∈os.toFinset,Eligible g T := fun T hT=>hinit T (List.mem_toFinset.mp hT)
  induction k generalizing c p l r s path with
  | zero => exact False.elim hPath
  | succ k ih =>
    cases path with
    | nil => exact False.elim hPath
    | cons a rest =>
      obtain ⟨ha,_,_,_,_,_,hMore⟩ := hPath
      cases routed_catalogue_address_is_named_or_owned_offcore hw ban c hSup a ha with
      | inl hN =>
        obtain ⟨o,ho,rfl,hO⟩ := hN
        obtain ⟨j,hj⟩ := (hBan o.2.val (List.mem_toFinset.mp o.2.property)).mp hO
        have hEq : o.2=τ j := Subtype.ext hj.symm
        obtain ⟨hIn,hNext⟩ := routed_port_next_named_progress P dir v vs hv _ hτ hC ho j hj.symm
        let q := if dir then j.succ else j.castSucc
        have hRanks := routed_named_gate_progress_eq_rank dir j
        have h₀ : routedConeProgress dir p=routedNamedRank dir j := hIn.symm ▸ hRanks.1
        have h₁ : routedConeProgress dir q=routedNamedRank dir j+1 := hRanks.2
        have hAt (i : Fin L) (hr : routedNamedRank dir i=routedNamedRank dir j) :
            ∃ a : Address Root g os B,Sum.inl a∈Sum.inl o::rest ∧ a.2=τ i := by
          have hi := routedNamedRank_injective dir hr
          exact ⟨o,List.mem_cons_self,hi.symm ▸ hEq⟩
        rcases hMore with ⟨hTar,rfl⟩|⟨_,_,_,hRec⟩
        · refine ⟨q,by omega,?_,?_⟩
          · intro i hi hf
            exact hAt i (by omega)
          · rw [←hTar]
            exact ⟨j,hEq,rfl⟩
        · obtain ⟨q',hp,hAll,hEnd⟩ := ih (nextCall o) q hNext (eager_child_supported o.1 o.2)
            r l (r (.inl o)) rest hRec
          refine ⟨q',by omega,?_,hEnd⟩
          intro i hi hj'
          by_cases hR : routedNamedRank dir i=routedNamedRank dir j
          · exact hAt i hR
          · obtain ⟨o',ho',hi'⟩ := hAll i (by omega) hj'
            exact ⟨o',List.mem_cons_of_mem _ ho',hi'⟩
      | inr hP =>
        obtain ⟨e,T,hOff,_,he,_,rfl⟩ := hP
        let a := effectiveEntryAddress (B:=B) ban e T hOff
        have hPort : e.val∈directionalFrontier dir v vs p := by
          rw [←routed_cone_port_focus_eq_frontier P dir v vs (fun j=>(τ j).val) hC]
          exact (physicalFocus_mem_iff c e).mpr he
        have hTarget : ∃ b,target=.inr (e,b) := by
          rcases hMore with ⟨hK,_⟩|⟨_,_,_,hRec⟩
          · exact ⟨a,hK.symm⟩
          · obtain ⟨r',hr',hT⟩ := causal_paired_pivot_path_contains_its_mark _ _ _ k _ _ _ _ rest hRec
            obtain ⟨b,hb⟩ := routed_private_pivot_path_has_only_its_initial_tag ban e k (nextCall a)
              (r (.inr (e,a))) r l target rest hRec r' hr'
            exact ⟨b,hT.symm.trans (congrArg (realRoutedEffectiveKey ban) hb)⟩
        refine ⟨p,le_rfl,fun _ h₁ h₂=>(not_lt_of_ge h₁ h₂).elim,?_⟩
        obtain ⟨b,rfl⟩ := hTarget
        exact hPort

end
end JSP960.TrueFourCycle

