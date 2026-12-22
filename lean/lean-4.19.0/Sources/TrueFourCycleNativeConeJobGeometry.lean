module

public import TrueFourCycleNativeNonfinalPortPayment
public import TrueFourCycleNativeLocalPrefixLanes
@[expose] public section

/-! For a finite genuine portfolio of open-cone jobs, the same
stopped tape provides the old payable pairs and determines which
late ports are literally untouched. The two initial endpoint
spokes are handled separately from the union of reached intervals. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {O C : Type*} {g : Graph} {os : List Offer} {L : ℕ}

def coneInitialPort (v : ℕ) (vs : Fin (L+1)↪ℕ) : Option Bool→Edge
  | none => conePathClosure vs
  | some dir => coneSpoke v vs (if dir then 0 else Fin.last L)

def coneExtremeGates (L : ℕ) : Finset (Fin L) :=
  (Finset.univ.filter (fun i : Fin L=>i.val=0)) ∪ (Finset.univ.filter (fun i : Fin L=>i.val+1=L))

theorem coneExtremeGates_card (L : ℕ) : (coneExtremeGates L).card≤2 := by
  have hS : coneExtremeGates L⊆isolatedOrdinalBoundary (L:=L) 1 (L-2) := by
    intro a ha
    rcases Finset.mem_union.mp ha with h|h
    · have h' := (Finset.mem_filter.mp h).2
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩)
    · have h' := (Finset.mem_filter.mp h).2
      by_cases hL : 2≤L
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩)
  exact (Finset.card_le_card hS).trans (isolatedOrdinalBoundary_card 1 (L-2))

theorem coneIncomingCharge_subset_gate
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (dir : Bool) (T : Offer) (i : Fin L) (hT : faceVerts T={v,vs i.castSucc,vs i.succ}) :
    coneIncomingCharge v vs dir i⊆faceEdges T := by
  rw [coneFace_exact_edges v vs hv T i hT]
  intro e he
  cases dir <;> simp only [coneIncomingCharge,coneChargeSpoke,Bool.false_eq_true,ite_false,ite_true,
    Finset.mem_insert,Finset.mem_singleton] at he ⊢ <;> rcases he with rfl|rfl <;> simp

theorem cone_interior_pair_avoids_all_initial_ports
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i) (hL : 2≤L)
    (dir : Bool) (T : Offer) (i : Fin L) (hi : i∉coneExtremeGates L)
    (hT : faceVerts T={v,vs i.castSucc,vs i.succ}) :
    ∀ mode,coneInitialPort v vs mode∉coneIncomingCharge v vs dir i := by
  intro mode h
  cases mode with
  | none =>
    exact cone_closure_not_in_named_gate v vs hv hL T i hT
      (coneIncomingCharge_subset_gate v vs hv dir T i hT h)
  | some b =>
    have h' : coneSpoke v vs (if b then 0 else Fin.last L)=
        coneSpoke v vs (coneChargeSpoke dir i) := by
      change coneSpoke v vs (if b then 0 else Fin.last L)∈
        {coneSpoke v vs (coneChargeSpoke dir i),coneRim vs i} at h
      exact (Finset.mem_insert.mp h).resolve_right (fun hh=>
        coneSpoke_ne_coneRim v vs hv _ _ (Finset.mem_singleton.mp hh))
    have val := congrArg Fin.val (coneSpoke_injective v vs hv h')
    apply hi
    cases b <;> cases dir <;>
      simp only [coneChargeSpoke,Bool.false_eq_true,ite_false,ite_true,Fin.val_zero,Fin.val_last,
        Fin.val_succ,Fin.val_castSucc] at val
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩)

set_option maxHeartbeats 1700000 in
theorem actual_cone_one_job_geometry
    (P : Presentation O C g os) (v : ℕ) (vs : Fin (L+1)↪ℕ)
    (hv : ∀ i,v≠vs i) (hL : 2≤L) (τ : Fin L→Offer)
    (hτ : ∀ j,faceVerts (τ j)={v,vs j.castSucc,vs j.succ})
    {seed : Finset Edge} {seen : Finset ℕ} {xs : List (Action C O)}
    (hCh : Chronology P seen xs) (hCore : ∀ T∈os,faceEdges T⊆seed → ∃ j,τ j=T)
    (r : C) (hInj : ∀ a∈P.catalog r,∀ b∈P.catalog r,P.kind a=P.kind b→a=b)
    (mode : Option Bool) (hFocus : (P.data r).focus⊆{coneInitialPort v vs mode}) :
    let dir := mode.getD false
    ∃ ord : List (Fin L),
      ord.IsChain (fun a b=>if dir then b.val=a.val+1 else a.val=b.val+1) ∧
      (∀ a,oldTouchedConePort P seed {r} xs a → a=coneInitialPort v vs mode ∨
        ∃ i∈ord,a∈coneIncomingCharge v vs dir i) ∧
      (∀ i∈ord.dropLast,∃ c o j,Action.invoke c o∈xs ∧ P.kind o=τ j ∧
        (P.data c).parent=some (τ i) ∧ (P.data c).focus=coneIncomingCharge v vs dir i) := by
  intro dir
  cases mode with
  | none =>
    refine ⟨[],by simp,?_,by simp⟩
    exact fun a ha=>Or.inl (actual_passive_closure_prefix_has_only_its_root_port P v vs hv hL τ hτ hCh hCore r hFocus ha)
  | some b =>
    change (P.data r).focus⊆{coneSpoke v vs (if b then 0 else Fin.last L)} at hFocus
    have h := actual_cone_endpoint_has_witnessed_port_interval P b v vs hv τ hτ hCh hCore r hInj hFocus
    rcases h with h|⟨o,i,c,ls,ho,hi,hF,hR,hChain,hCover⟩
    · exact ⟨[],by simp,fun a ha=>Or.inl (Finset.mem_singleton.mp (hFocus (h a ha))),by simp⟩
    · refine ⟨i::ls.map Prod.fst,hChain,?_,?_⟩
      · intro a ha
        rcases hCover a ha with hA|hA
        · exact Or.inl (Finset.mem_singleton.mp (hFocus hA))
        · exact Or.inr hA
      · intro a ha
        have hPar := (P.childParent r o (hCh.invoked_face_known P ho).1).trans (congrArg some hi)
        exact hR.nonfinal_port_has_invocation P b v vs hv τ hτ hCh i a hPar hF ha

end
end JSP960.TrueFourCycle

