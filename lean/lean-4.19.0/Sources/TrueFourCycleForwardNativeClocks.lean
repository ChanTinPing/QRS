module

public import TrueFourCycleForwardActivePriority
public import TrueFourCycleForwardChronologicalWord
public import TrueFourCycleForwardActualOmissionCover
public import BookJointSurvivalRawSupportBound
@[expose] public section

/-! Index the exact real accepting worlds by the complete offer pool.
A common active occurrence has the false copy at both worlds. The
right-root test uses the true copy only for the displaced pivot. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def nativeForwardClock {d : ℕ} {os : List Offer}
    (label : Fin d ≃ OfferType os) (r : OfferType os×Bool→ℝ) : RawTwoTape d :=
  fun z => r (label z.1,z.2)

def nativeForwardPriority {d : ℕ} {os : List Offer}
    (label : Fin d ≃ OfferType os) (i : Fin d) (r : OfferType os×Bool→ℝ)
    (right : Bool) : Offer→ℝ :=
  forwardNamedPrio (fun T => r (T,right && decide (T.val=(label i).val)))

theorem nativeForwardPriority_key {d : ℕ} {os : List Offer}
    (label : Fin d ≃ OfferType os) (i : Fin d) (r : OfferType os×Bool→ℝ)
    (right : Bool) (j : Fin d) :
    nativeForwardPriority label i r right (label j).val =
      r (label j,right && decide (j=i)) := by
  unfold nativeForwardPriority
  rw [forwardNamedPrio_on_type]
  have hEq : ((label j).val=(label i).val) ↔ j=i :=
    ⟨fun h => label.injective (Subtype.ext h),fun h => congrArg (fun z => (label z).val) h⟩
  simp [hEq]

theorem nativeForwardGetter_priority {Root : Type*} {g : Graph} {os : List Offer} {B d : ℕ}
    (label : Fin d ≃ OfferType os) (i : Fin d) (r : OfferType os×Bool→ℝ)
    (world : Bool) :
    (twoRawForwardGetter (Root:=Root) (g:=g) (B:=B) (label i).val r world) =
      fun a => nativeForwardPriority label i r world a.2.val := by
  funext a
  unfold nativeForwardPriority
  rw [forwardNamedPrio_on_type]
  rfl

theorem nativeForwardClock_injective {d : ℕ} {os : List Offer}
    (label : Fin d ≃ OfferType os) (r : OfferType os×Bool→ℝ) (hr : Function.Injective r) :
    Function.Injective (nativeForwardClock label r) := by
  intro p q he
  have h := hr he
  exact Prod.ext (label.injective (congrArg Prod.fst h)) (congrArg (fun z : OfferType os×Bool => z.2) h)

theorem nativeForward_phase_order_perm {d : ℕ} {os : List Offer}
    (label : Fin d ≃ OfferType os) (hN : os.Nodup) (x : Fin d→ℝ) :
    (c4PhaseOrder (fun j => (label j).val) x).Perm os := by
  let lab := fun j => (label j).val
  let base := (List.finRange d).map lab
  have hbase : base.Perm os := by
    apply (List.perm_ext_iff_of_nodup (List.Nodup.map (Subtype.val_injective.comp label.injective)
      (List.nodup_finRange d)) hN).mpr
    intro T
    simp only [base,List.mem_map,List.mem_finRange,true_and]
    exact ⟨fun ⟨j,hj⟩ => hj ▸ List.mem_toFinset.mp (label j).property,
      fun h => ⟨label.symm ⟨T,List.mem_toFinset.mpr h⟩,congrArg Subtype.val (label.apply_symm_apply _)⟩⟩
  exact ((List.mergeSort_perm _ _).map lab).trans hbase

theorem nativeForward_sorted_phases {d : ℕ} {os : List Offer}
    (label : Fin d ≃ OfferType os) (hN : os.Nodup)
    (i : Fin d) (r : OfferType os×Bool→ℝ) (hr : Function.Injective r) :
    let lab := fun j => (label j).val
    let x := nativeForwardClock label r
    (c4PhaseOrder lab (hybrid x d)).Perm os ∧
    (c4PhaseOrder lab (hybrid (pointSwap i x) d)).Perm os ∧
    (c4PhaseOrder lab (hybrid x d)).Pairwise
      (fun a b => nativeForwardPriority label i r false a<nativeForwardPriority label i r false b) ∧
    (c4PhaseOrder lab (hybrid (pointSwap i x) d)).Pairwise
      (fun a b => nativeForwardPriority label i r true a<nativeForwardPriority label i r true b) := by
  intro lab x
  have hx := nativeForwardClock_injective label r hr
  have hF := true_twoClockOrder_strict i x hx
  refine ⟨nativeForward_phase_order_perm label hN _,nativeForward_phase_order_perm label hN _,?_,?_⟩
  · rw [←actual_sorted_left_is_shared_schedule i x hx lab,List.pairwise_map]
    apply (hF.filter leftPriorityFlag).imp_of_mem
    intro p q hp hq h
    have hp' : p.2=false := by
      have hh := (List.mem_filter.mp hp).2
      cases hP : p.2 <;> simp [leftPriorityFlag,hP] at hh ⊢
    have hq' : q.2=false := by
      have hh := (List.mem_filter.mp hq).2
      cases hQ : q.2 <;> simp [leftPriorityFlag,hQ] at hh ⊢
    rw [show lab p.1=(label p.1).val from rfl,show lab q.1=(label q.1).val from rfl,
      nativeForwardPriority_key,nativeForwardPriority_key]
    change r (label p.1,false)<r (label q.1,false)
    change r (label p.1,p.2)<r (label q.1,q.2) at h
    rwa [hp',hq'] at h
  · rw [←actual_sorted_right_is_shared_schedule i x hx lab,List.pairwise_map]
    apply (hF.filter (rightPriorityFlag i)).imp_of_mem
    intro p q hp hq h
    have hro (z : Fin d×Bool) (hz : z∈twoClockOrder i x) : z∈twoClockRoster i :=
      (List.mergeSort_perm (twoClockRoster i) fun a b => decide (x a≤x b)).mem_iff.mp hz
    have hp' := (twoClockOrder_right_flags_exact i p (hro p (List.mem_filter.mp hp).1)).mp (List.mem_filter.mp hp).2
    have hq' := (twoClockOrder_right_flags_exact i q (hro q (List.mem_filter.mp hq).1)).mp (List.mem_filter.mp hq).2
    rw [show lab p.1=(label p.1).val from rfl,show lab q.1=(label q.1).val from rfl,
      nativeForwardPriority_key,nativeForwardPriority_key]
    change x (twoClockChoose i p.1)<x (twoClockChoose i q.1)
    rwa [←hp',←hq']

end
end JSP960.TrueFourCycle
