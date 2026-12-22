module

public import TrueFourCycleNativeRoutedCoreBits
public import BookJointSurvivalReset
@[expose] public section

/-! Ordered scanner projection. Abstract semantic projections need
not be injective: clocks are preserved on the actual catalogue, so
stable merge sort maps exactly, even on ties. -/
namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.InvocationProgram
noncomputable section

variable {O O' C C' K V : Type*} [LinearOrder V]

theorem ordered_map_with_preserved_catalogue_clocks
    (get : O→V) (get' : O'→V) (m : O→O') (ls : List O)
    (h : ∀ o∈ls,get o=get' (m o)) :
    (ordered get ls).map (fun p=>(m p.1,p.2))=ordered get' (ls.map m) := by
  have hInput : (ls.map (fun o=>(o,get o))).map (fun p=>(m p.1,p.2)) =
      (ls.map m).map (fun o=>(o,get' o)) := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro a ha
    exact congrArg (Prod.mk (m a)) (h a ha)
  unfold ordered
  rw [←hInput]
  exact List.map_mergeSort (fun _ _ _ _=>rfl)

def projectedInvokes (kind : O→Option K) (w : List (Action C O)) : List K :=
  w.filterMap fun a=>match a with
    | .read _ _ => none
    | .invoke _ o => kind o

@[simp] theorem projectedInvokes_append (kind : O→Option K)
    (l r : List (Action C O)) :
    projectedInvokes kind (l++r)=projectedInvokes kind l++projectedInvokes kind r :=
  List.filterMap_append

@[simp] theorem projectedInvokes_read (kind : O→Option K) (c : C) (o : O)
    (ls : List (Action C O)) : projectedInvokes kind (.read c o::ls)=projectedInvokes kind ls := rfl

@[simp] theorem projectedInvokes_invoke (kind : O→Option K) (c : C) (o : O)
    (ls : List (Action C O)) :
    projectedInvokes kind (.invoke c o::ls)=(kind o).toList++projectedInvokes kind ls := by
  cases hk : kind o <;> simp [projectedInvokes,hk]

@[simp] theorem projectedInvokes_map_reads (kind : O→Option K) (c : C) (ls : List O) :
    projectedInvokes kind (ls.map (Action.read c))=[] := by
  induction ls with
  | nil => rfl
  | cons o rest ih => simpa only [List.map_cons,projectedInvokes_read] using ih

theorem paired_batches_project_named_invokes
    (kind : O→Option K) (kind' : O'→Option K)
    (child : O→V→List (Action C O)×Bool) (child' : O'→V→List (Action C' O')×Bool)
    (m : O→O') (c : C) (c' : C') (t : V) (ls : List (O×V))
    (h : ∀ p∈ls,kind' (m p.1)=kind p.1 ∧
      (child' (m p.1) p.2).2=(child p.1 p.2).2 ∧
      projectedInvokes kind' (child' (m p.1) p.2).1=projectedInvokes kind (child p.1 p.2).1) :
    let a := timedBatch child c t ls
    let b := timedBatch child' c' t (ls.map (fun p=>(m p.1,p.2)))
    projectedInvokes kind' b.1=projectedInvokes kind a.1 ∧ b.2=a.2 := by
  induction ls with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    rcases p with ⟨o,v⟩
    obtain ⟨hk,hBit,hChild⟩ := h (o,v) List.mem_cons_self
    obtain ⟨hP,hB⟩ := ih (fun a ha=>h a (List.mem_cons_of_mem _ ha))
    by_cases hv : v<t
    · cases hD : (child o v).2 <;>
        simp only [List.map_cons, timedBatch, hv, ite_true, hBit, hD, Bool.false_eq_true,
          ite_false,projectedInvokes_invoke,projectedInvokes_append,hk,hChild,hP,hB,and_self]
    · simpa only [List.map_cons,timedBatch,hv,ite_false] using And.intro hP hB

end
end JSP960.TrueFourCycle

