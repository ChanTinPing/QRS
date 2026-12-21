module

public import TrueFourCycleNativeNamedBatchProjection
public import TrueFourCycleMixedBraceChronology
public import BookJointSurvivalExtraStop
@[expose] public section

/-! Raw physical sweeps do not depend on the storage capacity of
logical occurrence histories. In particular the real seed's B=q
overflow and the per-core B=2q comparison live on the same real tape.
The effective independent arrays are not transported by this map. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookJointSurvival.InvocationProgram PhysicalInvocation
open scoped List
noncomputable section

variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

def lowerCapacityCall (b : ℕ) (c : Call Root g os B) : Call Root g os b :=
  ⟨c.root,⟨c.history.back.take b,List.length_take_le _ _⟩,c.focus,c.parent⟩

def lowerCapacityAddress (b : ℕ) (z : Address Root g os B) : Address Root g os b :=
  (lowerCapacityCall b z.1,z.2)

def lowerCapacityAction (b : ℕ) : Action (Call Root g os B) (Address Root g os B) →
    Action (Call Root g os b) (Address Root g os b)
  | .read c o => .read (lowerCapacityCall b c) (lowerCapacityAddress b o)
  | .invoke c o => .invoke (lowerCapacityCall b c) (lowerCapacityAddress b o)

@[simp] theorem lower_capacity_root (b : ℕ) (tag : Root) (f : Finset (HostEdge g)) :
    lowerCapacityCall b (rootCall (os:=os) (L:=B) tag f)=rootCall tag f := by
  simp [lowerCapacityCall,rootCall,History.empty]

@[simp] theorem lower_capacity_catalog (b : ℕ) (c : Call Root g os B) :
    (catalog c).map (lowerCapacityAddress b)=catalog (lowerCapacityCall b c) := by
  classical
  unfold catalog
  rw [List.map_map]
  rfl

theorem lower_capacity_next (b : ℕ) (hb : b≤B) (z : Address Root g os B) :
    lowerCapacityCall b (nextCall z)=nextCall (lowerCapacityAddress b z) := by
  classical
  have hL :
      ((z.2::z.1.history.back).take B).take b=(z.2::z.1.history.back.take b).take b := by
    rw [List.take_take,Nat.min_eq_left hb]
    cases b with
    | zero => rfl
    | succ b =>
      simp only [List.take_succ_cons,List.take_take,Nat.min_eq_left (Nat.le_succ b)]
  unfold lowerCapacityCall lowerCapacityAddress nextCall History.push
  simp only [Call.mk.injEq,History.mk.injEq, and_self, and_true]
  exact ⟨rfl,hL,rfl⟩

set_option maxHeartbeats 7500000 in
theorem raw_timed_project_capacity (b : ℕ) (hb : b≤B)
    {V : Type*} [LinearOrder V] (clock : OfferType os→V) (q : ℕ)
    (c : Call Root g os B) (t : V) :
    timed (clock∘Prod.snd) catalog nextCall q (lowerCapacityCall b c) t =
      ((timed (clock∘Prod.snd) catalog nextCall q c t).1.map (lowerCapacityAction b),
        (timed (clock∘Prod.snd) catalog nextCall q c t).2) := by
  induction q generalizing c t with
  | zero => rfl
  | succ q ih =>
    let f := lowerCapacityAddress (Root:=Root) (g:=g) (os:=os) (B:=B) b
    let M := lowerCapacityAction (Root:=Root) (g:=g) (os:=os) (B:=B) b
    let get (z : Address Root g os B) := clock z.2
    let get' (z : Address Root g os b) := clock z.2
    let a := fun z u=>timed get catalog nextCall q (nextCall z) u
    let a' := fun z u=>timed get' catalog nextCall q (nextCall z) u
    have hC (z : Address Root g os B) (u : V) : a' (f z) u=((a z u).1.map M,(a z u).2) := by
      dsimp only [a,a',f]
      rw [←lower_capacity_next b hb z]
      exact ih (nextCall z) u
    have hB (ls : List (Address Root g os B×V)) :
        timedBatch a' (lowerCapacityCall b c) t (ls.map (fun z=>(f z.1,z.2))) =
          ((timedBatch a c t ls).1.map M,(timedBatch a c t ls).2) := by
      induction ls with
      | nil => rfl
      | cons z zs iZ =>
        obtain ⟨z,u⟩ := z
        by_cases ht : u<t
        · cases hbit : (a z u).2 <;>
            simp [timedBatch,ht,hC z u,hbit,iZ,M,f,lowerCapacityAction]
        · simpa only [List.map_cons,timedBatch,ht,if_false] using iZ
    have hOrd := ordered_map_with_preserved_catalogue_clocks get get' f (catalog c) (fun _ _=>rfl)
    change (ordered get (catalog c)).map (fun p=>(f p.1,p.2)) =
      ordered get' ((catalog c).map (lowerCapacityAddress b)) at hOrd
    rw [lower_capacity_catalog] at hOrd
    change
      ((catalog (lowerCapacityCall b c)).map (Action.read (lowerCapacityCall b c)) ++
        (timedBatch a' (lowerCapacityCall b c) t (ordered get' (catalog (lowerCapacityCall b c)))).1,
        (timedBatch a' (lowerCapacityCall b c) t (ordered get' (catalog (lowerCapacityCall b c)))).2) =
      (((catalog c).map (Action.read c) ++ (timedBatch a c t (ordered get (catalog c))).1).map M,
        (timedBatch a c t (ordered get (catalog c))).2)
    rw [←hOrd,hB,List.map_append,←lower_capacity_catalog,List.map_map,List.map_map]
    rfl

theorem lower_capacity_invocations {b : ℕ} (w : List (Action (Call Root g os B) (Address Root g os B))) :
    invocations (w.map (lowerCapacityAction b)) =
      (invocations w).map (fun p=>(lowerCapacityCall b p.1,lowerCapacityAddress b p.2)) := by
  induction w with
  | nil => rfl
  | cons a l ih =>
    cases a <;> simp [lowerCapacityAction,ih]

theorem lower_capacity_timeline_visits (hinit : ∀ U∈os,Eligible g U) {b : ℕ}
    (w : List (Action (Call Root g os B) (Address Root g os B))) :
    timelineVisits (actualPresentation Root g os b hinit) (w.map (lowerCapacityAction b)) =
      timelineVisits (actualPresentation Root g os B hinit) w := by
  unfold timelineVisits
  rw [lower_capacity_invocations,List.map_map]
  apply List.map_congr_left
  intro z _
  unfold visit
  rfl

theorem lower_capacity_extra (hinit : ∀ U∈os,Eligible g U) {b : ℕ}
    (seed : Finset Edge) (seen : Finset ℕ) (w : List (Action (Call Root g os B) (Address Root g os B))) :
    extraSnapshot (actualPresentation Root g os b hinit) seed seen (w.map (lowerCapacityAction b)) =
      extraSnapshot (actualPresentation Root g os B hinit) seed seen w := by
  let low := actualPresentation Root g os b hinit
  let high := actualPresentation Root g os B hinit
  have hA : advance low seen (w.map (lowerCapacityAction b)) = advance high seen w := by
    rw [advance_eq_seenAfter,advance_eq_seenAfter]
    change seenAfter seen (timelineVisits low (w.map (lowerCapacityAction b))) =
      seenAfter seen (timelineVisits high w)
    dsimp only [low,high]
    rw [lower_capacity_timeline_visits]
  change extraSnapshot low seed seen (w.map (lowerCapacityAction b)) = extraSnapshot high seed seen w
  unfold extraSnapshot
  rw [hA]
  dsimp only [low,high]
  rw [lower_capacity_timeline_visits]

end
end JSP960.TrueFourCycle
