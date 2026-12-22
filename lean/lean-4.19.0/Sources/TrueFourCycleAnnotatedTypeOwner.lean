module

public import TrueFourCycleAnnotatedMeasuredTransfer
@[expose] public section

/-! First ownership is attached to a physical triangle type, not
to its currently selected replica slot. Other raw slots at that
owner remain unread until requested. Thus an eager read with a
different replica selector still detects a changed owner, without
conditioning on any of the unseen replica values. -/
namespace JSP960.TrueFourCycle.AnnotatedProgram
open JSP960.BookSingleSurvival JSP960.BookJointSurvival.FirstRead MeasureTheory
variable {Q I K R V E A X : Type*}

abbrev GroupSeen (Q I K E : Type*) := SeenMarkers I K (Q×E)

def stopWithGroupOwner [DecidableEq I] [DecidableEq K]
    (base : Q→I) (kind : I→K) :
    GroupSeen Q I K E → AnnotatedProgram Q V E A →
      AnnotatedProgram Q V E (A⊕((Q×E)×(Q×E)))
  | _, .stop a => .stop (.inl a)
  | s, .emit e p => .emit e (stopWithGroupOwner base kind s p)
  | s, .ask q e p =>
    match s (kind (base q)) with
    | none => .ask q e (fun v => stopWithGroupOwner base kind
                  (rememberMarker s (kind (base q)) (base q) (q,e)) (p v))
    | some (i,first) => if i=base q then
        .ask q e (fun v => stopWithGroupOwner base kind s (p v))
      else .stop (.inr (first,(q,e)))

def groupCompatible (base : Q→I) (kind : I→K) (s : GroupSeen Q I K E) (l : List Q) : Prop :=
  ∀ q∈l,∀ i z,s (kind (base q))=some (i,z) → i=base q

def groupNoConflict (base : Q→I) (kind : I→K) (l : List Q) : Prop :=
  ∀ a∈l,∀ b∈l,kind (base a)=kind (base b) → base a=base b

theorem stopped_group_owner_read_properties [DecidableEq I] [DecidableEq K]
    (base : Q→I) (kind : I→K) (get : Q→V) (s : GroupSeen Q I K E)
    (P : AnnotatedProgram Q V E A) :
    let L := ((P.stopWithGroupOwner base kind s).queryProgram.run get).1
    groupCompatible base kind s L ∧ groupNoConflict base kind L := by
  induction P generalizing s with
  | stop a => exact ⟨by simp [groupCompatible,stopWithGroupOwner,queryProgram,Program.run],
       by simp [groupNoConflict,stopWithGroupOwner,queryProgram,Program.run]⟩
  | emit e p ih => exact ih s
  | ask q e p ih =>
    let k := kind (base q)
    cases hS : s k with
    | none =>
      let s' := rememberMarker s k (base q) (q,e)
      let L := (((p (get q)).stopWithGroupOwner base kind s').queryProgram.run get).1
      obtain ⟨hC,hN⟩ := ih (get q) s'
      have ht (a : Q) (ha : a∈L) (hEq : k=kind (base a)) : base q=base a := by
        apply hC a ha (base q) (q,e)
        simp [s',rememberMarker,←hEq]
      simp only [stopWithGroupOwner,show s (kind (base q))=none from hS,queryProgram,Program.run]
      change groupCompatible base kind s (q::L) ∧ groupNoConflict base kind (q::L)
      constructor
      · intro a ha i z haz
        rcases List.mem_cons.mp ha with rfl|ha
        · have hImpossible := hS.symm.trans haz
          cases hImpossible
        · by_cases hEq : k=kind (base a)
          · have hK := haz
            rw [← hEq] at hK
            have hImpossible := hS.symm.trans hK
            cases hImpossible
          · exact hC a ha i z (by
              show s' (kind (base a))=some (i,z)
              simpa [s',rememberMarker,Function.update_apply,Ne.symm hEq] using haz)
      · intro a ha b hb hab
        rcases List.mem_cons.mp ha with rfl|ha <;> rcases List.mem_cons.mp hb with rfl|hb
        · rfl
        · exact ht b hb hab
        · exact (ht a ha hab.symm).symm
        · exact hN a ha b hb hab
    | some z =>
      obtain ⟨i,z⟩ := z
      by_cases hQ : i=base q
      · let L := (((p (get q)).stopWithGroupOwner base kind s).queryProgram.run get).1
        obtain ⟨hC,hN⟩ := ih (get q) s
        have ht (a : Q) (ha : a∈L) (hEq : k=kind (base a)) : base q=base a := by
          exact hQ.symm.trans (hC a ha i z (hEq ▸ hS))
        simp only [stopWithGroupOwner,show s (kind (base q))=some (i,z) from hS,hQ,ite_true,
          queryProgram,Program.run]
        change groupCompatible base kind s (q::L) ∧ groupNoConflict base kind (q::L)
        constructor
        · intro a ha j w hw
          rcases List.mem_cons.mp ha with rfl|ha
          · exact (congrArg Prod.fst (Option.some.inj (hw.symm.trans hS))).trans hQ
          · exact hC a ha j w hw
        · intro a ha b hb hab
          rcases List.mem_cons.mp ha with rfl|ha <;> rcases List.mem_cons.mp hb with rfl|hb
          · rfl
          · exact ht b hb hab
          · exact (ht a ha hab.symm).symm
          · exact hN a ha b hb hab
      · simp [stopWithGroupOwner,show s (kind (base q))=some (i,z) from hS,hQ,queryProgram,Program.run,
          groupCompatible,groupNoConflict]

theorem group_owner_implies_scalar_read_conflict_free
    (base : Q→I) (kind : I→K) (key : Q→R) (L : List Q)
    (hGroup : groupNoConflict base kind L)
    (hKey : ∀ a b,key a=key b → kind (base a)=kind (base b))
    (hBase : ∀ a b,base a=base b → key a=key b → a=b) :
    NoConflict key L := by
  intro a ha b hb he
  exact hBase a b (hGroup a ha b hb (hKey a b he)) he

end JSP960.TrueFourCycle.AnnotatedProgram

