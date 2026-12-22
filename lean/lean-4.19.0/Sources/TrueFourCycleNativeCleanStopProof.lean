module

public import TrueFourCycleGeometryAndTypeOwnerStop
@[expose] public section

/-! Completion of both genuine stops preserves the exact original
answer; conversely a clean full trace is not altered by the
adaptive bookkeeping. -/
namespace JSP960.TrueFourCycle.AnnotatedProgram
open JSP960.BookSingleSurvival JSP960.BookJointSurvival.FirstRead
open scoped List
variable {Q I K V E A : Type*}

theorem marker_guard_completes_on_safe_trace
    (guard : List E→E→Bool) (get : Q→V) (pref : List E) (P : AnnotatedProgram Q V E A)
    (h : ∀ pre e, pre++[e] <+: (P.run get).1 → guard (pref++pre) e=false) :
    (P.stopAtMarkerGuard guard pref).run get = ((P.run get).1,.inl (P.run get).2) := by
  induction P generalizing pref with
  | stop a => rfl
  | emit e p ih =>
    have hE : guard pref e=false := by
      have h' := h [] e ⟨(p.run get).1,rfl⟩
      simpa only [List.append_nil] using h'
    have hTail := ih (pref++[e]) (fun pre w hp=>by
      have hs := (List.prefix_cons_inj e).mpr hp
      simpa only [List.append_assoc,List.singleton_append] using h (e::pre) w hs)
    simp only [stopAtMarkerGuard,hE,Bool.false_eq_true,ite_false,run,hTail]
  | ask q e p ih =>
    have hE : guard pref e=false := by
      have h' := h [] e ⟨((p (get q)).run get).1,rfl⟩
      simpa only [List.append_nil] using h'
    have hTail := ih (get q) (pref++[e]) (fun pre w hp=>by
      have hs := (List.prefix_cons_inj e).mpr hp
      simpa only [List.append_assoc,List.singleton_append] using h (e::pre) w hs)
    simp only [stopAtMarkerGuard,hE,Bool.false_eq_true,ite_false,run,hTail]

theorem marker_guard_completed_exact
    (guard : List E→E→Bool) (get : Q→V) (pref : List E) (P : AnnotatedProgram Q V E A) (a : A)
    (h : ((P.stopAtMarkerGuard guard pref).run get).2=.inl a) :
    P.run get = (((P.stopAtMarkerGuard guard pref).run get).1,a) := by
  induction P generalizing pref with
  | stop _ =>
    simp only [stopAtMarkerGuard,run,Sum.inl.injEq] at h ⊢
    exact congrArg (fun b=>([],b)) h
  | emit e p ih =>
    cases hG : guard pref e
    · have hP := ih (pref++[e]) (by simpa only [stopAtMarkerGuard,hG,Bool.false_eq_true,ite_false,run] using h)
      simp only [stopAtMarkerGuard,hG,Bool.false_eq_true,ite_false,run,hP]
    · simp [stopAtMarkerGuard,hG,run] at h
  | ask q e p ih =>
    cases hG : guard pref e
    · have hP := ih (get q) (pref++[e]) (by simpa only [stopAtMarkerGuard,hG,Bool.false_eq_true,ite_false,run] using h)
      simp only [stopAtMarkerGuard,hG,Bool.false_eq_true,ite_false,run,hP]
    · simp [stopAtMarkerGuard,hG,run] at h

theorem group_owner_completes_on_compatible_trace [DecidableEq I] [DecidableEq K]
    (base : Q→I) (kind : I→K) (get : Q→V) (s : GroupSeen Q I K E)
    (P : AnnotatedProgram Q V E A)
    (hCompat : groupCompatible base kind s (P.queryProgram.run get).1)
    (hConflict : groupNoConflict base kind (P.queryProgram.run get).1) :
    (P.stopWithGroupOwner base kind s).run get = ((P.run get).1,.inl (P.run get).2) := by
  induction P generalizing s with
  | stop a => rfl
  | emit e p ih =>
    have he := ih s hCompat hConflict
    simp only [stopWithGroupOwner,run,he]
  | ask q e p ih =>
    let k := kind (base q)
    have hTail : groupNoConflict base kind ((p (get q)).queryProgram.run get).1 := by
      intro a ha b hb hE
      exact hConflict a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) hE
    cases hs : s k with
    | none =>
      let s' := rememberMarker s k (base q) (q,e)
      have hS' : groupCompatible base kind s' ((p (get q)).queryProgram.run get).1 := by
        intro a ha i z hA
        by_cases hEq : kind (base a)=k
        · have hAb : base a=base q :=
            hConflict a (List.mem_cons_of_mem _ ha) q List.mem_cons_self hEq
          have hI : base q=i := congrArg Prod.fst (Option.some.inj
            (show some (base q,(q,e))=some (i,z) from by simpa [s',rememberMarker,hEq] using hA))
          exact hI.symm.trans hAb.symm
        · exact hCompat a (List.mem_cons_of_mem _ ha) i z (by simpa [s',rememberMarker,hEq] using hA)
      have hEt := ih (get q) s' hS' hTail
      change run get (stopWithGroupOwner base kind (rememberMarker s (kind (base q)) (base q) (q,e)) (p (get q))) = _ at hEt
      simp only [stopWithGroupOwner,show s (kind (base q))=none from hs,run,hEt]
    | some z =>
      obtain ⟨i,z⟩ := z
      have hi : i=base q := hCompat q List.mem_cons_self i z hs
      have hc : groupCompatible base kind s ((p (get q)).queryProgram.run get).1 := by
        intro a ha i z hs
        exact hCompat a (List.mem_cons_of_mem _ ha) i z hs
      have he := ih (get q) s hc hTail
      simp only [stopWithGroupOwner,show s (kind (base q))=some (i,z) from hs,hi,ite_true,run,he]

theorem group_owner_completed_exact [DecidableEq I] [DecidableEq K]
    (base : Q→I) (kind : I→K) (get : Q→V) (s : GroupSeen Q I K E)
    (P : AnnotatedProgram Q V E A) (a : A)
    (h : ((P.stopWithGroupOwner base kind s).run get).2=.inl a) :
    P.run get = (((P.stopWithGroupOwner base kind s).run get).1,a) := by
  induction P generalizing s with
  | stop _ =>
    simp only [stopWithGroupOwner,run,Sum.inl.injEq] at h ⊢
    exact congrArg (fun b=>([],b)) h
  | emit e p ih =>
    have hh := ih s (by simpa only [stopWithGroupOwner,run] using h)
    simp only [stopWithGroupOwner,run,hh]
  | ask q e p ih =>
    cases hs : s (kind (base q)) with
    | none =>
      simp only [stopWithGroupOwner,hs,run] at h ⊢
      rw [ih (get q) _ h]
    | some z =>
      obtain ⟨i,z⟩ := z
      by_cases hi : i=base q
      · simp only [stopWithGroupOwner,hs,hi,ite_true,run] at h ⊢
        rw [ih (get q) s h]
      · simp [stopWithGroupOwner,hs,hi,run] at h

end JSP960.TrueFourCycle.AnnotatedProgram

