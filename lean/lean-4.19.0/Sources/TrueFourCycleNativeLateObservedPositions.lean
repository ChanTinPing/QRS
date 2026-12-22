module

public import TrueFourCycleNativeLateCapturePins
@[expose] public section

/-! Positional observed-prefix facts. Erasing keys leaves the one
physical sequence of markers, so cutting it after a known number of
actions does not attach a later stage's slot to an earlier read. -/
namespace JSP960.TrueFourCycle.AnnotatedProgram
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Eager
open JSP960.BookJointSurvival JSP960.BookJointSurvival.FirstRead
open scoped List

variable {Q V E A Z : Type*}

def observedMarker (z : Observed Q E) : E :=
  z.elim id Prod.snd

theorem observed_run_markers_eq_actual (P : AnnotatedProgram Q V E A) (get : Q→V) :
    ((P.observedRun get).1.map observedMarker,(P.observedRun get).2)=P.run get := by
  induction P with
  | stop a => rfl
  | emit e p ih =>
    have he : (p.observedRun get).1.map observedMarker=(p.run get).1 := congrArg Prod.fst ih
    have ha : (p.observedRun get).2=(p.run get).2 := congrArg Prod.snd ih
    simp only [observedRun,run,List.map_cons,observedMarker,Sum.elim_inl,he,ha,id_eq]
  | ask q e p ih =>
    have he : ((p (get q)).observedRun get).1.map observedMarker=((p (get q)).run get).1 :=
      congrArg Prod.fst (ih (get q))
    have ha : ((p (get q)).observedRun get).2=((p (get q)).run get).2 :=
      congrArg Prod.snd (ih (get q))
    simp only [observedRun,run,List.map_cons,observedMarker,Sum.elim_inr,he,ha]

theorem observed_run_of_agree_on_actual_queries
    (P : AnnotatedProgram Q V E A) (x y : Q→V)
    (h : ∀ q∈(P.queryProgram.run x).1,x q=y q) :
    P.observedRun x=P.observedRun y := by
  induction P with
  | stop a => rfl
  | emit e p ih =>
    have he := ih (fun q hq=>h q hq)
    simp only [observedRun,he]
  | ask q e p ih =>
    have hq : x q=y q := h q (by simp only [queryProgram,Program.run]; exact List.mem_cons_self)
    have he := ih (x q) (fun u hu=>h u (by
      simp only [queryProgram,Program.run]
      exact List.mem_cons_of_mem _ hu))
    simp only [observedRun,←hq,he]

theorem marker_guard_observed_prefix_actual
    (P : AnnotatedProgram Q V E A) (guard : List E→E→Bool) (get : Q→V) (pre : List E) :
    ((P.stopAtMarkerGuard guard pre).observedRun get).1<+:(P.observedRun get).1 := by
  induction P generalizing pre with
  | stop a => exact List.prefix_rfl
  | emit e p ih =>
    cases hg : guard pre e
    · simpa only [stopAtMarkerGuard,hg,ite_false,Bool.false_eq_true,observedRun,List.prefix_cons_inj]
        using ih (pre++[e])
    · simp [stopAtMarkerGuard,hg,observedRun]
  | ask q e p ih =>
    cases hg : guard pre e
    · simpa only [stopAtMarkerGuard,hg,ite_false,Bool.false_eq_true,observedRun,List.prefix_cons_inj]
        using ih (get q) (pre++[e])
    · simp [stopAtMarkerGuard,hg,observedRun]

theorem marker_guard_observed_are_exact_initial_take
    (P : AnnotatedProgram Q V E A) (guard : List E→E→Bool) (get : Q→V) (pre : List E) :
    ((P.stopAtMarkerGuard guard pre).observedRun get).1=
      (P.observedRun get).1.take ((P.stopAtMarkerGuard guard pre).run get).1.length := by
  let R := P.stopAtMarkerGuard guard pre
  have hLen : (R.run get).1.length=(R.observedRun get).1.length := by
    rw [←congrArg Prod.fst (observed_run_markers_eq_actual R get),List.length_map]
  obtain ⟨tail,ht⟩ := marker_guard_observed_prefix_actual P guard get pre
  change (R.observedRun get).1++tail=(P.observedRun get).1 at ht
  change (R.observedRun get).1=(P.observedRun get).1.take (R.run get).1.length
  rw [hLen,←ht,List.take_append_of_le_length (by rfl),List.take_length]

theorem actual_ask_in_observed_list_is_queried
    (P : AnnotatedProgram Q V E A) (get : Q→V) (q : Q) (a : E)
    (h : Sum.inr (q,a)∈(P.observedRun get).1) :
    q∈(P.queryProgram.run get).1 := by
  rw [projected_observed_queries]
  exact List.mem_filterMap.mpr ⟨Sum.inr (q,a),h,rfl⟩

end JSP960.TrueFourCycle.AnnotatedProgram
