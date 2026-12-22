module

public import BookPrivateCavitySameMStaticTrueDegreeMatchingReplay
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.CriticalQuery JSP960.CriticalQuery.Predictable
open scoped BigOperators Classical
noncomputable section

variable {I X V : Type*} [Fintype I] [DecidableEq I] [Fintype X]
  [DecidableEq X] [DecidableEq V]

def gridScoreOn {T : Type*} [Fintype T] (P : FiniteLaw T) (E : T→Prop) (f : T→ℝ) : ℝ :=
  ∑ x,if E x then P.mass x*f x else 0

theorem gridScoreOn_split {T : Type*} [Fintype T] (P : FiniteLaw T)
    (E H : T→Prop) (f : T→ℝ) :
    gridScoreOn P E f=gridScoreOn P (fun x=>E x∧H x) f+gridScoreOn P (fun x=>E x∧¬H x) f := by
  classical
  unfold gridScoreOn
  rw [←sum_add_distrib]
  exact sum_congr rfl (fun x _=>by by_cases h : E x <;> by_cases hh : H x <;> simp [h,hh])

theorem gridScoreOn_constant {T : Type*} [Fintype T] (P : FiniteLaw T)
    (E : T→Prop) (f : T→ℝ) (c : ℝ) (h : ∀ x,E x→f x=c) :
    gridScoreOn P E f=probability P E*c := by
  classical
  unfold gridScoreOn probability
  rw [sum_mul]
  exact sum_congr rfl (fun x _=>by by_cases he : E x <;> simp [he,h x])

omit [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] in
theorem gridClockFibre_branch_iff (p : List (I×X)) (q : I×X) (a b x : I→X) (hit : Prop)
    (hb : gridClockFibre p a b) (hB : b q.1=q.2 ↔ hit) :
    gridClockFibre (p++[q]) b x ↔ gridClockFibre p a x ∧ (x q.1=q.2 ↔ hit) := by
  rw [gridClockFibre_append_singleton]
  constructor
  · intro h
    exact ⟨fun g hg=>(h.1 g hg).trans (hb g hg),h.2.trans hB⟩
  · intro h
    exact ⟨fun g hg=>(h.1 g hg).trans (hb g hg).symm,h.2.trans hB.symm⟩

theorem grid_actual_matching_expectation_from_schedule
    (P : I→FiniteLaw X) (e : I→V×V) (S : Finset V) (pay : Finset V→ℝ)
    (p r : List (I×X)) (hNR : r.Nodup) (hFresh : ∀ q∈r,q∉p) (base : I→X) :
    gridScoreOn (piLaw P) (gridClockFibre p base) (fun x=>pay (gridMatchState e S (p++r) x)) =
      probability (piLaw P) (gridClockFibre p base)*
        linkScheduleMean pay (gridClockSchedule P e p r) (gridMatchState e S p base) := by
  classical
  induction r generalizing p base with
  | nil =>
    simp only [List.append_nil,gridClockSchedule,linkScheduleMean]
    exact gridScoreOn_constant _ _ _ _ (fun x hx=>congrArg pay (gridMatchState_eq_on_fibre e S p base x hx))
  | cons q r ih =>
    have hq : q∉p := hFresh q (List.mem_cons_self)
    have hqr : q∉r := (List.nodup_cons.mp hNR).1
    have hR : r.Nodup := (List.nodup_cons.mp hNR).2
    have hFresh' (z : I×X) (hz : z∈r) : z∉p++[q] := by
      intro hh
      rcases List.mem_append.mp hh with hh|hh
      · exact hFresh z (List.mem_cons_of_mem q hz) hh
      · have hh' : z=q := by simpa only [List.mem_singleton] using hh
        exact hqr (hh' ▸ hz)
    let H := gridClockFibre p base
    let hit (x : I→X) := x q.1=q.2
    let state := gridMatchState e S p base
    let state' := linkMatchStep state (e q.1)
    let F := linkScheduleMean pay (gridClockSchedule P e (p++[q]) r)
    let f (x : I→X) := pay (gridMatchState e S (p++q::r) x)
    let D := piLaw P
    have hCat : p++q::r=(p++[q])++r := by rw [List.append_assoc]; rfl
    have branch (yes : Bool) :
        gridScoreOn D (fun x=>H x∧(hit x ↔ yes=true)) f =
        probability D (fun x=>H x∧(hit x↔yes=true)) * F (if yes then state' else state) := by
      by_cases hExists : ∃ x,H x∧(hit x↔yes=true)
      · obtain ⟨x,hx,hHit⟩ := hExists
        have hFibre : (fun y=>H y∧(hit y↔yes=true))=gridClockFibre (p++[q]) x :=
          funext (fun y=>propext (gridClockFibre_branch_iff p q base x y (yes=true) hx hHit).symm)
        have hState := gridMatchState_append_singleton e S p q x
        have hSame := gridMatchState_eq_on_fibre e S p base x hx
        rw [hSame] at hState
        have hState' : gridMatchState e S (p++[q]) x=if yes then state' else state := by
          cases yes
          · have hNo : x q.1≠q.2 := fun h=>Bool.noConfusion (hHit.mp h)
            simpa [state,hNo] using hState
          · have hYes : x q.1=q.2 := hHit.mpr rfl
            simpa [state,state',hYes] using hState
        rw [hFibre]
        have hIH := ih (p++[q]) hR hFresh' x
        unfold f
        rw [hCat,hIH,hState']
      · have hNo : (fun x=>H x∧(hit x↔yes=true))=(fun _=>False) :=
          funext (fun x=>propext ⟨fun hx=>hExists ⟨x,hx⟩,False.elim⟩)
        rw [hNo,probability_const]
        simp [gridScoreOn]
    have hPos := branch true
    have hNeg := branch false
    simp only [Bool.false_eq_true,iff_false,iff_true,ite_true,ite_false] at hPos hNeg
    have hSplit := gridScoreOn_split D H hit f
    rw [hPos,hNeg] at hSplit
    have hMass : probability D H=probability D (fun x=>H x∧hit x)+probability D (fun x=>H x∧¬hit x) := by
      have hh := gridScoreOn_split D H hit (fun _=>1)
      rw [gridScoreOn_constant D H _ 1 (fun _ _=>rfl),
        gridScoreOn_constant D (fun x=>H x∧hit x) _ 1 (fun _ _=>rfl),
        gridScoreOn_constant D (fun x=>H x∧¬hit x) _ 1 (fun _ _=>rfl)] at hh
      simpa only [mul_one] using hh
    change gridScoreOn D H f=probability D H*linkValueOneClock (e q.1) (gridClockHazard P p q) F state
    by_cases hAct : (e q.1).1∈state ∧ (e q.1).2∈state
    · have hPosMass := grid_active_matching_hazard_mass P e S p q base hq hAct.1 hAct.2
      change probability D (fun x=>H x∧hit x)=probability D H*gridClockHazard P p q at hPosMass
      have hNegMass : probability D (fun x=>H x∧¬hit x)=
          probability D H-probability D H*gridClockHazard P p q := by linarith only [hMass,hPosMass]
      have hSt : state'=afterLinkPair state (e q.1) := by simp [state',linkMatchStep,hAct,afterLinkPair]
      rw [hSplit,hPosMass,hNegMass,hSt]
      simp only [linkValueOneClock,ite_eq_left hAct,linkJump]
      ring
    · have hSt : state'=state := by simp [state',linkMatchStep,hAct]
      rw [hSplit,hSt,linkValueOneClock,ite_eq_right hAct,mul_zero,add_zero,hMass]
      ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
