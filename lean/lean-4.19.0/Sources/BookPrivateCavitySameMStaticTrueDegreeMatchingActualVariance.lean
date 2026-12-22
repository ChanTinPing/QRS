module

public import BookPrivateCavitySameMStaticTrueDegreeMatchingVarianceCap
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.CriticalQuery JSP960.CriticalQuery.Predictable
open scoped BigOperators Classical
noncomputable section
variable {I X V : Type*} [Fintype I] [DecidableEq I] [Fintype X]
  [DecidableEq X] [DecidableEq V]

omit [Fintype I] [DecidableEq I] [DecidableEq X] in
theorem gridClockHazard_valid (P : I→FiniteLaw X) (p : List (I×X)) (q : I×X) (hq : q∉p) :
    0≤gridClockHazard P p q ∧ gridClockHazard P p q≤1 := by
  classical
  let m := probability (P q.1) (fun a=>∀ l,(q.1,l)∈p→a≠l)
  have hp : 0≤(P q.1).mass q.2 := (P q.1).nonneg _
  have hm : 0≤m := sum_nonneg (fun _ _=>by split <;> first | exact (P q.1).nonneg _ | exact le_rfl)
  change 0≤(P q.1).mass q.2/m ∧ (P q.1).mass q.2/m≤1
  refine ⟨div_nonneg hp hm,?_⟩
  rcases hm.eq_or_lt with heq|hPos
  · simp [←heq]
  · apply (div_le_one hPos).mpr
    have hAtom : probability (P q.1) (fun a=>a=q.2)=(P q.1).mass q.2 := by
      unfold probability
      rw [Finset.sum_eq_single q.2]
      · exact ite_eq_left rfl
      · intro x _ hx
        exact ite_eq_right hx
      · exact fun hn=>False.elim (hn (mem_univ _))
    rw [←hAtom]
    apply probability_mono
    intro x hx l hL hl
    have hEq : l=q.2 := hl.symm.trans hx
    apply hq
    change (q.1,q.2)∈p
    simpa only [hEq] using hL

omit [Fintype I] [DecidableEq I] [DecidableEq X] [DecidableEq V] in
theorem gridClockSchedule_valid (P : I→FiniteLaw X) (e : I→V×V)
    (hE : ∀ i,(e i).1≠(e i).2)
    (p r : List (I×X)) (hNR : r.Nodup) (hFresh : ∀ q∈r,q∉p) :
    ∀ x∈gridClockSchedule P e p r,x.1.1≠x.1.2 ∧ 0≤x.2 ∧ x.2≤1 := by
  induction r generalizing p with
  | nil => simp [gridClockSchedule]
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
    intro x hx
    simp only [gridClockSchedule,List.mem_cons] at hx
    rcases hx with rfl|hx
    · exact ⟨hE q.1,gridClockHazard_valid P p q hq⟩
    · exact ih (p++[q]) hR hFresh' x hx

theorem grid_actual_matching_conditional_variance
    (P : I→FiniteLaw X) (e : I→V×V) (S : Finset V)
    (p r : List (I×X)) (hNR : r.Nodup) (hFresh : ∀ q∈r,q∉p) (base : I→X) :
    let q := gridClockSchedule P e p r
    let B := gridMatchState e S p base
    let v := linkScheduleValue q B
    gridScoreOn (piLaw P) (gridClockFibre p base)
      (fun x=>((gridMatchState e S (p++r) x).card-v)^2)=
      probability (piLaw P) (gridClockFibre p base)*linkScheduleVariance q B := by
  classical
  intro q B v
  let Q := piLaw P
  let H := gridClockFibre p base
  let f (x : I→X) : ℝ := (gridMatchState e S (p++r) x).card
  have h1 := grid_actual_matching_expectation_from_schedule P e S (fun x=>(x.card:ℝ))
    p r hNR hFresh base
  have h2 := grid_actual_matching_expectation_from_schedule P e S (fun x=>(x.card:ℝ)^2)
    p r hNR hFresh base
  change gridScoreOn Q H f=probability Q H*v at h1
  change gridScoreOn Q H (fun x=>(f x)^2)=probability Q H*linkScheduleMean (fun x=>(x.card:ℝ)^2) q B at h2
  have he : gridScoreOn Q H (fun x=>(f x-v)^2)=
      gridScoreOn Q H (fun x=>(f x)^2)-2*v*gridScoreOn Q H f+(v^2)*probability Q H := by
    unfold gridScoreOn probability
    rw [mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases h : H x
    · simp only [ite_eq_left h]
      ring
    · simp [h]
  change gridScoreOn Q H (fun x=>(f x-v)^2)=_
  rw [he,h1,h2]
  unfold linkScheduleVariance
  change _=probability Q H*(linkScheduleMean (fun x=>(x.card:ℝ)^2) q B-v^2)
  ring

theorem grid_actual_matching_late_noise_cap
    (P : I→FiniteLaw X) (e : I→V×V) (hE : ∀ i,(e i).1≠(e i).2) (S : Finset V)
    (p r : List (I×X)) (hNR : r.Nodup) (hFresh : ∀ q∈r,q∉p) (base : I→X) :
    let q := gridClockSchedule P e p r
    let B := gridMatchState e S p base
    let v := linkScheduleValue q B
    gridScoreOn (piLaw P) (gridClockFibre p base)
      (fun x=>((gridMatchState e S (p++r) x).card-v)^2)≤
      probability (piLaw P) (gridClockFibre p base)*2*((B.card:ℝ)-v) := by
  intro q B v
  rw [grid_actual_matching_conditional_variance P e S p r hNR hFresh base]
  have h := link_schedule_variance_by_consumed_tips q B (gridClockSchedule_valid P e hE p r hNR hFresh)
  have hP : 0≤probability (piLaw P) (gridClockFibre p base) :=
    sum_nonneg (fun _ _=>by split <;> first | exact (piLaw P).nonneg _ | exact le_rfl)
  simpa only [←mul_assoc] using mul_le_mul_of_nonneg_left h hP

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
