module

public import CriticalQueryActualLateEmptySelector
public import CriticalQueryActualLateExactPrefixTF
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def lateEmptyCandidates {W : ℕ} (K T : ℕ) (a : Path (IntegerAction W) T) : Finset ℕ :=
  (range (T+1)).filter (fun j=>
    let h := finalHistory j [] (chronologicalFixedCounts (finiteCountCalendar T a) j)
    K≤ordinalPopCount h ∧ (ordinalFromCounts h).queue=[])

def firstLateEmpty {W : ℕ} (K T : ℕ) (a : Path (IntegerAction W) T) : Option ℕ :=
  if h : (lateEmptyCandidates K T a).Nonempty then some ((lateEmptyCandidates K T a).min' h) else none

theorem first_late_empty_exact {W : ℕ} (K T : ℕ) (a : Path (IntegerAction W) T) :
    (firstLateEmpty K T a=none↔criticalCalendarLateMiss K T a) ∧
    ∀ j,firstLateEmpty K T a=some j→j∈lateEmptyCandidates K T a ∧
      ∀ i∈lateEmptyCandidates K T a,j ≤ i := by
  classical
  have hE : ¬(lateEmptyCandidates K T a).Nonempty↔criticalCalendarLateMiss K T a := by
    constructor
    · intro h j hj
      dsimp only
      intro hk he
      exact h ⟨j,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hj),hk,he⟩⟩
    · rintro h ⟨j,hj⟩
      exact h j (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1)) (mem_filter.mp hj).2.1 (mem_filter.mp hj).2.2
  constructor
  · unfold firstLateEmpty
    by_cases h : (lateEmptyCandidates K T a).Nonempty
    · simp only [dite_eq_left h,Option.some_ne_none,false_iff]
      exact fun hm=>(hE.mpr hm) h
    · simp only [dite_eq_right h,true_iff]
      exact hE.mp h
  · unfold firstLateEmpty
    intro j h
    split at h
    · rename_i he
      cases Option.some.inj h
      exact ⟨min'_mem _ _,fun i hi=>min'_le _ _ hi⟩
    · cases h

theorem masked_tilted_event_probability {A : Type*} [Fintype A]
    (P : FiniteLaw A) (F E : A→Prop) [DecidablePred E] :
    (∑ x∈(univ : Finset A).filter E, tiltedMass P (vetoWeight F) x)=
      eventProb P (fun x=>F x∧E x)/eventProb P F := by
  classical
  rw [show eventProb P F=mean P (vetoWeight F) from (mean_vetoWeight P _).symm,
    eventProb,Finset.sum_filter,sum_div]
  apply sum_congr rfl
  intro x _
  by_cases hF : F x <;> by_cases hE : E x <;>
    simp [hF,hE,tiltedMass,vetoWeight]

theorem criticalExactPrefixCast_first {W T r s : ℕ} (h : r=s) (a : CriticalExactPrefixTape W T r) :
    (criticalExactPrefixCast W T h a).1=a.1 := by subst s; rfl

theorem actual_late_empty_miss_transferred
    (R : Finset V) (W K T r : ℕ) (hR : R.card=r) (hW : R.card≤W+2)
    (hT : T≤R.card) (hTK : 4*K≤T) (d : V)
    (q δ C : ℝ) (hq : 0<q) (hq1 : q<1) (hδ : 0≤δ)
    (hLow : 1/2≤q*(R.card:ℝ)) (hCal : q*(R.card:ℝ)≤1+δ) (hδK : 4*δ≤q*(K:ℝ))
    (hR0 : 0<R.card) (hC : (R.card:ℝ)*q≤C) (hQ : q^3≤1/2)
    (hSmall : C^5/(R.card:ℝ)≤Real.exp (-(C^3)/3)/2)
    (A : FiniteLaw (CriticalExactPrefixTape W T r)) (ε : ℝ)
    (hTV :
      let p := bitField (E:=Finset V) q hq.le hq1.le
      let f := fun x=>(refMacroCountPath R W T x,refMacroExactMarkPath R W T d x)
      EventTVBound A.mass
        (pushMass (criticalExactPrefixCast W T hR) (pushMass f (tiltedMass p (vetoWeight (erTriangleFree R))))) ε) :
    probability A (fun z=>firstLateEmpty K T z.1=none)≤
      ε+2*Real.exp (C^3/3)*(K:ℝ)*Real.exp (-((K:ℝ)^3/(64*(R.card:ℝ)^2))) := by
  classical
  let p := bitField (E:=Finset V) q hq.le hq1.le
  let f := fun x=>(refMacroCountPath R W T x,refMacroExactMarkPath R W T d x)
  let g := criticalExactPrefixCast W T hR
  let S := (univ : Finset (CriticalExactPrefixTape W T r)).filter (fun z=>firstLateEmpty K T z.1=none)
  have h1 := (abs_le.mp (hTV S)).2
  change (∑ z∈S,A.mass z)-(∑ z∈S,pushMass g (pushMass f (tiltedMass p (vetoWeight (erTriangleFree R)))) z)≤ε at h1
  have hS : (∑ z∈S,A.mass z)=probability A (fun z=>firstLateEmpty K T z.1=none) := by
    unfold S probability
    rw [sum_filter]
    apply sum_congr rfl
    intro z _
    by_cases h : firstLateEmpty K T z.1=none <;> simp only [h,ite_eq_left]
  rw [hS,eventMass_pushMass,eventMass_pushMass] at h1
  have hF : ((univ : Finset (Finset V→Bool)).filter (fun x=>f x∈univ.filter (fun z=>g z∈S)))=
      univ.filter (fun x=>criticalCalendarLateMiss K T (refMacroCountPath R W T x)) := by
    ext x
    simp only [S,mem_filter,mem_univ,true_and,g,criticalExactPrefixCast_first,f]
    exact (first_late_empty_exact K T _).1
  rw [hF,masked_tilted_event_probability] at h1
  have hm := reference_fifo_critical_tf_late_nonhit R K (by omega) q δ C hq hq1 hδ hLow hCal hδK
    hR0 hC hQ hSmall
  have hMiss : eventProb p (fun x=>erTriangleFree R x ∧ criticalCalendarLateMiss K T
        (refMacroCountPath R W T x))≤eventProb p (fun x=>erTriangleFree R x ∧ referenceLateMiss R K x) :=
    eventProb_mono p _ _ (fun x hx=>⟨hx.1,critical_reference_calendar_miss_subset R W K T hW hT hTK x hx.2⟩)
  have hRatio := (div_le_div_of_nonneg_right hMiss (eventProb_nonneg p (erTriangleFree R))).trans hm
  linarith only [h1,hRatio]

#print axioms actual_late_empty_miss_transferred
end
end JSP960.CriticalQuery.FixedSample

