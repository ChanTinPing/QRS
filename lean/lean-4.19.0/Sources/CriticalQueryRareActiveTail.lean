module

public import CriticalQueryStoppedArrival
public import CriticalQueryTotalClipping
public import CriticalQueryPredictableRareStop
@[expose] public section

/-!
# Cumulative rare active-neighbor error under the true adaptive law
All local witnesses and their caps are taken before the next output.
Actual width/sampled-degree exceptions are paid as an event, never by
conditioning the path distribution on that future event.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem finite_predictable_markov {Z : Type*} [Fintype Z] (p : FiniteLaw Z)
    (A : Z→Prop) (f : Z→ℝ) (b : ℝ) (hb : 0<b) (hf : ∀ z,0≤f z)
    (h : ∀ z,A z→b≤f z) :
    probability p A≤pathMean p f/b := by
  classical
  apply (le_div_iff₀ hb).mpr
  unfold probability pathMean
  rw [sum_mul]
  apply sum_le_sum
  intro z hz
  by_cases he : A z
  · simp only [ite_eq_left he]
    exact mul_le_mul_of_nonneg_left (h z he) (p.nonneg z)
  · simp only [ite_eq_right he,zero_mul]
    exact mul_nonneg (p.nonneg z) (hf z)

theorem rare_active_tail_from_good (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) (schedule : List (Arrival (V:=V))→ArrivalAction V)
    (good : V→List (Arrival (V:=V))→Prop) [∀ w,DecidablePred (good w)]
    (B a : ℝ) (hB : 0≤B) (ha : 0≤a)
    (hRate : ∀ w∈P, ∀ hs,good w hs→ActionBudget G w B a (schedule hs))
    (K W M : ℕ) (hs : List (Arrival (V:=V))) (q b : ℝ) (hq : 0≤q) (hb : 0<b)
    (ok : Path (Arrival (V:=V)) K→Prop) (err : Path (Arrival (V:=V)) K→ℝ)
    (hErr : ∀ tr,ok tr→ err tr≤q*(((K*(M*(M+2*M^2))):ℕ):ℝ)+
      q*27*(∑ w∈P, ∑ u∈orderedNearTimes K W,
        timedChooseProduct (stoppedArrivals G w (good w))
        (tripleMultiplicity u.1 u.2.1 u.2.2) K 0 hs tr)) :
    probability (pathLaw (fun h=>arrivalLaw G (schedule h)) hs K) (fun tr=>b<err tr) ≤
      probability (pathLaw (fun h=>arrivalLaw G (schedule h)) hs K) (fun tr=>¬ok tr)+
        (q*(((K*(M*(M+2*M^2))):ℕ):ℝ)+q*27*(P.card:ℝ)*(2*(K:ℝ)^2*(W+1))*a^3)/b := by
  classical
  let p := pathLaw (fun h=>arrivalLaw G (schedule h)) hs K
  let C : ℝ := ((K*(M*(M+2*M^2))):ℕ)
  let F := fun tr : Path (Arrival (V:=V)) K => ∑ w∈P,∑ u∈orderedNearTimes K W,
    timedChooseProduct (stoppedArrivals G w (good w))
      (tripleMultiplicity u.1 u.2.1 u.2.2) K 0 hs tr
  let f := fun tr=>q*C+q*27*F tr
  have hnF (tr : Path (Arrival (V:=V)) K) : 0≤F tr :=
    sum_nonneg fun w _ => sum_nonneg fun u _ => timedChooseProduct_nonneg _ _ _ _ _ _
  have hEx : pathMean p F≤(P.card:ℝ)*((2*(K:ℝ)^2*(W+1))*a^3) := by
    unfold pathMean F
    simp only [mul_sum]
    rw [sum_comm]
    have hh := sum_le_sum (s:=P) fun w hw =>
      stopped_actual_near_expectation G w schedule (good w) B a hB ha (hRate w hw) K W hs
    simpa only [pathMean,mul_sum,sum_const,nsmul_eq_mul,p] using hh
  have hEf : pathMean p f≤q*C+q*27*(P.card:ℝ)*(2*(K:ℝ)^2*(W+1))*a^3 := by
    have he : pathMean p f=q*C+q*27*pathMean p F := by
      unfold pathMean f
      simp_rw [mul_add]
      rw [sum_add_distrib,←sum_mul,p.total,one_mul,mul_sum]
      congr 1
      exact sum_congr rfl fun _ _=>by ring
    rw [he]
    have hL := mul_le_mul_of_nonneg_left hEx (show 0≤q*27 by positivity)
    linarith [show q*27*((P.card:ℝ)*((2*(K:ℝ)^2*(W+1))*a^3)) =
      q*27*(P.card:ℝ)*(2*(K:ℝ)^2*(W+1))*a^3 by ring]
  change probability p (fun tr=>b<err tr)≤_
  apply (probability_mono p _ (fun tr=> (¬ok tr) ∨ (ok tr∧b<err tr)) _).trans
  · apply (probability_union_le p _ _).trans
    apply add_le_add_right
    apply (finite_predictable_markov p _ f b hb (fun tr=>add_nonneg (by positivity)
      (mul_nonneg (by positivity) (hnF tr))) _).trans
    · exact div_le_div_of_nonneg_right hEf hb.le
    · intro tr htr
      exact htr.2.le.trans (hErr tr htr.1)
  · intro tr htr
    by_cases h : ok tr
    · exact Or.inr ⟨h,htr⟩
    · exact Or.inl h

#print axioms rare_active_tail_from_good
end
end JSP960.CriticalQuery.FixedSample
