module

public import CriticalQueryCanonicalScheduler
public import CriticalQueryOptimizedInterval
public import CriticalQueryClippedQueueRates
@[expose] public section

/-!
# Bounded signed field MGF on each actual scheduler step
The martingale subtracts the actual hypergeometric mean, not a nominal
expected score. Forced roots do not enter it; their direct injections
are accounted separately by the exact queue telescope.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def retainedPayload : Arrival (V:=V)→Finset V
  | some (.inl H) => H
  | _ => ∅

def canonicalCenteredScore (G : SimpleGraph V) [DecidableRel G.Adj] (f : V→ℝ)
    (act : ArrivalAction V) (z : Arrival (V:=V)) : ℝ :=
  match act with
  | .pop x U k _ => centeredScore f (hostHits G x U).toList U k (retainedPayload z)
  | _ => 0

def BatchScoreCap (G : SimpleGraph V) [DecidableRel G.Adj] (v : ℝ) :
    ArrivalAction V→Prop
  | .pop x U k _ => (hostHits G x U).card<U.card ∧
        (k:ℝ)*(hostHits G x U).card/((U.card-(hostHits G x U).card:ℕ):ℝ)≤v
  | _ => True

theorem actual_action_mgf (G : SimpleGraph V) [DecidableRel G.Adj] (f : V→ℝ)
    (act : ArrivalAction V) (b θ v : ℝ) (hb : 0≤b) (hv : 0≤v)
    (hθ : |θ| * (2*b)≤1) (hf : ∀ x,|f x|≤b) (hA : BatchScoreCap G v act) :
    pathMean (arrivalLaw G act) (fun z => Real.exp (θ*canonicalCenteredScore G f act z))
      ≤ Real.exp (4*θ^2*b^2*v) := by
  cases act with
  | inactive =>
    simp only [canonicalCenteredScore,mul_zero,Real.exp_zero,pathMean,mul_one,
      (arrivalLaw G ArrivalAction.inactive).total]
    exact Real.one_le_exp (by positivity)
  | root U hU =>
    simp only [canonicalCenteredScore,mul_zero,Real.exp_zero,pathMean,mul_one,
      (arrivalLaw G (.root U hU)).total]
    exact Real.one_le_exp (by positivity)
  | pop x U k hk =>
    obtain ⟨hM,hV⟩ := hA
    let F := hostHits G x U
    let p := trueReadSubset U k hk F
    simp only [arrivalLaw,canonicalCenteredScore,pathMean_mapLaw,Function.comp_def,retainedPayload]
    have h := true_batch_emission_mgf U k hk F.toList F.nodup_toList
      (fun z hz=>(mem_filter.mp (mem_toList.mp hz)).1)
      (by simpa only [length_toList] using hM) f b θ v hb hθ
      (fun z _=>hf z) (by simpa only [length_toList] using hV) p id
      (by
        rw [toList_toFinset]
        funext z
        simp only [mapLaw,pushMass,id_eq]
        rw [sum_ite_eq']
        simp [p])
    simpa only [id_eq] using h

def predictableScore (G : SimpleGraph V) [DecidableRel G.Adj] (f : V→ℝ)
    (schedule : List (Arrival (V:=V))→ArrivalAction V) (good : List (Arrival (V:=V))→Prop)
    [DecidablePred good] (hs : List (Arrival (V:=V))) (z : Arrival (V:=V)) : ℝ :=
  if good hs then canonicalCenteredScore G f (schedule hs) z else 0

theorem actual_predictable_score_mgf (G : SimpleGraph V) [DecidableRel G.Adj] (f : V→ℝ)
    (schedule : List (Arrival (V:=V))→ArrivalAction V)
    (good : List (Arrival (V:=V))→Prop) [DecidablePred good]
    (b θ v : ℝ) (hb : 0≤b) (hv : 0≤v) (hθ : |θ| * (2*b)≤1) (hf : ∀ x,|f x|≤b)
    (hA : ∀ hs,good hs→BatchScoreCap G v (schedule hs)) (hs : List (Arrival (V:=V))) :
    pathMean (arrivalLaw G (schedule hs)) (fun z => Real.exp (θ*predictableScore G f schedule good hs z))
      ≤Real.exp (4*θ^2*b^2*v) := by
  by_cases h : good hs
  · simpa only [predictableScore,ite_eq_left h] using actual_action_mgf G f _ b θ v hb hv hθ hf (hA hs h)
  · simp only [predictableScore,ite_eq_right h,mul_zero,Real.exp_zero,pathMean,mul_one,
    (arrivalLaw G (schedule hs)).total]
    exact Real.one_le_exp (by positivity)

theorem simultaneous_true_schedule_scores {I : Type*} [Fintype I]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : I→V→ℝ)
    (schedule : List (Arrival (V:=V))→ArrivalAction V)
    (good : List (Arrival (V:=V))→Prop) [DecidablePred good] (check : I→ℕ→Bool)
    (b v R L : ℝ) (hb : 0<b) (hv : 0<v) (hR : 0<R) (hL : 0≤L) (hLR : L≤v*R)
    (n j : ℕ) (h : List (Arrival (V:=V))) (hcnt : ∀ i, (selectedCount (check i) n j:ℝ)≤R)
    (hf : ∀ i x,|f i x|≤b) (hA : ∀ hs,good hs→BatchScoreCap G v (schedule hs)) :
    eventMass (pathLaw (fun hs=>arrivalLaw G (schedule hs)) h n)
      (fun w => ∃ i, intervalThreshold b v R L≤
        score (predictableScore G (f i) schedule good) (check i) n j h w)
       ≤(Fintype.card I:ℝ)*Real.exp (-L) :=
  simultaneous_fifo_interval_control (fun hs=>arrivalLaw G (schedule hs))
    (fun i=>predictableScore G (f i) schedule good) check b v R L hb hv hR hL hLR n j h hcnt
    (fun i θ hθ hs=>actual_predictable_score_mgf G (f i) schedule good b θ v hb.le hv.le hθ (hf i) hA hs)

#print axioms simultaneous_true_schedule_scores
end
end JSP960.CriticalQuery.FixedSample
