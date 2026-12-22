module

public import CriticalQueryOrderedLiftKernel
@[expose] public section

/-! Reverse predictably stopped fine-path comparison on truly shuffled
physically sampled siblings. The exceptional probability is still
measured under the reference lift, not under the genuine trace. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample Poissonization
noncomputable section
variable {A Z : Type*} [Fintype A] [Fintype Z]

theorem remain_generic_costSum (P Q : List (A×Z)→FiniteLaw (A×Z)) (e : ℝ) (he : 0≤e)
    (h : List (A×Z)) :
    remain P Q e h =
      if costSum (fun g=>hsq (P g) (Q g)) h≤e
      then some (e-costSum (fun g=>hsq (P g) (Q g)) h)
      else none := by
  induction h with
  | nil => simp [remain,costSum,he]
  | cons z h ih =>
    simp only [remain,costSum,ih]
    let a := costSum (fun g=>hsq (P g) (Q g)) h
    let b := hsq (P h) (Q h)
    have hb : 0≤b := sum_nonneg (fun _ _=>sq_nonneg _)
    change spend (if a≤e then some (e-a) else none) b =
      if a+b≤e then some (e-(a+b)) else none
    by_cases hA : a≤e
    · by_cases hB : a+b≤e
      · have H : b≤e-a := by linarith
        rw [ite_eq_left hA,ite_eq_left hB]
        change (if b≤e-a then some ((e-a)-b) else none)=some (e-(a+b))
        rw [ite_eq_left H]
        congr 1
        ring
      · have H : ¬ b≤e-a := by intro h; exact hB (by linarith)
        simp [hA,hB,H,spend]
    · have hB : ¬a+b≤e := fun hh=>hA (by linarith)
      simp [hA,hB,spend]

theorem tv_from_reverse_path_upper_bill
    (K L : List (A×Z)→FiniteLaw (A×Z)) (B : List (A×Z)→ℝ)
    (hB : ∀ h,hsq (K h) (L h)≤B h) (n : ℕ) (e : ℝ) (he : 0≤e) :
    EventTVBound (pathLaw L [] n).mass (pathLaw K [] n).mass
      (probability (pathLaw L [] n) (fun w=>e<costSum B (finalHistory n [] w))+√e) := by
  classical
  have H := eventTVBound_of_predictable_stop L K he n
  have hLe (h : List (A×Z)) : costSum (fun g=>hsq (L g) (K g)) h≤costSum B h := by
    induction h with
    | nil => rfl
    | cons z h ih =>
      simp only [costSum]
      rw [hsq_comm_finite (L h) (K h)]
      exact add_le_add ih (hB _)
  have hFail : failMass (pathLaw L [] n) (fun w=>(remain L K e (finalHistory n [] w)).isSome) =
      probability (pathLaw L [] n) (fun w=>e<costSum (fun g=>hsq (L g) (K g)) (finalHistory n [] w)) := by
    unfold failMass probability
    rw [sum_filter]
    apply sum_congr rfl
    intro w _
    dsimp only
    simp only [remain_generic_costSum L K e he]
    by_cases hX : costSum (fun g=>hsq (L g) (K g)) (finalHistory n [] w)≤e
    · simp [hX,not_lt.mpr hX]
    · simp [hX,lt_of_not_ge hX]
  rw [hFail] at H
  exact fun X=>(H X).trans (add_le_add_left (probability_mono _ _ _
    (fun y hy=>hy.trans_le (hLe _))) _)

#print axioms tv_from_reverse_path_upper_bill
end
end JSP960.CriticalQuery.Predictable

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem true_ordered_integer_lift_fine_path_tv
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W n : ℕ)
    (p a : ℝ) (hp : 0<p) (hp1 : p<1) (ha : 0<a)
    (remaining : List (IntegerAction W)→Option ℕ) (e : ℝ) (he : 0≤e) :
    let L := referenceIntegerKernel p hp.le hp1.le remaining
    let B := fun h : List (IntegerAction W×OrderedArrival W V) =>
      pairIntegerAllowance G W p a (remaining (h.map Prod.fst)) (canonicalArrival (orderedFineCursor G T W h))
    EventTVBound (pathLaw (orderedLiftKernel G T W L) [] n).mass
      (pathLaw (orderedTrueKernel G T W) [] n).mass
      (probability (pathLaw (orderedLiftKernel G T W L) [] n)
        (fun w=>e<costSum B (finalHistory n [] w))+√e) := by
  dsimp only
  exact tv_from_reverse_path_upper_bill _ _ _
    (ordered_lift_local_hsq_bound G T W p a hp hp1 ha remaining) n e he

#print axioms true_ordered_integer_lift_fine_path_tv
end
end JSP960.CriticalQuery.FixedSample

