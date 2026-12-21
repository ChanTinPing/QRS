module

public import CriticalQueryActualJointView
@[expose] public section

/-!
# The finally comparable visible law uses only the original true-path bill
Use a joint label/color lift for the proof, then remove it exactly.
A good-path event measured under the true single-sample scheduler
therefore gives the final TV comparison without a reference-side cap.
-/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample
noncomputable section
variable {A Z : Type*} [Fintype A] [Fintype Z] [DecidableEq A] [DecidableEq Z]

def rawCostSum (cost : List Z→ℝ) : List Z→ℝ
  | [] => 0
  | _::h => rawCostSum cost h+cost h

omit [Fintype Z] [DecidableEq Z] [Fintype A] [DecidableEq A] in
theorem actualJointView_costSum (cost : List Z→ℝ) (hs : List (A×Z)) :
    costSum (fun h=>cost (h.map Prod.snd)) hs=rawCostSum cost (hs.map Prod.snd) := by
  induction hs with
  | nil => rfl
  | cons o hs ih => simp only [costSum,rawCostSum,List.map_cons,ih]

omit [Fintype Z] [DecidableEq Z] [Fintype A] [DecidableEq A] in
theorem actualJointView_final_history (n : ℕ) (hs : List (A×Z)) (tr : Path (A×Z) n) :
    (finalHistory n hs tr).map Prod.snd =
      finalHistory n (hs.map Prod.snd) (mapPath Prod.snd n tr) := by
  induction n generalizing hs with
  | zero => rfl
  | succ n ih => exact ih (tr.1::hs) tr.2

theorem actualJointView_visible_kernel (K : List Z→FiniteLaw Z) (out : List Z→Z→A)
    (hs : List (A×Z)) :
    mapLaw (actualJointView K out hs) Prod.fst =
      mapLaw (K (hs.map Prod.snd)) (out (hs.map Prod.snd)) := by
  classical
  apply eqLaw_of_mass
  funext a
  have hE (p : FiniteLaw A) : p.mass a=pathMean p (fun z=>if z=a then 1 else 0) := by
    unfold pathMean
    simp only [mul_ite,mul_one,mul_zero]
    rw [←sum_filter]
    have hF : (univ : Finset A).filter (fun z=>z=a)={a} := by ext z; simp
    rw [hF,sum_singleton]
  rw [hE,hE,actualJointView_one_coordinate,pathMean_mapLaw]
  rfl

theorem true_raw_cost_visible_TV (K : List Z→FiniteLaw Z) (out : List Z→Z→A)
    (L : List A→FiniteLaw A) (z0 : Z) (cost : List Z→ℝ)
    (hlocal : ∀ h : List (A×Z),
      hsq (mapLaw (K (h.map Prod.snd)) (out (h.map Prod.snd))) (L (h.map Prod.fst))
        ≤cost (h.map Prod.snd))
    (n : ℕ) (e : ℝ) (he : 0≤e) :
    EventTVBound (pushMass (mapPath Prod.fst n) (pathLaw (actualJointView K out) [] n).mass)
      (pathLaw L [] n).mass
      (probability (pathLaw K [] n) (fun tr=>e<rawCostSum cost (finalHistory n [] tr))+√e) := by
  have hLocal h :
      hsq (mapLaw (actualJointView K out h) Prod.fst) (L (h.map Prod.fst))≤cost (h.map Prod.snd) := by
    rw [actualJointView_visible_kernel]
    exact hlocal h
  have h := visible_FIFO_budget (actualJointView K out) L z0 (fun h=>cost (h.map Prod.snd)) hLocal n e he
  have hE :
    failMass (pathLaw (actualJointView K out) [] n)
      (fun w=>costSum (fun h=>cost (h.map Prod.snd)) (finalHistory n [] w)≤e) =
        probability (pathLaw K [] n) (fun tr=>e<rawCostSum cost (finalHistory n [] tr)) := by
    classical
    simp only [actualJointView_costSum,actualJointView_final_history]
    have hR := actualJointView_raw_event K out n [] (fun tr=>e<rawCostSum cost (finalHistory n [] tr))
    simp only [List.map_nil] at hR ⊢
    rw [←hR]
    unfold failMass probability
    simp only [sum_filter,not_le]
  rwa [hE] at h

#print axioms true_raw_cost_visible_TV
end
end JSP960.CriticalQuery.Predictable
