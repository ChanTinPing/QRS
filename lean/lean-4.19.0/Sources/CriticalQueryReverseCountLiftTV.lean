module

public import CriticalQuerySparseStencilDomination
@[expose] public section

/-! Full fine-path comparison for the reverse count lift. The stopping
bill is measured under the **lifted reference**, with its genuine
conditional label updates. It is not transferred from a true-path
width or drift estimate by assuming the desired comparison. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample
noncomputable section
variable {Z A : Type*} [Fintype Z] [Fintype A] [DecidableEq A]

theorem hsq_comm_finite (P Q : FiniteLaw Z) : hsq P Q=hsq Q P := by
  unfold hsq
  exact sum_congr rfl (fun z _=>by ring)

theorem remain_symmetric (P Q : List Z→FiniteLaw Z) (e : ℝ) (h : List Z) :
    remain P Q e h=remain Q P e h := by
  induction h with
  | nil => rfl
  | cons z h ih =>
    simp only [remain,ih]
    rw [hsq_comm_finite]

theorem reverse_count_lift_full_fine_tv
    (K : List (A×Z)→FiniteLaw (A×Z)) (L : List A→FiniteLaw A) (z0 : Z)
    (n : ℕ) (e : ℝ) (he : 0≤e) :
    EventTVBound (pathLaw (liftPath K L z0) [] n).mass (pathLaw K [] n).mass
      (probability (pathLaw (liftPath K L z0) [] n) (fun w=>e<observableBill K L (finalHistory n [] w))+√e) := by
  classical
  let P := liftPath K L z0
  let Law := pathLaw P [] n
  have h := eventTVBound_of_predictable_stop P K he n
  have he' : failMass Law (fun w=>(remain P K e (finalHistory n [] w)).isSome) =
    probability Law (fun w=>e<observableBill K L (finalHistory n [] w)) := by
    unfold failMass probability
    rw [sum_filter]
    apply sum_congr rfl
    intro w _
    dsimp only
    have hBill := (remain_symmetric P K e (finalHistory n [] w)).trans
      (bill_matches_remain K L z0 _ e he)
    simp only [hBill]
    by_cases hw : observableBill K L (finalHistory n [] w)≤e
    · simp [hw,not_lt.mpr hw]
    · simp [hw,lt_of_not_ge hw]
  rwa [he'] at h

theorem reverse_count_lift_full_fine_tv_from_bound
    (K : List (A×Z)→FiniteLaw (A×Z)) (L : List A→FiniteLaw A) (z0 : Z)
    (n : ℕ) (e : ℝ) (he : 0≤e) (b : List (A×Z)→ℝ)
    (hBound : ∀ h,hsq (mapLaw (K h) Prod.fst) (L (h.map Prod.fst))≤b h) :
    EventTVBound (pathLaw (liftPath K L z0) [] n).mass (pathLaw K [] n).mass
      (probability (pathLaw (liftPath K L z0) [] n) (fun w=>e<costSum b (finalHistory n [] w))+√e) := by
  have hh (h : List (A×Z)) : observableBill K L h≤costSum b h := by
    induction h with
    | nil => exact le_rfl
    | cons z h ih => exact add_le_add ih (hBound h)
  intro s
  exact ((reverse_count_lift_full_fine_tv K L z0 n e he) s).trans
    (add_le_add_left (probability_mono _ _ _ (fun x h=>h.trans_le (hh _))) _)

#print axioms reverse_count_lift_full_fine_tv_from_bound
end
end JSP960.CriticalQuery.Predictable
