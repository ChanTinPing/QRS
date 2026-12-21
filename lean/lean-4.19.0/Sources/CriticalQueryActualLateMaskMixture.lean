module

public import CriticalQueryActualLateExactMaskTapeTV
public import CriticalQueryOrderedCountDisintegration
@[expose] public section

namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample Poissonization
noncomputable section
variable {C X A : Type*} [Fintype C] [Fintype X] [Fintype A]
  [DecidableEq C] [DecidableEq X] [DecidableEq A]

def chronologicalMarkedReadout (marks : List (C×X)→C→X→Finset A)
    (n : ℕ) (h : List (C×X)) (w : Path (C×X) n) : Path C n×Path (Finset A) n :=
  let z := (countLabelEquiv n).symm w
  (z.1,mapPath Prod.snd n (fixedCountStampedTruth marks n h z.1 z.2))

omit [DecidableEq X] in
theorem ordered_lift_marked_count_disintegration
    (L : List C→FiniteLaw C) (M : List (C×X)→C→FiniteLaw X)
    (marks : List (C×X)→C→X→Finset A) (n : ℕ) (h : List (C×X)) :
    mapLaw (pathLaw (fun j=>join (L (j.map Prod.fst)) (M j)) h n)
      (chronologicalMarkedReadout marks n h) =
      join (pathLaw L (h.map Prod.fst) n) (fun a=>
        mapLaw (fixedCountExplicitUpdates M n h a)
          (fun z=>mapPath Prod.snd n (fixedCountStampedTruth marks n h a z))) := by
  apply finite_law_eq_of_path_means
  intro f
  rw [pathMean_mapLaw,explicit_count_update_disintegration,pathMean_join_exact]
  unfold pathMean
  apply sum_congr rfl
  intro a _
  congr 1
  change (∑ z,(fixedCountExplicitUpdates M n h a).mass z*
    (f ∘ chronologicalMarkedReadout marks n h) (zipCountLabels n a z))=_
  have he (z : Path X n) : (countLabelEquiv n).symm (zipCountLabels n a z)=(a,z) :=
    (countLabelEquiv n).symm_apply_apply (a,z)
  let P := fixedCountExplicitUpdates M n h a
  change pathMean P (fun z=>f (chronologicalMarkedReadout marks n h (zipCountLabels n a z)))=
    (∑ x,(mapLaw P (fun z=>mapPath Prod.snd n (fixedCountStampedTruth marks n h a z))).mass x*f (a,x))
  change pathMean P _=pathMean (mapLaw P _) (fun x=>f (a,x))
  rw [pathMean_mapLaw]
  unfold chronologicalMarkedReadout
  simp only [he,Function.comp_apply]
  rfl

theorem half_mass_l1_upper_one {Z : Type*} [Fintype Z] (P Q : FiniteLaw Z) :
    halfMassL1 P Q≤1 := by
  unfold halfMassL1
  have hh : ∑ z,|P.mass z-Q.mass z|≤∑ z,(P.mass z+Q.mass z) := by
    apply sum_le_sum
    intro z _
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (P.nonneg z),abs_of_nonneg (Q.nonneg z)])
  rw [sum_add_distrib,P.total,Q.total] at hh
  linarith

omit [DecidableEq X] in
/-- Transfer from the actual integer path to the reference-lifted path,
then tune exact endpoint bits only on supported good count calendars.
The discarded count histories are paid by their actual count-law mass. -/
theorem actual_marked_calendar_mixture_tv
    (actual : FiniteLaw (Path (C×X) n)) (L : List C→FiniteLaw C)
    (M : List (C×X)→C→FiniteLaw X) (marks : List (C×X)→C→X→Finset A)
    (h : List (C×X)) (Ref : Path C n→FiniteLaw (Path (Finset A) n))
    (good : Path C n→Prop) (E η : ℝ) (hη : 0≤η)
    (hCount : halfMassL1 actual (pathLaw (fun j=>join (L (j.map Prod.fst)) (M j)) h n)≤E)
    (hMark : ∀ a,0<(pathLaw L (h.map Prod.fst) n).mass a→good a→
      halfMassL1 (mapLaw (fixedCountExplicitUpdates M n h a)
        (fun z=>mapPath Prod.snd n (fixedCountStampedTruth marks n h a z))) (Ref a)≤η) :
    halfMassL1 (mapLaw actual (chronologicalMarkedReadout marks n h))
      (join (pathLaw L (h.map Prod.fst) n) Ref)≤
      E+η+probability (pathLaw L (h.map Prod.fst) n) (fun a=>¬good a) := by
  classical
  let P := pathLaw L (h.map Prod.fst) n
  let F := fun a=>mapLaw (fixedCountExplicitUpdates M n h a)
    (fun z=>mapPath Prod.snd n (fixedCountStampedTruth marks n h a z))
  let H := pathLaw (fun j=>join (L (j.map Prod.fst)) (M j)) h n
  let R := chronologicalMarkedReadout marks n h
  have hD := (halfMassL1_mapLaw_contraction actual H R).trans hCount
  rw [ordered_lift_marked_count_disintegration] at hD
  have hSame : halfMassL1 (join P F) (join P Ref)≤η+probability P (fun a=>¬good a) := by
    apply (halfMassL1_join P P F Ref).trans
    have h0 : halfMassL1 P P=0 := by simp [halfMassL1]
    rw [h0,zero_add]
    have hb : pathMean P (fun x=>halfMassL1 (F x) (Ref x))≤
        pathMean P (fun x=>η+(if ¬good x then 1 else 0)) := by
      unfold pathMean
      apply sum_le_sum
      intro x _
      by_cases hPx : 0<P.mass x
      · apply mul_le_mul_of_nonneg_left _ (P.nonneg x)
        by_cases hg : good x
        · simpa [hg] using hMark x hPx hg
        · simp only [if_pos hg]
          exact (half_mass_l1_upper_one _ _).trans (by linarith)
      · simp only [le_antisymm (le_of_not_gt hPx) (P.nonneg x),zero_mul,le_rfl]
    apply hb.trans_eq
    rw [probability_eq_pathMean_indicator]
    unfold pathMean
    simp only [mul_add,sum_add_distrib,←sum_mul,P.total,one_mul]
    congr 1
    apply sum_congr rfl
    intro a _
    by_cases hg : good a <;> simp [hg]
  exact (halfMassL1_triangle _ (join P F) _).trans ((add_le_add hD hSame).trans_eq (by ring))

#print axioms actual_marked_calendar_mixture_tv
end
end JSP960.CriticalQuery.Predictable

