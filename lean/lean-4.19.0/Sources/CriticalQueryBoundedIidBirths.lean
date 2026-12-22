module

public import CriticalQueryOrderedIidCountTail
public import CriticalQueryPrivateBranchLaw
@[expose] public section

/-! A physically feasible truncated iid row with an explicit local
budget. It retains the exact old-count reference except for the
exponentially small pre-cap tail. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section

def boundedIidBirths (p : ℝ) (hp : 0≤p) (hp1 : p≤1) (R W C : ℕ)
    (hpos : 0<probability (iid p hp hp1 R) (fun w=>rawIidCount R w≤C)) :
    FiniteLaw (IntegerAction W) := by
  classical
  exact mapLaw (conditionalEventLaw (iid p hp hp1 R) (fun w=>rawIidCount R w≤C) hpos)
    (fun w=>some (clippedPhysicalBitCount W R w))

theorem bounded_iid_births_support (p : ℝ) (hp : 0≤p) (hp1 : p≤1) (R W C : ℕ)
    (hpos : 0<probability (iid p hp hp1 R) (fun w=>rawIidCount R w≤C))
    (a : IntegerAction W) (ha : 0<(boundedIidBirths p hp hp1 R W C hpos).mass a) :
    ∃ m : Fin (W+3), a=some m ∧ m.val≤C := by
  classical
  by_contra h
  change 0<∑ w,if some (clippedPhysicalBitCount W R w)=a then
    (conditionalEventLaw (iid p hp hp1 R) (fun w=>rawIidCount R w≤C) hpos).mass w else 0 at ha
  have hZ (w : Path Bool R) :
      (if some (clippedPhysicalBitCount W R w)=a then
        (conditionalEventLaw (iid p hp hp1 R) (fun w=>rawIidCount R w≤C) hpos).mass w else 0)=0 := by
    by_cases hQ : rawIidCount R w≤C
    · refine ite_eq_right ?_
      intro hEq
      apply h
      refine ⟨clippedPhysicalBitCount W R w,hEq.symm,?_⟩
      apply (min_le_right _ _).trans
      rwa [←raw_iid_count_eq_coordinates]
    · have he : (conditionalEventLaw (iid p hp hp1 R) (fun w=>rawIidCount R w≤C) hpos).mass w=0 := by
        simp [conditionalEventLaw,hQ]
      rw [he]
      split <;> rfl
  simp only [hZ,sum_const_zero,lt_self_iff_false] at ha

theorem bounded_iid_births_fits {V : Type*} [Fintype V] [DecidableEq V]
    (U B : Finset V) (k : ℕ) (p : ℝ) (hp : 0≤p) (hp1 : p≤1)
    (R W C : ℕ) (hCount : C≤B.card) (hQuota : C≤k) (hRest : k≤(U\B).card)
    (hpos : 0<probability (iid p hp hp1 R) (fun w=>rawIidCount R w≤C))
    (a : IntegerAction W) (ha : 0<(boundedIidBirths p hp hp1 R W C hpos).mass a) :
    countFits B U k a ∧ eventTagCount a≤C := by
  obtain ⟨m,rfl,hm⟩:=bounded_iid_births_support p hp hp1 R W C hpos a ha
  exact ⟨⟨m,rfl,hm.trans hCount,hm.trans hQuota,(Nat.sub_le ..).trans hRest⟩,hm⟩

theorem bounded_iid_births_hsq_from_raw (p : ℝ) (hp : 0≤p) (hp1 : p≤1)
    (R W C : ℕ) (hpos : 0<probability (iid p hp hp1 R) (fun w=>rawIidCount R w≤C)) :
    hsq (mapLaw (iidPhysicalOffspring p hp hp1 R W) some) (boundedIidBirths p hp hp1 R W C hpos)≤
      2*probability (iid p hp hp1 R) (fun w=>C<rawIidCount R w) := by
  classical
  unfold iidPhysicalOffspring boundedIidBirths
  rw [map_comp_law]
  apply (hsq_mapLaw _ _ _).trans
  apply (hsq_conditioning_event_le _ _ hpos).trans_eq
  have hComp := probability_compl_sum (iid p hp hp1 R) (fun w=>rawIidCount R w≤C)
  have hTail : probability (iid p hp hp1 R) (fun w=>¬rawIidCount R w≤C)=
      probability (iid p hp hp1 R) (fun w=>C<rawIidCount R w) := by simp only [not_le]
  rw [hTail] at hComp
  linarith

theorem bounded_iid_births_true_row_hsq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (W R C : ℕ) (p a t : ℝ) (hp : 0<p) (hp1 : p<1) (ha : 0<a) (ht : 0≤t)
    (act : ArrivalAction V)
    (hpos : 0<probability (iid p hp.le hp1.le R) (fun w=>rawIidCount R w≤C)) :
    hsq (orderedActualStep G W act)
      (orderedPrescribedStep G W act (boundedIidBirths p hp.le hp1.le R W C hpos))≤
      2*pairIntegerAllowance G W p a (some R) act+
        4*Real.exp ((R:ℝ)*p*(Real.exp t-1)-t*C) := by
  rw [ordered_fine_hsq_equals_count_hsq]
  refine (hsq_triangle_sq _ (mapLaw (iidPhysicalOffspring p hp.le hp1.le R W) some) _).trans ?_
  have hA := integer_row_hsq_bound G W p a hp hp1 ha (some R) act
  have hB := bounded_iid_births_hsq_from_raw p hp.le hp1.le R W C hpos
  have hTail := raw_iid_count_tail p hp.le hp1.le R C t ht
  change hsq (orderedActualCount G W act) (mapLaw (iidPhysicalOffspring p hp.le hp1.le R W) some)≤
    pairIntegerAllowance G W p a (some R) act at hA
  linarith

#print axioms bounded_iid_births_fits
#print axioms bounded_iid_births_true_row_hsq
end
end JSP960.CriticalQuery.FixedSample

