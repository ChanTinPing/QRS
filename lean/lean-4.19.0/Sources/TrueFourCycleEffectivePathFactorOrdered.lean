module

public import TrueFourCycleEffectivePathFactorComplete
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset
open scoped BigOperators
noncomputable section

def EffectiveOrderedMarkPrefix {L : ℕ} (marks : Fin L→ℝ) (k : ℕ) (t : ℝ) : Prop :=
  (∀ j : Fin L,j.val<k→marks j<t) ∧
    ∀ i j : Fin L,i.val<j.val→j.val<k→marks j < marks i

theorem effective_prior_deadline_of_order {L k : ℕ} (marks : Fin L→ℝ) (t : ℝ)
    (h : EffectiveOrderedMarkPrefix marks k t) (j : Fin L) (hj : j.val<k) :
    ∃ x, effectiveLeftDeadline marks k t (.inl j.castSucc)=some x ∧ marks j≤x := by
  rw [effective_previous_spoke_deadline_left marks t k j hj.le]
  by_cases hzero : j.val=0
  · exact ⟨t,dite_eq_left hzero,(h.1 j hj).le⟩
  · let i : Fin L := ⟨j.val-1,by omega⟩
    have hi : i.val<j.val := by dsimp [i]; omega
    exact ⟨marks i,dite_eq_right hzero,(h.2 i j hi hj).le⟩

theorem effective_shared_factor_prior_deadlines_of_orders {L k l : ℕ}
    (hk : k≤L) (hl : l≤L) (h : k+l=L+1) (marks : Fin L→ℝ) (t s : ℝ)
    (ha : EffectiveOrderedMarkPrefix marks k t)
    (hb : EffectiveOrderedMarkPrefix (fun j=>marks j.rev) l s) :
    let j : Fin L := ⟨k-1,by omega⟩
    ∃ x y, effectiveLeftDeadline marks k t (.inl j.castSucc)=some x ∧
      effectiveRightDeadline marks l s (.inl j.succ)=some y ∧
      marks j≤x ∧ marks j≤y := by
  dsimp only
  let j : Fin L := ⟨k-1,by omega⟩
  have hj : j.val<k := by dsimp [j]; omega
  have hjR : j.rev.val<l := by rw [Fin.val_rev]; dsimp [j]; omega
  obtain ⟨x,hx,hxle⟩ := effective_prior_deadline_of_order marks t ha j hj
  obtain ⟨y,hy,hyle⟩ := effective_prior_deadline_of_order (fun j=>marks j.rev) s hb j.rev hjR
  have he : j.succ.rev=j.rev.castSucc := by
    apply Fin.ext
    change (L+1)-(j.val+1+1)=L-(j.val+1)
    omega
  refine ⟨x,y,hx,?_,hxle,?_⟩
  · change effectiveLeftDeadline (fun i=>marks i.rev) l s (.inl j.succ.rev)=some y
    rwa [he]
  · simpa only [Fin.rev_rev] using hyle

#print axioms effective_shared_factor_prior_deadlines_of_orders
end
end JSP960.TrueFourCycle
