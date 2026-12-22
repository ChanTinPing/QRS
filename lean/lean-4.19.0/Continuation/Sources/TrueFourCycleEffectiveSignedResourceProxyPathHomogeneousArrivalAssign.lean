module

public import TrueFourCycleEffectiveSignedResourceProxyPathHomogeneousLife
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open scoped Classical BigOperators
noncomputable section

/-- Assign each physical mark one arrival spoke. At the split only
the meeting spoke can be reused; removing j=k repairs injectivity
even when k+l=L+1 and the two probes read one shared clock. -/
def effectiveProxyCoarseArrival {L : ℕ} (k : ℕ) (j : Fin L) : Fin (L+1) :=
  if j.val<k then j.succ else j.castSucc

theorem effective_proxy_coarse_arrival_injective
    {L k : ℕ} :
    Set.InjOn (effectiveProxyCoarseArrival (L:=L) k) {j | j.val≠k} := by
  intro j hj i hi h
  change j.val≠k at hj
  change i.val≠k at hi
  have H := congrArg Fin.val h
  apply Fin.ext
  by_cases hj' : j.val<k <;> by_cases hi' : i.val<k <;>
    simp only [effectiveProxyCoarseArrival,ite_true,ite_false,hj',hi',Fin.val_succ,
      Fin.val_castSucc] at H <;> omega

theorem effective_proxy_coarse_left_arrival_deadline {L k : ℕ}
    (marks : Fin L→ℝ) (t : ℝ) (j : Fin L) (hj : j.val<k) :
    effectiveLeftDeadline marks k t (.inl j.succ)=some (marks j) := by
  have hz : j.succ.val≠0 := by simp
  have hb : j.succ.val≤k := by simpa using hj
  rw [effectiveLeftDeadline,dite_eq_right hz,ite_eq_left hb]
  congr 2

theorem effective_proxy_coarse_right_arrival_deadline {L l : ℕ}
    (marks : Fin L→ℝ) (s : ℝ) (j : Fin L) (hj : j.rev.val<l) :
    effectiveRightDeadline marks l s (.inl j.castSucc)=some (marks j) := by
  have hrev : (j.castSucc).rev=j.rev.succ := by
    apply Fin.ext
    simp only [Fin.val_rev,Fin.val_castSucc,Fin.val_succ]
    have h := j.isLt
    omega
  simp only [effectiveRightDeadline,effectivePathLifeRev,Sum.map_inl,hrev,
    effective_proxy_coarse_left_arrival_deadline (fun i=>marks i.rev) s j.rev hj,Fin.rev_rev]

theorem effective_proxy_coarse_rim_arrival_covered {L k l : ℕ}
    (marks : Fin L→ℝ) (t s : ℝ) (j : Fin L) (hCover : L≤k+l) :
    let a := effectiveLeftDeadline marks k t
    let b := effectiveRightDeadline marks l s
    let i : EffectivePathLifeKey L := .inl (effectiveProxyCoarseArrival k j)
    (a (.inr j)=some (marks j) ∨ b (.inr j)=some (marks j)) ∧
    (a i=some (marks j) ∨ b i=some (marks j)) := by
  intro a b i
  by_cases hj : j.val<k
  · refine ⟨Or.inl (ite_eq_left hj),Or.inl ?_⟩
    dsimp [a,i,effectiveProxyCoarseArrival]
    rw [ite_eq_left hj]
    exact effective_proxy_coarse_left_arrival_deadline marks t j hj
  · have hr : j.rev.val<l := by
      have hrev := Fin.val_rev j
      have hJ := j.isLt
      omega
    refine ⟨Or.inr ?_,Or.inr ?_⟩
    · simp only [b,effectiveRightDeadline,effectivePathLifeRev,Sum.map_inr,effectiveLeftDeadline,hr,ite_true,Fin.rev_rev]
    · dsimp [b,i,effectiveProxyCoarseArrival]
      rw [ite_eq_right hj]
      exact effective_proxy_coarse_right_arrival_deadline marks s j hr

#print axioms effective_proxy_coarse_rim_arrival_covered
end
end JSP960.TrueFourCycle
