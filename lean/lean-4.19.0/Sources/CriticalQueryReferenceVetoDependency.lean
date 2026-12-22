module

public import CriticalQueryResidualConditioning
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
open scoped BigOperators

noncomputable section
variable {α ι : Type*} [Fintype α] [DecidableEq ι]

noncomputable def eventProb (p : FiniteLaw α) (A : α→Prop) : ℝ := by
  classical
  exact ∑ x, if A x then p.mass x else 0

theorem eventProb_nonneg (p : FiniteLaw α) (A : α→Prop) : 0≤eventProb p A := by
  classical
  exact sum_nonneg fun x _ => by split <;> simp [p.nonneg]

theorem eventProb_le_one (p : FiniteLaw α) (A : α→Prop) : eventProb p A≤1 := by
  classical
  rw [←p.total]
  apply sum_le_sum
  intro x _
  split <;> simp [p.nonneg]

theorem eventProb_mono (p : FiniteLaw α) (A B : α→Prop) (h : ∀ x,A x→B x) :
    eventProb p A≤eventProb p B := by
  classical
  apply sum_le_sum
  intro x _
  by_cases hx : A x
  · simp [hx,h x hx]
  · by_cases hB : B x <;> simp [hx,hB,p.nonneg]

theorem eventProb_split (p : FiniteLaw α) (A B : α→Prop) :
    eventProb p A=eventProb p (fun x => A x∧B x)+eventProb p (fun x => A x∧¬B x) := by
  classical
  unfold eventProb
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases h : A x <;> by_cases h' : B x <;> simp [h,h']

omit [DecidableEq ι] in
theorem eventProb_union_le (p : FiniteLaw α) (S : Finset ι) (A : ι→α→Prop) :
    eventProb p (fun x => ∃ j∈S,A j x)≤∑ j∈S,eventProb p (A j) := by
  classical
  unfold eventProb
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  by_cases h : ∃ j∈S,A j x
  · obtain ⟨j,hj,ha⟩ := h
    rw [_root_.ite_eq_left (show ∃ j∈S,A j x from ⟨j,hj,ha⟩)]
    exact (by simpa [ha] using (single_le_sum (f:=fun k => if A k x then p.mass x else 0)
      (fun k _ => by split <;> simp [p.nonneg]) hj))
  · rw [_root_.ite_eq_right h]
    exact sum_nonneg fun k _ => by split <;> simp [p.nonneg]

def avoids (A : ι→α→Prop) (S : Finset ι) (x : α) : Prop := ∀ i∈S,¬A i x

theorem eventProb_avoids_insert (p : FiniteLaw α) (A : ι→α→Prop) (S : Finset ι) (i : ι) :
    eventProb p (avoids A (insert i S)) =
      eventProb p (avoids A S)-eventProb p (fun x => A i x∧avoids A S x) := by
  have h := eventProb_split p (avoids A S) (A i)
  have h₁ : (fun x => avoids A S x∧A i x)=(fun x => A i x∧avoids A S x) := by
    funext x
    rw [and_comm]
  have h₂ : (fun x => avoids A S x∧¬A i x)=avoids A (insert i S) := by
    funext x
    simp [avoids,and_comm]
  rw [h₁,h₂] at h
  linarith only [h]

set_option maxHeartbeats 3000000 in
theorem veto_insert_approx (p : FiniteLaw α) (A : ι→α→Prop) (S D : Finset ι) (i : ι)

    (hIndependent : eventProb p (fun x => A i x∧avoids A (S\D) x) =
        eventProb p (A i)*eventProb p (avoids A (S\D))) :
    |eventProb p (avoids A (insert i S))-
       (1-eventProb p (A i))*eventProb p (avoids A S)|≤
      ∑ j∈D,(eventProb p (fun x => A i x∧A j x)+eventProb p (A i)*eventProb p (A j)) := by
  classical
  let B := avoids A S
  let C := avoids A (S\D)
  let e := eventProb p (A i)
  let v := eventProb p (fun x => C x∧¬B x)
  let w := eventProb p (fun x => A i x∧C x∧¬B x)
  have hInc : ∀ x,B x→C x := fun x h j hj => h j (mem_sdiff.mp hj).1
  have hU : ∀ x,C x∧¬B x→∃ j∈D,A j x := by
    intro x hx
    by_contra! hup
    apply hx.2
    intro j hj
    by_cases h : j∈D
    · exact hup j h
    · exact hx.1 j (mem_sdiff.mpr ⟨hj,h⟩)
  have hB₀ : eventProb p C=eventProb p B+v := by
    have H := eventProb_split p C B
    have H' : (fun x => C x∧B x)=B := funext fun x => propext
      ⟨And.right,fun h => ⟨hInc x h,h⟩⟩
    rw [H'] at H
    exact H
  have hAB : eventProb p (fun x => A i x∧C x)=eventProb p (fun x => A i x∧B x)+w := by
    have H := eventProb_split p (fun x => A i x∧C x) B
    have H' : (fun x => (A i x∧C x)∧B x)=(fun x => A i x∧B x) := funext fun x => propext
      ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,hInc x h.2⟩,h.2⟩⟩
    rw [H'] at H
    exact H.trans (congrArg (fun F => eventProb p (fun x => A i x∧B x)+eventProb p F)
      (funext fun x => propext and_assoc))
  have hW : w≤∑ j∈D,eventProb p (fun x => A i x∧A j x) := by
    apply (eventProb_mono p _ _ ?_).trans (eventProb_union_le p D (fun j x => A i x∧A j x))
    intro x hx
    obtain ⟨j,hj,ha⟩ := hU x hx.2
    exact ⟨j,hj,hx.1,ha⟩
  have hV : v≤∑ j∈D,eventProb p (A j) := (eventProb_mono p _ _ hU).trans (eventProb_union_le p D A)
  have hDiff : eventProb p (avoids A (insert i S))-(1-e)*eventProb p B=w-e*v := by
    rw [eventProb_avoids_insert]
    change eventProb p (fun x => A i x∧C x)=e*eventProb p C at hIndependent
    rw [hB₀,hAB] at hIndependent
    nlinarith only [hIndependent]
  change |eventProb p (avoids A (insert i S))-(1-e)*eventProb p B|≤_
  rw [hDiff,Finset.sum_add_distrib,←Finset.mul_sum]
  refine (abs_sub _ _).trans ?_
  have hv := eventProb_nonneg p (fun x => C x∧¬B x)
  have hw := eventProb_nonneg p (fun x => A i x∧C x∧¬B x)
  have he := eventProb_nonneg p (A i)
  rw [abs_of_nonneg hw,abs_of_nonneg (mul_nonneg he hv)]
  exact add_le_add hW (mul_le_mul_of_nonneg_left hV he)

set_option maxHeartbeats 2600000 in
/-- Product approximation for avoidance of locally dependent events,
with no higher moments or asymptotic independence assumptions. -/
theorem veto_product_approx (p : FiniteLaw α) (A : ι→α→Prop)
    (Nbd : ι→Finset ι) (S : Finset ι) (c : ℝ) (d : ℕ)
    (hc : 0≤c)
    (hDegree : ∀ i∈S,(Nbd i).card≤d)
    (hPair : ∀ i∈S,∀ j∈S,j∈Nbd i→j≠i→
      eventProb p (fun x => A i x∧A j x)+eventProb p (A i)*eventProb p (A j)≤c)
    (hIndependent : ∀ i∈S,∀ U⊆S,i∉U→
      eventProb p (fun x => A i x∧avoids A (U\Nbd i) x) =
        eventProb p (A i)*eventProb p (avoids A (U\Nbd i))) :
    |eventProb p (avoids A S)-∏ i∈S,(1-eventProb p (A i))|≤(S.card:ℝ)*(d:ℝ)*c := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have H : eventProb p (avoids A ∅)=1 := by
      simp [eventProb,avoids,p.total]
    simp [H]
  | insert i S hi ih =>
    have hsub : S⊆insert i S := Finset.subset_insert _ _
    have hloc : ∀ j∈S∩Nbd i,
        eventProb p (fun x => A i x∧A j x)+eventProb p (A i)*eventProb p (A j)≤c := by
      intro j hj
      have h := Finset.mem_inter.mp hj
      have hj' : j≠i := fun H => hi (H ▸ h.1)
      exact hPair i (mem_insert_self ..) j (hsub h.1) h.2 hj'
    have hInd := hIndependent i (mem_insert_self ..) S hsub hi
    have hS : S\(S∩Nbd i)=S\Nbd i := by
      ext x; simp only [mem_sdiff,mem_inter]; tauto
    rw [←hS] at hInd
    have hStep := veto_insert_approx p A S (S∩Nbd i) i hInd
    have hSmall : (∑ j∈S∩Nbd i,
        (eventProb p (fun x => A i x∧A j x)+eventProb p (A i)*eventProb p (A j)))≤(d:ℝ)*c := by
      refine (sum_le_sum hloc).trans ?_
      simp only [sum_const,nsmul_eq_mul]
      have h : (S∩Nbd i).card≤d :=
        (card_le_card inter_subset_right).trans (hDegree i (mem_insert_self ..))
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hc
    have hStep' := hStep.trans hSmall
    have hOld := ih (fun j hj => hDegree j (hsub hj))
      (fun j hj k hk => hPair j (hsub hj) k (hsub hk))
      (fun j hj U hU => hIndependent j (hsub hj) U (hU.trans hsub))
    let a := 1-eventProb p (A i)
    have ha₀ : 0≤a := sub_nonneg.mpr (eventProb_le_one p (A i))
    have ha₁ : a≤1 := by unfold a; linarith only [eventProb_nonneg p (A i)]
    rw [prod_insert hi]
    change |eventProb p (avoids A (insert i S))-a*(∏ j∈S,(1-eventProb p (A j)))|≤_
    rw [show eventProb p (avoids A (insert i S))-a*(∏ j∈S,(1-eventProb p (A j))) =
        (eventProb p (avoids A (insert i S))-a*eventProb p (avoids A S))+
        a*(eventProb p (avoids A S)-∏ j∈S,(1-eventProb p (A j))) by ring,
      card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg ha₀]
    have hOld' := (mul_le_mul_of_nonneg_left hOld ha₀).trans
      (mul_le_of_le_one_left (by positivity) ha₁)
    exact (add_le_add hStep' hOld').trans_eq (by ring)

end
end JSP960.CriticalQuery.Reference
