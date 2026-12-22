module

public import CriticalQueryFrozenCausalMarkLabels
public import CriticalQueryRawMultiMarkBound
public import CriticalQueryDelayedRawJoint
@[expose] public section

/-! A mismatched categorical surplus record is charged on the same
trajectory that produced the real label. Past auxiliary choices never
enter the expected future label ledger. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample Poissonization
noncomputable section
variable {C X A : Type*} [Fintype C] [Fintype X] [Fintype A]

omit [Fintype C] [Fintype X] [Fintype A] in
def fixedCountStampedTruth (g : List (C×X)→C→X→A) :
    (n : ℕ)→List (C×X)→Path C n→Path X n→Path (X×A) n
  | 0,_,_,_ => PUnit.unit
  | n+1,h,c,w => ((w.1,g h c.1 w.1),fixedCountStampedTruth g n ((c.1,w.1)::h) c.2 w.2)

omit [Fintype C] [Fintype A] in
def fixedCountExpectedMarkDebt (M : List (C×X)→C→FiniteLaw X)
    (B : List (C×X)→C→ℝ) :
    (n : ℕ)→List (C×X)→Path C n→ℝ
  | 0,_,_ => 0
  | n+1,h,c => B h c.1+pathMean (M h c.1)
    (fun x=>fixedCountExpectedMarkDebt M B n ((c.1,x)::h) c.2)

omit [Fintype C] in
theorem fixed_count_causal_raw_replacement_debt [DecidableEq A]
    (M : List (C×X)→C→FiniteLaw X)
    (g : List (C×X)→C→X→A) (raw : List (C×X)→C→FiniteLaw A)
    (a0 : A) (B : List (C×X)→C→ℝ)
    (hBill : ∀ h c,halfMassL1 (mapLaw (M h c) (g h c)) (raw h c)≤B h c)
    (n : ℕ) (h : List (C×(X×A))) (c : Path C n) :
    let U := fixedCountCausalMarkKernel M (fixedCountMaximalRawAttachment M g raw a0)
    probability (fixedCountExplicitUpdates U n h c)
      (fun w=>fixedCountStampedTruth g n (h.map eraseCountMark) c (mapPath Prod.fst n w)≠w)≤
      fixedCountExpectedMarkDebt M B n (h.map eraseCountMark) c := by
  classical
  let U := fixedCountCausalMarkKernel M (fixedCountMaximalRawAttachment M g raw a0)
  induction n generalizing h with
  | zero =>
    have he : (fun w : Path (X×A) 0=>fixedCountStampedTruth g 0 (h.map eraseCountMark) c (mapPath Prod.fst 0 w)≠w)=
        (fun _=>False) := by
      funext w
      cases w
      simp [fixedCountStampedTruth]
      rfl
    change probability (nilLaw : FiniteLaw (Path (X×A) 0)) _≤0
    rw [he]
    simp [probability]
  | succ n ih =>
    let P := U h c.1
    let Q := fun z=>fixedCountExplicitUpdates U n ((c.1,z)::h) c.2
    let bad₁ (w : (X×A)×Path (X×A) n) := g (h.map eraseCountMark) c.1 w.1.1≠w.1.2
    let bad₂ (w : (X×A)×Path (X×A) n) :=
      fixedCountStampedTruth g n (((c.1,w.1.1)::h.map eraseCountMark)) c.2 (mapPath Prod.fst n w.2)≠w.2
    have hLocal : ∀ w : Path (X×A) (n+1),
        fixedCountStampedTruth g (n+1) (h.map eraseCountMark) c (mapPath Prod.fst (n+1) w)≠w→
          bad₁ w ∨ bad₂ w := by
      intro w hw
      by_contra hh
      have h1 : g (h.map eraseCountMark) c.1 w.1.1=w.1.2 := of_not_not (fun k=>hh (Or.inl k))
      have h2 : fixedCountStampedTruth g n ((c.1,w.1.1)::h.map eraseCountMark) c.2 (mapPath Prod.fst n w.2)=w.2 :=
        of_not_not (fun k=>hh (Or.inr k))
      apply hw
      change ((w.1.1,g (h.map eraseCountMark) c.1 w.1.1),
        fixedCountStampedTruth g n ((c.1,w.1.1)::h.map eraseCountMark) c.2 (mapPath Prod.fst n w.2))=w
      rw [h1,h2]
      rcases w with ⟨⟨x,a⟩,rest⟩
      rfl
    change probability (join P Q) _ ≤_
    apply ((probability_mono (join P Q) _ _ hLocal).trans (probability_union_le _ _ _)).trans
    have hHead : probability (join P Q) bad₁≤B (h.map eraseCountMark) c.1 := by
      rw [probability_join]
      have hb (z : X×A) : probability (Q z) (fun y=>bad₁ (z,y))=
          (if g (h.map eraseCountMark) c.1 z.1≠z.2 then (1:ℝ) else 0) := by
        change probability (Q z) (fun _=>g (h.map eraseCountMark) c.1 z.1≠z.2)=_
        exact probability_const (Q z) (g (h.map eraseCountMark) c.1 z.1≠z.2)
      simp_rw [hb,mul_ite,mul_one,mul_zero]
      have HE : (∑ x,if g (h.map eraseCountMark) c.1 x.1≠x.2 then P.mass x else 0)=
          probability P (fun x=>g (h.map eraseCountMark) c.1 x.1≠x.2) := by
        unfold probability
        apply sum_congr rfl
        intro x _
        by_cases hx : g (h.map eraseCountMark) c.1 x.1≠x.2 <;> simp [hx]
      rw [HE]
      change probability (join (M (h.map eraseCountMark) c.1)
        (attachRawMark (M (h.map eraseCountMark) c.1) (g (h.map eraseCountMark) c.1)
          (raw (h.map eraseCountMark) c.1) a0))
          (fun z=>g (h.map eraseCountMark) c.1 z.1≠z.2)≤_
      rw [attached_raw_mark_mismatch]
      exact hBill _ _
    have hTail : probability (join P Q) bad₂≤pathMean (M (h.map eraseCountMark) c.1)
      (fun x=>fixedCountExpectedMarkDebt M B n ((c.1,x)::h.map eraseCountMark) c.2) := by
      rw [probability_join]
      have hBd (z : X×A) : probability (Q z) (fun y=>bad₂ (z,y))≤
          fixedCountExpectedMarkDebt M B n ((c.1,z.1)::h.map eraseCountMark) c.2 :=
        ih ((c.1,z)::h) c.2
      apply (sum_le_sum (fun z _=>mul_le_mul_of_nonneg_left (hBd z) (P.nonneg z))).trans_eq
      rw [Fintype.sum_prod_type]
      unfold pathMean
      apply sum_congr rfl
      intro x _
      change (∑ a,(M (h.map eraseCountMark) c.1).mass x*
        (attachRawMark (M (h.map eraseCountMark) c.1) (g (h.map eraseCountMark) c.1)
          (raw (h.map eraseCountMark) c.1) a0 x).mass a*
        fixedCountExpectedMarkDebt M B n ((c.1,x)::h.map eraseCountMark) c.2)=_
      simp only [mul_assoc,←sum_mul,←mul_sum,FiniteLaw.total,one_mul]
    exact add_le_add hHead hTail

omit [Fintype C] in
theorem fixed_count_causal_raw_replacement_tv [DecidableEq X] [DecidableEq A]
    (M : List (C×X)→C→FiniteLaw X)
    (g : List (C×X)→C→X→A) (raw : List (C×X)→C→FiniteLaw A)
    (a0 : A) (B : List (C×X)→C→ℝ)
    (hBill : ∀ h c,halfMassL1 (mapLaw (M h c) (g h c)) (raw h c)≤B h c)
    (n : ℕ) (h : List (C×(X×A))) (c : Path C n) :
    let U := fixedCountCausalMarkKernel M (fixedCountMaximalRawAttachment M g raw a0)
    let P := fixedCountExplicitUpdates U n h c
    let Q := mapLaw (fixedCountExplicitUpdates M n (h.map eraseCountMark) c)
      (fixedCountStampedTruth g n (h.map eraseCountMark) c)
    halfMassL1 Q P≤fixedCountExpectedMarkDebt M B n (h.map eraseCountMark) c := by
  let U := fixedCountCausalMarkKernel M (fixedCountMaximalRawAttachment M g raw a0)
  let P := fixedCountExplicitUpdates U n h c
  let f := fixedCountStampedTruth g n (h.map eraseCountMark) c
  change halfMassL1 (mapLaw (fixedCountExplicitUpdates M n (h.map eraseCountMark) c) f) P≤_
  rw [←fixed_count_causal_mark_labels M (fixedCountMaximalRawAttachment M g raw a0) n h c, map_comp_law]
  have hId : mapLaw P id=P := by
    apply finite_law_eq_of_path_means
    intro f
    rw [pathMean_mapLaw]
    rfl
  change halfMassL1 (mapLaw P (f ∘ mapPath Prod.fst n)) P≤_
  calc
    _=halfMassL1 (mapLaw P (f ∘ mapPath Prod.fst n)) (mapLaw P id) := by rw [hId]
    _≤_ := (halfMassL1_maps_same_sample P _ id).trans
      (fixed_count_causal_raw_replacement_debt M g raw a0 B hBill n h c)

#print axioms fixed_count_causal_raw_replacement_tv
end
end JSP960.CriticalQuery.Predictable
