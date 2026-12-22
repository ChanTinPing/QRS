module

public import CriticalQueryTrueResidualForestActualBernoulliOdds
public import CriticalQueryReferenceVetoDependency
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset Reference
open scoped Classical
noncomputable section
variable {E : Type*} [Fintype E] [DecidableEq E]
theorem edge_product_conditioned_bernoulli_event
    (A : Finset E→Prop) (hA : A ∅) (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (B : FeasibleEdgeState E A→Prop) :
    eventProb (bitField (E:=E) p hp.le hp1.le)
      (fun b=>∃ s : FeasibleEdgeState E A, (∀ i,b i=decide (i∈s.val)) ∧ B s) /
    eventProb (bitField (E:=E) p hp.le hp1.le)
      (fun b=>A (univ.filter (fun i=>b i=true))) =
    ∑ s : FeasibleEdgeState E A,if B s then (edgeProductConditionedLaw A hA p hp hp1).mass s else 0 := by
  unfold eventProb
  classical
  let c := (1-p)^Fintype.card E
  let activity := p/(1-p)
  let e : Finset E≃(E→Bool) :=
    { toFun := fun s i=>decide (i∈s)
      invFun := fun b=>univ.filter (fun i=>b i=true)
      left_inv := fun s=>by ext i; simp
      right_inv := fun b=>by funext i; cases hi : b i <;> simp [hi] }
  have hMass (s : Finset E) : (bitField p hp.le hp1.le).mass (e s)=c*activity^s.card := by
    change (∏ i,bernWeight p (decide (i∈s)))=_
    have he : (∏ i,bernWeight p (decide (i∈s)))=p^s.card*(1-p)^(Fintype.card E-s.card) := by
      rw [←prod_sdiff (subset_univ s)]
      have ha : (∏ i∈s,bernWeight p (decide (i∈s)))=p^s.card := by
        rw [←prod_const]
        exact prod_congr rfl (fun i hi=>by simp [hi,bernWeight])
      have hb : (∏ i∈univ\s,bernWeight p (decide (i∈s)))=(1-p)^(Fintype.card E-s.card) := by
        rw [←card_univ,←card_sdiff_of_subset (subset_univ s),←prod_const]
        exact prod_congr rfl (fun i hi=>by simp [(mem_sdiff.mp hi).2,bernWeight])
      rw [ha,hb,mul_comm]
    rw [he]
    unfold c activity
    rw [div_pow]
    have he : (1-p)^Fintype.card E=(1-p)^(Fintype.card E-s.card)*(1-p)^s.card := by
      rw [←pow_add,Nat.sub_add_cancel (card_le_univ s)]
    rw [he]
    field_simp [ne_of_gt (sub_pos.mpr hp1)]
  let P := bitField (E:=E) p hp.le hp1.le
  have hNum : (∑ b : E→Bool,if ∃ s : FeasibleEdgeState E A, (∀ i,b i=decide (i∈s.val)) ∧ B s then
      P.mass b else 0)=c*∑ s : FeasibleEdgeState E A, if B s then activity^s.val.card else 0 := by
    rw [←e.sum_comp (fun b=>if ∃ s : FeasibleEdgeState E A, (∀ i,b i=decide (i∈s.val)) ∧ B s then
      P.mass b else 0)]
    rw [mul_sum]
    have hu : (univ : Finset (FeasibleEdgeState E A))=(univ : Finset (Finset E)).subtype A := by
      ext s; simp
    let F : Finset E→ℝ := fun s=>if h : A s then if B ⟨s,h⟩ then c*activity^s.card else 0 else 0
    have hx (t : FeasibleEdgeState E A) : c*(if B t then activity^t.val.card else 0)=F t.val := by
      by_cases hb : B t <;> simp [F,t.property,hb]
    simp_rw [hx]
    rw [hu,Finset.sum_subtype_eq_sum_filter (fun s=>F s),sum_filter]
    apply sum_congr rfl
    intro s _
    have hh : (∃ t : FeasibleEdgeState E A, (∀ i,e s i=decide (i∈t.val)) ∧ B t) ↔
      ∃ h : A s,B ⟨s,h⟩ := by
      constructor
      · rintro ⟨t,he,ht⟩
        have ht' : s=t.val := e.injective (funext he)
        subst s
        exact ⟨t.property,ht⟩
      · rintro ⟨h,hb⟩
        exact ⟨⟨s,h⟩,fun _=>rfl,hb⟩
    by_cases h : A s
    · by_cases hb : B ⟨s,h⟩
      · simp [hh,h,hb,hMass,P,F]
      · simp [hh,h,hb,F]
    · simp [hh,h,F]
  have hDen : (∑ b : E→Bool,if A (univ.filter (fun i=>b i=true)) then P.mass b else 0)=c*edgeLawNorm A activity := by
    rw [←e.sum_comp (fun b=>if A (univ.filter (fun i=>b i=true)) then P.mass b else 0)]
    have hf (s : Finset E) : (univ : Finset E).filter (fun i=>e s i=true)=s := e.left_inv s
    simp only [hf]
    unfold edgeLawNorm
    rw [mul_sum]
    have hu : (univ : Finset (FeasibleEdgeState E A))=(univ : Finset (Finset E)).subtype A := by
      ext s; simp
    rw [hu,Finset.sum_subtype_eq_sum_filter (fun s : Finset E=>c*activity^s.card),sum_filter]
    apply sum_congr rfl
    intro s _
    by_cases h : A s <;> simp [h,hMass,P]
  have hN : (∑ x, @ite ℝ ((fun b : E→Bool=>∃ s : FeasibleEdgeState E A,
      (∀ i,b i=decide (i∈s.val)) ∧ B s) x) (Classical.propDecidable _)
      ((bitField p hp.le hp1.le).mass x) 0) = c*∑ s : FeasibleEdgeState E A,
        if B s then activity^s.val.card else 0 := by
    refine Eq.trans ?_ hNum
    apply sum_congr rfl
    intro x _
    by_cases hx : ∃ s : FeasibleEdgeState E A, (∀ i,x i=decide (i∈s.val)) ∧ B s
    · simp only [ite_eq_left hx]; rfl
    · simp only [ite_eq_right hx]
  have hD : (∑ x, @ite ℝ ((fun b : E→Bool=>A (univ.filter (fun i=>b i=true))) x)
      (Classical.propDecidable _) ((bitField p hp.le hp1.le).mass x) 0)=c*edgeLawNorm A activity := by
    refine Eq.trans ?_ hDen
    apply sum_congr rfl
    intro x _
    by_cases hx : A (univ.filter (fun i=>x i=true))
    · simp only [ite_eq_left hx]; rfl
    · simp only [ite_eq_right hx]
  rw [hN,hD,mul_div_mul_left _ _ (by unfold c; exact pow_ne_zero _ (sub_pos.mpr hp1).ne' : c≠0)]

  rw [div_eq_mul_inv,Finset.sum_mul]
  apply sum_congr rfl
  intro s _
  by_cases h : B s <;> simp [h,edgeProductConditionedLaw,activity,div_eq_mul_inv]

#print axioms edge_product_conditioned_bernoulli_event
end
end JSP960.CriticalQuery.Predictable
