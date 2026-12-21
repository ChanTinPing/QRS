module

public import Response.Regular.Clip
public import Mathlib.Data.Fintype.Pi
@[expose] public section

noncomputable section
open scoped Classical
namespace Response.Regular
variable {A I : Type*} [Fintype A] [Fintype I] [DecidableEq I] [DecidableEq A]

/-- iid draws. Every specified position must be the only occurrence
of its letter, and each such letter has mass at least t. -/
theorem single_sites (p : A → ℝ) (S : Finset I) (E : (I → A) → Prop) [DecidablePred E]
    {t : ℝ} (hp : ∀ a, 0 ≤ p a) (np : ∑ a, p a = 1)
    (ht : S.card * t ≤ 1)
    (mass : ∀ f, E f → ∀ i ∈ S, t ≤ p (f i))
    (unique : ∀ f, E f → ∀ i ∈ S, ∀ j, f j = f i → j = i) :
    (∑ f : I → A, if E f then ∏ i, p (f i) else 0) ≤
      (1-S.card*t)^(Fintype.card I-S.card) := by
  let cut := fun (f : I → A) (i : S) => f i
  let B := (1-S.card*t)^(Fintype.card I-S.card)
  have nn : 0 ≤ B := pow_nonneg (sub_nonneg.mpr ht) _
  let h := fun (u : S → A) (f : I → A) =>
    if cut f = u then (if E f then ∏ i, p (f i) else 0) else 0
  have row (u : S → A) : (∑ f, h u f) ≤ (∏ i, p (u i))*B := by
    by_cases ex : ∃ f, E f ∧ cut f = u
    case neg =>
      refine le_trans (b:=0) ?_ (mul_nonneg (Finset.prod_nonneg fun i _ => hp _) nn)
      refine Finset.sum_nonpos fun f _ => ?_
      unfold h
      split
      next e => rw [ite_eq_right (fun hf => ex ⟨f,hf,e⟩)]
      next => exact le_rfl
    obtain ⟨f,hf,rfl⟩ := ex
    let D := S.image f
    have inj : Set.InjOn f S := fun i _ j hj e => unique f hf j hj i e
    have big : S.card*t ≤ ∑ a ∈ D, p a := by
      unfold D
      rw [Finset.sum_image inj]
      simpa using Finset.sum_le_sum (s:=S) (fun i hi => mass f hf i hi)
    have bd : (∑ a ∈ Dᶜ, p a) ≤ 1-S.card*t := by
      linarith only [big,Finset.sum_add_sum_compl D p,np]
    let w := fun i a => if i ∈ S then (if f i = a then p a else 0)
      else (if a ∈ Dᶜ then p a else 0)
    have nw (i a) : 0 ≤ w i a := by unfold w; split_ifs <;> simp [hp]
    have aux (g : I → A) : h (cut f) g ≤ ∏ i, w i (g i) := by
      unfold h
      split_ifs with e hg
      · apply le_of_eq
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases l : i ∈ S
        · have q : g i = f i := congrFun e ⟨i,l⟩
          simp [w,l,q]
        · have q : g i ∈ Dᶜ := by
            rw [Finset.mem_compl]
            intro m
            obtain ⟨j,hj,hj'⟩ := Finset.mem_image.mp m
            have eq : g j = f j := congrFun e ⟨j,hj⟩
            exact l ((unique g hg j hj i (hj'.symm.trans eq.symm)).symm ▸ hj)
          simp only [w,l,q,↓reduceIte]
      all_goals exact Finset.prod_nonneg fun i _ => nw _ _
    have g := Finset.sum_le_sum (s:=Finset.univ) fun f _ => aux f
    rw [← Fintype.prod_sum w,← Finset.prod_mul_prod_compl S] at g
    have exactS : (∏ i ∈ S, ∑ a, w i a) = ∏ i, p (cut f i) := by
      rw [Finset.prod_subtype S (p:=fun i => i ∈ S) (fun i => Iff.rfl)]
      exact Finset.prod_congr rfl fun i _ => by simp [w,i.property,cut]
    rw [exactS] at g
    refine g.trans (mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => hp _))
    have q : (∏ i ∈ Sᶜ, ∑ a, w i a) ≤ ∏ _i ∈ Sᶜ, (1-S.card*t) := by
      refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun j _ => nw i j) fun i hi => ?_
      simp only [w,Finset.mem_compl.mp hi,↓reduceIte,← Finset.sum_filter,Finset.filter_mem_eq_inter,
        Finset.univ_inter]
      exact bd
    simpa [Finset.prod_const,Finset.card_compl,B] using q
  have g := Finset.sum_le_sum (s:=Finset.univ) fun u _ => row u
  rw [Finset.sum_comm,← Finset.sum_mul,← Fintype.prod_sum (fun (_ : S) a => p a)] at g
  simpa [np,h,B] using g

end Response.Regular
