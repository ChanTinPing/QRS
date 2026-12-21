module

public import CriticalQueryReferenceERLaw
public import CriticalQueryAdaptiveChernoff
public import CriticalQueryTrueResidualForestRelativeJansonStep
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Reference Predictable
open scoped Classical
noncomputable section

def forestBoolOrder {X : Type*} (x y : X→Bool) : Prop := ∀ i,x i=true→y i=true

theorem forest_bit_mean_succ (n : ℕ) (q : ℝ) (hp : 0≤q) (hq : q≤1)
    (f : (Fin (n+1)→Bool)→ℝ) :
    pathMean (bitField q hp hq) f=
      (1-q)*pathMean (bitField q hp hq) (fun h : Fin n→Bool=>f (Fin.cons false h)) +
      q*pathMean (bitField q hp hq) (fun h : Fin n→Bool=>f (Fin.cons true h)) := by
  unfold pathMean
  let e := Fin.consEquiv (fun _ : Fin (n+1)=>Bool)
  calc
    _ = ∑ z : Bool×(Fin n→Bool),bernWeight q z.1*(bitField q hp hq).mass z.2*f (Fin.cons z.1 z.2) := by
      refine (Fintype.sum_equiv e _ _ ?_).symm
      intro z
      simp only [bitField,Fin.prod_univ_succ,e,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type,Fintype.sum_bool]
      simp only [bernWeight,Bool.false_eq_true,if_false,if_true]
      simp_rw [mul_assoc,←mul_sum]
      exact add_comm _ _

theorem forest_harris_bitfield_fin (n : ℕ) (q : ℝ) (hp : 0≤q) (hq : q≤1)
    (f g : (Fin n→Bool)→ℝ)
    (hf : ∀ x y,forestBoolOrder x y→f x≤f y)
    (hg : ∀ x y,forestBoolOrder x y→g x≤g y) :
    pathMean (bitField q hp hq) f*pathMean (bitField q hp hq) g ≤
      pathMean (bitField q hp hq) (fun x=>f x*g x) := by
  induction n with
  | zero =>
    let w : Fin 0→Bool := fun i=>Fin.elim0 i
    have hh : ∀ z : Fin 0→Bool,z=w := by intro z; funext i; exact Fin.elim0 i
    unfold pathMean
    simp only [hh,(bitField q hp hq : FiniteLaw (Fin 0→Bool)).total]
    simp [bitField,Fintype.card_fun,Fintype.card_fin]
  | succ n ih =>
    let f₀ := fun w : Fin n→Bool=>f (Fin.cons false w)
    let f₁ := fun w : Fin n→Bool=>f (Fin.cons true w)
    let g₀ := fun w : Fin n→Bool=>g (Fin.cons false w)
    let g₁ := fun w : Fin n→Bool=>g (Fin.cons true w)
    have hcon (b : Bool) (x y : Fin n→Bool) (h : forestBoolOrder x y) :
        forestBoolOrder (Fin.cons b x) (Fin.cons b y) := by
      intro i
      refine Fin.cases ?_ (fun j=>?_ ) i
      · simp
      · simpa only [Fin.cons_succ] using h j
    have hf0 : ∀ x y,forestBoolOrder x y→f₀ x≤f₀ y := fun x y h=>hf _ _ (hcon false x y h)
    have hf1 : ∀ x y,forestBoolOrder x y→f₁ x≤f₁ y := fun x y h=>hf _ _ (hcon true x y h)
    have hg0 : ∀ x y,forestBoolOrder x y→g₀ x≤g₀ y := fun x y h=>hg _ _ (hcon false x y h)
    have hg1 : ∀ x y,forestBoolOrder x y→g₁ x≤g₁ y := fun x y h=>hg _ _ (hcon true x y h)
    have hmono (x : Fin n→Bool) : forestBoolOrder (Fin.cons false x) (Fin.cons true x) := by
      intro i
      refine Fin.cases ?_ (fun _=>?_ ) i <;> simp
    have hF : pathMean (bitField q hp hq) f₀≤pathMean (bitField q hp hq) f₁ := by
      unfold pathMean
      exact sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (hf _ _ (hmono x)) ((bitField q hp hq).nonneg x))
    have hG : pathMean (bitField q hp hq) g₀≤pathMean (bitField q hp hq) g₁ := by
      unfold pathMean
      exact sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (hg _ _ (hmono x)) ((bitField q hp hq).nonneg x))
    rw [forest_bit_mean_succ n q hp hq f,forest_bit_mean_succ n q hp hq g,
      forest_bit_mean_succ n q hp hq (fun x=>f x*g x)]
    let μ := fun f' : (Fin n→Bool)→ℝ=>pathMean (bitField q hp hq) f'
    change ((1-q)*μ f₀+q*μ f₁)*((1-q)*μ g₀+q*μ g₁) ≤
      (1-q)*μ (fun x=>f₀ x*g₀ x)+q*μ (fun x=>f₁ x*g₁ x)
    have hA := mul_le_mul_of_nonneg_left (ih f₀ g₀ hf0 hg0) (sub_nonneg.mpr hq)
    have hB := mul_le_mul_of_nonneg_left (ih f₁ g₁ hf1 hg1) hp
    have hC : 0≤q*(1-q)*(μ f₁-μ f₀)*(μ g₁-μ g₀) :=
      mul_nonneg (mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hq)) (sub_nonneg.mpr hF)) (sub_nonneg.mpr hG)
    change (1-q)*(μ f₀*μ g₀)≤_ at hA
    change q*(μ f₁*μ g₁)≤_ at hB
    nlinarith only [hA,hB,hC]

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem forest_bit_mean_equiv {Y : Type*} [Fintype Y] [DecidableEq Y]
    (e : Y≃X) (q : ℝ) (hp : 0≤q) (hq : q≤1) (f : (X→Bool)→ℝ) :
    pathMean (bitField q hp hq) f=
      pathMean (bitField q hp hq) (fun w : Y→Bool=>f (fun x=>w (e.symm x))) := by
  let E : (Y→Bool) ≃ (X→Bool) :=
    { toFun := fun (w : Y→Bool) x=>w (e.symm x)
      invFun := fun (w : X→Bool) y=>w (e y)
      left_inv := fun w=>by funext y; simp
      right_inv := fun w=>by funext x; simp }
  unfold pathMean
  refine (Fintype.sum_equiv E _ _ ?_).symm
  intro w
  change (∏ y,bernWeight q (w y))*f (fun x=>w (e.symm x))=
    (∏ x,bernWeight q (w (e.symm x)))*f (fun x=>w (e.symm x))
  rw [Fintype.prod_equiv e (fun y=>bernWeight q (w y)) (fun x=>bernWeight q (w (e.symm x)))
    (fun y=>by simp)]

theorem forest_harris_bitfield (q : ℝ) (hp : 0≤q) (hq : q≤1)
    (f g : (X→Bool)→ℝ)
    (hf : ∀ x y,forestBoolOrder x y→f x≤f y)
    (hg : ∀ x y,forestBoolOrder x y→g x≤g y) :
    pathMean (bitField q hp hq) f*pathMean (bitField q hp hq) g ≤
      pathMean (bitField q hp hq) (fun x=>f x*g x) := by
  let e := (Fintype.equivFin X).symm
  rw [forest_bit_mean_equiv e q hp hq f,forest_bit_mean_equiv e q hp hq g,
    forest_bit_mean_equiv e q hp hq (fun x=>f x*g x)]
  exact forest_harris_bitfield_fin _ q hp hq _ _
    (fun x y h=>hf _ _ (fun j=>h (e.symm j)))
    (fun x y h=>hg _ _ (fun j=>h (e.symm j)))

theorem forest_bitfield_event_negative_assoc (q : ℝ) (hp : 0≤q) (hq : q≤1)
    (A B : (X→Bool)→Prop)
    (hA : ∀ x y,forestBoolOrder x y→A x→A y)
    (hB : ∀ x y,forestBoolOrder x y→B y→B x) :
    eventProb (bitField q hp hq) (fun x=>A x∧B x)≤
      eventProb (bitField q hp hq) A*eventProb (bitField q hp hq) B := by
  classical
  let f := fun x=>if A x then (1:ℝ) else 0
  let g := fun x=>if B x then (-1:ℝ) else 0
  have hf (x y) (h : forestBoolOrder x y) : f x≤f y := by
    unfold f
    by_cases hAx : A x
    · simp [hAx,hA x y h hAx]
    · by_cases hAy : A y <;> simp [hAx,hAy]
  have hg (x y) (h : forestBoolOrder x y) : g x≤g y := by
    unfold g
    by_cases hBy : B y
    · simp [hBy,hB x y h hBy]
    · by_cases hBx : B x <;> simp [hBx,hBy]
  have hm₁ : pathMean (bitField q hp hq) f=eventProb (bitField q hp hq) A := by
    unfold pathMean f eventProb; simp only [mul_ite,mul_one,mul_zero]
  have hm₂ : pathMean (bitField q hp hq) g= -eventProb (bitField q hp hq) B := by
    unfold pathMean g eventProb
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro x _
    by_cases h : B x <;> simp [h]
  have hm₃ : pathMean (bitField q hp hq) (fun x=>f x*g x)=
      -eventProb (bitField q hp hq) (fun x=>A x∧B x) := by
    unfold pathMean f g eventProb
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro x _
    by_cases h : A x <;> by_cases h' : B x <;> simp [h,h']
  have ht := forest_harris_bitfield q hp hq f g hf hg
  rw [hm₁,hm₂,hm₃,mul_neg] at ht
  exact neg_le_neg_iff.mp ht

#print axioms forest_bitfield_event_negative_assoc
#print axioms forest_harris_bitfield_fin
end
end JSP960.CriticalQuery.FixedSample
