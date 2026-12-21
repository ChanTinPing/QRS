module

public import Response.SATModel.Frozen
@[expose] public section

/-!
The log of a finite mixture of the minimum costs, tilted by 1−q. The
saturation of a repeated unary request is used in exactly one direction
(`mark_partition`). There is no assumption that the minimizing assignment
is unique, or that its forced variables are independent.
-/
noncomputable section
namespace Response.SATModel.Upper
open Real Finset
open ER (UnitInterval)
open scoped BigOperators Classical

variable {n m : ℕ} {q : ℝ}

def Z (q : ℝ) (C : Cost n) (A : Priors n) : ℝ :=
  (marks A).mean fun S => (1-q)^best C S

def pressure (q : ℝ) (C : Cost n) (A : Priors n) : ℝ := log (Z q C A)

theorem Z_pos (hq : q ∈ Set.Ioo (0:ℝ) 1) (C : Cost n) (A : Priors n) : 0 < Z q C A := by
  have hp : 0 < 1-q := sub_pos.mpr hq.2
  have he : ∃ S, 0 < (marks A).w S := by
    by_contra! h
    have h0 : ∑ S, (marks A).w S ≤ 0 := sum_nonpos (fun _ _ => h _)
    rw [(marks A).total] at h0
    norm_num at h0
  obtain ⟨S,hS⟩ := he
  exact sum_pos' (fun i _ => mul_nonneg ((marks A).nn _) (pow_nonneg hp.le _))
    ⟨S,mem_univ _, mul_pos hS (pow_pos hp _)⟩

theorem pressure_cont (hq : q ∈ Set.Ioo (0:ℝ) 1) (C : Cost n) : Continuous (pressure q C) :=
  (marks_cont _).log (fun A => (Z_pos hq C A).ne')

def tilted (hq : q ∈ Set.Ioo (0:ℝ) 1) (C : Cost n) (A : Priors n) : Mix (Flags n) where
  w S := ((marks A).w S * (1-q)^best C S) / Z q C A
  nn _ := div_nonneg (mul_nonneg ((marks A).nn _) (pow_nonneg (sub_nonneg.mpr hq.2.le) _))
    (Z_pos hq C A).le
  total := by rw [← sum_div]; exact div_self (Z_pos hq C A).ne'

def row (C : Cost n) (S : Flags n) (l : Lit n) := test (locked C S l)

theorem tilt_cost (hq : q ∈ Set.Ioo (0:ℝ) 1) (C : Cost n) (A : Priors n)
    (f : Flags n → ℝ) (u : ℝ) :
    (marks A).mean (fun S => (1-q)^best C S * (1-u*f S)) =
      Z q C A * (1-u*(tilted hq C A).mean f) := by
  have he : Z q C A * (tilted hq C A).mean f =
      (marks A).mean (fun S => (1-q)^best C S * f S) := by
    rw [Mix.mean,mul_sum,Mix.mean]
    apply sum_congr rfl
    intro S _
    simp only [tilted,← mul_assoc,mul_div_cancel₀ _ (Z_pos hq C A).ne']
  calc
    _ = (marks A).mean (fun S => (1-q)^best C S - u*((1-q)^best C S*f S)) := by
      apply congrArg (marks A).mean
      funext S
      ring
    _ = _ := by
      rw [Mix.sub,Mix.mul,← he]
      change Z q C A - _ = _
      ring

theorem charge_partition (hq : q ∈ Set.Ioo (0:ℝ) 1) (C : Cost n) (A : Priors n)
    (c : Clause n) : Z q (charge C c) A = Z q C A * (1-q*(tilted hq C A).mean (triple (row C) c)) := by
  rw [← tilt_cost]
  apply congrArg (marks A).mean
  funext S
  rw [charge_best,pow_add]
  unfold row
  rw [prod_locked]
  by_cases h : ∀ i, locked C S (c i) <;> simp [h,test]

theorem mark_partition (hq : q ∈ Set.Ioo (0:ℝ) 1) (C : Cost n) (A : Priors n)
    (l : Lit n) (z : UnitInterval) : Z q C A *
      (1-(q*z.val)*(tilted hq C A).mean (fun S => row C S l)) ≤ Z q C (mark A l z) := by
  rw [← tilt_cost,Z,mark_mean]
  apply (marks A).mono
  intro S
  have h := pow_le_pow_of_le_one (sub_nonneg.mpr hq.2.le)
    (sub_le_self (1:ℝ) hq.1.le) (switch_best C S l)
  rw [pow_add] at h
  have hh := mul_le_mul_of_nonneg_left h z.property.1
  by_cases he : locked C S l <;> simp only [row,test,he,pow_zero,pow_one,ite_true,ite_false] at * <;>
    linarith

def stayCost (q x : ℝ) := -log (1-q*x)

theorem strict_stay (hq : q ∈ Set.Ioo (0:ℝ) 1) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    0 < 1-q*x := sub_pos.mpr ((mul_le_of_le_one_right hq.1.le hx.2).trans_lt hq.2)

theorem stayCost_nn (hq : q ∈ Set.Ioo (0:ℝ) 1) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ stayCost q x :=
  neg_nonneg.mpr (log_nonpos (strict_stay hq hx).le (sub_le_self _ (mul_nonneg hq.1.le hx.1)))

theorem unit_mul {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    x*y ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg hx.1 hy.1,(mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩

theorem charge_pressure (hq : q ∈ Set.Ioo (0:ℝ) 1) (C : Cost n) (A : Priors n)
    (c : Clause n) : pressure q (charge C c) A =
      pressure q C A - stayCost q ((tilted hq C A).mean (triple (row C) c)) := by
  have hm : (tilted hq C A).mean (triple (row C) c) ∈ Set.Icc (0:ℝ) 1 := by
    apply Mix.unit
    intro S
    unfold row
    rw [prod_locked]
    exact test_mem _
  rw [pressure,charge_partition hq,log_mul (Z_pos hq C A).ne' (strict_stay hq hm).ne',
    pressure,stayCost,sub_neg_eq_add]

theorem mark_pressure (hq : q ∈ Set.Ioo (0:ℝ) 1) (C : Cost n) (A : Priors n)
    (l : Lit n) (z : UnitInterval) :
    pressure q C A - stayCost q (z.val*(tilted hq C A).mean (fun S => row C S l)) ≤
      pressure q C (mark A l z) := by
  have hm := unit_mul z.property ((tilted hq C A).unit fun S => test_mem (locked C S l))
  have h := mark_partition hq C A l z
  rw [mul_assoc q] at h
  have h' := log_le_log (mul_pos (Z_pos hq C A) (strict_stay hq hm)) h
  rw [log_mul (Z_pos hq C A).ne' (strict_stay hq hm).ne'] at h'
  rw [pressure,stayCost,sub_neg_eq_add]
  exact h'

theorem pressure_off (F : Formula n m) :
    pressure q (violations F) (clear (Lit n)) = opt F * log (1-q) := by
  rw [pressure,Z,clear_mean,best_off,log_pow]

def conflict (A : Priors n) (i : Fin n) :=
  (1-(A (i,true)).val) * (1-(A (i,false)).val)

theorem complement_mem (x : UnitInterval) : 1-x.val ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr x.property.2, sub_le_self _ x.property.1⟩

theorem conflict_mem (A : Priors n) (i : Fin n) : conflict A i ∈ Set.Icc (0:ℝ) 1 :=
  unit_mul (complement_mem _) (complement_mem _)

private theorem pair_risk (A : Profile Bool) :
    (marks A).mean (fun s => (1-q)^clash s) = 1-q*((1-(A true).val)*(1-(A false).val)) := by
  unfold Mix.mean
  rw [← (Equiv.boolArrowEquivProd Bool).symm.sum_comp,Fintype.sum_prod_type]
  simp [marks,mass,clash,Equiv.boolArrowEquivProd]
  ring

theorem pressure_blank (hq : q ∈ Set.Ioo (0:ℝ) 1) (A : Priors n) :
    pressure q 0 A = -(∑ i, stayCost q (conflict A i)) := by
  unfold pressure Z
  simp_rw [best_blank,← prod_pow_eq_pow_sum]
  rw [factor A (fun _ s => (1-q)^clash s)]
  simp only [pair_risk]
  change log (∏ i, (1-q*conflict A i)) = _
  rw [log_prod (fun i _ => (strict_stay hq (conflict_mem A i)).ne')]
  simp [stayCost]

#print axioms charge_pressure
#print axioms mark_pressure
#print axioms pressure_blank

end Response.SATModel.Upper
