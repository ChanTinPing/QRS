module

public import Response.ER.Mode
public import Response.ER.Peel
public import Response.ER.Slope
@[expose] public section
open Finset Real Response.Regular
noncomputable section
namespace Response.ER.Profile
open Probe
variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq A] [DecidableEq I] [Nonempty A]

def addOne (x : A) (u : A → ℕ) (a : A) := u a + if x = a then 1 else 0

omit [Nonempty A] in
theorem poisson_add (x : A) (u : A → ℕ) (d : ℝ) :
    (∏ a, poissonMass d (addOne x u a)) * ((u x:ℝ)+1) =
      d * ∏ a, poissonMass d (u a) := by
  rw [← mul_prod_erase _ _ (mem_univ x),← mul_prod_erase univ (fun a => poissonMass d (u a))
    (mem_univ x)]
  have he : (∏ a ∈ univ.erase x, poissonMass d (addOne x u a)) =
      ∏ a ∈ univ.erase x, poissonMass d (u a) := by
    apply prod_congr rfl
    intro a ha
    simp [addOne,Ne.symm (mem_erase.mp ha).1]
  rw [he,show addOne x u x = u x+1 by simp [addOne],mul_right_comm,poisson_shift,mul_assoc]

theorem step_move (x y : A) (u : A → ℕ) :
    mass I (uniform A) (addOne x u) * ((u x:ℝ)+1) =
    mass I (uniform A) (addOne y u) * ((u y:ℝ)+1) := by
  have he := tilt (I := I) (uniform A) (h := addOne x u) (g := addOne y u) (x := x) (y := y)
    (by intro a; unfold addOne; omega)
  simp only [show addOne x u x = u x+1 by simp [addOne],
    show addOne y u y = u y+1 by simp [addOne],Nat.cast_add,Nat.cast_one,uniform] at he
  exact mul_right_cancel₀ (by positivity : (Fintype.card A:ℝ)⁻¹ ≠ 0) he

theorem concentrated (I : Type) [Fintype I] [DecidableEq I] (x : A) :
    mass I (uniform A) (fun a => if x = a then Fintype.card I else 0) =
      ((Fintype.card A:ℝ)⁻¹)^(Fintype.card I) := by
  let v : I → A := fun _ => x
  have he (w : I → A) : histogram w = (fun a => if x = a then Fintype.card I else 0) ↔ w = v := by
    constructor
    · intro h
      ext i
      by_contra hi
      have hp : 0 < histogram w (w i) := Fintype.card_pos_iff.mpr ⟨⟨i,rfl⟩⟩
      have hx : x ≠ w i := Ne.symm hi
      simp [h,hx] at hp
    rintro rfl
    funext a
    by_cases ha : x = a <;> simp [hist_sum,v,ha]
  simp only [mass,avg,he,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
  simp [iid,uniform]

theorem poisson_degree (I : Type) [Fintype I] [DecidableEq I]
    (d : ℝ) (h : A → ℕ) (hs : ∑ a, h a = Fintype.card I) :
    mass I (uniform A) h * poissonMass (Fintype.card A*d) (Fintype.card I) =
      ∏ a, poissonMass d (h a) := by
  obtain ⟨y⟩ := ‹Nonempty A›
  generalize hn : Fintype.card I - h y = n
  induction n using Nat.strong_induction_on generalizing h with
  | ind n ih =>
    by_cases hz : ∀ a, a ≠ y → h a = 0
    · have hy : h y = Fintype.card I := by rw [← hs,sum_eq_single y]; exact fun a _ ha => hz a ha; simp
      have he : h = (fun a => if y = a then Fintype.card I else 0) := by
        ext a; split
        · rename_i he; rw [← he,hy]
        · exact hz _ (Ne.symm (by assumption))
      have hh : ∏ a, (d^(h a) / (h a).factorial) = d^(h y) / (h y).factorial := by
        apply prod_eq_single y
        · intro a _ ha; simp [hz a ha]
        simp
      have hu : mass I (uniform A) h = ((Fintype.card A:ℝ)⁻¹)^Fintype.card I := by
        rw [he,concentrated]
      rw [hu]
      simp only [poissonMass,mul_div_assoc,prod_mul_distrib,prod_const,card_univ,hh,hy]
      rw [← exp_natCast_mul]
      have hp : (Fintype.card A:ℝ) ≠ 0 := by positivity
      rw [mul_pow,inv_pow,mul_neg]
      field_simp
    push Not at hz
    obtain ⟨x,hxy,hx⟩ := hz
    let u (a : A) := h a - if x = a then 1 else 0
    have he : h = addOne x u := by
      funext a; unfold addOne u; split <;> grind
    have hg : ∑ a, addOne y u a = Fintype.card I := by
      rw [← hs,he]
      simp [addOne,sum_add_distrib]
    have hl : Fintype.card I - addOne y u y < n := by
      have ha := single_le_sum (f := h) (s := univ.erase y) (fun _ _ => Nat.zero_le _)
        (mem_erase.mpr ⟨hxy,mem_univ x⟩)
      rw [← add_sum_erase _ _ (mem_univ y)] at hs
      simp only [addOne,u,hxy,ite_false,ite_true]
      omega
    have hih := ih _ hl _ hg rfl
    apply mul_right_cancel₀ (by positivity : (u x:ℝ)+1 ≠ 0)
    rw [he,mul_right_comm,step_move (I := I) x y,mul_right_comm,hih,poisson_add,poisson_add]
end Response.ER.Profile
