module

public import Response.Regular.Letter
public import Response.Regular.Kernel
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C]

def headTable (p : ℝ) (d : ℕ) (a b : Option C) :=
  (∑ x : Fin d → Option C, if gives x a ∧
    1 ≤ (absent (hardSet C) (Fin.cons b x : Fin (d+1) → Option C)).card
      then wordMass (plantedLetter C p) (Fin.cons b x : Fin (d+1) → Option C) else 0) /
    tailMass (plantedLetter C p) (hardSet C) 1 (d+1)

theorem valid_step {d k : ℕ} {p : ℝ} (fp : (1-k*p)*Z p k d = Y p k d) :
    Z p k (d+1) = q p k * Z p k d := by
  cases k with
  | zero => simp [Z,hit]
  | succ k => rw [step,← fp,q,Nat.cast_succ]; ring

theorem head_formula {d : ℕ} {p : ℝ}
    (fp : (1-Fintype.card C*p)*Z p (Fintype.card C) d = Y p (Fintype.card C) d)
    (hz : 0 < Z p (Fintype.card C) d) (a b : Option C) :
    headTable p d a b = if allowed a b then
      plantedLetter C p a * plantedLetter C p b / q p (Fintype.card C) else 0 := by
  have den := iid_Z (plantedLetter C p) (letter_unit p) (hardSet C) (hard_equal p) (d+1)
  rw [hard_card,valid_step fp] at den
  unfold headTable
  rw [den]
  by_cases g : allowed a b
  · have point (x : Fin d → Option C) :
        (if gives x a ∧
          1 ≤ (absent (hardSet C) (Fin.cons b x : Fin (d+1) → Option C)).card
          then wordMass (plantedLetter C p) (Fin.cons b x : Fin (d+1) → Option C) else 0) =
        plantedLetter C p b * (if gives x a then wordMass (plantedLetter C p) x else 0) := by
      by_cases e : gives x a
      · simp only [e,(valid_head x a b e).mpr g,true_and,↓reduceIte,word_head]
      · simp [e]
    rw [Finset.sum_congr rfl (fun x _ => point x),← Finset.mul_sum,output_mass fp a,ite_eq_left g,
      show plantedLetter C p b * (Z p (Fintype.card C) d * plantedLetter C p a) =
        plantedLetter C p a*plantedLetter C p b*Z p (Fintype.card C) d by ring]
    exact mul_div_mul_right _ _ hz.ne'
  · rw [ite_eq_right g,Finset.sum_eq_zero,zero_div]
    intro x _
    exact ite_eq_right (fun e => g ((valid_head x a b e.1).mp e.2))

omit [Fintype C] [DecidableEq C] in
theorem allowed_symmetric (a b : Option C) : allowed a b ↔ allowed b a := by
  cases a <;> cases b <;> simp [allowed,ne_comm]

theorem head_reversal {d : ℕ} {p : ℝ}
    (fp : (1-Fintype.card C*p)*Z p (Fintype.card C) d = Y p (Fintype.card C) d)
    (hz : 0 < Z p (Fintype.card C) d) (a b : Option C) :
    headTable p d a b = headTable p d b a := by
  rw [head_formula fp hz,head_formula fp hz,mul_comm]
  simp only [allowed_symmetric a b]

def rowScale (p : ℝ) : Option C → ℝ
  | none => 1
  | some _ => 1-p

def portMass (p : ℝ) (a : Option C) :=
  plantedLetter C p a * rowScale p a / q p (Fintype.card C)

theorem letter_row (p : ℝ) (a : Option C) :
    (∑ b, if allowed a b then plantedLetter C p b else 0) = rowScale p a := by
  cases a with
  | none => simpa [allowed,rowScale] using letter_unit (C:=C) p
  | some c =>
    have e (b : Option C) : (if allowed (some c) b then plantedLetter C p b else 0) =
        plantedLetter C p b - if some c = b then plantedLetter C p b else 0 := by
      by_cases u : b = some c
      · simp [u,allowed]
      · simp [allowed,u,Ne.symm u]
    rw [Finset.sum_congr rfl (fun b _ => e b),Finset.sum_sub_distrib,letter_unit]
    simp [rowScale,plantedLetter]

theorem port_marginal {d : ℕ} {p : ℝ}
    (fp : (1-Fintype.card C*p)*Z p (Fintype.card C) d = Y p (Fintype.card C) d)
    (hz : 0 < Z p (Fintype.card C) d) (a : Option C) :
    (∑ b, headTable p d a b) = portMass p a := by
  unfold portMass
  rw [← letter_row p a,Finset.mul_sum,div_eq_mul_inv,Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by rw [head_formula fp hz]; split <;> simp [div_eq_mul_inv]

omit [DecidableEq C] in
theorem port_unit {p : ℝ} (hq : q p (Fintype.card C) ≠ 0) :
    (∑ a : Option C, portMass p a) = 1 := by
  rw [Fintype.sum_option]
  simp only [portMass,rowScale,plantedLetter,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp
  unfold q
  ring

theorem kernel_weight {p : ℝ} (hp : 1-p ≠ 0) (hq : q p (Fintype.card C) ≠ 0)
    (a b : Option C) :
    kernel (q p (Fintype.card C)) p a b * portMass p b =
    (if allowed a b then plantedLetter C p b else 0) / rowScale p a := by
  cases a with
  | none =>
    cases b <;> simp [portMass,kernel,rowScale,allowed] <;> field_simp
  | some i =>
    cases b with
    | none => simp [portMass,kernel,rowScale,allowed]; field_simp
    | some j =>
      by_cases e : i=j
      · simp [portMass,kernel,rowScale,allowed,e]
      · simp [portMass,kernel,rowScale,allowed,e,Ne.symm e]
        field_simp

theorem kernel_unit {p : ℝ} (hp : 1-p ≠ 0) (hq : q p (Fintype.card C) ≠ 0)
    (a : Option C) : (∑ b, kernel (q p (Fintype.card C)) p a b * portMass p b) = 1 := by
  have h : rowScale p a ≠ 0 := by cases a <;> simp [rowScale,hp]
  simp_rw [kernel_weight hp hq,div_eq_mul_inv]
  rw [← Finset.sum_mul,letter_row,mul_inv_cancel₀ h]

theorem port_factor {d : ℕ} {p : ℝ}
    (fp : (1-Fintype.card C*p)*Z p (Fintype.card C) d = Y p (Fintype.card C) d)
    (hz : 0 < Z p (Fintype.card C) d)
    (hp : 1-p ≠ 0) (hq : q p (Fintype.card C) ≠ 0) (a b : Option C) :
    headTable p d a b = portMass p a * (kernel (q p (Fintype.card C)) p a b * portMass p b) := by
  have h : rowScale p a ≠ 0 := by cases a <;> simp [rowScale,hp]
  rw [head_formula fp hz,kernel_weight hp hq]
  unfold portMass
  split
  · field_simp
  · simp

end Response.Regular
