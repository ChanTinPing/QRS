module

public import Response.ER.ProbeLaw
@[expose] public section
open Real Finset Set
noncomputable section
namespace Response.ER.Probe
variable {X C : Type} [Fintype X] (μ : Law X) (i : C)

theorem subtract (f g : X → ℝ) :
    avg μ (fun x => f x - g x) = avg μ f - avg μ g := by simp only [avg,mul_sub,sum_sub_distrib]

def charge (i : C) (b : X → ℝ) (n : ℕ) (F : Family X C) :=
  avg μ (fun x => b x * survives μ n (avoid i x F))

theorem charge_step (b : X → ℝ) (n : ℕ) (F : Family X C) :
    avg μ (fun x => avg μ (fun y => charge μ i b n (hit x y F))) =
      charge μ i b (n+1) F := by
  have he (x y z : X) : avoid i z (hit x y F) = hit x y (avoid i z F) := by
    ext σ; simp [avoid,hit,and_assoc,and_comm]
  simp only [charge,he,survives,avg,mul_sum]
  conv_rhs =>
    rw [sum_comm]
    arg 2
    ext x
    rw [sum_comm]
  simp only [mul_left_comm,mul_comm,mul_assoc]

theorem rejection (b : X → ℝ) (hb : ∀ x, b x = 0 ∨ b x = 1)
    (n : ℕ) (F : Family X C) :
    survives μ n F ≤ (1-(avg μ b)^2)^n +
      2*n*charge μ i b (n-1) F := by
  induction n generalizing F with
  | zero => simpa using (mem μ 0 F).2
  | succ n ih =>
    let R := (1-(avg μ b)^2)^n
    let A (x : X) := b x * survives μ n (avoid i x F)
    let D (x y : X) := 2*(n:ℝ)*charge μ i b (n-1) (hit x y F)
    have hn (x : X) : 0 ≤ b x := by rcases hb x with h|h <;> norm_num [h]
    have ha (x : X) : 0 ≤ A x := mul_nonneg (hn x) (mem μ _ _).1
    have hd (x y : X) : 0 ≤ D x y :=
      mul_nonneg (by positivity) (nonneg μ fun z => mul_nonneg (hn z) (mem μ _ _).1)
    have step (x y : X) : survives μ n (hit x y F) ≤
        ((1-b x*b y)*R + D x y) + A x + A y := by
      by_cases h : b x = 1 ∧ b y = 1
      · have hle := subadd μ n (F := hit x y F) (G := avoid i x F) (H := avoid i y F) (by
          rintro σ ⟨hσ,hs⟩
          rcases hs i with h₁|h₂
          · exact Or.inl ⟨hσ,h₁⟩
          · exact Or.inr ⟨hσ,h₂⟩)
        simp only [A,h.1,h.2,one_mul,sub_self,zero_mul,zero_add]
        linarith [hd x y]
      have hz : b x*b y = 0 := by
        rcases hb x with hx|hx <;> rcases hb y with hy|hy <;> grind
      rw [hz,sub_zero,one_mul]
      exact ((ih _).trans (le_add_of_nonneg_right (ha x))).trans (le_add_of_nonneg_right (ha y))
    have hv : avg μ (fun x => avg μ (fun y => D x y)) = 2*n*charge μ i b n F := by
      simp only [D,scale]
      cases n with
      | zero => simp
      | succ n => rw [Nat.add_sub_cancel,charge_step]
    have hr : avg μ (fun x => avg μ (fun y => (1-b x*b y)*R)) = R*(1-(avg μ b)^2) := by
      simp_rw [mul_comm (1-_) R]
      simp only [scale,subtract,avg_const]
      rw [show (fun x => b x * avg μ b) = (fun x => avg μ b * b x) by funext x; ring,scale,sq]
    rw [survives]
    apply le_trans (mono μ fun x => mono μ (step x))
    simp only [add,avg_const]
    rw [hr,hv,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
    change _ + charge μ i b n F + charge μ i b n F ≤ _
    unfold R
    exact le_of_eq (by ring)

def reject (i : C) (m : ℕ) (F : Family X C) (x : X) : ℝ :=
  if survives μ (m-1) (avoid i x F) < survives μ m F / (4*m) then 1 else 0

theorem reject_bit (m : ℕ) (F : Family X C) (x : X) :
    reject μ i m F x = 0 ∨ reject μ i m F x = 1 := by
  unfold reject; split <;> simp

theorem rejection_exp {m : ℕ} (hm : 0 < m) (F : Family X C) :
    survives μ m F / 2 ≤ exp (-(avg μ (reject μ i m F))^2 * m) := by
  let b := reject μ i m F
  have ht : 0 < (m:ℝ) := by exact_mod_cast hm
  have hc : charge μ i b (m-1) F ≤ survives μ m F / (4*m) := by
    unfold charge
    apply le_trans _ (avg_const μ _).le
    apply mono μ
    intro x
    unfold b reject
    split
    · rename_i h; simpa using h.le
    · rw [zero_mul]
      exact div_nonneg (mem μ _ _).1 (by positivity)
  have h := rejection μ i b (reject_bit μ i m F) m F
  have he : 2*m*charge μ i b (m-1) F ≤ survives μ m F/2 := by
    apply (mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ 2*m)).trans
    apply le_of_eq
    field_simp
    ring
  have hb : avg μ b ∈ Icc (0:ℝ) 1 :=
    ⟨nonneg μ (fun x => by rcases reject_bit μ i m F x with h|h <;> simp [b,h]),
     (mono μ (g := fun _ => 1) (fun x => by
       rcases reject_bit μ i m F x with h|h <;> simp [b,h])).trans_eq (avg_const μ _)⟩
  apply le_trans (b := (1-(avg μ b)^2)^m) (by linarith)
  rw [mul_comm _ (m:ℝ),Real.exp_natCast_mul]
  apply pow_le_pow_left₀ (by nlinarith [hb.1,hb.2])
  linarith [Real.add_one_le_exp (-(avg μ b)^2)]
end Response.ER.Probe
