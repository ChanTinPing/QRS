module

public import TrueFourCycleEffectiveProxyForecastPathGram
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open JSP960.BookPrivateCavity.SameM
open scoped Classical BigOperators
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem effective_proxy_forecast_two_edges_sum
    (B : V → V → ℝ) (L W : ℝ) (hL : 0≤L) (_hW₀ : 0≤W)
    (hB : ∀ a b,B a b=B b a) (hW : ∀ a,(∑ b,|B a b|)≤W) :
    (∑ a,∑ b,∑ c,(L*|B a b| * |B b c|))≤L*(Fintype.card V:ℝ)*W^2 := by
  rw [sum_comm]
  calc
    _ = ∑ b,L*(∑ a,|B b a|)^2 := by
      refine sum_congr rfl fun b _ => ?_
      simp_rw [←mul_sum,hB _ b,←sum_mul,←mul_sum]
      ring
    _ ≤ ∑ _b : V,L*W^2 := by
      exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sum_nonneg fun a _ => abs_nonneg (B b a)) (hW b) 2) hL
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul]; ring

/-- Keep all three legitimate collision budgets. The discarded walks
are not treated as an independent product on four different labels. -/
theorem effective_proxy_forecast_distinct_path_le
    (B : V → V → ℝ) (L W : ℝ) (hL : 0≤L) (hW₀ : 0≤W)
    (hB : ∀ a b,B a b=B b a) (hZ : ∀ a,B a a=0)
    (hEntry : ∀ a b,|B a b|≤L) (hW : ∀ a,(∑ b,|B a b|)≤W) :
    |cycleFold (markPath B)| ≤
      W*(∑ a,(∑ b,B a b)^2)+3*L*(Fintype.card V:ℝ)*W^2 := by
  let f := markPath B
  let Z : V → V → V → V → ℝ := fun a b c d =>
    (if distinctCycle a b c d then f a b c d else 0)-f a b c d
  let H₁ : V → V → V → V → ℝ := fun a b c d => if a=c then |f a b c d| else 0
  let H₂ : V → V → V → V → ℝ := fun a b c d => if a=d then |f a b c d| else 0
  let H₃ : V → V → V → V → ℝ := fun a b c d => if b=d then |f a b c d| else 0
  have hh (a b c d : V) : |Z a b c d|≤H₁ a b c d+H₂ a b c d+H₃ a b c d := by
    by_cases h : distinctCycle a b c d
    · simp only [Z,h,ite_true,sub_self,abs_zero]
      unfold H₁ H₂ H₃
      split <;> split <;> split <;> positivity
    simp only [Z,h,ite_false,zero_sub,abs_neg]
    by_cases h₁ : a=c
    · simp only [H₁,ite_eq_left h₁]
      have h₂ : 0≤H₂ a b c d := by unfold H₂; split <;> positivity
      have h₃ : 0≤H₃ a b c d := by unfold H₃; split <;> positivity
      linarith only [h₂,h₃]
    by_cases h₂ : a=d
    · simp only [H₁,H₂,ite_eq_right h₁,ite_eq_left h₂,zero_add]
      have h₃ : 0≤H₃ a b c d := by unfold H₃; split <;> positivity
      linarith only [h₃]
    by_cases h₃ : b=d
    · simp [H₁,H₂,H₃,h₁,h₂,h₃]
    have hEdge : a=b ∨ b=c ∨ c=d := by
      apply Classical.byContradiction
      intro H
      push Not at H
      exact h ⟨H.1,h₁,h₂,H.2.1,h₃,H.2.2⟩
    rcases hEdge with e|e|e <;>
      simp [f,markPath,e,hZ,H₁,H₂,H₃,h₁,h₂,h₃]
  have hPrice := effective_proxy_forecast_two_edges_sum B L W hL hW₀ hB hW
  have hMid (a b c : V) : |f a b a c|≤L*|B b a| * |B a c| := by
    unfold f markPath
    simp only [abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hEntry a b) (abs_nonneg _)) (abs_nonneg _)
  have hLast (a b c d : V) : |f a b c d|≤L*|B a b| * |B b c| := by
    unfold f markPath
    simp only [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hEntry c d) (by positivity)).trans_eq (by ring)
  have h₁ : (∑ a,∑ b,∑ c,∑ d,H₁ a b c d)≤L*(Fintype.card V:ℝ)*W^2 := by
    calc
      _ = ∑ a,∑ b,∑ d,∑ c,H₁ a b c d := sum_congr rfl fun a _ =>
        sum_congr rfl fun b _ => sum_comm
      _ = ∑ a,∑ b,∑ d,|f a b a d| := by simp [H₁]
      _ = ∑ b,∑ a,∑ d,|f a b a d| := sum_comm
      _ ≤ _ := (sum_le_sum (fun b _=>sum_le_sum (fun a _=>sum_le_sum
        (fun d _=>hMid a b d)))).trans hPrice
  have h₂ : (∑ a,∑ b,∑ c,∑ d,H₂ a b c d)≤L*(Fintype.card V:ℝ)*W^2 := by
    simpa only [H₂,sum_ite_eq,mem_univ,ite_true] using
      ((sum_le_sum (fun a _=>sum_le_sum (fun b _=>sum_le_sum
        (fun c _=>hLast a b c a)))).trans hPrice)
  have h₃ : (∑ a,∑ b,∑ c,∑ d,H₃ a b c d)≤L*(Fintype.card V:ℝ)*W^2 := by
    simpa only [H₃,sum_ite_eq,mem_univ,ite_true] using
      ((sum_le_sum (fun a _=>sum_le_sum (fun b _=>sum_le_sum
        (fun c _=>hLast a b c b)))).trans hPrice)
  have hAbs : |∑ a,∑ b,∑ c,∑ d,Z a b c d|≤
      3*L*(Fintype.card V:ℝ)*W^2 := by
    have H :
        |∑ a,∑ b,∑ c,∑ d,Z a b c d|≤
          ∑ a,∑ b,∑ c,∑ d,(H₁ a b c d+H₂ a b c d+H₃ a b c d) := by
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun a _ => (abs_sum_le_sum_abs _ _).trans ?_
      refine sum_le_sum fun b _ => (abs_sum_le_sum_abs _ _).trans ?_
      refine sum_le_sum fun c _ => (abs_sum_le_sum_abs _ _).trans ?_
      exact sum_le_sum fun d _ => hh a b c d
    simp only [sum_add_distrib] at H
    linarith only [H,h₁,h₂,h₃]
  let U := ∑ a,∑ b,∑ c,∑ d,f a b c d
  have hZsum : (∑ a,∑ b,∑ c,∑ d,Z a b c d) = cycleFold f-U := by
    unfold Z U cycleFold
    simp only [sum_sub_distrib]
  rw [hZsum] at hAbs
  have hU : |U|≤W*(∑ a,(∑ b,B a b)^2) := by
    unfold U f
    rw [effective_proxy_forecast_unrestricted_path B hB]
    exact effective_proxy_forecast_quadratic_le B (fun a=>∑ b,B a b) W hB hW
  change |cycleFold f|≤_
  calc
    _ = |U+(cycleFold f-U)| := by rw [show U+(cycleFold f-U)=cycleFold f by ring]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hU hAbs)

end
end JSP960.TrueFourCycle
