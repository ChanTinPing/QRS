module

public import Response.Regular.LawSubsequence
public import Response.Regular.StarProfile
public import Response.Regular.GoodWord
@[expose] public section

open Real Finset Filter Topology Response.ER Response.ER.Profile
noncomputable section
namespace Response.Regular.Low

variable {X A B : Type} [Fintype X] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {d : ℕ}

theorem induced_ports (f : X → Fin (d+1) → A × A) (l : Probe.Law X) :
    PortLaw l.w f (fun a b => (inducedLaw f l).w (a,b)) := by
  intro g
  let G := Function.uncurry g
  have t (x : X) :
      ∑ i, g (f x i).1 (f x i).2 = ∑ a, (letterCounts f x a:ℝ) * G a := by
    simp only [letterCounts,hist_sum,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      sum_mul,ite_mul,one_mul,zero_mul]
    rw [sum_comm (f:=fun a i => if f x i = a then G a else 0)]
    simp [G,Function.uncurry]
  have z : ((d+1:ℕ):ℝ) ≠ 0 := by positivity
  conv_lhs => simp only [t,mul_sum]
  rw [sum_comm]
  change _ = _ * (∑ a, ∑ b, (inducedLaw f l).w (a,b) * G (a,b))
  rw [← Fintype.sum_prod_type (fun a => (inducedLaw f l).w a * G a),mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [inducedLaw,Fintype.card_fin,← mul_assoc,mul_div_cancel₀ _ z,sum_mul]

variable {l : ℕ → Probe.Law X} {q : Probe.Law X}

theorem induced_limit (h : ∀ a, Tendsto (fun n => (l n).w a) atTop (𝓝 (q.w a)))
    (f : X → Fin (d+1) → A) (a : A) :
    Tendsto (fun n => (inducedLaw f (l n)).w a) atTop (𝓝 ((inducedLaw f q).w a)) :=
  (tendsto_finsetSum univ (fun i _ => (h i).mul_const (letterCounts f i a:ℝ))).div_const _

omit [Fintype B] in
theorem fiber_limit (h : ∀ a, Tendsto (fun n => (l n).w a) atTop (𝓝 (q.w a)))
    (f : X → B) (a : B) :
    Tendsto (fun n => fiber f (l n).w a) atTop (𝓝 (fiber f q.w a)) := by
  refine tendsto_finsetSum univ fun i _ => ?_
  by_cases e : f i = a
  · simpa only [e,↓reduceIte] using h i
  · simp only [e,↓reduceIte]
    exact tendsto_const_nhds

theorem entropy_limit (h : ∀ a, Tendsto (fun n => (l n).w a) atTop (𝓝 (q.w a))) :
    Tendsto (fun n => entropy (l n)) atTop (𝓝 (entropy q)) := by
  exact (tendsto_finsetSum univ fun a _ => (continuous_mul_log.tendsto _).comp (h a)).neg

end Response.Regular.Low
