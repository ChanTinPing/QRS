module

public import BookPrivateCavitySameMStaticTrueDegreeGateParameterDepthBound
public import BookPrivateCavityLinearDepth
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Set MeasureTheory intervalIntegral Filter JSP960.BookPrivateCavity
open scoped Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem degree_gate_parameter_iterative_factorial (X : ℕ→ℝ→ℝ→V)
    (F : ℝ→V→V) (B D : ℝ) (hB : 0≤B) (_hD : 0≤D)
    (h0 : ∀ a∈Icc (0:ℝ) 1,∀ t∈Icc (0:ℝ) 1,‖X 1 a t-X 0 a t‖≤D)
    (hC : ∀ n a, Continuous (fun t=>F a (X n a t)))
    (hL : ∀ n a,∀ t∈Icc (0:ℝ) 1,‖F a (X (n+1) a t)-F a (X n a t)‖≤B*‖X (n+1) a t-X n a t‖)
    (hStep : ∀ n a,∀ t∈Icc (0:ℝ) 1,X (n+1) a t=∫ u in (0:ℝ)..t,F a (X n a u)) :
    ∀ n a,a∈Icc (0:ℝ) 1→∀ t∈Icc (0:ℝ) 1,
      ‖X (n+1) a t-X n a t‖≤D*B^n*t^n/(n.factorial:ℝ) := by
  intro n
  induction n with
  | zero => intro a ha t ht; simpa using h0 a ha t ht
  | succ n ih =>
    intro a ha t ht
    let f := fun u=>F a (X (n+1) a u)-F a (X n a u)
    let g := fun u : ℝ=>(D*B^(n+1)/(n.factorial:ℝ))*u^n
    have hf : Continuous f := (hC (n+1) a).sub (hC n a)
    have hg : Continuous g := by unfold g; fun_prop
    rw [hStep (n+1) a t ht,hStep n a t ht,
      ←intervalIntegral.integral_sub ((hC (n+1) a).intervalIntegrable _ _) ((hC n a).intervalIntegrable _ _)]
    change ‖∫ u in (0:ℝ)..t, f u‖≤_
    apply (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
    refine (integral_mono_on ht.1 (hf.norm.intervalIntegrable _ _) (hg.intervalIntegrable _ _) ?_).trans_eq ?_
    · intro u hu
      have hu' : u∈Icc (0:ℝ) 1 := ⟨hu.1,hu.2.trans ht.2⟩
      refine ((hL n a u hu').trans (mul_le_mul_of_nonneg_left (ih a ha u hu') hB)).trans_eq ?_
      dsimp [g]
      rw [pow_succ]
      ring
    · unfold g
      rw [intervalIntegral.integral_const_mul,integral_nat_monomial,Nat.factorial_succ n,Nat.cast_mul]
      push_cast
      have hn : (n:ℝ)+1≠0 := by positivity
      have hf : (n.factorial:ℝ)≠0 := by exact_mod_cast (Nat.factorial_pos n).ne'
      field_simp [hn,hf]
      simp [mul_comm]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
