module

public import TrueFourCycleNativeInitialFixedChart
public import TrueFourCycleNativeInitialLabelCount
public import TrueFourCycleNativeDoubleFactorial
@[expose] public section

/-! The unpriced portfolio loses at most the named pivot/seam
and one private pivot. The polynomial label cost pays one extra
H-edge and one shared clock factorial. This is an algebraic
normalization, separate from the all-schedules coverage lemma. -/
namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival
open scoped BigOperators
noncomputable section

theorem paid_route_chart_loss_card {J K : Type*} [Fintype J] [Fintype K]
    [DecidableEq J] [DecidableEq K] {m : ℕ}
    (S : Finset J) (T : Finset K) (order : Fin m≃J⊕K) :
    (Finset.univ \ paidRouteChartTimes S T order).card=
      (Finset.univ \ S).card+(Finset.univ \ T).card := by
  classical
  let side : J⊕K→Bool := fun z=>match z with
    | .inl j => decide (j∉S)
    | .inr k => decide (k∉T)
  let A : Finset (Fin m) := Finset.univ \ paidRouteChartTimes S T order
  let B := (Finset.univ \ S).disjSum (Finset.univ \ T)
  have hMap : A.map order.toEmbedding=B := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hz
      have h : ¬(match order i with | .inl j=>j∈S | .inr k=>k∈T) := by
        simpa [A,paidRouteChartTimes] using! hi
      cases hi' : order i with
      | inl j => simpa [B,hi'] using h
      | inr k => simpa [B,hi'] using h
    · intro hz
      refine Finset.mem_map.mpr ⟨order.symm z,?_,order.apply_symm_apply z⟩
      have hNE : (match z with | .inl j=>j∉S | .inr k=>k∉T) := by
        cases z <;> simpa [B] using hz
      cases z <;> simpa [A,paidRouteChartTimes] using hNE
  rw [←Finset.card_map (f:=order.toEmbedding),hMap,Finset.card_disjSum]

theorem initial_external_price_series
    {N p D α C R : ℝ} (hN : 0≤N) (hp : 0≤p) (hD : 0≤D) (hα : 0≤α)
    (hC : 0≤C) (hR : 1≤R) (E M K : ℕ) :
    (∑ b∈Finset.range M,∑ k∈Finset.range K,
      C*(R+(b:ℝ)+(k:ℝ))^E * N^b * p^(5+2*b) * D^k *
        α^(b+k+1)/(((b+k+1).factorial):ℝ))≤
      C*p^5*α*(R^E*(E.factorial:ℝ)*Real.exp 1)^2 *
        Real.exp (Real.exp 1*(N*p^2*α+D*α)) := by
  have hR₀ : 0≤R := by linarith
  let f (b k : ℕ) := (R+(b:ℝ)+(k:ℝ))^E*(N*p^2*α)^b*(D*α)^k/((b+k).factorial:ℝ)
  have hTerms (b k : ℕ) :
      C*(R+(b:ℝ)+(k:ℝ))^E*N^b*p^(5+2*b)*D^k*
        α^(b+k+1)/((b+k+1).factorial:ℝ)≤C*p^5*α*f b k := by
    have hF : ((b+k).factorial:ℝ)≤((b+k+1).factorial:ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ (b+k))
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hF).trans_eq ?_
    unfold f
    rw [pow_add p 5,pow_mul p 2,pow_succ α,pow_add α,mul_pow,mul_pow,mul_pow]
    ring
  calc
    _ ≤ ∑ b∈Finset.range M,∑ k∈Finset.range K,C*p^5*α*f b k :=
      Finset.sum_le_sum (fun b _=>Finset.sum_le_sum (fun k _=>hTerms b k))
    _ = C*p^5*α*(∑ b∈Finset.range M,∑ k∈Finset.range K,f b k) := by simp only [Finset.mul_sum]
    _ ≤ _ := by
      rw [mul_assoc (C*p^5*α)]
      exact mul_le_mul_of_nonneg_left
        (split_physical_abstract_factorial_sum hR (by positivity) (by positivity) E M K) (by positivity)

end
end JSP960.TrueFourCycle

