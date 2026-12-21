module

public import TrueFourCycleSignedShiftBounds
@[expose] public section

/-! A triangle-free adjacency matrix supplies its own trace bound.
Bounding the signed entries by A+p produces two-edge wedges, not
a raw third-degree triangle term. -/
namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity.SameM
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem sum3_cyclic (f : V → V → V → ℝ) :
    (∑ a,∑ b,∑ c,f b c a) = ∑ a,∑ b,∑ c,f a b c := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]

omit [Fintype V] in
theorem absolute_centered_entry (A : V → V → Bool) {p : ℝ} (hp : 0 ≤ p)
    (a b : V) : |centeredAdjacency A p a b| ≤ edgeWeight A a b+p := by
  by_cases h : a=b
  · subst b
    rw [centeredAdjacency_diag,abs_zero]
    unfold edgeWeight
    split <;> linarith
  cases e : A a b <;> simp [centeredAdjacency,edgeWeight,h,e,abs_neg,abs_of_nonneg hp]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem triangle_free_signed_trace_budget
    (A : V → V → Bool) (h0 : ∀ a,A a a=false) (hSym : ∀ a b,A a b=A b a)
    (hTF : ∀ a b c, a≠b → b≠c → c≠a → ¬(A a b=true ∧ A b c=true ∧ A c a=true))
    (p Δ : ℝ) (hp : 0 ≤ p) (hΔ : 0 ≤ Δ) (hDeg : ∀ a,observedDegree A a≤Δ) :
    |signedTriTrace (centeredAdjacency A p)| ≤
      3*p*(Fintype.card V:ℝ)*(Δ+(Fintype.card V:ℝ)*p)^2 := by
  let E := edgeWeight A
  let B := centeredAdjacency A p
  let n : ℝ := Fintype.card V
  have hn : 0 ≤ n := by positivity
  have hE (a b : V) : 0 ≤ E a b := by
    unfold E edgeWeight
    split <;> norm_num
  have hpnt (a b c : V) : E a b*E b c*E c a=0 := by
    by_cases hab : a=b
    · subst b
      simp [E,edgeWeight,h0]
    by_cases hbc : b=c
    · subst c
      simp [E,edgeWeight,h0]
    by_cases hca : c=a
    · subst c
      simp [E,edgeWeight,h0]
    have ht := hTF a b c hab hbc hca
    cases ea : A a b <;> cases eb : A b c <;> cases ec : A c a <;>
      simp_all [E,edgeWeight]
  have hpAbs (a b c : V) :
      |B a b*B b c*B c a| ≤
        p*(E a b*E b c+E b c*E c a+E c a*E a b)+
          p^2*(E a b+E b c+E c a)+p^3 := by
    rw [abs_mul,abs_mul]
    have h := mul_le_mul (mul_le_mul (absolute_centered_entry A hp a b)
      (absolute_centered_entry A hp b c) (abs_nonneg _) (add_nonneg (hE _ _) hp))
      (absolute_centered_entry A hp c a) (abs_nonneg _)
      (mul_nonneg (add_nonneg (hE _ _) hp) (add_nonneg (hE _ _) hp))
    exact h.trans_eq (by linear_combination hpnt a b c)
  have hPair : (∑ a,∑ b,∑ c,E a b*E b c)≤ n*Δ^2 := by
    rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum,←Finset.sum_mul]
    have hSymE : ∀ a b,E a b=E b a := fun a b => by simp [E,edgeWeight,hSym a b]
    simp_rw [signed_column_sum E hSymE]
    change (∑ b,observedDegree A b*observedDegree A b) ≤ _
    have h (a : V) : 0 ≤ observedDegree A a :=
      Finset.sum_nonneg fun b _ => hE a b
    have ht (a : V) : observedDegree A a*observedDegree A a≤Δ^2 := by
      rw [pow_two]
      exact mul_le_mul (hDeg a) (hDeg a) (h a) hΔ
    simpa only [n,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      (Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset V)) => ht a)
  have hSingle : (∑ a,∑ b,∑ _c : V,E a b)≤ n^2*Δ := by
    simp_rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Finset.mul_sum]
    change n*(∑ a,observedDegree A a) ≤ n^2*Δ
    have hs : (∑ a,observedDegree A a) ≤ n*Δ := by
      simpa only [n,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
        (Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset V)) => hDeg a))
    exact (mul_le_mul_of_nonneg_left hs hn).trans_eq (by ring)
  have hPairC := sum3_cyclic (fun a b c : V => E a b*E b c)
  have hPairC' := sum3_cyclic (fun a b c : V => E b c*E c a)
  have hSingleC := sum3_cyclic (fun a b _c : V => E a b)
  have hSingleC' := sum3_cyclic (fun a b c : V => E b c)
  change |∑ a,∑ b,∑ c,B a b*B b c*B c a| ≤ _
  calc
    _ ≤ ∑ a,∑ b,∑ c,|B a b*B b c*B c a| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ =>
          Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ a,∑ b,∑ c,(p*(E a b*E b c+E b c*E c a+E c a*E a b)+
          p^2*(E a b+E b c+E c a)+p^3) :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => hpAbs a b c
    _ = 3*p*(∑ a,∑ b,∑ c,E a b*E b c)+3*p^2*(∑ a,∑ b,∑ _c : V,E a b)+n^3*p^3 := by
      simp_rw [mul_add,Finset.sum_add_distrib,←Finset.mul_sum]
      rw [hPairC',hPairC,hSingleC',hSingleC]
      simp_rw [←Finset.mul_sum]
      simp only [n,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      ring
    _ ≤ 3*p*(n*Δ^2)+3*p^2*(n^2*Δ)+n^3*p^3 := by
      gcongr
    _ ≤ _ := by
      nlinarith only [show 0 ≤ 3*p^2*n^2*Δ by positivity,
        show 0 ≤ 2*n^3*p^3 by positivity]

end
end JSP960.TrueFourCycle

