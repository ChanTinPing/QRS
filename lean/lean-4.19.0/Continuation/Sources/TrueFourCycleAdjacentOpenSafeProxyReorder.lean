module

-- Source only. Exact adjacent open five-term ledger, with one safe proxy.
public import TrueFourCycleAdjacentOpenCompareLedger
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section
local instance (n : ℕ) : Fintype (AdjacentWedgeKey n) := by
  unfold AdjacentWedgeKey
  exact Fintype.ofFinite _

/-- A passive product of a capped live field is uniformly bounded without
a terminal codegree estimate. The degree/codegree are measured only on the
accepted prefix, and the forecast floor is not included in the live term. -/
theorem adjacent_open_safe_passive_gram_absolute {I : Type*} [Fintype I]
    (H : I→Finset I) (B : I→I→ℝ) (c l : ℝ)
    (hc : 0≤c) (hl : 0≤l)
    (hB : ∀ i j,|B i j|≤c+(if j∈H i then l else 0))
    (hS : ∀ i j,i∈H j ↔ j∈H i) (a b : I) :
    (∑ d,|B a d*B d b|) ≤
      (Fintype.card I:ℝ)*c^2+c*l*((H a).card+(H b).card)+(l^2:ℝ)*(H a∩H b).card := by
  classical
  have hs (d : I) : (if b∈H d then l else 0)=(if d∈H b then l else 0) :=
    if_congr (hS b d) rfl rfl
  let A (d : I) := if d∈H a then l else 0
  let C (d : I) := if d∈H b then l else 0
  have hT (d : I) : |B a d*B d b|≤(c+A d)*(c+C d) := by
    rw [abs_mul]
    refine mul_le_mul (hB a d) ?_ (abs_nonneg _) ?_
    · simpa only [hs d,C] using hB d b
    · change 0≤c+(if d∈H a then l else 0)
      exact add_nonneg hc (ite_nonneg hl le_rfl)
  have hEq (d : I) :
      (c+A d)*(c+C d) = c^2+c*A d+c*C d+l^2*(if d∈H a∩H b then 1 else 0) := by
    by_cases ha : d∈H a <;> by_cases hb : d∈H b <;>
      simp only [A,C,Finset.mem_inter,ha,hb,and_self,and_true,and_false,false_and,if_true,if_false] <;> ring
  have hSum (S : Finset I) (z : ℝ) : (∑ d : I,if d∈S then z else 0)=(S.card:ℝ)*z := by
    rw [←Finset.sum_filter]
    simp
  refine (Finset.sum_le_sum (fun d _=>hT d)).trans_eq ?_
  simp_rw [hEq,Finset.sum_add_distrib,←Finset.mul_sum]
  simp only [A,C,hSum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

/-- Keep the absent-diagonal and distinct fourth-label mask unchanged.
Move raw→safe on the literal trimmed kernel; move trimmed→full with
the safe passive factors; only then compare safe→private on the already
grouped signed full kernel. -/
theorem adjacent_open_safe_proxy_five_charge {n : ℕ}
    (G : Graph) (J K K' : AdjacentWedgeKey n→ℝ) (L X B : Fin n→Fin n→ℝ)
    (C₁ C₂ P₁ P₂ R : ℝ)
    (hL : ∀ w : AdjacentWedgeKey n,(∑ d,|L w.c d*L d w.a|)≤C₁)
    (hX : ∀ w : AdjacentWedgeKey n,(∑ d,|X w.c d*X d w.a|)≤C₂)
    (hP₁ : (∑ w : AdjacentWedgeKey n,∑ d∈openWedgeFourthLabels w.v w.a w.c,
      if nativeAdjacentOpenMask G w d then |K w*(L w.c d*L d w.a-X w.c d*X d w.a)| else 0)≤P₁)
    (hP₂ : (∑ w : AdjacentWedgeKey n,∑ d∈openWedgeFourthLabels w.v w.a w.c,
      if nativeAdjacentOpenMask G w d then |K' w*(X w.c d*X d w.a-B w.c d*B d w.a)| else 0)≤P₂)
    (hEnd : |nativeAdjacentSignedContraction G K' B|≤R) :
    |nativeAdjacentSignedContraction G J L|≤
      C₁*(∑ w,|J w-K w|)+P₁+C₂*(∑ w,|K w-K' w|)+P₂+R := by
  let F := nativeAdjacentSignedContraction (n:=n) G
  have ha : |F J L-F K L|≤C₁*(∑ w,|J w-K w|) :=
    native_open_covariance_swap_absolute G J K L C₁ hL
  have hb : |F K L-F K X|≤P₁ := (native_open_passive_swap_absolute G K L X).trans hP₁
  have hc : |F K X-F K' X|≤C₂*(∑ w,|K w-K' w|) :=
    native_open_covariance_swap_absolute G K K' X C₂ hX
  have hd : |F K' X-F K' B|≤P₂ := (native_open_passive_swap_absolute G K' X B).trans hP₂
  have he : |F K' B|≤R := hEnd
  change |F J L|≤_
  have h₁ := abs_sub_le (F J L) (F K L) 0
  have h₂ := abs_sub_le (F K L) (F K X) 0
  have h₃ := abs_sub_le (F K X) (F K' X) 0
  have h₄ := abs_sub_le (F K' X) (F K' B) 0
  simp only [sub_zero] at h₁ h₂ h₃ h₄
  linarith only [ha,hb,hc,hd,he,h₁,h₂,h₃,h₄]

#print axioms adjacent_open_safe_passive_gram_absolute
#print axioms adjacent_open_safe_proxy_five_charge
end
end JSP960.TrueFourCycle
