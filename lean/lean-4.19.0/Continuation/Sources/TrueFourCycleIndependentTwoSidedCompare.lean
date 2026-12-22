module

-- Unverified source: the assembled two-sided finite independent C4 comparison.
public import TrueFourCycleIndependentTwoSidedCorrections
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Matrix JSP960.BookPrivateCavity.SameM
open scoped BigOperators Matrix
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem two_side_gram_is_square (B : Matrix I I ℝ) (hSym : ∀ u v,B u v=B v u)
    (i j : I) : twoSideGram B i j=(B^2) i j := by
  rw [pow_two,Matrix.mul_apply]
  unfold twoSideGram
  exact Finset.sum_congr rfl (fun k _=>congrArg (fun z=>B i k*z) (hSym j k))

theorem two_side_matrix_cube_entry (B : Matrix I I ℝ) {a c q U : ℝ}
    (hc₀ : 0≤c) (hq₀ : 0≤q)
    (ha : ∀ u,|(B^2) u u|≤a)
    (hc : ∀ u v,u≠v→|(B^2) u v|≤c)
    (hq : ∀ u v,|B u v|≤q) (hU : ∀ u,twoSideRowMass B u≤U)
    (u v : I) : |(B^3) u v|≤q*a+c*U := by
  rw [show B^3=B*(B^2) by noncomm_ring,Matrix.mul_apply]
  have hPt (k : I) : |B u k*(B^2) k v|≤c*|B u k|+(if k=v then q*a else 0) := by
    rw [abs_mul]
    by_cases h : k=v
    · subst k
      rw [ite_eq_left rfl]
      exact (mul_le_mul (hq u v) (ha v) (abs_nonneg _) hq₀).trans
        (le_add_of_nonneg_left (mul_nonneg hc₀ (abs_nonneg _)))
    · rw [ite_eq_right h,add_zero,mul_comm c]
      exact mul_le_mul_of_nonneg_left (hc k v h) (abs_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun k _=>hPt k)).trans ?_)
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,←Finset.mul_sum]
  have hr := mul_le_mul_of_nonneg_left (hU u) hc₀
  simpa only [twoSideRowMass,add_comm] using add_le_add_left hr (q*a)

theorem two_side_trace_triple_error (B E : Matrix I I ℝ) {a c q U : ℝ}
    (hc₀ : 0≤c) (hq₀ : 0≤q)
    (ha : ∀ u,|(B^2) u u|≤a)
    (hc : ∀ u v,u≠v→|(B^2) u v|≤c)
    (hq : ∀ u v,|B u v|≤q) (hU : ∀ u,twoSideRowMass B u≤U)
    (hE : ∀ u v,E u v=E v u) :
    |Matrix.trace (B^3*E)|≤(q*a+c*U)*twoSideTotalMass E := by
  rw [two_side_trace_mul_entries]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold twoSideTotalMass twoSideRowMass
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro v _
  rw [abs_mul,hE v u]
  exact mul_le_mul_of_nonneg_right (two_side_matrix_cube_entry B hc₀ hq₀ ha hc hq hU u v)
    (abs_nonneg _)

set_option maxHeartbeats 6500000 in
theorem two_side_signedC4_finite_compare (B E : Matrix I I ℝ) (s : I→I→Bool)
    (hB : ∀ u v,B u v=B v u) (hE : ∀ u v,E u v=E v u)
    (hB₀ : ∀ u,B u u=0) (hE₀ : ∀ u,E u u=0)
    (hSupp : ∀ u v,s u v=false→E u v=0)
    {q δ a c U R d₂ : ℝ}
    (hq₀ : 0≤q) (hδ₀ : 0≤δ) (ha₀ : 0≤a) (hc₀ : 0≤c)
    (hR₀ : 0≤R) (hd₂ : 0≤d₂)
    (hq : ∀ u v,|B u v|≤q) (hδ : ∀ u v,|E u v|≤δ)
    (ha : ∀ u,|(B^2) u u|≤a) (hc : ∀ u v,u≠v→|(B^2) u v|≤c)
    (hU : ∀ u,twoSideRowMass B u≤U) (hR : ∀ u,twoSideRowMass E u≤R)
    (hD₂ : ∀ u v,u≠v→(((Finset.univ : Finset I).filter
      (fun w=>s u w=true ∧ s v w=true)).card:ℝ)≤d₂) :
    let L := twoSideTotalMass E
    let G := (q*a+c*U)*L
    let K := (a*δ+c*R)*L
    let J := (d₂+1)*δ^2*R*L
    8*|signedC4 (B+E)-signedC4 B|≤4*G+6*K+4*Real.sqrt (K*J)+J+
      2*(2*a+(2*q+δ)*R)*(2*q+δ)*L+4*(q+δ)^3*L := by
  intro L G K J
  have hBT : Bᵀ=B := by ext u v; exact hB v u
  have hET : Eᵀ=E := by ext u v; exact hE v u
  have hg := two_side_trace_triple_error B E hc₀ hq₀ ha hc hq hU hE
  have hJ : twoSideFrobSq (E^2)≤J := by
    unfold twoSideFrobSq
    simp_rw [←two_side_gram_is_square E hE]
    exact two_side_error_quartic_bound E s hE hSupp hR₀ hδ₀ hd₂ hR hδ hD₂
  obtain ⟨hId,_⟩ := two_side_trace_Gram_identifications B E hBT hET
  have hk : twoSideFrobSq (B*E)≤K := by
    rw [hId,two_side_trace_mul_entries]
    have hReindex :
        (∑ u,∑ v,(B^2) u v*(E^2) v u) =
          ∑ u,∑ v,twoSideGram B u v*twoSideGram E u v := by
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      rw [←two_side_gram_is_square B hB,←two_side_gram_is_square E hE]
      apply congrArg (fun z=>twoSideGram B u v*z)
      unfold twoSideGram
      exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)
    rw [hReindex]
    refine (le_abs_self _).trans (two_side_mixed_gram_trace_bound B E hE hδ₀ ha₀ hc₀ hR hδ ?_ ?_)
    · intro u
      rw [two_side_gram_is_square B hB]
      exact ha u
    · intro u v hv
      rw [two_side_gram_is_square B hB]
      exact hc u v hv
  have hNN : 0≤K := (two_side_frobsq_nonneg (B*E)).trans hk
  have hSqrt : Real.sqrt (twoSideFrobSq (B*E)*twoSideFrobSq (E^2))≤Real.sqrt (K*J) :=
    Real.sqrt_le_sqrt (mul_le_mul hk hJ (two_side_frobsq_nonneg _) hNN)
  have hTrace := (two_side_trace_four_common_bound B E hBT hET).trans
    (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hg (by norm_num))
      (mul_le_mul_of_nonneg_left hk (by norm_num)))
      (mul_le_mul_of_nonneg_left hSqrt (by norm_num))) hJ)
  have hBdiag (u : I) : (∑ v,(B u v)^2)≤a := by
    have h : (∑ v,(B u v)^2)=(B^2) u u := by
      rw [←two_side_gram_is_square B hB]
      simp only [twoSideGram,sq]
    rw [h]
    exact (le_abs_self _).trans (ha u)
  have hRow := two_side_repeat_row_delta B E hq₀ hδ₀ ha₀ hR₀ hq hδ hBdiag hR
  have hEntry := two_side_fourth_entry_delta B E hq₀ hδ₀ hq hδ
  let Rdiff := (∑ u,(∑ v,((B+E) u v)^2)^2)-(∑ u,(∑ v,(B u v)^2)^2)
  let Ediff := (∑ u,∑ v,((B+E) u v)^4)-(∑ u,∑ v,(B u v)^4)
  let Tdiff := Matrix.trace ((B+E)^4)-Matrix.trace (B^4)
  have hZ : ∀ u,(B+E) u u=0 := by intro u; simp only [Matrix.add_apply,hB₀,hE₀,add_zero]
  have hS : ∀ u v,(B+E) u v=(B+E) v u := fun u v=>congrArg₂ HAdd.hAdd (hB u v) (hE u v)
  have hp : 8*(signedC4 (B+E)-signedC4 B)=Tdiff-2*Rdiff+Ediff := by
    rw [mul_sub,two_side_trace_signedC4_repeat_exact (B+E) hZ hS,two_side_trace_signedC4_repeat_exact B hB₀ hB]
    unfold Rdiff Ediff Tdiff
    ring
  have hp' := congrArg abs hp
  rw [abs_mul,abs_of_nonneg (show (0:ℝ)≤8 by norm_num)] at hp'
  rw [hp']
  calc
    _ ≤ |Tdiff-2*Rdiff|+|Ediff| := abs_add_le _ _
    _ ≤ (|Tdiff|+2*|Rdiff|)+|Ediff| := by
      apply add_le_add_left
      simpa only [abs_mul,abs_of_nonneg (show (0:ℝ)≤2 by norm_num)] using abs_sub Tdiff (2*Rdiff)
    _ ≤ _ := by
      have H := add_le_add (add_le_add hTrace
        (mul_le_mul_of_nonneg_left hRow (show (0 : ℝ) ≤ 2 by norm_num))) hEntry
      convert H using 1
      ring

#print axioms two_side_signedC4_finite_compare
end
end JSP960.TrueFourCycle
