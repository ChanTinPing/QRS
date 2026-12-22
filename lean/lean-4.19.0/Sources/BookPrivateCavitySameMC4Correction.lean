module

public import BookPrivateCavitySameMC4Graph
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem observedDegree_centered_zero (A : V → V → Bool) (hn : 2≤Fintype.card V) :
    ∑ v, (observedDegree A v-((Fintype.card V : ℝ)-1)*observedDensity A)=0 := by
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hN : (2:ℝ)≤Fintype.card V := by exact_mod_cast hn
  unfold observedDensity
  have hz : (Fintype.card V : ℝ)*((Fintype.card V : ℝ)-1) ≠ 0 :=
    ne_of_gt (mul_pos (by linarith) (by linarith))
  rw [←mul_assoc,mul_div_cancel₀ _ hz,sub_self]


theorem centered_sqRows_sum (A : V → V → Bool) (hA : ∀ v,A v v=false)
    (hn : 2≤Fintype.card V) :
    let q := observedDensity A
    let D := ((Fintype.card V : ℝ)-1)*q
    (∑ v,(∑ w,(centeredAdjacency A q v w)^2)^2) =
       (Fintype.card V : ℝ)*D^2*(1-q)^2
          +(1-2*q)^2*(∑ v,(observedDegree A v-D)^2) := by
  dsimp only
  simp_rw [sum_centeredAdjacency_sq_at_density A hA]
  generalize hq : observedDensity A = q
  have hz := observedDegree_centered_zero A hn
  rw [hq] at hz
  let D := ((Fintype.card V : ℝ)-1)*q
  change (∑ v,(D*(1-q)+(1-2*q)*(observedDegree A v-D))^2) =
    (Fintype.card V : ℝ)*D^2*(1-q)^2 +(1-2*q)^2*(∑ v,(observedDegree A v-D)^2)
  have hp (v : V) :
      (D*(1-q)+(1-2*q)*(observedDegree A v-D))^2 =
       D^2*(1-q)^2 + (2*D*(1-q)*(1-2*q))*(observedDegree A v-D)
         +(1-2*q)^2*(observedDegree A v-D)^2 := by ring
  simp_rw [hp,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Finset.mul_sum]
  change (∑ v, (observedDegree A v-D))=0 at hz
  rw [hz]
  ring

theorem centered_quartic_sum (A : V → V → Bool) (hA : ∀ v,A v v=false)
    (hn : 2≤Fintype.card V) :
    let q := observedDensity A
    (∑ v,∑ w,(centeredAdjacency A q v w)^4) =
    (Fintype.card V : ℝ)*((Fintype.card V : ℝ)-1) *
      (q*(1-q)^4+(1-q)*q^4) := by
  let q := observedDensity A
  change (∑ v,∑ w,(centeredAdjacency A q v w)^4) = _
  have h (v w : V) : (centeredAdjacency A q v w)^4 =
      (if v=w then 0 else 1)*q^4 + ((1-q)^4-q^4)*(if A v w then 1 else 0) := by
    by_cases hvw : v=w
    · subst w
      simp [hA,centeredAdjacency]
    · cases ha : A v w <;> simp [centeredAdjacency,hvw,ha]
      ring

  have hc (v : V) : (∑ w : V, if v=w then (0:ℝ) else 1) = (Fintype.card V : ℝ)-1 := by
    have ht (w : V) : (if v=w then (0:ℝ) else 1)=1-(if v=w then 1 else 0) := by split <;> norm_num
    simp_rw [ht,Finset.sum_sub_distrib]
    simp
  have hz : (∑ v, observedDegree A v)=(Fintype.card V : ℝ)*((Fintype.card V : ℝ)-1)*q := by
    have hz := observedDegree_centered_zero A hn
    rw [Finset.sum_sub_distrib,sub_eq_zero] at hz
    simpa [nsmul_eq_mul,q,mul_assoc] using hz
  simp_rw [h,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,hc]
  change (((∑ _ : V, ((Fintype.card V : ℝ)-1))*q^4) + ((1-q)^4-q^4)*(∑ v, observedDegree A v)) = _
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [hz]
  change _ = (Fintype.card V : ℝ)*((Fintype.card V : ℝ)-1) * (q*(1-q)^4+(1-q)*q^4)
  ring

theorem centered_walk4_graph_formula (A : V → V → Bool) (hA : ∀ v,A v v=false)
    (hS : ∀ v w,A v w=A w v) (hn : 2≤Fintype.card V) :
    let q := observedDensity A
    let D := ((Fintype.card V : ℝ)-1)*q
    walk4 (centeredAdjacency A q)=8*signedC4 (centeredAdjacency A q)
      +2*(Fintype.card V : ℝ)*D^2*(1-q)^2
      +2*(1-2*q)^2*(∑ v,(observedDegree A v-D)^2)
      -(Fintype.card V : ℝ)*((Fintype.card V : ℝ)-1)*(q*(1-q)^4+(1-q)*q^4) := by
  dsimp only
  rw [walk4_eq_signedC4 _ (centeredAdjacency_diag _ _) (centeredAdjacency_symm _ hS _),
    centered_sqRows_sum A hA hn,centered_quartic_sum A hA hn]
  ring

end JSP960.BookPrivateCavity.SameM
