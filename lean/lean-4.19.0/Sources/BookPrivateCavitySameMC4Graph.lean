module

public import BookPrivateCavitySameMC4Walk
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def observedDegree (A : V → V → Bool) (v : V) : ℝ :=
  ∑ w, if A v w then 1 else 0

noncomputable def observedDensity (A : V → V → Bool) : ℝ :=
  (∑ v,observedDegree A v) / ((Fintype.card V : ℝ)*((Fintype.card V : ℝ)-1))

noncomputable def centeredAdjacency (A : V → V → Bool) (q : ℝ) (v w : V) : ℝ :=
  if v=w then 0 else (if A v w then 1 else 0)-q

omit [Fintype V] in
@[simp] theorem centeredAdjacency_diag (A : V → V → Bool) (q : ℝ) (v : V) :
    centeredAdjacency A q v v=0 := by simp [centeredAdjacency]

omit [Fintype V] in
theorem centeredAdjacency_symm (A : V → V → Bool) (hA : ∀ v w,A v w=A w v) (q : ℝ)
    (v w : V) : centeredAdjacency A q v w=centeredAdjacency A q w v := by
  simp only [centeredAdjacency,eq_comm (a:=v),hA v w]

theorem sum_centeredAdjacency_sq (A : V → V → Bool) (hA : ∀ v,A v v=false)
    (q : ℝ) (v : V) :
    (∑ w,(centeredAdjacency A q v w)^2) =
       ((Fintype.card V : ℝ)-1)*q^2 + (1-2*q)*observedDegree A v := by
  have h (w : V) : (centeredAdjacency A q v w)^2 =
      ((if v=w then 0 else 1)*q^2+(1-2*q)*(if A v w then 1 else 0)) := by
    by_cases hvw : v=w
    · subst w
      simp [hA,centeredAdjacency]
    · cases ha : A v w <;> simp [centeredAdjacency,hvw,ha]
      all_goals ring
  have hc : (∑ w : V, if v=w then (0:ℝ) else 1) = (Fintype.card V : ℝ)-1 := by
    have ht (w : V) : (if v=w then (0:ℝ) else 1)=1-(if v=w then 1 else 0) := by split <;> norm_num
    simp_rw [ht,Finset.sum_sub_distrib]
    simp
  simp_rw [h,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,hc,observedDegree]

theorem sum_centeredAdjacency_sq_at_density
    (A : V → V → Bool) (hA : ∀ v,A v v=false) (v : V) :
    let q := observedDensity A
    let D := ((Fintype.card V : ℝ)-1)*q
    ∑ w,(centeredAdjacency A q v w)^2 =
      D*(1-q)+(1-2*q)*(observedDegree A v-D) := by
  dsimp
  rw [sum_centeredAdjacency_sq A hA]
  ring

end JSP960.BookPrivateCavity.SameM
