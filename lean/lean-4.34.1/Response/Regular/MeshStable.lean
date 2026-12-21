module

public import Response.Regular.MeshIntegrate
public import Response.Regular.PivotPenalty
@[expose] public section

open Real Finset Filter Topology Response.Regular.Pivot
open scoped Classical
noncomputable section
namespace Response.Regular.Mesh.Chart
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n r : ℕ}
    {f : X → Fin (n+1) → A × A} {H : A → A → ℝ} (B : Chart r f H)
    {p : X → ℝ} {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

def Stable (B : Chart r f H) (p : X → ℝ) :=
  ∀ y, y ≠ 0 → form f p H (B.tangent y) < 0

def sizeQ (B : Chart r f H) (p : X → ℝ) (y : Fin r → ℝ) :=
  quad p (B.tangent y) + ∑ i, y i ^ 2

theorem scalar_tangent (a : ℝ) (y : Fin r → ℝ) : B.tangent (a • y) = a • B.tangent y := by
  have e : Sum.elim (a • y) (0 : Option (Dir H) → ℝ) = a • Sum.elim y (0 : Option (Dir H) → ℝ) := by
    funext j
    cases j <;> simp
  rw [tangent,e,map_smul,tangent]

theorem scalar_quad (p : X → ℝ) (a : ℝ) (u : X → ℝ) : quad p (a • u) = a^2 * quad p u := by
  simp only [quad,Pi.smul_apply,smul_eq_mul,mul_pow,mul_sum,← mul_div_assoc]

theorem scalar_size (a : ℝ) (y : Fin r → ℝ) :
    B.sizeQ p (a • y) = a^2 * B.sizeQ p y := by
  rw [sizeQ,scalar_tangent,scalar_quad,sizeQ,mul_add,mul_sum]
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow]

theorem scalar_form (a : ℝ) (y : Fin r → ℝ) :
    form f p H (B.tangent (a • y)) = a^2 * form f p H (B.tangent y) := by
  rw [scalar_tangent]
  have e : project f (a • B.tangent y) = a • project f (B.tangent y) :=
    funext fun _ => project_mul _ _ _
  change -quad p (a • B.tangent y) + ((n+1:ℕ):ℝ)/2 * quad (Function.uncurry H) (project f (a • B.tangent y)) = a^2 * (-quad p (B.tangent y) + ((n+1:ℕ):ℝ)/2 * quad (Function.uncurry H) (project f (B.tangent y)))
  rw [e,scalar_quad,scalar_quad]
  ring

theorem compact (stable : B.Stable p) :
    ∃ c : ℝ, 0 < c ∧ ∀ y, form f p H (B.tangent y) ≤ -c*B.sizeQ p y := by
  let S := Metric.sphere (0 : Fin r → ℝ) 1
  let F := fun y => form f p H (B.tangent y)
  have f0 : F 0 = 0 := by simpa [F] using B.scalar_form (p:=p) 0 0
  have b0 : B.sizeQ p 0 = 0 := by simpa using B.scalar_size (p:=p) 0 0
  have c1 : Continuous F := by
    unfold F form project
    have := B.continuous_tangent
    fun_prop
  have c2 : Continuous (B.sizeQ p) := by
    unfold sizeQ quad
    have := B.continuous_tangent
    fun_prop
  have pick : ∃ c : ℝ, 0 < c ∧ ∀ y ∈ S, F y ≤ -c*B.sizeQ p y := by
    by_cases ne : S.Nonempty
    · obtain ⟨x,hx,min⟩ := (isCompact_sphere _ _).exists_isMaxOn ne c1.continuousOn
      obtain ⟨z,hz,max⟩ := (isCompact_sphere _ _).exists_isMaxOn ne c2.continuousOn
      have neg : F x < 0 := stable x (by intro h; simp [h] at hx)
      have t : 0 < |B.sizeQ p z| + 1 := by positivity
      refine ⟨-F x/(|B.sizeQ p z|+1),div_pos (neg_pos.mpr neg) t,?_⟩
      intro y hy
      refine (min hy).trans ?_
      rw [← neg_div,neg_neg,div_mul_eq_mul_div,le_div_iff₀ t]
      exact mul_le_mul_of_nonpos_left ((max hy).trans
        ((le_abs_self _).trans (lt_add_one _).le)) neg.le
    exact ⟨1,by norm_num,fun y hy => (ne ⟨y,hy⟩).elim⟩
  obtain ⟨c,hc,v⟩ := pick
  refine ⟨c,hc,fun y => ?_⟩
  by_cases e : y = 0
  · subst y; change F 0 ≤ _; rw [f0,b0,mul_zero]
  have a : 0 < ‖y‖ := norm_pos_iff.mpr e
  have m : ‖y‖⁻¹ • y ∈ S := by simp [S,norm_smul,a.ne']
  have u := v _ m
  unfold F at u
  rw [scalar_form,scalar_size,mul_left_comm (-c)] at u
  exact le_of_mul_le_mul_left u (by positivity)

end Response.Regular.Mesh.Chart
