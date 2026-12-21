module

public import ERChartMix
@[expose] public section

/-! Continuous tests on finitely many compact report coordinates
are determined by products of continuous one-coordinate tests. -/
noncomputable section
namespace Response.ERLower.Chart
open Filter MeasureTheory Finset Response.ER QRSColour
open scoped Classical Topology

variable {k : ℕ} (hk : 2 ≤ k)
    {I Y : Type} [Fintype I] [TopologicalSpace Y] [CompactSpace Y]
    (e : I → C(Y,T k))

def productTest (r : ℝ) (f : I → C(T k,ℝ)) : C(Y,ℝ) :=
  ⟨fun y => r * ∏ i, f i (e i y),continuous_const.mul
    (continuous_finsetProd _ fun i _ => (f i).continuous.comp (e i).continuous)⟩

def coordinate (i : I × Option (Fin k)) : C(Y,ℝ) :=
  (reportCoordinate (scaledPrior (1/k) (u k)) (col k).P i.2).comp (e i.1)

omit [CompactSpace Y] in
theorem monomial_test (j : (I × Option (Fin k)) →₀ ℕ) (r : ℝ) :
    ∃ f, MvPolynomial.aeval (coordinate e) (MvPolynomial.monomial j r) =
      productTest e r f := by
  let a := reportCoordinate (scaledPrior (1/k) (u k)) (col k).P
  let f (i : I) : C(T k,ℝ) := ∏ c ∈ j.support,
    if c.1 = i then (a c.2)^(j c) else 1
  refine ⟨f,?_⟩
  ext y
  rw [MvPolynomial.aeval_monomial]
  simp only [Finsupp.prod,_root_.mul_apply,_root_.prod_apply,
    _root_.pow_apply,productTest,ContinuousMap.coe_mk,f,coordinate,ContinuousMap.comp_apply]
  rw [prod_comm (s:=univ) (t:=j.support)]
  congr 1
  apply prod_congr rfl
  intro z _
  rw [prod_eq_single z.1]
  · simp [a]
  · intro i _ ne
    simp [ne.symm]
  · simp

variable (L R : C(Y,ℝ) → ℝ) (addL : ∀ f g, L (f+g) = L f + L g)
    (addR : ∀ f g, R (f+g) = R f + R g)
    (pure : ∀ r f, L (productTest e r f) = R (productTest e r f))

omit [CompactSpace Y] in
include addL addR pure in
theorem polynomial_test (p : MvPolynomial (I × Option (Fin k)) ℝ) :
    L (MvPolynomial.aeval (coordinate e) p) = R (MvPolynomial.aeval (coordinate e) p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add,addL,addR,hp,hq]
  | monomial j r =>
    obtain ⟨f,h⟩ := monomial_test e j r
    rw [h,pure]

include hk addL addR pure in
theorem product_ext (inj : ∀ x y, (∀ i, e i x = e i y) → x = y)
    (ml : Monotone L) (mr : Monotone R)
    (cl : ∀ c : ℝ, L (ContinuousMap.const _ c) = c) (f : C(Y,ℝ)) : L f = R f := by
  let A : Subalgebra ℝ C(Y,ℝ) := (MvPolynomial.aeval (coordinate e)).range
  have sep : A.SeparatesPoints := by
    intro x y ne
    obtain ⟨i,hi⟩ := not_forall.mp (mt (inj x y) ne)
    obtain ⟨c,hc⟩ := separates hk hi
    refine ⟨coordinate e (i,c),⟨coordinate e (i,c),
      ⟨MvPolynomial.X (i,c),by simp⟩,rfl⟩,hc⟩
  have cr (c : ℝ) : R (ContinuousMap.const _ c) = c := by
    have h := pure c (fun _ => 1)
    have eq : productTest e c (fun _ => 1) = ContinuousMap.const _ c := by
      ext; simp [productTest]
    rw [eq,cl] at h
    exact h.symm
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  refine le_antisymm (le_of_forall_pos_le_add fun ε he => ?_) (abs_nonneg _)
  obtain ⟨g,hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    A sep f (ε/2) (half_pos he)
  have eq : L g = R g := by
    obtain ⟨p,hp⟩ := g.property
    rw [← hp]
    exact polynomial_test e L R addL addR pure p
  have est (x) : |g.val x - f x| ≤ ε/2 := by
    simpa only [_root_.sub_apply,Real.norm_eq_abs] using
      ((g.val - f).norm_coe_le_norm x).trans hg.le
  have h₁ : g.val ≤ f + ContinuousMap.const _ (ε/2) :=
    fun x => by simpa [sub_le_iff_le_add',add_comm] using (abs_le.mp (est x)).2
  have h₂ : f ≤ g.val + ContinuousMap.const _ (ε/2) := by
    intro x
    change f x ≤ g.val x + ε/2
    linarith [(abs_le.mp (est x)).1]
  have a := ml h₁
  have b := ml h₂
  have c := mr h₁
  have d := mr h₂
  rw [addL,cl] at a b
  rw [addR,cr] at c d
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms product_ext
end Response.ERLower.Chart
