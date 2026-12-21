module

public import ERHistoryEdgePrice
@[expose] public section

/-! Pairing two conditional scalar distributions adds their spreads. -/
noncomputable section
namespace Response.ERLower.WordKernel
open Filter MeasureTheory Finset Response.ER Response.ER.Probe Macro ReportFixed Information
open scoped Classical Topology

variable {l k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)

theorem compact_modulus {T : Type} [MetricSpace T] [CompactSpace T] {f : T → ℝ} (cf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v, |f u - f v| ≤ ε + C * dist u v := by
  let g := BoundedContinuousFunction.mkOfCompact (ContinuousMap.mk _ cf)
  have bd (u) : |f u| ≤ ‖g‖ := by simpa [Real.norm_eq_abs,g] using g.norm_coe_le_norm u
  obtain ⟨δ,p,small⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous cf) ε he
  refine ⟨2*‖g‖/δ,by positivity,fun u v => ?_⟩
  rcases lt_or_ge (dist u v) δ with lo|hi
  · have h := small lo
    rw [Real.dist_eq] at h
    exact h.le.trans (le_add_of_nonneg_right (by positivity))
  have a := mul_le_mul_of_nonneg_left hi (show 0 ≤ 2*‖g‖/δ by positivity)
  rw [div_mul_cancel₀ _ p.ne'] at a
  exact (abs_sub _ _).trans (by linarith only [he,a,bd u,bd v])

def gapPair (i : H.J × H.J) :=
  deviation (H.U i.1) + deviation (H.U i.2)

def midPair (i : H.J × H.J) :=
  (centre (H.U i.1),centre (H.U i.2))

theorem mean_gap : avg (barePair H) (gapPair H) = 2 * spread H := by
  rw [barePair,SATGraph.avg_joint]
  simp only [gapPair,Probe.add,avg_const,spread,two_mul]

theorem gap_bound (i : H.J × H.J) :
    (∫ z, dist z (midPair H i) ∂scalarPair H i) ≤ gapPair H i := by
  let f (z : Scalars) := |z.1.val - wild (H.U i.1)|
  let g (z : Scalars) := |z.2.val - wild (H.U i.2)|
  have int {h : Scalars → ℝ} (c : Continuous h) : Integrable h (scalarPair H i) :=
    c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have fi := int (h:=f) (by unfold f; fun_prop)
  have gi := int (h:=g) (by unfold g; fun_prop)
  have di := int (h:=fun z => dist z (midPair H i)) (by fun_prop)
  have eq (z : Scalars) : dist z (midPair H i) ≤ f z + g z := by
    change max (dist z.1 (centre (H.U i.1))) (dist z.2 (centre (H.U i.2))) ≤ _
    simp only [Subtype.dist_eq,Real.dist_eq,centre,f,g]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  refine (integral_mono di (fi.add gi) eq).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add fi gi,integral_prod f fi,integral_prod_symm g gi]
  simp [f,g,gapPair,deviation]

theorem pair_modulus {f : Scalars → ℝ} (cf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {l : ℕ} (H : History l) (i : H.J × H.J),
      |(∫ z, f z ∂scalarPair H i) - f (midPair H i)| ≤ ε + C * gapPair H i := by
  obtain ⟨C,nn,h⟩ := compact_modulus cf he
  refine ⟨C,nn,fun {l} H i => ?_⟩
  let μ := scalarPair H i
  let m := midPair H i
  have int {g : Scalars → ℝ} (c : Continuous g) : Integrable g μ :=
    c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have fd := int (g:=fun z => dist z m) (by fun_prop)
  have eq : (∫ z, f z ∂μ) - f m = ∫ z, f z - f m ∂μ := by
    rw [integral_sub (int cf) (integrable_const _)]; simp
  rw [eq]
  refine abs_integral_le_integral_abs.trans ?_
  have hi := (integrable_const (μ:=μ) ε).add (fd.const_mul C)
  refine (integral_mono ((int cf).sub (integrable_const (f m))).abs hi (fun z => h z m)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const ε) (fd.const_mul C),integral_const_mul]
  simpa only [integral_const,probReal_univ,one_smul] using
    add_le_add_right (mul_le_mul_of_nonneg_left (gap_bound H i) nn) ε

#print axioms pair_modulus
end Response.ERLower.WordKernel
