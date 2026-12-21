module

public import ERReverseRatio
@[expose] public section

/-! A forward test on the unmarked children and their incoming
letters. The reverse weight cancels before any maximum is taken. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe Macro ReportFixed
open scoped Classical

variable {l k n : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)
    (Γ : Channel (Letters hd hk H))

abbrev Forward (J : Type) (k l : ℕ) :=
  (j : Z l) → (Fin j.val → J) → Word k j.val → ℝ

def slice (F : Forward H.J k l) (x : Half H.J k) (j : Z l)
    (h : Fin j.val → H.J) (u : Inputs j.val) :=
  if H.build j h = x.1 then cavityTest hk u x.2 (F j h) else 0

def forwardBill (F : Forward H.J k l) (x : Half H.J k) :=
  avg (tag hd l) (fun j => raw H.ν H.U (slice hk H F x j))

theorem slice_cont (F : Forward H.J k l) (x : Half H.J k) (j : Z l) (h : Fin j.val → H.J) :
    Continuous (slice hk H F x j h) := by
  unfold slice
  split
  · exact cavityTest_cont _ _ _
  exact continuous_const

theorem cavityTest_nn (u : Inputs n) (x : Option (Fin k)) {f : Word k n → ℝ} (nn : ∀ w, 0 ≤ f w) :
    0 ≤ cavityTest hk u x f :=
  sum_nonneg fun w _ => mul_nonneg (cavity_nn hk _ _ _) (nn w)

theorem forwardBill_nn {F : Forward H.J k l} (nn : ∀ j h w, 0 ≤ F j h w) (x : Half H.J k) :
    0 ≤ forwardBill hd hk H F x := by
  refine Probe.nonneg _ fun j => raw_nonneg _ _ fun h u => ?_
  unfold slice
  split
  · exact cavityTest_nn hk u x.2 (nn _ _)
  exact le_rfl

theorem incident_cap (a : Tag H.J k) (ha : compatible a.1.2 a.2.2 = 1)
    (W : Price H.J k l) (F : Forward H.J k l) (nn : ∀ j h w, 0 ≤ F j h w)
    (cmp : ∀ t h w, readLetter a.1.2 (physicalMissing w) ≠ 0 →
      W t (replaceParent (H.build t.1) t.2 a.2 h w) ≤ F t.1 h w) :
    incident hd hk H a W ≤ 2 * halfMass hk H a.2 * forwardBill hd hk H F a.1 := by
  rw [incident,forwardBill,← sockets_const hd,← Probe.scale]
  refine Probe.mono _ fun t => ?_
  rw [branch_read,← raw_scale]
  refine raw_mono _ _ (branch_cont _ _ _ _ _ _ _)
    (fun h => continuous_const.mul (slice_cont hk H F a.1 t.1 h)) fun h u => ?_
  simp only [branch,slice,ha,one_mul]
  split
  · have le : cavityTest hk u a.1.2
        (fun w => W t (replaceParent (H.build t.1) t.2 a.2 h w)) ≤
        cavityTest hk u a.1.2 (F t.1 h) := by
      refine sum_le_sum fun w _ => ?_
      by_cases hw : readLetter a.1.2 (physicalMissing w) = 0
      · simp [cavityMass,hw]
      exact mul_le_mul_of_nonneg_left (cmp t h w hw) (cavity_nn hk _ _ _)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left le
      (rate_nonneg hk _ _ _)) (H.ν.nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (rate_bounds hk (H.U a.2.1) a.2.2 (message hk u)).2
        (H.ν.nonneg _)).trans_eq (by unfold halfMass; ring)) (cavityTest_nn hk _ _ (nn _ _))
  simp

#print axioms incident_cap
end Response.ERLower.WordKernel
