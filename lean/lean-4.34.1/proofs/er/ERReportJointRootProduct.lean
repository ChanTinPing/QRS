module

public import ERReportJointObserved
@[expose] public section

/-! D2 must move the test of the named root multiplied by a function
of the entire empirical posterior, not merely the whole-channel law.
This is a direct common-joint comparison from the two genuine Bayes laws. -/
open scoped Classical BigOperators Topology
open Finset Real Filter MeasureTheory Response.ER Response.ER.Probe Response.SATGraph
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A : Type} [Fintype A]
local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩

private theorem testBound (j : A →₀ ℕ) (x : A → ℝ) : |clippedMonomial j x| ≤ testSize j := by
  have h := (unitMonomial j).bounded x
  change |clippedMonomial j x / testSize j| ≤ 1 at h
  rw [abs_div,abs_of_pos (testSize_pos j),div_le_iff₀ (testSize_pos j),one_mul] at h
  exact h

private theorem avg_diff_price {O : Type} [Fintype O] (m n : Probe.Law O)
    (f : O → ℝ) {R : ℝ} (hR : ∀ o, |f o| ≤ R) :
    |avg m f - avg n f| ≤ R * ∑ o, |m.w o - n.w o| := by
  unfold avg
  rw [← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro o _
  rw [← sub_mul,abs_mul,mul_comm R]
  exact mul_le_mul_of_nonneg_left (hR o) (abs_nonneg _)

theorem jointly_actually_rooted_multiplier
    {O W S : ℕ → Type} [∀ t, Fintype (O t)] [∀ t, Fintype (W t)] [∀ t, Fintype (S t)]
    (J K : ∀ t, Probe.Law (O t × W t))
    (u : ∀ t, O t → Probe.Law (S t)) (word : ∀ t, O t → S t → W t → A)
    (root : ∀ t, O t → S t) (j : A →₀ ℕ)
    (h : Tendsto (fun t => posteriorL1 (J t) (K t)) atTop (𝓝 0))
    (g : C(Channel A, ℝ)) {R : ℝ} (hR : 0 ≤ R) (hg : ∀ Γ, |g Γ| ≤ R) :
    Tendsto (fun t =>
      |avg (observeJoint (J t)) (fun o =>
        clippedMonomial j (push (hiddenAfter (J t) o) (word t o (root t o))).w *
          g (jointChannel (u t) (hiddenAfter (J t)) (word t) o)) -
       avg (observeJoint (K t)) (fun o =>
        clippedMonomial j (push (hiddenAfter (K t) o) (word t o (root t o))).w *
          g (jointChannel (u t) (hiddenAfter (K t)) (word t) o))|) atTop (𝓝 0) := by
  let m (t : ℕ) := observeJoint (J t)
  let n (t : ℕ) := observeJoint (K t)
  let p (t : ℕ) := hiddenAfter (J t)
  let q (t : ℕ) := hiddenAfter (K t)
  let P (t : ℕ) (o : O t) := jointChannel (u t) (p t) (word t) o
  let Q (t : ℕ) (o : O t) := jointChannel (u t) (q t) (word t) o
  let X (t : ℕ) (o : O t) := clippedMonomial j (push (p t o) (word t o (root t o))).w
  let Y (t : ℕ) (o : O t) := clippedMonomial j (push (q t o) (word t o (root t o))).w
  let d (t : ℕ) := jointL1 (m t) (n t) (p t) (q t)
  have d0 : Tendsto d atTop (𝓝 0) := by
    convert h using 1
    exact funext (fun t => actualJointL1 (J t) (K t))
  have rootBound (t : ℕ) : avg (m t) (fun o => |X t o - Y t o|) ≤
      (2*testSize j)*d t := by
    have e := moment_under_jointL1 (m t) (n t) (p t) (q t)
      (fun o => atom (root t o)) (word t) j
    simpa only [momentRead,jointChannel,atoms_read,avg_atom] using e
  have rz : Tendsto (fun t => avg (m t) (fun o => |X t o-Y t o|)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => Probe.nonneg _ fun _ => abs_nonneg _) rootBound
      (by simpa only [mul_zero] using d0.const_mul (2*testSize j))
  let U (t : ℕ) : ProbabilityMeasure (Channel A × Channel A) :=
    ⟨atoms (m t) (fun o => (P t o,Q t o)), atoms_probability _ _⟩
  have moments (i : A →₀ ℕ) :
      Tendsto (fun t => ∫ x, |momentRead i x.1-momentRead i x.2| ∂(U t).val) atTop (𝓝 0) := by
    simp only [U,atoms_read]
    exact squeeze_zero (fun _ => Probe.nonneg _ fun _ => abs_nonneg _)
      (fun t => moment_under_jointL1 (m t) (n t) (p t) (q t) (u t) (word t) i)
      (by simpa only [mul_zero] using d0.const_mul (2*testSize i))
  have gc := continuous_multiplier_drift U moments g
  simp only [U,atoms_read] at gc
  have xb (t : ℕ) (o : O t) : |X t o| ≤ testSize j := testBound _ _
  have yb (t : ℕ) (o : O t) : |Y t o| ≤ testSize j := testBound _ _
  have point (t : ℕ) (o : O t) :
      |X t o*g (P t o)-Y t o*g (Q t o)| ≤
        R*|X t o-Y t o| + testSize j*|g (P t o)-g (Q t o)| := by
    refine (abs_sub_le _ (Y t o*g (P t o)) _).trans ?_
    rw [← sub_mul,← mul_sub,abs_mul,abs_mul]
    exact add_le_add (by
      rw [mul_comm (R:ℝ)]
      exact mul_le_mul_of_nonneg_left (hg _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (yb t o) (abs_nonneg _))
  have abs_product (t : ℕ) (o : O t) : |Y t o*g (Q t o)| ≤ testSize j*R := by
    rw [abs_mul]
    exact mul_le_mul (yb t o) (hg _) (abs_nonneg _) (testSize_pos j).le
  have up (t : ℕ) :
      |avg (m t) (fun o => X t o*g (P t o))-avg (n t) (fun o => Y t o*g (Q t o))| ≤
        R*avg (m t) (fun o => |X t o-Y t o|) +
          testSize j*avg (m t) (fun o => |g (P t o)-g (Q t o)|) + (testSize j*R)*d t := by
    refine (abs_sub_le _ (avg (m t) (fun o => Y t o*g (Q t o))) _).trans ?_
    apply add_le_add
    · refine (abs_avg_sub (m t) _ _).trans ((Probe.mono _ (point t)).trans_eq ?_)
      rw [Probe.add,Probe.scale,Probe.scale]
    · refine (avg_diff_price (m t) (n t) _ (abs_product t)).trans ?_
      exact mul_le_mul_of_nonneg_left (marginal_under_jointL1 (m t) (n t) (p t) (q t))
        (mul_nonneg (testSize_pos j).le hR)
  have lim := ((rz.const_mul R).add (gc.const_mul (testSize j))).add (d0.const_mul (testSize j*R))
  simp only [mul_zero,add_zero] at lim
  exact squeeze_zero (fun _ => abs_nonneg _) up lim

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.jointly_actually_rooted_multiplier
