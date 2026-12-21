module

public import ERReverseColour
@[expose] public section

/-! Forget the outgoing letter and drop the survival indicator.
Only the cavity denominator needs to be retained. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe Macro ReportFixed
open scoped Classical

variable {l k n : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)
    (Γ : Channel (Letters hd hk H))

def freeBill (f : Word k n → ℝ) (u : Inputs n) :=
  avg (product hk u) f / ER.Z k (inputs u)

theorem free_cont (f : Word k n → ℝ) : Continuous (freeBill hk f) := by
  have hprod (w : Word k n) : Continuous (fun u : Inputs n => (product hk u).w w) := by
    change Continuous (fun u : Inputs n => ∏ i, (theta hk (u i)).w (w i))
    exact continuous_finsetProd (Finset.univ : Finset (Fin n)) fun i _ =>
      (theta_cont hk (w i)).comp (continuous_apply i)
  have havg : Continuous (fun u : Inputs n => avg (product hk u) f) :=
    continuous_finsetSum (Finset.univ : Finset (Word k n)) fun w _ =>
      (hprod w).mul continuous_const
  exact Continuous.div havg (continuous_Z hk n) fun u => (z_pos hk u).ne'

theorem free_sum {X : Type} (s : Finset X) (f : X → Word k n → ℝ) (u : Inputs n) :
    freeBill hk (fun w => ∑ x ∈ s, f x w) u = ∑ x ∈ s, freeBill hk (f x) u := by
  simp only [freeBill,avg_finset_sum',sum_div]

theorem cavity_free (f : Word k n → ℝ) (nf : ∀ w, 0 ≤ f w) (u : Inputs n) :
    (∑ x, cavityTest hk u x f) ≤ freeBill hk f u := by
  unfold cavityTest freeBill cavityMass avg
  rw [sum_comm,sum_div]
  refine sum_le_sum fun w _ => ?_
  rw [← sum_mul,← sum_div,← mul_sum,read_letter_sum,div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (nf _)) (z_pos hk u).le
  exact mul_le_of_le_one_right ((product hk u).nonneg w) (by unfold ER.live; split <;> norm_num)

theorem forward_sum (F : Forward H.J k l) (nf : ∀ j h w, 0 ≤ F j h w) :
    (∑ x, forwardBill hd hk H F x) ≤
      avg (tag hd l) (fun j => raw H.ν H.U (fun h => freeBill hk (F j h))) := by
  unfold forwardBill
  rw [← avg_finset_sum' univ (tag hd l) (fun j x => raw H.ν H.U (slice hk H F x j))]
  refine Probe.mono _ fun j => ?_
  rw [← raw_sum H.ν H.U univ (fun x => slice hk H F x j) (fun x h => slice_cont hk H F x j h)]
  refine raw_mono _ _ (fun h => continuous_finsetSum _ fun x _ => slice_cont hk H F x j h)
    (fun h => free_cont hk _) ?_
  intro h u
  simpa [Half,Fintype.sum_prod_type,slice] using cavity_free hk (F j h) (nf j h) u

#print axioms forward_sum
end Response.ERLower.WordKernel
