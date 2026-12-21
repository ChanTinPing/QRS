module

public import ZigzagLocalMark
public import Response.Zigzag.Sum
@[expose] public section

/-! Uniform local-field asymptotics for the actual two-point marks. The
cubic rate is negative precisely above one third. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

theorem localMark_partialLog_le {x b : ℕ} (hb : 0 < b) {β s : ℝ} (hs : 0 ≤ s) (hβ : s ≤ β)
    (c : Fin x → ℕ) (hc : ∀ v, c v ≤ 2) (small : 32*β*(b:ℝ)^2 ≤ 1) :
    |log (∏ v, localPartitionFactor (4*b) (s-β*c v) s) -
      ((3/2:ℝ)*x*s^2 - 2*s*β*(∑ v, (c v:ℝ)) + β^2*(∑ v, (c v:ℝ)^2))| ≤
      4*x*(32*β*(b:ℝ)^2)^3 := by
  have βnn := hs.trans hβ
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have r : 1 ≤ (4:ℝ)*b := by linarith
  have hlarge (v : Fin x) : localLogBudget (4*b) (s-β*c v) s ≤ 32*β*(b:ℝ)^2 := by
    have cnt : (c v:ℝ) ≤ 2 := by exact_mod_cast hc v
    have hbnd : |s-β*c v| ≤ 2*β := by
      apply abs_le.mpr
      constructor
      · nlinarith only [mul_le_mul_of_nonneg_left cnt βnn,hs]
      · nlinarith only [mul_nonneg βnn (Nat.cast_nonneg (c v)),hβ,βnn]
    unfold localLogBudget
    rw [abs_of_nonneg hs]
    calc
      _ ≤ 2*(2*β)*(4*b) + β*(4*(b:ℝ))^2 := add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbnd (by norm_num)) (by positivity))
        (mul_le_mul_of_nonneg_right hβ (sq_nonneg _))
      _ ≤ _ := by
        nlinarith only [mul_nonneg (mul_nonneg βnn (Nat.cast_nonneg (α:=ℝ) b)) (sub_nonneg.mpr hb')]
  have cubic := localPartition_product_error r (fun v => s-β*c v) s (fun v => (hlarge v).trans small)
  have expansion : (∑ v : Fin x, ((s-β*c v)^2+s^2/2)) =
      (3/2:ℝ)*x*s^2 - 2*s*β*(∑ v, (c v:ℝ)) + β^2*(∑ v, (c v:ℝ)^2) := by
    have term (v : Fin x) : (s-β*c v)^2+s^2/2 = (3/2:ℝ)*s^2-2*s*β*c v+β^2*(c v:ℝ)^2 := by ring
    simp only [term,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,← mul_sum]
    ring
  rw [← expansion]
  have sum_bound : (∑ v : Fin x, (localLogBudget (4*b) (s-β*c v) s)^3) ≤ ∑ _v : Fin x, (32*β*(b:ℝ)^2)^3 :=
    sum_le_sum fun v _ => pow_le_pow_left₀ (by unfold localLogBudget; positivity) (hlarge v) _
  refine (cubic.trans (mul_le_mul_of_nonneg_left sum_bound (by norm_num))).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  ring

theorem localMark_partialLog_window {u x b : ℕ → ℕ} {β : ℕ → ℝ} {δ : ℝ}
    (hu : Tendsto u atTop atTop) (hx : OrderAt u (fun i => (x i:ℝ)) 1)
    (hb : OrderAt u (fun i => (b i:ℝ)) 0) (hβ : OrderAt u β (-δ)) (phase : 1/3 < δ)
    {ε : ℝ} (positive : 0 < ε) :
    ∀ᶠ i in atTop, ∀ s : ℝ, 0 ≤ s → s ≤ β i → ∀ c : Fin (x i) → ℕ, (∀ v, c v ≤ 2) →
      |log (∏ v, localPartitionFactor (4*b i) (s-β i*c v) s) -
        ((3/2:ℝ)*x i*s^2 - 2*s*β i*(∑ v, (c v:ℝ)) + (β i)^2*(∑ v, (c v:ℝ)^2))| ≤ ε := by
  have B := ((OrderAt.fixed hu (by norm_num : (0:ℝ) < 32)).mul hβ).mul (hb.nat 2)
  have hB := B.zero hu (by norm_num; linarith)
  have hE := (((OrderAt.fixed hu (by norm_num : (0:ℝ) < 4)).mul hx).mul (B.nat 3)).zero hu (by norm_num; linarith)
  filter_upwards [hb.pos,hB.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    hE.eventually (gt_mem_nhds positive)] with i hi hB hE s hs ht c hc
  exact (localMark_partialLog_le (by exact_mod_cast hi) hs ht c hc hB.le).trans hE.le

end Response.Zigzag.Replica.FibreRepair
