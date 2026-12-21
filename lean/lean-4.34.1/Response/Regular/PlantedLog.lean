module

public import Response.Regular.TableSupport
public import Response.Regular.PortDivergence
public import Response.Regular.Marginal
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [DecidableEq C]

theorem kernel_floor {p q : ℝ} (hp : 0 ≤ p) (hl : p < 1) (hq : 0 ≤ q)
    (a b : Option C) : kernel q p a b = 0 ∨ q ≤ kernel q p a b := by
  have h := sub_pos.mpr hl
  have e : q ≤ q/(1-p) := (le_div_iff₀ h).mpr (by nlinarith)
  have g : q ≤ q/(1-p)^2 :=
    e.trans (div_le_div_of_nonneg_left hq (by positivity) (by nlinarith))
  cases a <;> cases b <;> simp only [kernel] <;> first | split <;> simp_all | exact .inr e | exact .inr le_rfl

theorem tensor_range {p q : ℝ} (hp : 0 ≤ p) (hl : p < 1) (hq : 0 ≤ q)
    (a b : Labels C) : 0 ≤ tensor q p a b ∧ tensor q p a b ≤ (q/(1-p)^2)^2 ∧
      (tensor q p a b = 0 ∨ q^2 ≤ tensor q p a b) := by
  obtain ⟨u,v⟩ := kernel_limit hq hp hl a.1 b.1
  obtain ⟨w,z⟩ := kernel_limit hq hp hl a.2 b.2
  unfold tensor
  rw [sq (q/_),sq q]
  refine ⟨mul_nonneg u w,mul_le_mul v z w (u.trans v),?_⟩
  rcases kernel_floor hp hl hq a.1 b.1 with h|h
  · left; rw [h,zero_mul]
  rcases kernel_floor hp hl hq a.2 b.2 with g|g
  · left; rw [g,mul_zero]
  exact .inr (mul_le_mul h g hq u)

variable [Fintype C] {d : ℕ}

theorem paired_positive {p : ℝ} (hp : 0 < p) (small : Fintype.card C*p < 1)
    (hz : 0 < Z p (Fintype.card C) (d+1)) (x : TwoWords C d) :
    0 < pairedLaw p x :=
  mul_pos (good_positive hp small hz x.1) (good_positive hp small hz x.2)

theorem coupling_sum {p : ℝ} {ν : TwoWords C d → ℝ} (c : Coupling p ν)
    (hz : 0 < Z p (Fintype.card C) (d+1)) : ∑ x, ν x = 1 := by
  simpa only [mul_one,good_total hz] using (c (fun _ => 1)).1

theorem planted_log {p L v : ℝ} {ν : TwoWords C d → ℝ} {H : Labels C → Labels C → ℝ}
    (hp : 0 < p) (hl : p < 1) (small : Fintype.card C*p < 1)
    (hz : 0 < Z p (Fintype.card C) (d+1)) (hc : 1 ≤ L)
    (law : PortLaw ν wordPorts H) (pos : ∀ x, 0 ≤ ν x) (c : Coupling p ν)
    (hv : 0 < v) (base : ∀ a : Labels C, v ≤ pairPort p a)
    (low : exp (-L) ≤ (q p (Fintype.card C))^2 * v^2) (a b : Labels C) :
    log (H a b / (tensor (q p (Fintype.card C)) p a b * (pairPort p a*pairPort p b))) ≤ L := by
  have hd : 0 < ((d+1:ℕ):ℝ) := by positivity
  have q₀ : 0 < q p (Fintype.card C) := by unfold q; nlinarith
  have pr := tensor_range hp.le hl q₀.le a b
  rcases pr.2.2 with z|g
  · simp [z]; linarith
  apply planted_cap (table_pos law hd pos _ _) (table_le_one law hd pos (coupling_sum c hz) _ _) hc
  intro _
  apply low.trans
  rw [sq v]
  exact mul_le_mul g (mul_le_mul (base _) (base _) hv.le (hv.le.trans (base _)))
    (mul_nonneg hv.le hv.le) pr.1

end Response.Regular
