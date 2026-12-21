module

public import ZigzagPosMomActualWindow
public import ZigzagRepairNextHighPeak
public import ZigzagMenuRealize
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.MenuAnchor
open Tilt Residue FibreRepair Profile
variable {n a b x k s : ℕ} {G : Graph n} {q : ℕ × ℕ} {f : ℕ → ℕ}
  {u A B : ℕ → ℕ} {δ d w v ε D : ℝ}

variable {t z κ η ρ : ℝ} {R : ℕ → ℕ}

def Covered (n b r : ℕ) (z κ η L ε v ρ : ℝ) :=
  ∀ x k : ℕ, admissible n (b+1) x k → (n:ℝ)-L ≤ x →
    ∀ G : Graph n, G ∉ CountGate.damageBad n (b+1) v ρ →
      CountGate.Actual G x b k (Profile.slack (b+1)) r z κ η L ε

theorem covered_window (h : Peak u (fun i => B i+1) δ) (hb : Peak u B (1+δ))
    (hr : OrderAt u (fun i => (R i:ℝ)+1) v)
    (lo : 1/3 < δ) (hi : δ ≤ 1/2) (hv : 0 < v) (z : ℝ)
    (kp : 0 < κ) (gap : 0 < η) (ep : 0 < ε) (low : ρ < 1)
    (ht : δ < t) (ht' : t < (1+δ)/2) :
    ∀ᶠ i in atTop, Covered (u i) (B i) (R i) z κ η ((u i:ℝ)^t) ε v ρ := by
  by_contra hf
  rw [Filter.not_eventually,frequently_atTop] at hf
  unfold Covered at hf
  push Not at hf
  choose r he x k hk room G good hfail using hf
  have hit : Tendsto r atTop atTop := tendsto_atTop.2 (fun j =>
    (eventually_ge_atTop j).mono fun i hi => hi.trans (he i))
  have h' := take_peak h hit
  have hB := take_peak hb hit
  have hs : ∀ᶠ i in atTop, 9499*(u ∘ r) i ≤ 10000*x i ∧ x i ≤ (u ∘ r) i :=
    Eventually.of_forall fun i => (hk i).1
  have hK := number_order (K:=k) (X:=x) h' (Eventually.of_forall hk)
  have hx := (part_order hB hs).1
  have g := high_peak hB (show t < 1 by linarith) hs (Eventually.of_forall room)
  have key := new_base (x:=x) hK h'.large hx
  have hl : Tendsto (fun i => (x i:ℝ)/(u ∘ r) i) atTop (𝓝 1) := by
    have base := OrderAt.base h'.large
    have hy := tendsto_const_nhds (x:=(1:ℝ)) |>.sub
      (((base.power t).div base).zero h'.large (by linarith))
    rw [sub_zero] at hy
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hy tendsto_const_nhds ?_ ?_
    · filter_upwards [base.pos] with i hp
      rw [le_div_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne',one_mul]
      exact room i
    filter_upwards [base.pos,hs] with i hp hi
    exact (div_le_one hp).mpr (Nat.cast_le.mpr hi.2)
  have hg : Tendsto (fun i => (Profile.slack (B (r i)+1):ℝ)/B (r i)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,Nat.add_sub_cancel] using Witness.shifted_slack h'
  have hc := CountGate.actual_window (k:=k) (g:=fun i => Profile.slack (B (r i)+1)) (r:=R ∘ r)
    h' g hl key hg (take_order hr hit) lo hi hv z kp gap ep low t ht ht' (Eventually.of_forall room)
  obtain ⟨i,hi⟩ := hc.exists
  exact hfail i (hi (G i) (good i))

#print axioms covered_window
end Response.Zigzag.Replica.MenuAnchor
