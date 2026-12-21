module

public import ERReportLateGeometry
public import ERReportOldBandTail
@[expose] public section

/-! The uniform late old-only guard yields a physical bucket lower count,
with enough mass to pay the genuine offer of every residual degree. -/
open scoped Classical Topology
open Filter Real Response.ER Response.ER.Profile Response.ER.Probe
open Response.ERLower.Macro
noncomputable section
namespace Response.ERLower.ReportFixed

theorem hiddenDepth_top (l : ℕ) :
    Tendsto (fun i => (hiddenPairs l i:ℝ)) atTop atTop := by
  have h := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<9/10)).comp host_top
  apply tendsto_atTop.2
  intro x
  filter_upwards [((tendsto_atTop.1 h) (2*x))] with i hi
  have e := reportHoleDepth_lo l i
  change 2*x ≤ (host i:ℝ)^(9/10:ℝ) at hi
  linarith only [hi,e]

def actualOldFloor (l : ℕ) (p₀ : ℝ) (i : ℕ) :=
  ⌊((hiddenPairs l i+B l:ℕ):ℝ)*p₀/2⌋₊

set_option maxHeartbeats 650000 in
/-- Actual buffer remainder H'=hiddenPairs+B has enough stock margin to
pay every degree ≤K. The old postcut hole count is 2H'+t−1, hence
at most 3H' on these same rows. -/
theorem actual_late_old_budget (l K : ℕ) {p₀ : ℝ} (hp : 0 < p₀) (hp₁ : p₀ ≤ 1) :
    ∀ᶠ i in atTop, ∀ t ≤ K,
      let H := hiddenPairs l i+B l
      let L := actualOldFloor l p₀ i
      0 < L ∧
      ((L+t:ℕ):ℝ)+2*(radius i+(t+1:ℕ)) ≤ (H:ℝ)*p₀ ∧
      (((2*H+t-1:ℕ):ℝ)/(L:ℝ))^t ≤ (12/p₀)^K := by
  have v := tolerance_limit.eventually (gt_mem_nhds (show 0<p₀/8 by positivity))
  have hlarge := tendsto_atTop.1 (hiddenDepth_top l) ((12*(K:ℝ)+8)/p₀)
  filter_upwards [v,hlarge] with i hi hh
  intro t ht
  let H := hiddenPairs l i+B l
  let L := actualOldFloor l p₀ i
  have hHidden : (hiddenPairs l i:ℝ) ≤ (H:ℝ) := by exact_mod_cast Nat.le_add_right (hiddenPairs l i) (B l)
  have major := (div_le_iff₀ hp).1 (hh.trans hHidden)
  have Hpos : 0 < (H:ℝ) := by
    exact_mod_cast (show 0 < H from by dsimp [H]; have e := hidden_pos l i; omega)
  have tK : (t:ℝ) ≤ (K:ℝ) := by exact_mod_cast ht
  have floor_raw : 1 ≤ (H:ℝ)*p₀/2 := by
    nlinarith only [major,Nat.cast_nonneg (α:=ℝ) K]
  have Lpos : 0 < L := Nat.floor_pos.mpr floor_raw
  have Lmax : (L:ℝ) ≤ (H:ℝ)*p₀/2 := Nat.floor_le (by positivity)
  have Llower : (H:ℝ)*p₀/4 ≤ (L:ℝ) := by
    have lo : (H:ℝ)*p₀/2 < (L:ℝ)+1 := Nat.lt_floor_add_one _
    have one : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1≤L from Lpos)
    linarith only [lo,one]
  have rad : radius i ≤ (H:ℝ)*(p₀/8) :=
    (tolerance_bound l i).trans ((mul_le_mul_of_nonneg_right hHidden
      (by unfold tolerance; positivity)).trans (mul_le_mul_of_nonneg_left hi.le Hpos.le))
  have each : (t:ℝ) ≤ (H:ℝ) := by
    have tH := mul_le_of_le_one_right Hpos.le hp₁
    nlinarith only [tK,major,tH,Nat.cast_nonneg (α:=ℝ) K]
  refine ⟨Lpos,?_,?_⟩
  · change ((L+t:ℕ):ℝ)+2*(radius i+((t+1:ℕ):ℝ)) ≤ (H:ℝ)*p₀
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_one]
    nlinarith only [Lmax,major,tK,rad]
  · have top : ((2*H+t-1:ℕ):ℝ) ≤ 3*(H:ℝ) := by
      refine (Nat.cast_le.mpr (Nat.sub_le _ _)).trans ?_
      push_cast
      linarith only [each]
    have hL : 0 < (L:ℝ) := by exact_mod_cast Lpos
    have ratio : (((2*H+t-1:ℕ):ℝ)/(L:ℝ)) ≤ 12/p₀ := by
      apply (div_le_iff₀ hL).2
      have e := mul_le_mul_of_nonneg_left Llower (by positivity : (0:ℝ)≤12/p₀)
      have h : (12/p₀)*((H:ℝ)*p₀/4) = 3*(H:ℝ) := by field_simp; norm_num
      rw [h] at e
      exact top.trans e
    have one : (1:ℝ) ≤ 12/p₀ := (le_div_iff₀ hp).2 (by nlinarith)
    exact (pow_le_pow_left₀ (by positivity) ratio _).trans (pow_le_pow_right₀ one ht)

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.actual_late_old_budget
