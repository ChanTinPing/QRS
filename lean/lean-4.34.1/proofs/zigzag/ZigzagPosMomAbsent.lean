module

public import ZigzagPosMomAmbient
@[expose] public section

/-! All ambient graph sizes share the same constants and the
same phase threshold, determined solely by the residual size. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate

theorem eta_order {x b k : ℕ → ℕ} {δ : ℝ} (h : Peak x b (1+δ))
    (hk : OrderAt x (fun i => (k i:ℝ)) 1) :
    OrderAt x (fun i => ηBound (x i) (b i) (k i)) (-1) := by
  have a := edgeCap_order h (zcap_order h hk)
  rw [neg_add_cancel,zero_sub] at a
  have r := (fBound_order h).add ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)).mul a) h.large
  simpa only [ηBound,zero_add,max_self] using r

set_option maxHeartbeats 1200000 in
theorem absent_window {x b k : ℕ → ℕ} {δ ε : ℝ} (h : Peak x b (1+δ))
    (hk : OrderAt x (fun i => (k i:ℝ)) 1) (lo : 1/3 < δ)
    (ep : 0 < ε) (es : ε < log 2) :
    ∀ᶠ i in atTop, ∀ {n : ℕ} {V : Block n} (hv : V.card = x i)
      {P : Finset (Block (x i))} {f : ℕ}, Shape P (b i) (k i) → (internal P).card = f →
      Absent hv (b i) (k i) f P ε := by
  have β := (topTilt_order h hk).smaller (OrderAt.fixed h.large zero_lt_one) h.large (by linarith)
  have sm := (zcap_order h hk).smaller (OrderAt.fixed h.large
    (by norm_num : (0:ℝ)<1/2)) h.large (by linarith)
  have E := eta_order h hk
  have size := (E.mul (h.small.nat 2)).smaller
    (OrderAt.fixed h.large (sub_pos.mpr es)) h.large (by norm_num)
  filter_upwards [peak_geometry h,β,sm,size,E.pos,highIntegratedSingle_window h hk (fBound_order h) lo ep]
    with i geo small z se en upper n V hv P f p pf
  have hx : 2 ≤ x i := by omega
  have hb : 2 ≤ b i := by omega
  let B := highGraphSingleBenchmark (x i) (k i) (b i) f
  let μ := ambientMass hv (b i) (k i) f P
  let η := ηBound (x i) (b i) (k i)
  have bp : 0 < B := by unfold B highGraphSingleBenchmark;positivity [sub_pos.mpr small]
  have tot : ∑ G, μ G ≤ exp ε := by
    unfold μ
    rw [ambient_total]
    apply (div_le_iff₀ bp).mpr
    have r := (upper P _ p.dis p.cap p.top (rawTilt_bound hx p pf)).2
    rw [pf] at r
    rw [← benchmark_eq (pairs_pos hx)]
    exact r
  have lack (S : ER.Edges n) (leg : S ⊆ ER.pairs n) :
      (∑ G, μ G * Zigzag.miss S G) ≤
        exp (η*S.card+ε)/(2:ℝ)^(S \ (internal P).map (Shadow.edge hv)).card := by
    let c := exp (η*S.card)/(2:ℝ)^(S \ (internal P).map (Shadow.edge hv)).card
    have cmp : (∑ G, μ G * Zigzag.miss S G) ≤ c*∑ G, μ G := by
      unfold μ ambientMass
      simp only [div_mul_eq_mul_div,← sum_div,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
        (ambient_absence hv p pf hb geo.2.2.1.le z.le S leg) (by positivity)) bp.le
    refine (cmp.trans (mul_le_mul_of_nonneg_left tot (by unfold c;positivity))).trans_eq ?_
    rw [exp_add,← div_mul_eq_mul_div]
  refine ⟨bp,ambient_nonneg hv (by omega) small f P,tot,lack,?_⟩
  intro S leg sz
  have d : (S.card:ℝ) ≤ (b i:ℝ)^2 := by exact_mod_cast sz.trans (Nat.choose_le_pow _ _)
  refine (lack S leg).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  apply (Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<2)).mp
  change η*(b i:ℝ)^2 < log 2-ε at se
  linarith only [se,mul_le_mul_of_nonneg_left d en.le]

#print axioms absent_window
end CountGate

end Response.Zigzag.Replica.FibreRepair
