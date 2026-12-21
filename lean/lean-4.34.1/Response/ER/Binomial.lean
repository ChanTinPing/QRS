module

public import Response.ER.Fewer
public import Response.ER.BinLower
@[expose] public section
open Real Finset Filter
open scoped Topology
noncomputable section
namespace Response.ER.Delay

/-- A possibly different finite model for each tolerance. The lower and upper
bounds on arrivals per vertex are fixed before either tolerance is chosen. -/
def Rare (k : ℕ) (d : ℝ) :=
  ∃ B c : ℝ, 0 < B ∧ d/2 < c ∧ ∀ ε δ : ℝ, 0 < ε → 0 < δ →
    ∀ᶠ n : ℕ in atTop, ∀ [Nontrivial (Fin n)], ∃ b r : ℕ,
      c*n ≤ (b:ℝ) ∧ (b:ℝ) ≤ B*n ∧ (r:ℝ) ≤ ε*n ∧
      exp (-(δ*n)) ≤ H (raw (Fin n)) (win (Fin k) r) b ∅

theorem binomial {k : ℕ} {d : ℝ} (hk : 3 ≤ k) (hd : 0 ≤ d) (h : Rare k d) :
    Tendsto (fun n => colorProb k n d) atTop (𝓝 1) := by
  obtain ⟨B,c,hB,hc,hq⟩ := h
  let γ := (c-d/2)/3
  have hg : 0 < γ := by unfold γ; linarith
  obtain ⟨u,N,hu,hc'⟩ := comparison hd (show d/2 < d/2 + γ by linarith)
  apply tendsto_order.mpr
  constructor
  · intro b hb
    let η := (1-b)/3
    have hη : 0 < η := by unfold η; linarith
    obtain ⟨ε,δ,M,he,hd',hf⟩ := fewer B γ η hB hg hη
    have hg' := tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/γ))
    have hN := tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop N)
    have hM := tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop M)
    have hex := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-u)).le
      (exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))
    filter_upwards [eventually_gt_atTop 1,hg',hN,hM,hex.eventually (gt_mem_nhds hη),
      hq ε δ he hd'] with n hn hγ hN' hM' hx hn'
    let : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using hn)
    obtain ⟨m,r,hm,hm',hr,hs⟩ := hn'
    let a := ⌈(d/2+γ)*n⌉₊
    have ha : (d/2+γ)*n ≤ (a:ℝ) := Nat.le_ceil _
    have h1 : 1 ≤ (n:ℝ)*γ := (div_le_iff₀ hg).mp hγ
    have ha' : (a:ℝ) < (d/2+γ)*n+1 := Nat.ceil_lt_add_one (by positivity)
    have hgap : γ*n ≤ (m:ℝ)-a := by unfold γ at *; linarith
    have hl := hf (Fin n) (Fin k) (by simpa using hk) (by simpa using hM')
      (a := a) (b := m) (r := r) (by simpa using hm') (by simpa using hgap)
      (by simpa using hr) (by simpa using hs)
    have he' : exp (-(u*n)) < η := by
      rw [mul_comm u,← mul_neg,exp_natCast_mul]
      exact hx
    have hh := hl.trans (hc' n k a hN' ha)
    unfold η at he' hh
    linarith
  · intro b hb
    exact Eventually.of_forall fun n => (prob_bounds k n d).2.trans_lt hb
end Response.ER.Delay
