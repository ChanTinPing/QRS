module

public import ZigzagPosMomRow
@[expose] public section

/-! The charges from a forced short list of slots and from one
small-occupancy permutation sum both tend to zero. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

variable {x b k K : ℕ → ℕ} {a ζ ε : ℝ}

theorem local_diff_window (h : Peak x b a) (hk : OrderAt x (fun i => (k i:ℝ)) 1)
    (ha : 3/2 < a) (ep : 0 < ε) :
    ∀ᶠ i in atTop, localDiff (x i) (b i) (k i)*localCeil (x i) (b i) (k i) ≤ ε := by
  let β i := topTilt (x i) (k i) (b i)
  let S i := topPoissonMean (x i) (k i) (b i)
  let X := OrderAt.base h.large
  let W (c : ℝ) (hc : 0 < c) := OrderAt.fixed h.large hc
  have hS : OrderAt x S (2-a) := by
    have e := (hk.nat 2).div h.amount
    norm_num at e
    exact e.cong (Eventually.of_forall fun i => (topPoissonMean_expected (x i) (k i) (b i)).symm)
  have hβ : OrderAt x β (1-a) := by simpa only [β,topTilt,S,show 2-a-1 = 1-a by ring] using hS.div hk
  have h₂ := (W 2 (by norm_num)).mul h.small
  have h₄ := W 4 (by norm_num)
  have hd := (((h₄.mul (h.small.div X)).mul (h₂.mul h.small)).add (hβ.mul h₂) h.large)
  have hc := (h₄.mul (h.small.nat 2)).add hS h.large
  have u := (hd.mul hc).zero h.large (by
    simp only [max_def]
    split_ifs <;> norm_num at * <;> linarith)
  filter_upwards [u.eventually (gt_mem_nhds ep)] with i hi
  exact hi.le

theorem cross_row_rates (h : Peak x b a) (hk : OrderAt x (fun i => (k i:ℝ)) 1)
    (hK : OrderAt x (fun i => (K i:ℝ)) ζ) (ha : 3/2 < a) (zh : ζ < 1/2) (ep : 0 < ε) :
    ∀ᶠ i in atTop, 2*topTilt (x i) (k i) (b i) ≤ 1 ∧ 2*K i ≤ x i ∧
      rowCost (x i) (b i) (k i) (K i) ≤ ε := by
  let β i := topTilt (x i) (k i) (b i)
  let S i := topPoissonMean (x i) (k i) (b i)
  let X := OrderAt.base h.large
  let W (c : ℝ) (hc : 0 < c) := OrderAt.fixed h.large hc
  have hS : OrderAt x S (2-a) := by
    have e := (hk.nat 2).div h.amount
    norm_num at e
    exact e.cong (Eventually.of_forall fun i => (topPoissonMean_expected (x i) (k i) (b i)).symm)
  have hβ : OrderAt x β (1-a) := by simpa only [β,topTilt,S,show 2-a-1 = 1-a by ring] using hS.div hk
  have ee : 0 < ε/4 := by positivity
  have small := ((W 2 (by norm_num)).mul hβ).smaller (W 1 zero_lt_one) h.large (by linarith)
  have room := ((W 2 (by norm_num)).mul hK).smaller X h.large (by linarith)
  have c₁ := ((hK.nat 2).div X).zero h.large (by norm_num; linarith)
  have c₂ := ((((W 8 (by norm_num)).mul (h.small.nat 2)).mul hK).div X).zero h.large (by norm_num; linarith)
  have c₄ := (((W 4 (by norm_num)).mul hβ).mul hS).zero h.large (by linarith)
  filter_upwards [small,room,c₁.eventually (gt_mem_nhds ee),c₂.eventually (gt_mem_nhds ee),
    scaledPlacementTerm_intermediate_window h (by linarith) ee,c₄.eventually (gt_mem_nhds ee)] with i s r e₁ e₂ e₃ e₄
  refine ⟨s.le,by exact_mod_cast r.le,?_⟩
  unfold rowCost
  unfold β S at e₄
  linarith only [e₁,e₂,e₃,e₄]

#print axioms local_diff_window
#print axioms cross_row_rates

end Response.Zigzag.Replica.FibreRepair
