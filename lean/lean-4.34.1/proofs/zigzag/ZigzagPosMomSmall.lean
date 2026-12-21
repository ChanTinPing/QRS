module

public import ZigzagPosMomCost
@[expose] public section

/-! A residual set of asymptotically full size has negligible damage
after any prescribed positive power of extra colours. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue
namespace CountGate

def damageBad (n b : ℕ) (v ρ : ℝ) : Finset (Graph n) :=
  univ.filter fun G => ∃ (V : Block n) (P : Finset (Block n)) (k : ℕ),
    P ∈ parts V b k ∧ ρ*n ≤ ((V.card-b:ℕ):ℝ) ∧
    (n:ℝ)^(v/2) < damageEnvelope (seen G b) V P

theorem damageBad_rare {u b : ℕ → ℕ} {δ v : ℝ} (h : Peak u b δ)
    (lo : 1/3 < δ) (hi : δ < 1) (hv : 0 < v) :
    ∃ ρ : ℝ, ρ < 1 ∧ rare (u:=u) (fun i => damageBad (u i) (b i) v ρ) :=
  envelope_limit h lo hi (show 0 < v/2 by positivity)

theorem tail_residual {u x b r : ℕ → ℕ} {δ v ε ρ : ℝ} (h : Peak u b δ)
    (hx : Tendsto (fun i => (x i:ℝ)/u i) atTop (𝓝 1))
    (hr : OrderAt u (fun i => (r i:ℝ)+1) v)
    (low : ρ < 1) (hv : 0 < v) (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ G : Graph (u i), G ∉ damageBad (u i) (b i) v ρ →
      ∀ {V : Block (u i)} {P : Finset (Block (u i))} {k : ℕ},
        P ∈ parts V (b i) k → V.card = x i →
        2*damageEnvelope (seen G (b i)) V P/((r i:ℝ)+1) ≤ ε := by
  have dim := OrderAt.base h.large
  have short := hx.sub ((h.small.div dim).zero h.large (by norm_num))
  rw [sub_zero] at short
  have decay := (((OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)).mul
    (dim.power (v/2))).div hr).zero h.large (by linarith)
  filter_upwards [short.eventually (lt_mem_nhds low),decay.eventually (gt_mem_nhds ep),
      h.large.eventually (eventually_gt_atTop 0)] with i wide small hn G hG V P k hp room
  by_contra! high
  apply hG
  refine mem_filter.mpr ⟨mem_univ _,V,P,k,hp,?_,?_⟩
  · rw [room]
    change ρ < (x i:ℝ)/u i-(b i:ℝ)/u i at wide
    rw [← sub_div,lt_div_iff₀ (show (0:ℝ) < u i by exact_mod_cast hn)] at wide
    refine wide.le.trans ?_
    rw [sub_le_iff_le_add]
    exact_mod_cast (show x i ≤ x i-b i+b i by omega)
  by_contra! le
  exact (not_lt_of_ge ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left le
    (by norm_num : (0:ℝ)≤2)) (by positivity : (0:ℝ)≤r i+1)).trans small.le)) high

#print axioms tail_residual

end CountGate

end Response.Zigzag.Replica.FibreRepair
