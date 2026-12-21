module

public import ZigzagPosMomEnvelope
public import ZigzagRepairNextTrial
@[expose] public section

/-! Uniform tail estimates for sparse observations at every positive power. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue
namespace CountGate

theorem envelope_limit {u b : ℕ → ℕ} {δ v : ℝ} (h : Peak u b δ)
    (lo : 1/3 < δ) (hi : δ < 1) (hv : 0 < v) :
    ∃ ρ : ℝ, ρ < 1 ∧
      rare (u:=u) fun i => univ.filter (fun G : Graph (u i) =>
        ∃ (V : Block (u i)) (P : Finset (Block (u i))) (k : ℕ),
          P ∈ parts V (b i) k ∧ ρ*u i ≤ ((V.card-b i:ℕ):ℝ) ∧
          (u i:ℝ)^v < damageEnvelope (seen G (b i)) V P) := by
  let d := min (1/5:ℝ) (v/2)
  have hd : 0 < d := lt_min (by norm_num) (by linarith)
  have hd' : d ≤ 1/5 := min_le_left _ _
  let ρ := 1/(1+d/3)
  have positive : 0 < 1+d/3 := by positivity
  have high : (1/2:ℝ) ≤ ρ := (le_div_iff₀ positive).mpr (by linarith)
  have low : ρ < 1 := (div_lt_iff₀ positive).mpr (by linarith)
  have cost : -(29/10:ℝ)*log ρ ≤ d := by
    have bound := log_le_sub_one_of_pos positive
    unfold ρ
    rw [log_div one_ne_zero positive.ne', log_one, zero_sub]
    linarith
  refine ⟨ρ,low,envelope_sparse h lo hi high hd.le hd' cost ?_⟩
  have e : d ≤ v/2 := min_le_right _ _
  exact max_lt (by linarith) (by linarith)

theorem tail_sparse {u b : ℕ → ℕ} {δ d v w : ℝ} (h : Peak u b δ) (lo : 1/3 < δ) (hi : δ < 1)
    (hd : d < 1) (hv : 0 < v) :
    rare (damageTailExceptional u b (fun i V => (u i:ℝ) - (u i:ℝ)^d ≤ V.card) v w) := by
  obtain ⟨ρ,low,bad⟩ := envelope_limit h lo hi hv
  have dim := OrderAt.base h.large
  have short := ((dim.power d).add h.small h.large).smaller
    ((OrderAt.fixed h.large (sub_pos.mpr low)).mul dim) h.large (by simp [hd])
  refine rare.sub bad ?_
  filter_upwards [short,h.large.eventually (eventually_gt_atTop 0)] with i small hn G hG
  obtain ⟨V,P,k,weight,hp,room,nn,mono,high⟩ := (mem_filter.mp hG).2
  refine mem_filter.mpr ⟨mem_univ _,V,P,k,hp,?_,?_⟩
  · have le : (V.card:ℝ)-b i ≤ ((V.card-b i:ℕ):ℝ) := by
      rw [sub_le_iff_le_add]
      exact_mod_cast (show V.card ≤ V.card-b i+b i by omega)
    refine le_trans ?_ le
    change (u i:ℝ)^d+b i < (1-ρ)*u i at small
    change (u i:ℝ)-(u i:ℝ)^d ≤ V.card at room
    linarith
  have pos : 0 < (u i:ℝ) := by exact_mod_cast hn
  have ht := rpow_pos_of_pos pos w
  rw [rpow_sub pos] at high
  exact lt_of_not_ge fun small =>
    (not_lt_of_ge ((averageDamageTail_le _ _ _ _ nn ht).trans
      (div_le_div_of_nonneg_right ((meanDamage_placement_of_monotone _ _ _ _ nn mono).trans small) ht.le))) high

#print axioms tail_sparse

end CountGate

end Response.Zigzag.Replica.FibreRepair
