module

public import ZigzagTransVertex
@[expose] public section

/-! Uniform maximum degree of the observed hole set. -/
open Finset Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Filter

theorem rare_degree {u a : ℕ → ℕ} (h : Peak u a (4/3)) :
    rare (u := u) fun i => highDegree (u i) (a i) ((u i:ℝ)^(0.38:ℝ)) := by
  have hn := OrderAt.base h.large
  have hw := hn.power 0.36
  have hc := OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)
  have hc' := OrderAt.fixed h.large (by norm_num : (0:ℝ)<8)
  have hb := h.small.add (OrderAt.fixed h.large zero_lt_one) h.large
  have hl := OrderAt.fixed h.large (show 0 < log 2 by positivity)
  have rate := (hn.div (((hw.mul hl).div hc').nat 4)).zero h.large (by norm_num)
  have ht := (hw.mul (hb.nat 2)).smaller (hn.power 0.38) h.large (by norm_num [max_def])
  have hi := (((hc.mul (Cover.prem_rate h)).mul h.amount).mul hb).smaller
    (hn.mul ((hw.mul hl).div hc)) h.large (by norm_num [max_def])
  let E (i : ℕ) := highDegree (u i) (a i) ((u i:ℝ)^(0.38:ℝ))
  have hz : rare (u := u) fun i => E i ∩ (Cover.bad (u i) (a i))ᶜ := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds rate
    · exact Eventually.of_forall fun _ => fraction_nonneg _
    filter_upwards [Cover.falling h,h.big.eventually (eventually_ge_atTop 1),
      h.lt,ht,hi,hw.pos] with i he hb' hn' ht hi hw
    exact degree_bound (by exact_mod_cast hb') (by omega) he hw ht.le hi.le
  refine rare.sub (hz.add (Cover.no_bad h (by norm_num) (by norm_num))) ?_
  refine Eventually.of_forall fun i G hg => ?_
  by_cases hb : G ∈ Cover.bad (u i) (a i)
  · exact mem_union_right _ hb
  exact mem_union_left _ (mem_inter.mpr ⟨hg,mem_compl.mpr hb⟩)
#print axioms rare_degree

end Response.Zigzag.Replica.FibreRepair.Transition
end
