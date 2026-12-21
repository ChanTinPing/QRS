module

public import ZigzagProfileSubpeak
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Residue FibreRepair
variable {n b x : ℕ → ℕ} {a : ℝ}

theorem subpeak (h : Peak n b a)
    (hx : ∀ᶠ i in atTop, 9499*n i ≤ 10000*x i ∧ x i ≤ n i) :
    ∃ (u : ℕ → ℕ) (d : ℝ), Tendsto u atTop atTop ∧ a-0.16 ≤ d ∧ d ≤ a ∧
      Peak (x ∘ u) (b ∘ u) d := by
  obtain ⟨hu,ht⟩ := part_order h hx
  let e i := log (expected (x i) (b i) / expected (n i) (b i)) / log (n i)
  let z i := min 0 (max (-0.16) (e i))
  have hz (i : ℕ) : z i ∈ Set.Icc (-0.16:ℝ) 0 :=
    ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩
  have hq : ∀ᶠ i in atTop, 0 < expected (x i) (b i) ∧
      log (expected (x i) (b i)) / log (n i) =
      z i + log (expected (n i) (b i)) / log (n i) := by
    filter_upwards [part_bound h hx,h.amount.pos,h.large.eventually (eventually_gt_atTop 0),
      (large_log.comp h.large).eventually (eventually_gt_atTop 0)]
      with i hi hp hn hl
    change 0 < log (n i) at hl
    have hn' : 0 < (n i:ℝ) := by positivity
    have he := (le_div_iff₀ hp).mpr hi.1
    have hl' : -0.16 ≤ e i := by
      unfold e
      rw [le_div_iff₀ hl]
      have hh := log_le_log (by positivity) he
      rw [log_rpow hn'] at hh
      exact hh
    have hh : e i ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (log_nonpos (div_nonneg (by exact
        (show 0 < expected (x i) (b i) from lt_of_lt_of_le (by positivity) hi.1).le) hp.le)
        ((div_le_one hp).mpr hi.2)) hl.le
    have hh' : 0 < expected (x i) (b i) := lt_of_lt_of_le (by positivity) hi.1
    refine ⟨hh',?_⟩
    rw [show z i = e i by unfold z;rw [max_eq_right hl',min_eq_right hh]]
    unfold e
    rw [log_div hh'.ne' hp.ne',← add_div,sub_add_cancel]
  obtain ⟨t,ht',u,hm,hs⟩ := isCompact_Icc.tendsto_subseq hz
  have hm' := hm.tendsto_atTop
  refine ⟨u,t+a,hm',by linarith [ht'.1],by linarith [ht'.2],
    peak_on_part (take_peak h hm') (take_order (w:=fun i => (x i:ℝ)) (u:=u) hu hm') ?_ (ht.comp hm')⟩
  refine ⟨hm'.eventually (hq.mono fun _ hi => hi.1),?_⟩
  apply (hs.add (h.amount.rate.comp hm')).congr'
  exact hm'.eventually (hq.mono fun _ hi => hi.2.symm)

#print axioms subpeak
end Response.Zigzag.Replica.Profile
