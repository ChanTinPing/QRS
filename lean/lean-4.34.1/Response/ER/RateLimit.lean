module

public import Response.ER.MixedRate
public import Response.ER.ExtensionPairs
@[expose] public section
open Finset Real Filter Response.Overlap Response.Regular
open scoped Topology
noncomputable section
namespace Response.ER.Profile
open Probe
variable {C : Type} [Fintype C] {p : Probe.Law (C × C)} {P : ℕ → Probe.Law (C × C)}
  {n m r L Z : ℕ → ℝ} {d l b : ℝ}

theorem log_small (hn : Tendsto n atTop atTop)
    (hm : Tendsto (fun i => m i / n i) atTop (𝓝 (d/2))) (hd : 0 < d) :
    Tendsto (fun i => log (m i * 2 + 1) / n i) atTop (𝓝 0) := by
  have hw : Tendsto (fun i => (m i * 2 + 1) / n i) atTop (𝓝 d) := by
    convert (hm.mul_const 2).add (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop hn) using 1
    · ext i; ring
    · ring
  have hh : Tendsto (fun i => m i * 2 + 1) atTop atTop := by
    apply (hw.pos_mul_atTop hd hn).congr'
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    exact div_mul_cancel₀ _ hi.ne'
  have he : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hf := (he.comp hh).mul hw
  rw [zero_mul] at hf
  apply hf.congr'
  filter_upwards [hh.eventually (eventually_gt_atTop 0)] with i hi
  exact div_mul_div_cancel₀ hi.ne'

theorem rate_bound (hn : Tendsto n atTop atTop)
    (hm : Tendsto (fun i => m i / n i) atTop (𝓝 (d/2))) (hd : 0 < d)
    (hr : Tendsto (fun i => r i / n i) atTop (𝓝 0))
    (hl : Tendsto (fun i => L i / n i) atTop (𝓝 l))
    (hp : ∀ a, Tendsto (fun i => (P i).w a) atTop (𝓝 (p.w a)))
    (ha : ∀ a, 0 < legalMass p a)
    (hz : ∀ t : ℝ, 0 ≤ t → ∀ i, Z i ≤ (m i * 2 + 1)^Fintype.card (C × C) *
      exp (L i + m i * avg (P i) (toll (P i) t) + t*r i))
    (hb : l + d/2 * pairingRate p < b) :
    ∀ᶠ i in atTop, Z i ≤ exp (n i * b) := by
  have hv := ((price_tendsto ha).const_mul (d/2)).const_add l
  obtain ⟨t,ht,ht'⟩ := ((eventually_ge_atTop (0:ℝ)).and (hv.eventually (gt_mem_nhds hb))).exists
  let j : ℝ := Fintype.card (C × C)
  have he := ((log_small hn hm hd).const_mul j).add
    ((hl.add (hm.mul (toll_tendsto hp t))).add (hr.const_mul t))
  simp only [mul_zero,zero_add,add_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds ht'),hn.eventually (eventually_gt_atTop 0),
    hm.eventually (lt_mem_nhds (by positivity : 0 < d/2))] with i hi hni hmi
  have hmi' : 0 < m i := by
    have hh := (lt_div_iff₀ hni).mp hmi
    simpa using hh
  apply (hz t ht i).trans
  rw [← Real.exp_log (show 0 < m i * 2 + 1 by positivity),← exp_natCast_mul,← exp_add,exp_le_exp]
  apply le_of_lt
  rw [mul_comm (n i),← div_lt_iff₀ hni]
  change j * (log (m i * 2 + 1) / n i) + (L i / n i + m i / n i *
    avg (P i) (toll (P i) t) + t * (r i / n i)) < b at hi
  unfold j at hi
  convert hi using 1
  ring
end Response.ER.Profile
