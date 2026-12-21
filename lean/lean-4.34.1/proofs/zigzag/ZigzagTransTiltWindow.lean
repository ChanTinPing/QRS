module

public import ZigzagTransTiltRate
@[expose] public section

/-! Large deviations are excluded simultaneously over all
nonnegative fields up to n^(-0.95), hence also for adaptive residues. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard

def tiltExceptional (n b : ℕ) := univ.filter (fun G : Graph n =>
  ∃ t : EdgeField n, (∀ e, 0 ≤ t e) ∧ (∀ e, t e ≤ (n:ℝ)^(-(0.95:ℝ))) ∧
    (n:ℝ)^(-(0.2:ℝ)) <
    |log (avoid (seen G b) ∅ t)-log (avoid (seen G b) ∅ (fun _ => 0))-
      (∑ e ∈ ER.pairs n, t e)*Uniform.intensity n b/2|)

set_option maxRecDepth 4096 in
theorem rare_tilt {u a : ℕ → ℕ} (h : Peak u a (4/3)) :
    rare (u := u) fun i => tiltExceptional (u i) (a i) := by
  have hn := OrderAt.base h.large
  have hc := count_tail h (hn.power 1.36) (by norm_num)
  have hd := dirt_rare h (by norm_num) le_rfl (by norm_num : 2*(4/3:ℝ)-2 < 0.7)
  have hk := (coef_rate h).smaller (OrderAt.fixed h.large (by norm_num : (0:ℝ)<1/2))
    h.large (by norm_num)
  have hr := (hn.power (-0.95)).smaller (OrderAt.fixed h.large zero_lt_one) h.large (by norm_num)
  have ht := (bound_rate h).smaller (hn.power (-0.2)) h.large (by norm_num)
  have hs := Cover.subtotal_rate h (by decide : 2 ≤ 3) (le_refl 0)
  refine rare.sub (hc.add hd) ?_
  filter_upwards [Cover.starts h,Cover.falling h,h.big.eventually (eventually_ge_atTop 2),
    h.lt,hk,hr,ht,hs.pos] with i g he hb hn' hk hr ht hs
  have hb : 2 ≤ a i := by exact_mod_cast hb
  intro G hG
  obtain ⟨t,nn,lim,hbad⟩ := (mem_filter.mp hG).2
  by_contra h'
  simp only [mem_union,mem_filter,mem_univ,true_and,not_or,not_lt] at h'
  have kk := (kappa_upper hn'.le hb).trans hk.le
  have e := tilt g he hb hn'.le kk G (by positivity) hr.le nn lim
  exact (not_le.mpr hbad) (e.trans ((bound_le hb hn'.le hs.le _ h'.1 h'.2).trans ht.le))
#print axioms rare_tilt

end Response.Zigzag.Replica.FibreRepair.Transition
end
