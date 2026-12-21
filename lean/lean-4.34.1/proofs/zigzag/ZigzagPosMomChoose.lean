module

public import ZigzagPosMomEnv
@[expose] public section

/-! A cut simultaneously valid for all marks and all placements.
In the pair estimate the number of identically placed top blocks
is unrestricted. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate

structure Choice (x b k : ℕ) (Θ r ε : ℝ) : Prop where
  lower : ∀ {P : Finset (Block x)} {T : ℝ} {a : Fin x → Bool × Bool},
    Shape P b k → |T| ≤ Θ → Good b k a true →
    let m := highMarkedTerm (b:=b) k P T a true
    (tail x b r-ε)*finiteMean (m.weight sets) ≤ finiteMean (gated b r (m.weight sets))
  upper : ∀ {P Q : Finset (Block x)} {T : ℝ} {a : Fin x → Bool × Bool},
    Shape P b k → Shape Q b k → |T| ≤ Θ → Good b k a true → Good b k a false →
    finiteMean (gated b r ((markedPair b k P Q T a).weight sets)) ≤
      (tail x b r+2*ε)*exp (pairExponent b k P Q T a+ε)

variable {x b k : ℕ → ℕ} {δ η ε : ℝ} {Θ : ℕ → ℝ}
theorem choice_window (h : Peak x b (1+δ)) (hk : OrderAt x (fun i => (k i:ℝ)) 1)
    (he : OrderAt x Θ (-1)) (lo : 1/3 < δ) (hi : δ < 1)
    (z : ℝ) (gap : 0 < η) (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∃ r ∈ Set.Icc z (z+η), Choice (x i) (b i) (k i) (Θ i) r ε := by
  have hz := zcap_order h hk
  have hU := (OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)).mul hz
  rw [zero_add] at hU
  obtain ⟨t,tp,w⟩ := window h hU (fcap_order h hk he) lo hi z gap ep
  have c := (h.amount.mul (hz.nat 2)).smaller
    ((drift_order h).div (OrderAt.fixed h.large (by norm_num : (0:ℝ)<2))) h.large (by norm_num;linarith)
  have sm := hz.smaller (OrderAt.fixed h.large (by norm_num : (0:ℝ)<1/2)) h.large (by linarith)
  have grow := (topTilt_order h hk).mul ((OrderAt.fixed h.large tp).mul (h.amount.power (1/2)))
  have big := (grow.grows h.large (by linarith)).eventually (eventually_ge_atTop (-log ε))
  filter_upwards [peak_geometry h,w,c,sm,big,h.amount.pos,envelope_upper h hk he (by linarith) ep]
    with i geom wi ci small bi xp u
  have hb : 3 ≤ b i := by omega
  obtain ⟨r,rg,win⟩ := wi hb
  have d : exp (-topTilt (x i) (k i) (b i)*(t*√(expected (x i) (b i)))) ≤ ε := by
    rw [← Real.log_le_log_iff (exp_pos _) ep,Real.log_exp,Real.sqrt_eq_rpow,neg_mul]
    exact neg_le.mp bi
  refine ⟨r,rg,?_,?_⟩
  · intro P T a p cap g
    exact win.single _ (layout_single (by omega) geom.2.2.1.le small.le p cap g)
  intro P Q T a p q cap g v
  have s := layout_pair (by omega) geom.2.2.1.le small.le p q cap g v ci.le
  have y := win.pair _ s xp (tilt_nn ..) (pair_tag (by omega) small.le P Q T a).2.1 d
  have nn : 0 ≤ tail (x i) (b i) r := by
    rw [← plain_ev _ hb]
    exact (law_tail_bounds ..).1
  exact y.trans (mul_le_mul_of_nonneg_left (u a p q cap) (by positivity))

#print axioms choice_window
end CountGate

end Response.Zigzag.Replica.FibreRepair
