module

public import ZigzagPosMomBackRatio
@[expose] public section

/-! Undo the tilt on the common count by one copy of β. The
resulting deterministic ratio is applied to each marked square. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate

def undo {x : ℕ} (b k : ℕ) (G : Graph x) :=
  exp (topTilt x k b*(MarkedTerm.fullHits (sets (b:=b)) G-expected x b))

theorem undo_mean {x b k : ℕ} (m : Mark x b) (hb : 3 ≤ b) (L : ℝ)
    (nn : ∀ j, 0 ≤ reverseTag (topTilt x k b) m.tag j)
    (upper : -topTilt x k b*expected x b+log (rawMass true m.forced m.field
      (reverseTag (topTilt x k b) m.tag)) ≤ L+log (rawMass true m.forced m.field m.tag)) :
    finiteMean (fun G => m.weight sets G * undo b k G) ≤ exp L*finiteMean (m.envelope sets) := by
  let β := topTilt x k b
  let u := m.shifted (-β)
  have ne (j) : 0 ≤ u.tag j := nn j
  have point (G) : m.weight sets G * undo b k G ≤ exp (-β*expected x b)*u.envelope sets G := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (u.weight_le_envelope sets ne G) (exp_pos _).le)
    unfold u undo
    rw [MarkedTerm.weight_shift,← mul_assoc,← exp_add,mul_comm (m.weight sets G)]
    exact le_of_eq (by unfold β; congr 2;ring)
  have r := exp_le_exp.mpr upper
  rw [exp_add,exp_add,exp_log (rawMass_pos ..),exp_log (rawMass_pos ..)] at r
  unfold finiteMean
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((sum_le_sum (fun G _ => point G)).trans ?_) (by positivity)
  rw [← mul_sum]
  change exp _ * (∑ G, term true u G) ≤ exp L*∑ G, term true m G
  rw [term_total _ _ hb,term_total _ _ hb,mul_left_comm (exp L),mul_left_comm (exp (-β*expected x b))]
  exact mul_le_mul_of_nonneg_left r (normal_pos m).le

set_option maxHeartbeats 900000 in
theorem undo_window {x b k : ℕ → ℕ} {δ ε : ℝ} {Θ : ℕ → ℝ}
    (h : Peak x b (1+δ)) (hk : OrderAt x (fun i => (k i:ℝ)) 1)
    (he : OrderAt x Θ (-1)) (lo : 1/3 < δ) (hi : δ < 1) (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ {P : Finset (Block (x i))} {T : ℝ} {a : Fin (x i) → Bool × Bool},
      Shape P (b i) (k i) → |T| ≤ Θ i → Good (b i) (k i) a true → Good (b i) (k i) a false →
      let m := markedPair (b i) (k i) P P T a
      finiteMean (fun G => m.weight sets G*undo (b i) (k i) G) ≤
        exp (-(topPoissonMean (x i) (k i) (b i))/2+ε*scale (x i) (b i) (k i))*
          exp (pairExponent (b i) (k i) P P T a+1) := by
  have hz := zcap_order h hk
  have hU := (OrderAt.fixed h.large (by norm_num : (0:ℝ)<3)).mul hz
  rw [zero_add] at hU
  have c := (h.amount.mul (hz.nat 2)).smaller
    ((drift_order h).div (OrderAt.fixed h.large (by norm_num : (0:ℝ)<2))) h.large (by norm_num;linarith)
  have sm := hz.smaller (OrderAt.fixed h.large (by norm_num : (0:ℝ)<1/2)) h.large (by linarith)
  have rr := reverse_ratio h hk hU (fcap_order h hk he) lo hi ep
  filter_upwards [peak_geometry h,hk.pos,c,sm,rr,envelope_upper h hk he (by linarith) zero_lt_one]
    with i geom kp ci small ri u P T a p cap g w
  intro m
  have hb : 3 ≤ b i := by omega
  have hx := geom.2.2.1.le
  have s := layout_pair (by omega) hx small.le p p cap g w ci.le
  have fi : forceCount (b i) m.forced = k i := by
    have t := force_pair (by omega) p p
    rw [show topBlocks P (b i) ∪ topBlocks P (b i) = topBlocks P (b i) by simp,p.top] at t
    exact t
  have t := pair_tag (by omega) small.le P P T a
  have bn := tilt_nn (x i) (k i) (b i)
  have z : topTilt (x i) (k i) (b i) ≤ zcap (x i) (b i) (k i) :=
    le_mul_of_one_le_right bn (by linarith [sq_nonneg (b i:ℝ)])
  have tag := rev_bounds bn z t.2.1 t.2.2
  have d := rev_intensity (by omega) hx (by exact_mod_cast kp) small.le g w ci.le P T
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (u a p p cap) (exp_pos _).le)
  refine undo_mean m hb _ (fun j => (tag j).1) (ri m ?_ fi tag d)
  exact ⟨s.legal,s.size,s.degree,s.single,s.field,fun j =>
    ⟨(s.tag j).1,(s.tag j).2.trans (by linarith only [z,bn])⟩,s.centered⟩

#print axioms undo_window
end CountGate

end Response.Zigzag.Replica.FibreRepair
