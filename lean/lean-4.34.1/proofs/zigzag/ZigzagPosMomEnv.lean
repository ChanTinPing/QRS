module

public import ZigzagPosMomPairLayout
@[expose] public section

/-! Uniform envelope mass bound with the envelope kept explicit;
the common count event must be applied before this estimate. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
section
variable {x b k : ℕ → ℕ} {δ : ℝ} {Θ : ℕ → ℝ}

theorem zcap_order (h : Peak x b (1+δ)) (hk : OrderAt x (fun i => (k i:ℝ)) 1) :
    OrderAt x (fun i => zcap (x i) (b i) (k i)) (-δ) := by
  have a := (OrderAt.fixed h.large zero_lt_one).add
    ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<4)).mul (h.small.nat 2)) h.large
  simpa only [zcap,mul_zero,zero_add,max_self,add_zero] using (topTilt_order h hk).mul a

theorem fcap_order (h : Peak x b (1+δ)) (hk : OrderAt x (fun i => (k i:ℝ)) 1)
    (he : OrderAt x Θ (-1)) :
    OrderAt x (fun i => fcap (x i) (b i) (k i) (Θ i)) (-1) := by
  have a := edgeCap_order h (zcap_order h hk)
  rw [neg_add_cancel,zero_sub] at a
  have r := ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)).mul he).add
    ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<4)).mul a) h.large
  simpa only [fcap,zero_add,max_self] using r

theorem drift_order (h : Peak x b (1+δ)) : OrderAt x (fun i => driftCap (x i)) (2/3) := by
  simpa only [driftCap,mul_one] using (OrderAt.base h.large).power ((2:ℝ)/3)
end

def pairExponent {x : ℕ} (b k : ℕ) (P Q : Finset (Block x)) (T : ℝ) (a : Fin x → Bool × Bool) :=
  let R := internal P ∪ internal Q
  (-(R.card:ℝ))*log 2-T*R.card+((ER.pairs x).card:ℝ)*T^2/2+
    highMarkedExponent (topBlocks P b ∪ topBlocks Q b) k b a

theorem envelope_mean {x b k : ℕ} (P Q : Finset (Block x)) (T : ℝ) (a : Fin x → Bool × Bool)
    (hb : 3 ≤ b) :
    let m := markedPair b k P Q T a
    finiteMean (m.envelope sets) = exp (fairIntensity (probs b k a true)+fairIntensity (probs b k a false))*
      taggedEnvelopeMass m.forced m.field m.tag := by
  intro m
  change finiteMean (term true m) = _
  rw [finiteMean,term_total true m hb,normal,mul_right_comm,mul_div_cancel_right₀ _ (by positivity)]
  congr 2
  change fairIntensity (probs b k a true)-(∑ e ∈ ER.pairs x, highSideField T (probs b k a true) e)/2+
    (fairIntensity (probs b k a false)-(∑ e ∈ ER.pairs x, highSideField T (probs b k a false) e)/2)+
    (∑ e ∈ ER.pairs x, (highSideField T (probs b k a true) e+highSideField T (probs b k a false) e))/2 = _
  rw [sum_add_distrib]
  ring

set_option maxHeartbeats 1000000 in
theorem envelope_upper {x b k : ℕ → ℕ} {δ ε : ℝ} {Θ : ℕ → ℝ}
    (h : Peak x b (1+δ)) (hk : OrderAt x (fun i => (k i:ℝ)) 1) (he : OrderAt x Θ (-1))
    (lo : 0 < δ) (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ {P Q : Finset (Block (x i))} {T : ℝ} (a : Fin (x i) → Bool × Bool),
      Shape P (b i) (k i) → Shape Q (b i) (k i) → |T| ≤ Θ i →
      finiteMean ((markedPair (b i) (k i) P Q T a).envelope sets) ≤
        exp (pairExponent (b i) (k i) P Q T a+ε) := by
  have hz := zcap_order h hk
  have hU := (OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)).mul hz
  rw [zero_add] at hU
  have hC := edgeCap_order h (hz.nat 2)
  rw [show (2:ℕ)*(-δ)+δ-1 = -1-δ by norm_num;ring] at hC
  have zs := hz.smaller (OrderAt.fixed h.large (by norm_num : (0:ℝ)<1/2)) h.large (by linarith)
  have ep' : 0 < ε/2 := by positivity
  have env := taggedEnvelope_formula_window h hU (fcap_order h hk he) (by linarith) (by linarith)
    (by linarith) (by linarith) (show (0:ℝ)<2 by norm_num) ep'
  filter_upwards [peak_geometry h,zs,env,highEdgeRemainder_window h hC he lo ep'] with
    i geo small ev r P Q T a p q cap
  let m := markedPair (b i) (k i) P Q T a
  let z := overlapLabelProb (probs (b i) (k i) a true) (probs (b i) (k i) a false)
  have hb : 2 ≤ b i := by omega
  have hx := geo.2.2.1.le
  obtain ⟨f,g,d⟩ := twoPlacements_forcing_bounds p.dis q.dis p.cap q.cap
  obtain ⟨_,t,u⟩ := pair_tag hb small.le P Q T a
  have c := ev m.forced f g (2*b i) (by push_cast;rfl) d m.field m.tag
    (fun _ he => pair_field hb hx cap P Q a he) (fun s => ⟨(tilt_nn ..).trans (t s),u s⟩)
  have bound (j : Label (x i) (b i)) : |z j| ≤ zcap (x i) (b i) (k i)^2 := by
    obtain ⟨a,b⟩ := prod_prob (k:=k i) hb a j
    rw [abs_of_nonneg a]
    exact b
  have d' := r m.forced T z f g cap (fun _ he => edgeCap_le bound (sq_nonneg _) he hb hx)
  have eq := highTaggedEffectiveExponent_pair P Q (k i) a p.dis q.dis p.cap q.cap hb small.le T
  rw [envelope_mean P Q T a (by omega)]
  apply (log_le_iff_le_exp (mul_pos (exp_pos _) (taggedEnvelope_positive ..))).mp
  rw [log_mul (exp_pos _).ne' (taggedEnvelope_positive ..).ne',log_exp]
  change taggedEffectiveExponent m.forced m.field m.tag + fairIntensity (probs (b i) (k i) a true) +
    fairIntensity (probs (b i) (k i) a false) = pairExponent (b i) (k i) P Q T a+
      highEdgeRemainder m.forced T z at eq
  linarith only [eq,(le_abs_self _).trans c.1,(le_abs_self _).trans d']

#print axioms envelope_upper
end CountGate

end Response.Zigzag.Replica.FibreRepair
