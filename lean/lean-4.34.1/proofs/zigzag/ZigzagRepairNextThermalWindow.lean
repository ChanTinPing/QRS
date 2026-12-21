module

public import ZigzagRepairNextThermal
@[expose] public section

/-! Uniform version of the single-mass estimate on the ambient
graph, with the intensity determined by the smaller residue. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness
open Filter
open scoped Topology
variable {x f : ℕ} {V : Block n} {P : Finset (Block n)} {θ β H v : ℝ}


theorem poisson_rate {x k b : ℕ → ℕ} {d : ℝ} (g : Peak x b d)
    (hk : OrderAt x (fun i => (k i:ℝ)) 1) :
    OrderAt x (fun i => topPoissonMean (x i) (k i) (b i)) (2-d) := by
  have e := (hk.nat 2).div g.amount
  norm_num at e
  exact e.cong (Eventually.of_forall fun i => (topPoissonMean_expected (x i) (k i) (b i)).symm)

theorem taylor_window {x k b : ℕ → ℕ} {d : ℝ} (g : Peak x b d)
    (hk : OrderAt x (fun i => (k i:ℝ)) 1) (hd : 3/2 < d) :
    ∀ᶠ i in atTop, ∀ v : ℝ, 0 ≤ v → v ≤ 2 →
      let t := v * topTilt (x i) (k i) (b i)
      |exp (-t) - (1-t+t^2/2)| * expected (x i) (b i) ≤ 1 := by
  have β : OrderAt x (fun i => topTilt (x i) (k i) (b i)) (1-d) := by
    simpa only [topTilt,show 2-d-1=1-d by ring] using (poisson_rate g hk).div hk
  obtain ⟨C,cp,law⟩ := exp_quadratic_error
  obtain ⟨δ,dp,valid⟩ := Metric.eventually_nhds_iff.mp law
  have Z := (OrderAt.fixed g.large (by norm_num : (0:ℝ)<2)).mul β
  have r := ((OrderAt.fixed g.large cp).mul (Z.nat 3)).mul g.amount
  filter_upwards [Z.smaller (OrderAt.fixed g.large dp) g.large (by linarith),β.pos,
    r.smaller (OrderAt.fixed g.large zero_lt_one) g.large (by norm_num;linarith)]
      with i z p m v vp vu t
  have le : t ≤ 2*topTilt (x i) (k i) (b i) := mul_le_mul_of_nonneg_right vu p.le
  have tn : 0 ≤ t := mul_nonneg vp p.le
  have e := valid (y:=-t) (by rw [Real.dist_eq,sub_zero,abs_neg,abs_of_nonneg tn]; exact le.trans_lt z)
  rw [abs_neg,abs_of_nonneg tn,neg_sq,←sub_eq_add_neg] at e
  have pos : 0 ≤ expected (x i) (b i) := by unfold expected; positivity
  exact (mul_le_mul_of_nonneg_right (e.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ tn le 3) cp.le)) pos).trans m.le

set_option maxHeartbeats 1100000 in
theorem thermal_window {n x k b : ℕ → ℕ} {a d p : ℝ}
    (h : Peak n b a) (g : Peak x b d) (hx : OrderAt n (fun i => (x i:ℝ)) 1)
    (hk : OrderAt x (fun i => (k i:ℝ)) 1)
    (ht : OrderAt n (fun i => topTilt (x i) (k i) (b i)) p)
    (ha : 6/5 < a) (hd : 3/2 < d) (pneg : p < 0) (phase : a+p < 6/5)
    (close : a+2*p < 1) (triple : 2*a+3*p < 2) :
    ∀ᶠ i in atTop, ∀ (P : Finset (Block (n i))) (V : Block (n i)) (f : ℕ),
      OnResidue P V (x i) (b i) (k i) f → ∀ v : ℝ, 0 ≤ v → v ≤ 2 →
        thermal P V (x i) (b i) (k i) f v := by
  let Z i := 2*topTilt (x i) (k i) (b i)
  let E i := 32*((b i:ℝ)^2/(x i:ℝ))
  have hz : OrderAt n Z p := by
    simpa only [Z,zero_add] using (OrderAt.fixed h.large (show (0:ℝ)<2 by norm_num)).mul ht
  have hh : OrderAt n E (-1) := by
    simpa only [E,mul_zero,zero_sub,zero_add] using
      (OrderAt.fixed h.large (show (0:ℝ)<32 by norm_num)).mul ((h.small.nat 2).div hx)
  have w := single_taggedGraphMass_window h hz hh ha pneg phase close triple
    (show (0:ℝ)<1 by norm_num) zero_lt_one
  filter_upwards [w,taylor_window g hk hd,g.lt,g.big.eventually (eventually_ge_atTop 2),
    hk.pos,ht.pos] with i law err lt hb kp bp P V f q v vp vu
  have h₂ : 2 ≤ b i := by exact_mod_cast hb
  refine thermal_of_approx q h₂ lt.le (by exact_mod_cast kp) vp vu ?_ (err v vp vu)
  intro θ γ
  refine law P q.dis q.cap (by simpa only [one_mul] using internal_card_bound q.dis q.cap)
    (b i) (by simp) (internal_degree_bound q.dis q.cap) _ _ ?_ ?_
  · intro e _
    unfold patch
    split
    · have a := lowSingleField_le (h₂.trans lt.le) (by omega : 1 ≤ b i)
        q.edge_le (q.top_le (by omega)) zero_lt_one
      unfold θ E
      rw [abs_mul,abs_of_nonneg vp]
      linarith only [a,mul_le_mul_of_nonneg_right vu
        (abs_nonneg (lowSingleField (x i) (k i) (b i) f 1))]
    rw [abs_zero]
    unfold E
    positivity
  intro s
  have z : γ ≤ Z i := mul_le_mul_of_nonneg_right vu bp.le
  unfold residueTagProb
  split
  · exact ⟨mul_nonneg vp bp.le,tag_discount z⟩
  exact ⟨le_rfl,tag_discount ((mul_nonneg vp bp.le).trans z)⟩

#print axioms thermal_window
end Witness

end Response.Zigzag.Replica.FibreRepair
