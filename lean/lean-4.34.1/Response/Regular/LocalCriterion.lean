module

public import Response.Regular.ScaleReady
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

def hardPair {C : Type*} (a : Labels C) := a.1.isSome && a.2.isSome

def rareRow {C : Type*} [Fintype C] (H : Labels C → Labels C → ℝ) (a : Labels C) :=
  decide (out H a < rareCut (Fintype.card C))

/-- Warning II (1) conditional only on the weighted local estimate for
the concrete directional test, after imposing the original hypotheses. -/
def LocalCriterion (C : Type*) [Fintype C] [DecidableEq C] (d : ℕ) (p η t : ℝ) : Prop :=
  ∀ (ν : TwoWords C d → ℝ) (H : Labels C → Labels C → ℝ),
    PortLaw ν wordPorts H → (∀ x, 0 ≤ ν x) → Coupling p ν →
    (∀ a b, H a b = H b a) →
    (∀ i j : C, fiber centres ν (some i,some j) ≤ η/((Fintype.card C:ℝ)-1)) →
    let K := tensor (C:=C) (q p (Fintype.card C)) p
    (∑ x, cost (ν x) (pairedLaw p x)) ≤
      ((d+1:ℕ):ℝ)/2 * ∑ a, ∑ b, cost (H a b) (productTable K (pairPort p) a b) →
    localEstimate centres wordPorts ν (pairedLaw p) H K hardPair (rareRow H) t (pairPort p) →
    ν = pairedLaw p

theorem specialize_local {C : Type*} [Fintype C] [DecidableEq C] {d k : ℕ}
    (card : Fintype.card C = k) {p η t : ℝ} (he : 0 < η) (ht : 0 < t) (hb : t ≤ 1/2)
    (hk : 5 ≤ (k:ℝ)) (large : 1 ≤ log k)
    (fp : (1-k*p)*Z p k d = Y p k d) (hz : 0 < Z p k d)
    (hp : 0 < p) (small : k*p < 1) (hl : p < 1)
    (bl : Balanced k (d+1) p)
    (floor : 1/2 ≤ q p k) (kcap : (q p k/(1-p)^2)^2 ≤ 2)
    (comparison : PortComparison C d p)
    (squares : PortSquares C d p η)
    (ready : ScaleReady k (d+1) η t) :
    LocalCriterion C d p η t := by
  subst k
  intro ν H law pos c sym cutoff K feasible star
  have h : 0 < (Fintype.card C:ℝ) := by linarith
  have u : 0 < log (Fintype.card C) := by linarith
  have hq : 0 < q p (Fintype.card C) := by linarith
  have z : 0 < Z p (Fintype.card C) (d+1) := by rw [valid_step fp]; exact mul_pos hq hz
  have n : 0 < ((d+1:ℕ):ℝ) := by positivity
  have hm := paired_balance h bl z
  have j := tensor_range (C:=C) hp.le hl hq.le
  have g := comparison ν H law pos c feasible
  obtain ⟨_,m,b⟩ := squares ν H law pos c
  have a := (le_abs_self _).trans (m.trans (mul_le_mul_of_nonneg_left (b cutoff)
    (by norm_num : (0:ℝ) ≤ 2)))
  rw [← mul_assoc,← mul_assoc,show (2:ℝ)*4=8 by norm_num] at a
  have v : 0 < minimumMass (Fintype.card C) := by unfold minimumMass; positivity
  have ref (a : Labels C) : 0 < fiber (centres (d:=d)) (pairedLaw p) a := by
    have w := lt_of_lt_of_le v ((hm a).1.trans (hm a).2.1)
    linarith only [w]
  exact low_criterion (A:=8*cellScale (Fintype.card C) η) (τ:=rareCut (Fintype.card C)) centres (ports:=wordPorts) (J:=K) (μ:=pairPort p) hardPair (rareRow H)
    ht hb (by unfold rareCut; positivity) v (cutoff_scale hk) law sym
    (valid_ports fp hz (sub_pos.mpr hl).ne' hq.ne') (tensor_sym _ _)
    (fun i j' => (j i j').1) (fun i j' => (j i j').2.1.trans kcap)
    (fun i j' => (j i j').2.2.imp_right fun e => le_trans (by nlinarith) e)
    (fun _ e => le_of_lt (of_decide_eq_true e)) (fun i => (hm i).1)
    pos (paired_positive hp small z) ref (coupling_sum c z) (coupling_sum (independent_coupling z) z)
    n (by unfold cellScale; positivity) g a star ready.1 ready.2 feasible

end Response.Regular
