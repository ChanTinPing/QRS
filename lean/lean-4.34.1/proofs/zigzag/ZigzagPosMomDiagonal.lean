module

public import ZigzagPosMomBackDrift
@[expose] public section

/-! On the diagonal the full mark expansion is only needed
through its coarse error of order xβ², negligible against √S. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate

theorem diagonal_mass {x b k : ℕ} (P : Finset (Block x)) (hb : 0 < b) (hk : 0 < k)
    (small : topTilt x k b < 1) (E : ℝ)
    (h : log (highPairMarkRatio P k b) ≤ topPoissonMean x k b+E) :
    highMarkedMass P k b ≤ exp E*(1-topTilt x k b)^k := by
  let β := topTilt x k b
  let S := topPoissonMean x k b
  have p : 0 < 1-β := sub_pos.mpr small
  have mp : 0 < highMarkedMass P k b := highMarkMean_exp_pos hb _
  have rp : 0 < highPairMarkRatio P k b := div_pos mp (pow_pos p _)
  have a : (1-β)^k ≤ exp (-S) := by
    have z : S = β*k := by unfold β topTilt S;rw [div_mul_cancel₀ _ (by exact_mod_cast hk.ne')]
    rw [z,show -(β*k) = (k:ℝ)*(-β) by ring,exp_natCast_mul]
    exact pow_le_pow_left₀ p.le (by linarith only [Real.add_one_le_exp (-β)]) _
  have r := (log_le_iff_le_exp rp).mp h
  unfold highPairMarkRatio at r
  rw [Nat.mul_comm 2 k,pow_mul,sq] at r
  have y := (div_le_iff₀ (mul_pos (pow_pos p k) (pow_pos p k))).mp r
  refine y.trans ?_
  change exp (S+E)*((1-β)^k*(1-β)^k) ≤ _
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (pow_pos p _).le
  exact (mul_le_mul_of_nonneg_left a (exp_pos _).le).trans_eq (by rw [← exp_add];congr 1;ring)

theorem diagonal_window {x b k : ℕ → ℕ} {δ : ℝ}
    (h : Peak x b (1+δ)) (hk : OrderAt x (fun i => (k i:ℝ)) 1) (lo : 1/3 < δ) :
    ∀ᶠ i in atTop, ∀ {P : Finset (Block (x i))}, Shape P (b i) (k i) →
      highMarkedMass (topBlocks P (b i)) (k i) (b i) ≤
        exp (1+3*x i*(topTilt (x i) (k i) (b i))^2)*(1-topTilt (x i) (k i) (b i))^(k i) := by
  have z := topTilt_order h hk
  have s := z.smaller (OrderAt.fixed h.large zero_lt_one) h.large (by linarith)
  have bg : ∀ᶠ i in atTop, 2 ≤ b i := (peak_geometry h).mono fun _ g => by omega
  have p := highPairMarkRatio_expansion_window h.large (OrderAt.base h.large) h.small bg z lo zero_lt_one
  filter_upwards [peak_geometry h,hk.pos,p,s] with i geo kp q small P t
  let A := topBlocks P (b i)
  have hb : 0 < b i := by omega
  have ky : 0 < k i := by exact_mod_cast kp
  have size : ∀ U ∈ A ∪ A, U.card = b i := by
    rw [Finset.union_self]
    exact fun _ hu => (mem_filter.mp hu).2
  have e := (le_abs_self _).trans (q A A t.topDis t.topDis t.top t.top ky size)
  rw [Finset.union_self] at e
  have c := highMark_coarse_algebra geo.1 ky hb A A t.topDis t.top size
  apply diagonal_mass _ hb ky small
  linarith only [e,c]

#print axioms diagonal_window
end CountGate

end Response.Zigzag.Replica.FibreRepair
