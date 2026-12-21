module

public import SATEnergyRelayColumn
public import Mathlib.Topology.Algebra.InfiniteSum.Real
@[expose] public section

/-!
# Exact pointwise response of the physical relay to an entire test series

The stopped-arm coefficients act on every nonnegative bounded test
sequence, including the North-II witness. The equality is not just a
finite cutoff comparison: both order changes are justified by genuine
nonnegative summable weights. The random marked trajectory whose
conditional request mass uses this relay remains a separate input.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open Finset Response.SATSign.Schur

theorem nonnegative_finite_rows_exchange (f : ℕ → ℕ → ℝ)
    (hf : ∀ a b, 0 ≤ f a b) (hzero : ∀ a b, a < b → f a b = 0)
    (hS : Summable (fun a => ∑ b ∈ range (a+1), f a b)) :
    ∑' b, ∑' a, f a b = ∑' a, ∑ b ∈ range (a+1), f a b := by
  have hZ (a b : ℕ) (h : b ∉ range (a+1)) : f a b = 0 :=
    hzero a b (by simp only [mem_range] at h; omega)
  have hrow (a : ℕ) : Summable (f a) :=
    summable_of_hasFiniteSupport ((range (a+1)).finite_toSet.subset (fun b hb => by
      by_contra hnot
      exact hb (hZ a b hnot)))
  have hrows (a : ℕ) : (∑' b, f a b) = ∑ b ∈ range (a+1), f a b := tsum_eq_sum (hZ a)
  have hprod : Summable (Function.uncurry f) := (summable_prod_of_nonneg
    (fun z => hf z.1 z.2)).2 ⟨hrow,by simpa only [hrows] using hS⟩
  have hswap : Summable (Function.uncurry (fun b a => f a b)) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hprod
  have hcol (b : ℕ) : Summable (fun a => f a b) :=
    ((summable_prod_of_nonneg (fun z => hf z.2 z.1)).mp hswap).1 b
  exact (hprod.tsum_comm' hrow hcol).trans (tsum_congr hrows)

theorem waitMass_eq_zero_of_lt (p : ℝ) {a n : ℕ} (ha : a < n) : waitMass p n a = 0 := by
  simp [waitMass,binMass,Nat.choose_eq_zero_of_lt ha]

def localArmWeight (D : ℝ) (h : ℕ → ℝ) (a : ℕ) :=
  ∑ j ∈ range (a+1), waitMass D j a * h j

def localRelayRow (A D : ℝ) (h : ℕ → ℝ) (n : ℕ) :=
  ∑' a, waitMass A n a * localArmWeight D h a

theorem localArmWeight_range {D : ℝ} (hD : D ∈ Set.Icc 0 1) (h : ℕ → ℝ)
    (hh : ∀ j, h j ∈ Set.Icc 0 1) (a : ℕ) :
    localArmWeight D h a ∈ Set.Icc 0 D := by
  unfold localArmWeight
  have hn (j : ℕ) : 0 ≤ waitMass D j a := waitMass_nonneg hD.1 hD.2 _ _
  refine ⟨sum_nonneg (fun j _ => mul_nonneg (hn j) (hh j).1),?_⟩
  have hg := waitMass_generating D 1 a
  simp only [one_pow,mul_one,sub_add_cancel] at hg
  exact (sum_le_sum (fun j _ => mul_le_of_le_one_right (hn j) (hh j).2)).trans_eq hg

set_option maxHeartbeats 850000 in
theorem physical_relay_full_response {A D w : ℝ}
    (hA : A ∈ Set.Ioc 0 1) (hD : D ∈ Set.Ioc 0 1) (hw : w ∈ Set.Ico 0 1)
    (h : ℕ → ℝ) (hh : ∀ j, h j ∈ Set.Icc 0 1) :
    (∑' n, localRelayRow A D h n * w^n) =
      fieldC A D/(1-w*fieldV A D) *
        (∑' j, h j * ((fieldU A D+w*fieldC A D)/(1-w*fieldV A D))^j) := by
  let L := 1-A+A*w
  let W := localArmWeight D h
  have hL : L ∈ Set.Ico 0 1 := by
    refine ⟨add_nonneg (sub_nonneg.mpr hA.2) (mul_nonneg hA.1.le hw.1),?_⟩
    change 1-A+A*w < 1
    linarith only [mul_pos hA.1 (sub_pos.mpr hw.2)]
  have hW (a : ℕ) := localArmWeight_range ⟨hD.1.le,hD.2⟩ h hh a
  have hs : Summable (fun a => A*L^a*W a) :=
    Summable.of_nonneg_of_le (fun a => mul_nonneg (mul_nonneg hA.1.le (pow_nonneg hL.1 _)) (hW a).1)
      (fun a => mul_le_of_le_one_right (mul_nonneg hA.1.le (pow_nonneg hL.1 _)) ((hW a).2.trans hD.2))
      ((hasSum_geometric_of_lt_one hL.1 hL.2).summable.mul_left A)
  let F := fun a n => (waitMass A n a*w^n)*W a
  let G := fun a j => A*L^a*(waitMass D j a*h j)
  have hFs (a : ℕ) : ∑ n ∈ range (a+1), F a n = A*L^a*W a := by
    unfold F
    rw [← sum_mul,waitMass_generating]
  have hGs (a : ℕ) : ∑ j ∈ range (a+1), G a j = A*L^a*W a := (mul_sum _ _ _).symm
  have hF := nonnegative_finite_rows_exchange F (fun a n =>
    mul_nonneg (mul_nonneg (waitMass_nonneg hA.1.le hA.2 _ _) (pow_nonneg hw.1 _)) (hW a).1)
    (fun a n hlt => by simp [F,waitMass_eq_zero_of_lt A hlt]) (by simp only [hFs]; exact hs)
  have hG := nonnegative_finite_rows_exchange G (fun a j =>
    mul_nonneg (mul_nonneg hA.1.le (pow_nonneg hL.1 _))
      (mul_nonneg (waitMass_nonneg hD.1.le hD.2 _ _) (hh j).1))
    (fun a j hlt => by simp [G,waitMass_eq_zero_of_lt D hlt]) (by simp only [hGs]; exact hs)
  calc
    _ = ∑' n, ∑' a,F a n := by
      apply tsum_congr
      intro n
      unfold localRelayRow F W
      rw [← tsum_mul_right]
      exact tsum_congr (fun a => by ring)
    _ = ∑' a, A*L^a*W a := by simpa only [hFs] using hF
    _ = ∑' j, ∑' a,G a j := by simpa only [hGs] using hG.symm
    _ = _ := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro j
      have hh' (a : ℕ) : G a j = (A*L^a*waitMass D j a)*h j := by unfold G; ring
      rw [show (fun a => G a j) = (fun a => (A*L^a*waitMass D j a)*h j) from funext hh',tsum_mul_right]
      change (∑' a, A*(1-A+A*w)^a*waitMass D j a)*h j = _
      rw [(physical_relay_column hA hD hw j).tsum_eq]
      ring

#print axioms nonnegative_finite_rows_exchange
#print axioms physical_relay_full_response
end Response.SATModel.EnergyBridge
