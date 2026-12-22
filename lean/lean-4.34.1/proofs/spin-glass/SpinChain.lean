module

public import ChainOrder
public import GaussianFloor
@[expose] public section

/-!
# The finite Gaussian chain, with a fixed arbitrary prior

The only analytic input is FiniteField.Positive. Each site is a Boolean
spin, converted to a sign. The disorder coordinates are ordered pairs
of sites. Only entries above the diagonal appear in the energy.
-/

namespace SpinChain
open MeasureTheory Real FiniteField GaussianFloor ChainOrder
noncomputable section

abbrev Spin (L : ℕ) := Fin L → Bool
abbrev Edge (L : ℕ) := Fin L × Fin L

variable {L : ℕ}

def sign (x : Spin L) (i : ℕ) : ℝ :=
  if h : i < L then (if x ⟨i, h⟩ then 1 else -1) else 1

def site (z : Spin L × Spin L) (i : ℕ) : ℝ := sign z.1 i * sign z.2 i

def bond (x : Spin L) (e : Edge L) : ℝ := sign x e.1 * sign x e.2

def dist (periodic : Bool) (e : Edge L) : ℕ :=
  let k := e.2.val - e.1.val
  if periodic then min k (L-k) else k

def amplitude (periodic : Bool) (β σ : ℝ) (e : Edge L) : ℝ :=
  if e.1 < e.2 then β * (dist periodic e : ℝ)^(-σ) else 0

def overlap (z : Spin L × Spin L) : ℝ := meanOn (site z) 0 L

/-- The two-replica expectation, with independent standard Gaussians
on each ordered pair and unused lower-triangular entries. -/
def expect (periodic : Bool) (β σ : ℝ) (p : Spin L → ℝ)
    (f : Spin L × Spin L → ℝ) : ℝ :=
  annealed p bond (amplitude periodic β σ) f

def energy (periodic : Bool) (σ : ℝ) (g : Edge L → ℝ) (x : Spin L) : ℝ :=
  ∑ e : Edge L with e.1 < e.2,
    (dist periodic e : ℝ)^(-σ) * g e * sign x e.1 * sign x e.2

/-- Equivalence with weights proportional to p(x) exp(β energy(g,x)),
where the energy sums over i < j exactly once. -/
theorem expect_energy (periodic : Bool) (β σ : ℝ) (p : Spin L → ℝ)
    (f : Spin L × Spin L → ℝ) :
    expect periodic β σ p f =
      ∫ g, pair (Covariance.law p (energy periodic σ g) β) f ∂std (Edge L) := by
  have h (g : Edge L → ℝ) : tilt p bond 1 (diag (amplitude periodic β σ) g) =
      Covariance.law p (energy periodic σ g) β := by
    have hr : Covariance.ray p
        (fun x => ∑ e, diag (amplitude periodic β σ) g e * bond x e) 1 =
        Covariance.ray p (energy periodic σ g) β := by
      funext x
      rw [Covariance.ray, Covariance.ray, one_mul, energy, Finset.sum_filter, Finset.mul_sum]
      congr 2
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [diag_apply, amplitude, bond]
      split <;> ring
    unfold tilt Covariance.law Covariance.norm
    rw [hr]
  simp only [expect, annealed, h]

theorem abs_sign (x : Spin L) (i : ℕ) : |sign x i| = 1 := by
  unfold sign
  split_ifs <;> simp

theorem abs_site (z : Spin L × Spin L) (i : ℕ) : |site z i| = 1 := by
  rw [site, abs_mul, abs_sign, abs_sign, mul_one]

/-- Indicator of the integer interval from `s` through `s+n-1`. -/
def mask (s n i : ℕ) : ℝ := if i ∈ Finset.Ico s (s+n) then 1 else 0

private theorem mask_sum (f : ℕ → ℝ) {s n : ℕ} (hs : s+n ≤ L) :
    (∑ i : Fin L, mask s n i * f i) = ∑ i ∈ Finset.Ico s (s+n), f i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => mask s n i * f i)]
  have he : (Finset.range L).filter (fun i => i ∈ Finset.Ico s (s+n)) =
      Finset.Ico s (s+n) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  simp only [mask, ite_mul, one_mul, zero_mul, ← Finset.sum_filter, he]

private theorem mask_sq (s n i : ℕ) : mask s n i ^ 2 = mask s n i := by
  unfold mask
  split <;> simp

def tensor (a u z t : ℕ) (x : Spin L) (e : Edge L) : ℝ :=
  mask a u e.1 * mask z t e.2 * bond x e / √((u : ℝ) * t)

/-- The rectangle's normalized tensor has dot product exactly equal
to the product of the two interval overlaps. -/
theorem tensor_q {a u z t : ℕ} (ha : a+u ≤ L) (hz : z+t ≤ L) (x y : Spin L) :
    q (tensor a u z t) x y =
      meanOn (site (x,y)) a u * meanOn (site (x,y)) z t := by
  calc
    _ = ((∑ i : Fin L, mask a u i * site (x,y) i) *
        (∑ j : Fin L, mask z t j * site (x,y) j)) / (√((u : ℝ) * t))^2 := by
      rw [q, Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [tensor, bond, site]
      rw [show mask a u i * (sign x i * sign y i) * (mask z t j * (sign x j * sign y j)) =
        mask a u i ^ 2 * (sign x i * sign y i) * (mask z t j ^ 2 * (sign x j * sign y j))
        by rw [mask_sq, mask_sq]]
      ring
    _ = _ := by
      rw [sq_sqrt (by positivity), mask_sum _ ha, mask_sum _ hz]
      unfold meanOn
      ring

private theorem self_mean (x : Spin L) (s : ℕ) {n : ℕ} (hn : 0 < n) :
    meanOn (site (x,x)) s n = 1 := by
  have hh (i : ℕ) : site (x,x) i = 1 := by
    change sign x i * sign x i = 1
    rw [← sq, ← sq_abs, abs_sign, one_pow]
  simp [meanOn, hh, hn.ne']

theorem tensor_norm {a u z t : ℕ} (hu : 0 < u) (ht : 0 < t)
    (ha : a+u ≤ L) (hz : z+t ≤ L) (x : Spin L) :
    ∑ e, tensor a u z t x e ^ 2 = 1 := by
  simp only [sq]
  change q (tensor a u z t) x x = 1
  rw [tensor_q ha hz, self_mean _ _ hu, self_mean _ _ ht, one_mul]

variable {β σ : ℝ} {p : Spin L → ℝ}

theorem dist_le (periodic : Bool) {a r : ℕ} (e : Edge L)
    (ha : a ≤ e.1.val) (hr : e.2.val < r) (hlt : e.1 < e.2) :
    0 < dist periodic e ∧ dist periodic e ≤ r - a := by
  have h := e.2.isLt
  change e.1.val < e.2.val at hlt
  unfold dist
  dsimp only
  split <;> omega

private def signal (β σ : ℝ) (a u z t : ℕ) (e : Edge L) : ℝ :=
  β * ((z+t-a : ℕ) : ℝ)^(-σ) * mask a u e.1 * mask z t e.2

private theorem fits (periodic : Bool) (hb : 0 < β) (hσ : 0 ≤ σ)
    {a u z t : ℕ} (hs : a+u ≤ z) (e : Edge L) :
    signal β σ a u z t e ^ 2 ≤ amplitude periodic β σ e ^ 2 := by
  by_cases hi : e.1.val ∈ Finset.Ico a (a+u)
  · by_cases hj : e.2.val ∈ Finset.Ico z (z+t)
    · have h₁ := Finset.mem_Ico.mp hi
      have h₂ := Finset.mem_Ico.mp hj
      have hlt : e.1 < e.2 := show e.1.val < e.2.val by omega
      have hd := dist_le periodic e h₁.1 h₂.2 hlt
      have hx : (0 : ℝ) < dist periodic e := by exact_mod_cast hd.1
      have hy : (dist periodic e : ℝ) ≤ ((z+t-a : ℕ) : ℝ) := by exact_mod_cast hd.2
      have hz := rpow_le_rpow_of_nonpos hx hy (neg_nonpos.mpr hσ)
      simp only [signal, mask, ite_eq_left hi, ite_eq_left hj, mul_one, amplitude,
        ite_eq_left hlt]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hz hb.le) 2
    · simp [signal, mask, hj, sq_nonneg]
  · simp [signal, mask, hi, sq_nonneg]

private theorem scaled {a u z t : ℕ} (hu : 0 < u) (ht : 0 < t) (x : Spin L) (e : Edge L) :
    signal β σ a u z t e * bond x e =
      (β * ((z+t-a : ℕ) : ℝ)^(-σ) * √((u : ℝ) * t)) * tensor a u z t x e := by
  have hs : 0 < √((u : ℝ) * t) := by positivity
  unfold signal tensor
  field_simp

/-- `eq:cross` for the actual couplings, disorder and two replicas. -/
theorem rectangle (H : Positive) (periodic : Bool) (hb : 0 < β) (hσ : 0 ≤ σ)
    (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x ≠ 0)
    {a u z t : ℕ} (hu : 0 < u) (ht : 0 < t) (hs : a+u ≤ z) (hz : z+t ≤ L) :
    expect periodic β σ p
      (fun w => BlockLoss.neg (meanOn (site w) a u * meanOn (site w) z t)) ≤
      Scales.D (β * ((z+t-a : ℕ) : ℝ)^(-σ) * √((u : ℝ) * t)) := by
  have ha : a + u ≤ L := by omega
  have hm : (0 : ℝ) < ((z+t-a : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < z+t-a by omega)
  have he : (fun w : Spin L × Spin L =>
      BlockLoss.neg (meanOn (site w) a u * meanOn (site w) z t)) =
      negQ (tensor a u z t) := by
    funext w
    rw [BlockLoss.neg, negQ, tensor_q ha hz, max_comm]
  rw [he]
  exact GaussianFloor.extract H hp hn (fits periodic hb hσ hs)
    (scaled hu ht) (fun x => (tensor_norm hu ht ha hz x).le) (by positivity)

/-- The threshold precedes the volume, the choice of free or periodic
distance, and even the choice of arbitrary nonnegative, nonzero weights.
The weights need not be normalized. -/
theorem uniform_order (H : Positive) {ε : ℝ} (hσ : 0 ≤ σ) (hu : σ < 1) (he : 0 < ε) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (L : ℕ), 0 < L → ∀ (periodic : Bool) (p : Spin L → ℝ),
      (∀ x, 0 ≤ p x) → (∑ x, p x ≠ 0) →
      1 - ε < expect periodic β σ p (fun w => |overlap w|) ∧
      expect periodic β σ p (fun w => |overlap w|) ≤ 1 ∧
      1 - ε < expect periodic β σ p (fun w => overlap w ^ 2) ∧
      expect periodic β σ p (fun w => overlap w ^ 2) ≤ 1 := by
  obtain ⟨β₀, hb⟩ := ChainOrder.uniform_order.{0} hσ hu he
  refine ⟨max 1 β₀, ?_⟩
  intro β hβ L hL periodic p hp hn
  have hpos : 0 < β := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hβ)
  let : MeasurableSpace (Spin L) := ⊤
  let : MeasurableSingletonClass (Spin L) := ⟨fun _ => trivial⟩
  obtain ⟨ν, hν, htest⟩ := replica_law hp hn bond (amplitude periodic β σ)
  have hpair : PairBound ν site β σ L := by
    intro a u z t h₁ h₂ hs hz
    rw [htest]
    exact rectangle H periodic hpos hσ hp hn h₁ h₂ hs hz
  have hmeas (i : ℕ) (_ : i < L) : Measurable (fun w : Spin L × Spin L => site w i) :=
    measurable_of_countable _
  have hsite (w : Spin L × Spin L) (i : ℕ) (_ : i < L) := abs_site w i
  obtain ⟨habs, hsq, hsq'⟩ := hb β (le_trans (le_max_right _ _) hβ) L hL
    ν site hmeas hsite hpair
  have hdef : deficit ν site 0 L = 1 - expect periodic β σ p (fun w => |overlap w|) := by
    change (∫ w, 1 - |overlap w| ∂ν) = _
    rw [integral_sub (integrable_const _) Integrable.of_finite, htest (fun w => |overlap w|)]
    simp only [integral_const, probReal_univ, one_smul]
    rfl
  have hnn : 0 ≤ deficit ν site 0 L :=
    integral_nonneg (fun w => sub_nonneg.mpr (mean_bound hsite (by omega : 0+L ≤ L) hL w))
  have heq : (∫ w, meanOn (site w) 0 L ^ 2 ∂ν) =
      expect periodic β σ p (fun w => overlap w ^ 2) := htest _
  rw [heq] at hsq hsq'
  exact ⟨by linarith, by linarith, hsq, hsq'⟩

end

end SpinChain
