module

public import FVCondition
public import FVCompare
public import FVStep
@[expose] public section

/-!
# Local comparison inside the finite chain

Coordinates of the two subintervals are embedded into the physical
upper triangular array. The two separation conditions certify that
both ways around the ring are at least as long as the cut-off.
-/

namespace FVRectangle
open MeasureTheory Real SpinChain FiniteField ChainOrder
open FVTerminal (gibbs iid offset offset_strict)
open FVCondition (condition block)
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {L s n a m z k : ℕ}
    {β σ τ C r : ℝ} {p : Spin L → ℝ}

def embed (hm : a + m ≤ L) (hk : z + k ≤ L) (e : Fin m × Fin k) : Edge L :=
  (offset hm e.1, offset hk e.2)

theorem inj (hm : a + m ≤ L) (hk : z + k ≤ L) :
    Function.Injective (embed hm hk) := by
  intro i j h
  exact Prod.ext ((offset_strict hm).injective (congrArg Prod.fst h))
    ((offset_strict hk).injective (congrArg Prod.snd h))

theorem distance (per : Bool) (he : s+n ≤ L) (ha : s ≤ a) (haz : a+m ≤ z)
    (hz : z+k ≤ s+n) (hl : (a:ℝ) + m + r ≤ z) (hu : (z:ℝ) + k + r ≤ (n:ℝ) + a)
    (e : Fin m × Fin k) (hm : a+m ≤ L) (hk : z+k ≤ L) :
    (embed hm hk e).1 < (embed hm hk e).2 ∧
    r ≤ dist per (embed hm hk e) ∧ dist per (embed hm hk e) ≤ n := by
  let i := a + e.1.val
  let j := z + e.2.val
  have hi : a ≤ i ∧ i < a+m := by unfold i; omega
  have hj : z ≤ j ∧ j < z+k := by unfold j; omega
  have hij : i < j := by omega
  have h₀ : (embed hm hk e).1 < (embed hm hk e).2 := hij
  have h₁ : r ≤ ((j-i:ℕ):ℝ) := by
    have h' : (i:ℝ) ≤ a + (m:ℝ) := by exact_mod_cast hi.2.le
    have h'' : (z:ℝ) ≤ j := by exact_mod_cast hj.1
    rw [Nat.cast_sub hij.le]; linarith
  have h₂ : r ≤ ((L-(j-i):ℕ):ℝ) := by
    have h' : (j:ℝ) ≤ z + (k:ℝ) := by exact_mod_cast hj.2.le
    have h'' : (a:ℝ) ≤ i := by exact_mod_cast hi.1
    have h''' : (n:ℝ) ≤ L := by exact_mod_cast (show n ≤ L by omega)
    rw [Nat.cast_sub (by omega : j-i ≤ L), Nat.cast_sub hij.le]; linarith
  refine ⟨h₀, ?_⟩
  change r ≤ ((if per then min (j-i) (L-(j-i)) else j-i : ℕ):ℝ) ∧
    (if per then min (j-i) (L-(j-i)) else j-i : ℕ) ≤ n
  split
  · rw [Nat.cast_min]
    exact ⟨le_min h₁ h₂, (min_le_left _ _).trans (by omega)⟩
  · exact ⟨h₁, by omega⟩

def vec (h : a + m ≤ L) (x : Spin L) (i : Fin m) := sign x (offset h i)

theorem dot (h : a+m ≤ L) (w : Spin L × Spin L) :
    (Fintype.card (Fin m) : ℝ)⁻¹ * ∑ i : Fin m, vec h w.1 i * vec h w.2 i =
      meanOn (site w) a m := by
  rw [meanOn, Fintype.card_fin, div_eq_inv_mul, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel_left]
  exact congrArg (fun t : ℝ => (m:ℝ)⁻¹*t)
    (Fin.sum_univ_eq_sum_range (fun i => site w (a+i)) m)

theorem rectangle (per : Bool) (hb : 0 < β) (hs : 0 ≤ σ)
    (hc : FVCompare.Crossing ν τ C) (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x ≠ 0)
    (he : s+n ≤ L) (ha : s ≤ a) (haz : a+m ≤ z) (hz : z+k ≤ s+n)
    (hm : 0 < m) (hk : 0 < k) (hr : 0 < r)
    (hl : (a:ℝ) + m + r ≤ z) (hu : (z:ℝ) + k + r ≤ (n:ℝ) + a) :
    (∫ g, pair (gibbs per β σ p g)
        (fun w => BlockLoss.neg (meanOn (site w) a m * meanOn (site w) z k))
        ∂iid ν (Edge L)) ≤
      Scales.D (τ * (β * (n:ℝ)^(-σ)) * √((m:ℝ)*k)) +
        C * ((m:ℝ)*k) * (β * r^(-σ))^3 := by
  have hm' : a+m ≤ L := by omega
  have hk' : z+k ≤ L := by omega
  have hN : 0 < n := by omega
  let e := embed hm' hk'
  let c (i : Fin m × Fin k) := amplitude per β σ (e i)
  have hfit (i : Fin m × Fin k) :
      β * (n:ℝ)^(-σ) ≤ c i ∧ c i ≤ β * r^(-σ) := by
    obtain ⟨hij,hlo,hhi⟩ := distance per he ha haz hz hl hu i hm' hk'
    unfold c e
    rw [amplitude,ite_eq_left hij]
    exact ⟨mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (hr.trans_le hlo)
        (by exact_mod_cast hhi) (neg_nonpos.mpr hs)) hb.le,
      mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hr hlo (neg_nonpos.mpr hs)) hb.le⟩
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  apply condition (inj hm' hk') hp hn
  intro q hq hq'
  have ht := hc q (vec hm') (vec hk') hq hq' (fun x i => abs_sign x _)
    (fun x i => abs_sign x _) c (β * (n:ℝ)^(-σ)) (β * r^(-σ)) (by positivity) hfit
  simp only [dot] at ht
  simp only [Fintype.card_fin] at ht
  have hg (w : Spin L × Spin L) :
      BlockLoss.neg (meanOn (site w) a m * meanOn (site w) z k) =
      max (-(meanOn (site w) a m * meanOn (site w) z k)) 0 := max_comm _ _
  simp only [hg]
  exact ht

end
end FVRectangle
