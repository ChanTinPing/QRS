module

public import ZigzagMenuRates
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.MenuAnchor
open Tilt Residue FibreRepair Profile
variable {n a b x k s : ℕ} {G : Graph n} {q : ℕ × ℕ} {f : ℕ → ℕ}
  {u A B : ℕ → ℕ} {δ d w v ε D : ℝ}

theorem Rates.fits (h : Rates n a b D w) (hs : (s:ℝ) ≤ D) :
    1000*s*a+b ≤ n := by
  exact_mod_cast (show 1000*(s:ℝ)*a+b ≤ n by
    linarith only [h.small,mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) a)])

theorem Rates.compare (h : Rates n a b D w) (hk : narrow n a k)
    (hr : |(k:ℝ)-center n a| ≤ D) (hs : (s:ℝ) ≤ D)
    (hq : Dimensions n a k (s,0))
    (hf : Shape a (sites n a (s,0)) (colors k (s,0)) (saddle n a k (s,0)) f) :
    |topPoissonMean (sites n a (s,0)) (f (a-1)) b -
       price n a b^2 * expected n b| ≤ w := by
  have he := h.fits hs
  rw [mul_assoc] at he
  have hx : sites n a (s,0) = n-s*a := by simp [sites,remnant]
  have ht : ((n-sites n a (s,0):ℕ):ℝ) ≤ D*a := by
    rw [hx,Nat.sub_sub_self (by omega),Nat.cast_mul]
    gcongr
  obtain ⟨hu,hv⟩ := shrink_bound (b:=b) h.pos (by omega) (by omega) ht
  have hl := hv.trans (mul_le_mul_of_nonneg_right h.mean h.base.le)
  have hp : price n a b * expected n b = topCount n a (center n a) 0 :=
    div_mul_cancel₀ _ h.base.ne'
  rw [topPoissonMean_expected]
  refine (square_shift h.base (by linarith only [hl]) hu hv h.price_pos
    (Nat.cast_nonneg _) ?_ h.shift).trans h.error
  rw [hp]
  exact count_adjust hk h.segment hq (by unfold Tilt.fits;rw [mul_assoc];omega) hf hr hs

def bump (n a b : ℕ) := price n a b * expected n b + offset n a b
def tilt (n a b : ℕ) := price n a b * √(expected n b)

theorem Rates.adjusted (h : Rates n a b D w) :
    bump n a b ≤ -(tilt n a b)^2/2 + w := by
  rw [tilt,mul_pow,sq_sqrt h.base.le,bump,offset]
  rw [neg_mul,← sub_eq_add_neg]
  exact (offset_upper h.price_pos.le h.price_le h.base.le).trans (add_le_add_right h.cube _)

#print axioms Rates.compare
#print axioms Rates.adjusted
end Response.Zigzag.Replica.MenuAnchor
