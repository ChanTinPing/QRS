module

public import ZigzagExclSingle
public import ZigzagExclSlots
@[expose] public section

/-! The conditional first moment with the full top-class rebate.
The placement estimate can be used because the corrected product of block
weights is invariant under permutations of the residual sites. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica.Laplace
open Residue
variable {n a b : ℕ} {Y : Finset (Label n a)} {J : Finset (Label n b)}
  {s t : Label n b} {G : Graph n} {E : ER.Edges n} {r : ℝ}

variable {k : ℕ} {V : Block n} {P : Finset (Block n)}
  {e w d z B : ℝ}

theorem marked_same (σ : Equiv.Perm V) (P : Finset (Block n)) (e : ℝ) (b : ℕ) :
    ∏ D ∈ Slots.rename σ P, marked b e D = ∏ D ∈ P, marked b e D := by
  rw [Slots.rename,prod_image (Slots.block_inj σ).injOn]
  simp only [marked,fair,card_image_of_injective _ (Slots.move σ).injective]

theorem marked_nn (P : Finset (Block n)) (e : ℝ) (b : ℕ) :
    0 ≤ ∏ D ∈ P, marked b e D :=
  prod_nonneg fun D _ => mul_nonneg (by unfold fair; positivity) (marker_nn b e D.card)

structure Ready (n b : ℕ) (e w d r z : ℝ) : Prop where
  good : Cover.Good n b
  falling : expected n (b+1) ≤ expected n b
  base : 2 ≤ b
  fits : b ≤ n
  tag : 0 ≤ e
  small : r ≤ 0.001
  nonneg : 0 ≤ r
  price : 0 ≤ z
  sparse : 1000*w*(b+1:ℝ) ≤ n
  thin : 2*w*(b+1:ℝ) ≤ n*r

structure Typical (Y : Finset (Label n a)) (w d r z : ℝ) : Prop where
  size : Y.card ≤ w
  dirt : Hazard.dirt Y ≤ d
  tail : Slots.rough n a w + Cover.tail Y (2*r) (2*r) (a-1) ≤ z

def charge (n b : ℕ) (e w d z : ℝ) :=
  expense n b e w d - (1-exp (-e))*expected n b + n*z

theorem weighted_partitions {Y : Finset (Label n (b+1))}
    (h : Ready n b e w d r z) (hy : Typical Y w d r z)
    (hk : k ≤ n) (hx : n ≤ V.card + Y.card*(b+1)) :
    (∑ P ∈ parts V (b+1) k, partitionSum Y e b P) ≤
      (fibre Y).card * exp (charge n b e w d z) * Residue.mass V (b+1) k (marked b e) := by
  have hn : 0 < n := lt_of_lt_of_le (by have := h.base;omega) h.fits
  have hw := mul_le_mul_of_nonneg_right hy.size (by positivity : (0:ℝ) ≤ b+1)
  have hX : (n:ℝ) ≤ V.card + Y.card*(b+1:ℝ) := by exact_mod_cast hx
  have hu : 949*n ≤ 1000*V.card := by
    exact_mod_cast (show 949*(n:ℝ) ≤ 1000*V.card by linarith [h.sparse])
  have hu' : (n:ℝ) ≤ 2*V.card := by exact_mod_cast (show n ≤ 2*V.card by omega)
  have hp : Y.card*((b+1:ℕ):ℝ) ≤ V.card*r := by
    push_cast
    linarith only [hw,h.thin,mul_le_mul_of_nonneg_right hu' h.nonneg]
  have hv : (n:ℝ) ≤ V.card*exp r := by
    push_cast at hp
    linarith only [hX,hp,mul_le_mul_of_nonneg_left (add_one_le_exp r)
      (Nat.cast_nonneg (α := ℝ) V.card)]
  let D := expense n b e w d - (1-exp (-e))*expected n b
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < V.card.factorial by exact_mod_cast Nat.factorial_pos _)
  rw [Slots.symmetrize,Residue.mass,mul_sum,mul_sum]
  apply sum_le_sum
  intro P hP
  have hh (σ : Equiv.Perm V) : partitionSum Y e b (Slots.rename σ.symm P) ≤
      (fibre Y).card * exp D * (price Y (Slots.rename σ.symm P) * ∏ U ∈ P, marked b e U) := by
    rw [← marked_same σ.symm P e b]
    have ht := Slots.legal σ.symm hP
    exact partition_bound Y ht h.tag h.base
      (expense_bound h.good h.falling h.tag h.base h.fits hk ht hy.size hy.dirt)
  refine (sum_le_sum (s := univ) (fun σ _ => hh σ)).trans ?_
  rw [← mul_sum,← sum_mul]
  have ha := Slots.menu_average hP hn hu h.small hp hv hy.size hy.tail
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha (marked_nn _ _ _))
    (by positivity)) ?_
  have hz := exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) h.price)
  rw [charge,exp_add]
  change _ ≤ _ * (_ * (exp D * exp (n*z)) * _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hz (exp_pos D).le) (by positivity)) (marked_nn _ _ _)) (by positivity))
  exact le_of_eq (by ring)
#print axioms weighted_partitions

end Response.Zigzag.Replica.Laplace
end
