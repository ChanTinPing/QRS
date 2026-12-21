module

public import ZigzagPosMomVertex
@[expose] public section

/-! Concentration under the product of forced-tag factors. A
two-sided exponential test absorbs the linear mark bias. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
variable {x b k : ℕ} {P : Finset (Block x)} {t β : ℝ}

def forceProd (P : Finset (Block x)) (b k : ℕ) (a : Fin x → Bool) :=
  ∏ D ∈ topBlocks P b, (1-highTagProb b (topTilt x k b) (dup a) true D)

def lin (P : Finset (Block x)) (b k : ℕ) (t : ℝ) (v : Fin x) :=
  t-topTilt x k b*vertexOccupancy (topBlocks P b) v

def tiltExp (P : Finset (Block x)) (b k : ℕ) (t : ℝ) (a : Fin x → Bool) :=
  exp (∑ v, lin P b k t v*vertexMark (4*b) (a v))

theorem tiltExp_mean (hb : 0 < b) (p : Shape P b k)
    (s : topTilt x k b ≤ |t|) :
    markMean (singleVertexMarkMass (4*b)) (tiltExp P b k t) ≤
      exp ((x:ℝ)*(3*|t| *(4*b))^2/2) := by
  have br : (1:ℝ) ≤ b := by exact_mod_cast hb
  refine linear_mgf (by linarith) (by positivity) (lin P b k t) ?_
  intro v
  have q := occupancy_union_bound p.topDis p.topDis v
  rw [Finset.union_self] at q
  have u : (vertexOccupancy (topBlocks P b) v:ℝ) ≤ 2 := by exact_mod_cast q
  apply (abs_sub ..).trans
  rw [abs_of_nonneg (mul_nonneg (tilt_nn ..) (Nat.cast_nonneg _))]
  linarith only [mul_le_mul s u (Nat.cast_nonneg _) (abs_nonneg t)]

theorem forceProd_le (hb : 0 < b) (p : Shape P b k) (small : zcap x b k ≤ 1/2)
    (a : Fin x → Bool) (t : ℝ) :
    forceProd P b k a*exp (t*vertexSum b a) ≤ exp (-(k:ℝ)*topTilt x k b)*tiltExp P b k t a := by
  let A := topBlocks P b
  let z := highTagProb b (topTilt x k b) (dup a) true
  let β := topTilt x k b
  let w (v : Fin x) := vertexMark (4*b) (a v)
  have one (D : Block x) (hD : D ∈ A) : 0 ≤ 1-z D := by
    have h := (highTagProb_bounds (tilt_nn x k b) hb (mem_filter.mp hD).2 (dup a) true).2.trans small
    unfold z
    linarith
  have e : forceProd P b k a ≤ ∏ D ∈ A, exp (-z D) := by
    refine prod_le_prod₀ one fun D _ => ?_
    linarith only [Real.add_one_le_exp (-z D)]
  refine (mul_le_mul_of_nonneg_right e (exp_pos _).le).trans_eq ?_
  unfold tiltExp
  rw [← exp_sum,← exp_add,← exp_add]
  congr 1
  change (∑ D ∈ A, -(β*(1+∑ v ∈ D, w v))) + t*(∑ v, w v) =
    -(k:ℝ)*β+∑ v, (t-β*vertexOccupancy A v)*w v
  rw [sum_neg_distrib,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,occupancy_weighted_sum]
  have q : A.card = k := p.top
  simp only [q,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
  ring

theorem log_lower (bn : 0 ≤ β) (small : β ≤ 1/2) : -β ≤ log (1-β)+2*β^2 := by
  have h := (abs_le.mp (log_one_sub_quadratic_error bn small)).1
  nlinarith only [h,mul_le_mul_of_nonneg_right small (sq_nonneg β),sq_nonneg β]

def badProd (P : Finset (Block x)) (b k : ℕ) (a : Fin x → Bool) :=
  if Good b k (dup a) true then 0 else forceProd P b k a

theorem badProd_le (hb : 2 ≤ b) (hx : b ≤ x) (hk : 0 < k) (p : Shape P b k)
    (small : zcap x b k ≤ 1/2) (tn : 0 ≤ t) (a : Fin x → Bool) :
    badProd P b k a ≤ exp (-(k:ℝ)*topTilt x k b-t*(driftCap x/4))*
      (tiltExp P b k t a+tiltExp P b k (-t) a) := by
  have nn (s : ℝ) : 0 ≤ tiltExp P b k s a := (exp_pos _).le
  unfold badProd
  split
  · exact mul_nonneg (exp_pos _).le (add_nonneg (nn _) (nn _))
  rename_i g
  have big := lt_of_not_ge (mt (good_of_sum hb hx hk p) g)
  have aux (s : ℝ) (d : t*(driftCap x/4) ≤ s*vertexSum b a) :
      forceProd P b k a ≤ exp (-(k:ℝ)*topTilt x k b-t*(driftCap x/4))*tiltExp P b k s a := by
    have h := forceProd_le (by omega) p small a s
    apply (mul_le_mul_iff_left₀ (exp_pos (s*vertexSum b a))).mp
    refine h.trans ?_
    rw [mul_right_comm,← exp_add]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith only [d])) (nn _)
  rw [mul_add]
  rcases lt_abs.mp big with e|e
  · exact (aux _ (mul_le_mul_of_nonneg_left e.le tn)).trans
      (le_add_of_nonneg_right (mul_nonneg (exp_pos _).le (nn _)))
  refine (aux (-t) ?_).trans (le_add_of_nonneg_left (mul_nonneg (exp_pos _).le (nn _)))
  rw [neg_mul,← mul_neg]
  exact mul_le_mul_of_nonneg_left (by linarith only [e]) tn

#print axioms badProd_le
end CountGate

end Response.Zigzag.Replica.FibreRepair
