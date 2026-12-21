module

public import ZigzagPosMomMixSparse
@[expose] public section

/-! The centering condition is implied by concentration of the
sum of the independent marks. The relevant linear tilts can be
bounded before integrating over the graph. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
variable {x b k : ℕ} {P : Finset (Block x)}

theorem Shape.topDis (p : Shape P b k) :
    (topBlocks P b : Set (Block x)).PairwiseDisjoint id :=
  fun _ h _ g => p.dis (mem_filter.mp h).1 (mem_filter.mp g).1

theorem Shape.room (p : Shape P b k) : b*k ≤ x :=
  highMark_partition_size p.topDis p.top (fun _ h => (mem_filter.mp h).2)

def vertexSum (b : ℕ) (a : Fin x → Bool) := ∑ v, vertexMark (4*b) (a v)

theorem linear (hb : 2 ≤ b) (hx : b ≤ x) (hk : 0 < k) (a : Fin x → Bool) :
    fairIntensity (probs b k (dup a) true) = k+((k:ℝ)*b/x)*vertexSum b a := by
  let V := (univ : Finset (Fin x))
  let f (v : Fin x) := vertexMark (4*b) (a v)
  have e := tag_overlap_normalized V hb (by simpa only [V,card_univ,Fintype.card_fin] using hx)
    (k:ℝ) f (fun _ => 0)
  simp only [V,card_univ,Fintype.card_fin,sum_const_zero,add_zero,mul_zero,mul_one,sub_zero] at e
  have nc : (x.choose b:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hx).ne'
  have kc : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have id : topTilt x k b/(2:ℝ)^(b.choose 2) = k/(x.choose b:ℝ) := by
    rw [topTilt,topPoissonMean_expected]
    unfold expected
    field_simp
  unfold fairIntensity fairTagged probs highLabelProb
  rw [← sum_div,← attach_eq_univ,sum_attach _ (fun U : Block x =>
    highTagProb b (topTilt x k b) (dup a) true U)]
  change (∑ U ∈ V.powersetCard b, topTilt x k b*(1+∑ v ∈ U, f v))/(2:ℝ)^(b.choose 2) = _
  rw [← mul_sum,← div_mul_eq_mul_div,id]
  exact e

theorem good_of_sum (hb : 2 ≤ b) (hx : b ≤ x) (hk : 0 < k) (p : Shape P b k)
    {a : Fin x → Bool} (s : |vertexSum b a| ≤ driftCap x/4) : Good b k (dup a) true := by
  have xp : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have q : (k:ℝ)*b/x ≤ 1 := by
    rw [div_le_iff₀ xp,one_mul,mul_comm]
    exact_mod_cast p.room
  unfold Good
  rw [linear hb hx hk,add_sub_cancel_left,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)*b/x)]
  exact (mul_le_of_le_one_left (abs_nonneg _) q).trans s

theorem linear_mgf {r A : ℝ} (hr : 1 ≤ r) (an : 0 ≤ A)
    (c : Fin x → ℝ) (bound : ∀ v, |c v| ≤ A) :
    markMean (singleVertexMarkMass r) (fun a => exp (∑ v, c v*vertexMark r (a v))) ≤
      exp ((x:ℝ)*(A*r)^2/2) := by
  have rp := zero_lt_one.trans_le hr
  let μ (_ : Fin x) := vertexMarkMass r
  let f (v : Fin x) (w : Bool) := c v*vertexMark r w
  have pos (v : Fin x) (a : Bool) : 0 ≤ μ v a := (vertexMarkMass_pos rp _).le
  have tot (v : Fin x) : ∑ a, μ v a = 1 := by
    simp only [μ,Fintype.sum_bool,vertexMarkMass,ite_true,Bool.false_eq_true,ite_false]
    field_simp
  have ctr (v : Fin x) : markMean (μ v) (f v) = 0 := by
    simp only [μ,markMean,Fintype.sum_bool,f,vertexMarkMass,vertexMark,ite_true,
      Bool.false_eq_true,ite_false]
    field_simp
    ring
  have bd (v : Fin x) (a : Bool) : |f v a| ≤ A*r := by
    unfold f
    rw [abs_mul]
    exact mul_le_mul (bound v) (markSide_abs_le hr true (a,a)) (abs_nonneg _) an
  have z := markProduct_exp_le μ f pos tot ctr (mul_nonneg an rp.le) bd 1
  rw [Fintype.card_fin,one_pow,mul_one] at z
  simp only [one_mul] at z
  exact le_trans (le_of_eq (markMean_fintype_irrel _ _ _ _)) z

#print axioms linear_mgf
end CountGate

end Response.Zigzag.Replica.FibreRepair
