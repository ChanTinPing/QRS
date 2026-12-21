module

public import SATMidScale
@[expose] public section

/-! Separate the diagonal rays from all higher orders at once. -/

noncomputable section
namespace Response.SATSign.Middle
open SAT
open Finset Finsupp
open scoped RealInnerProductSpace

def index (k t : ℕ) : Index := (k-t,t)
def ampl (j : ℕ) : ℝ := Real.sqrt (((j:ℝ)+2)*((j:ℝ)+1))
def row (z : Space) (k : ℕ) := ∑ t ∈ range (k+1), z (index k t) * ampl (k-t)

theorem index_degree {k t : ℕ} (ht : t ∈ range (k+1)) : degree (index k t) = k :=
  Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp ht))

private def orderEquiv : (Σ k : ℕ, Fin (k+1)) ≃ Index where
  toFun p := index p.1 p.2.val
  invFun i := ⟨i.1+i.2,⟨i.2,by omega⟩⟩
  left_inv p := by
    obtain ⟨k,t⟩ := p
    have ht := t.isLt
    have h : k-t.val+t.val=k := by omega
    simp only [index]
    exact Sigma.ext h ((Fin.heq_ext_iff (congrArg (·+1) h)).2 rfl)
  right_inv i := by cases i; simp [index]

theorem grouped_inner (z w : Space) :
    HasSum (fun k => ∑ t ∈ range (k+1), z (index k t) * w (index k t)) ⟪z,w⟫ := by
  apply (orderEquiv.hasSum_iff.mpr (has_inner z w)).sigma
  intro k
  let f (t : ℕ) := z (index k t) * w (index k t)
  simpa only [Fin.sum_univ_eq_sum_range f] using!
    (hasSum_fintype (fun t : Fin (k+1) => f t.val))

def axis (p : Param) := atom (p,p)

theorem axis_coord (p : Param) (i : Index) : axis p i = ampl i.1 * p.val ^ degree i := by
  have he : root i = (ampl i.1)⁻¹ := by
    unfold root ampl Observation.coeff
    rw [one_div,Real.sqrt_inv]
  have hh : 0 < ((i.1:ℝ)+2)*((i.1:ℝ)+1) := by positivity
  have hs : ampl i.1 ^ 2 = ((i.1:ℝ)+2)*((i.1:ℝ)+1) := Real.sq_sqrt hh.le
  have ha : 0 < ampl i.1 := Real.sqrt_pos.mpr hh
  rw [axis,atom_coord,he]
  simp only [generator,degree,pow_add,← hs]
  field_simp

theorem row_sum (z : Space) (p : Param) :
    HasSum (fun k => row z k * p.val^k) ⟪z,axis p⟫ := by
  refine (grouped_inner z (axis p)).congr_fun fun k => ?_
  rw [row,Finset.sum_mul]
  apply sum_congr rfl
  intro t ht
  rw [axis_coord,index_degree ht,mul_assoc]
  rfl

def off : Submodule ℝ Space := (linearCombination ℝ axis).rangeᗮ
def central : Submodule ℝ Space := offᗮ

instance offComplete : CompleteSpace off := by unfold off; infer_instance
instance centralComplete : CompleteSpace central := by unfold central; infer_instance

theorem off_iff (z : Space) : z ∈ off ↔ ∀ p, ⟪z,axis p⟫ = 0 := by
  rw [off,Submodule.mem_orthogonal']
  constructor
  · intro h p
    exact h _ ⟨single p 1,by rw [linearCombination_single,one_smul]⟩
  · intro h _ hy
    obtain ⟨c,rfl⟩ := hy
    simp only [linearCombination_apply,Finsupp.sum,inner_sum,real_inner_smul_right,h,mul_zero,
      Finset.sum_const_zero]

theorem axis_mem (p : Param) : axis p ∈ central :=
  (off.mem_orthogonal _).mpr fun z hz => (off_iff z).mp hz p

theorem off_row (z : Space) : z ∈ off ↔ ∀ k, row z k = 0 := by
  rw [off_iff]
  constructor
  · intro h k
    refine SATModel.Field.vanish_series (f := row z) ?_ k
    intro p hp hp'
    have hs := row_sum z ⟨p,hp.le,hp'⟩
    rw [h] at hs
    simpa only [pow_succ,← mul_assoc,zero_mul] using hs.mul_right p
  · intro h p
    rw [← (row_sum z p).tsum_eq]
    simp [h]

theorem Mult.off_mem (m : Mult) {z : Space} (hz : z ∈ off) : m.act z ∈ off := by
  rw [off_row] at hz ⊢
  intro k
  suffices h : row (m.act z) k = m.weight k * row z k by rw [h,hz,mul_zero]
  rw [row,row,Finset.mul_sum]
  apply sum_congr rfl
  intro t ht
  rw [coord,index_degree ht,mul_assoc]

theorem Mult.central_mem (m : Mult) {z : Space} (hz : z ∈ central) : m.act z ∈ central := by
  rw [central,Submodule.mem_orthogonal'] at hz ⊢
  intro y hy
  rw [symm]
  exact hz _ (m.off_mem hy)

theorem Mult.project (m : Mult) (z : Space) :
    off.starProjection (m.act z) = m.act (off.starProjection z) := by
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact m.off_mem (off.starProjection_apply_mem _)
  rw [← map_sub]
  exact m.central_mem (off.sub_starProjection_mem_orthogonal z)

end Response.SATSign.Middle
