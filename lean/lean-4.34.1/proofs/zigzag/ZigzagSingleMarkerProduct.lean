module

public import ZigzagIntegratedHighWeight
@[expose] public section

/-! The forced-top factors of one proper partition have an exact
independent mark integral. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue

private theorem vertexMarkMass_total (r : ℝ) : ∑ b : Bool, vertexMarkMass r b = 1 := by
  simp only [Fintype.sum_bool,vertexMarkMass,ite_true,ite_false,Bool.false_eq_true]
  field_simp

private theorem vertexMark_mean {r : ℝ} (hr : 0 < r) : ∑ b : Bool, vertexMarkMass r b*vertexMark r b = 0 := by
  simp only [Fintype.sum_bool,vertexMarkMass,vertexMark,ite_true,ite_false,Bool.false_eq_true]
  field_simp [hr.ne']
  ring

theorem singleVertexMarkMass_total {x : ℕ} (r : ℝ) : ∑ a : Fin x → Bool, singleVertexMarkMass r a = 1 := by
  unfold singleVertexMarkMass
  have e := (prod_univ_sum (fun _ : Fin x => (univ : Finset Bool)) (fun _ => vertexMarkMass r)).symm
  simpa only [Fintype.piFinset_univ,vertexMarkMass_total,prod_const_one] using e

private theorem singleVertexMark_center {x : ℕ} {r : ℝ} (hr : 0 < r) (v : Fin x) (F : (Fin x → Bool) → ℝ)
    (indep : ∀ a a', (∀ j, j ≠ v → a j = a' j) → F a = F a') :
    markMean (singleVertexMarkMass r) (fun a => vertexMark r (a v)*F a) = 0 := by
  let e := (Equiv.funSplitAt v Bool).symm
  let F' (q : {j : Fin x // j ≠ v} → Bool) := F (e (false,q))
  let μ (q : {j : Fin x // j ≠ v} → Bool) := ∏ j : { j : Fin x // j ≠ v }, vertexMarkMass r (q j)
  have cv (b : Bool) (q : {j : Fin x // j ≠ v} → Bool) : e (b,q) v = b := by
    exact congrArg Prod.fst (e.symm_apply_apply (b,q))
  have cj (b : Bool) (q : {j : Fin x // j ≠ v} → Bool) (j : {j : Fin x // j ≠ v}) : e (b,q) j = q j := by
    have h := congrFun (congrArg Prod.snd (e.symm_apply_apply (b,q))) j
    exact h
  have hi (b : Bool) (q : {j : Fin x // j ≠ v} → Bool) : F (e (b,q)) = F' q := by
    apply indep
    intro j hj
    exact (cj b q ⟨j,hj⟩).trans (cj false q ⟨j,hj⟩).symm
  have hx (b : Bool) (q : {j : Fin x // j ≠ v} → Bool) : singleVertexMarkMass r (e (b,q)) = vertexMarkMass r b*μ q := by
    unfold singleVertexMarkMass μ
    rw [← prod_erase_mul _ _ (mem_univ v),mul_comm,cv]
    rw [prod_subtype (p:=fun j => j ≠ v) (univ.erase v) (by simp)]
    exact congrArg (vertexMarkMass r b*·) (Fintype.prod_congr _ _ fun j => congrArg (vertexMarkMass r) (cj b q j))
  let G (a : Fin x → Bool) := singleVertexMarkMass r a*(vertexMark r (a v)*F a)
  unfold markMean
  change (∑ a, G a) = 0
  rw [← Fintype.sum_equiv e (fun p => G (e p)) G (fun _ => rfl),Fintype.sum_prod_type,sum_comm]
  apply sum_eq_zero
  intro q _
  have eq (b : Bool) : G (e (b,q)) = vertexMarkMass r b*vertexMark r b*(μ q*F' q) := by
    unfold G
    rw [hx,cv,hi]
    ring
  simp_rw [eq,← sum_mul,vertexMark_mean hr,zero_mul]

theorem singleMark_block_product {x : ℕ} {r : ℝ} (hr : 0 < r) (P : Finset (Block x))
    (dis : (P : Set (Block x)).PairwiseDisjoint id) (c z : ℝ) :
    markMean (singleVertexMarkMass r) (fun a => ∏ D ∈ P, (c+z*∑ v ∈ D, vertexMark r (a v))) = c^P.card := by
  induction P using Finset.induction_on with
  | empty =>
    simp only [prod_empty,card_empty,pow_zero,markMean,mul_one,singleVertexMarkMass_total]
  | @insert D P hD ih =>
    let F (a : Fin x → Bool) := ∏ E ∈ P, (c+z*∑ v ∈ E, vertexMark r (a v))
    have hP : (P : Set (Block x)).PairwiseDisjoint id :=
      fun E hE G hG ne => dis (mem_insert_of_mem hE) (mem_insert_of_mem hG) ne
    have p := ih hP
    have zero (v : Fin x) (hv : v ∈ D) : markMean (singleVertexMarkMass r) (fun a => vertexMark r (a v)*F a) = 0 := by
      apply singleVertexMark_center hr
      intro a a' eq
      unfold F
      apply prod_congr rfl
      intro E hE
      have ne : D ≠ E := by rintro rfl; exact hD hE
      have ds := dis (mem_insert_self _ _) (mem_insert_of_mem hE) ne
      congr 2
      exact sum_congr rfl (fun j hj => congrArg (vertexMark r) (eq _ (fun e => disjoint_left.mp ds (e ▸ hv) hj)))
    simp_rw [prod_insert hD,card_insert_of_notMem hD,pow_succ]
    change markMean (singleVertexMarkMass r) (fun a => (c+z*(∑ v ∈ D, vertexMark r (a v)))*F a) = _
    have lin (a : Fin x → Bool) : singleVertexMarkMass r a*((c+z*(∑ v ∈ D, vertexMark r (a v)))*F a) =
        c*(singleVertexMarkMass r a*F a)+z*(∑ v ∈ D, singleVertexMarkMass r a*(vertexMark r (a v)*F a)) := by
      have e : (∑ v ∈ D, singleVertexMarkMass r a*(vertexMark r (a v)*F a)) =
          singleVertexMarkMass r a*((∑ v ∈ D, vertexMark r (a v))*F a) := by rw [sum_mul,mul_sum]
      rw [e]
      ring
    unfold markMean at p zero ⊢
    simp_rw [lin,sum_add_distrib]
    rw [← mul_sum,← mul_sum]
    rw [sum_comm (s:=univ) (t:=D),sum_eq_zero zero,mul_zero,add_zero,p]
    ring

end Response.Zigzag.Replica.FibreRepair
