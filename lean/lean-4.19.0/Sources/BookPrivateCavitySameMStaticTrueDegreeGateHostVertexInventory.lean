module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostDivideL2
public import BookPrivateCavitySameMStaticTrueDegreeGateSharpHarmonic
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

def degreeGateVertexInventory {V : Type*} [DecidableEq V] (A : Finset (V×V)) (v : V) : Finset (V×V) :=
  A.filter (fun e=>e.1=v ∨ e.2=v)

theorem degree_gate_edge_to_vertex_inventory_l2 {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset (V×V)) (f : V×V→ℝ) (D : ℝ)
    (h₀ : 0≤D) (hD : ∀ v,((degreeGateVertexInventory A v).card:ℝ)≤D) :
    (∑ v,(∑ e∈degreeGateVertexInventory A v,f e)^2)≤2*D*(∑ e∈A,(f e)^2) := by
  have hRows (v : V) : (∑ e∈degreeGateVertexInventory A v,f e)^2≤D*(∑ e∈degreeGateVertexInventory A v,(f e)^2) := by
    have H := sum_mul_sq_le_sq_mul_sq (degreeGateVertexInventory A v) (fun _=>(1:ℝ)) f
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at H
    exact H.trans (mul_le_mul_of_nonneg_right (hD v) (sum_nonneg fun _ _=>sq_nonneg _))
  have hOne (e : V×V) : (∑ v : V,if e.1=v ∨ e.2=v then (1:ℝ) else 0)≤2 := by
    have hEq : (univ.filter fun v : V=>e.1=v ∨ e.2=v)={e.1,e.2} := by
      ext v
      simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton,eq_comm]
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,hEq]
    exact_mod_cast (card_insert_le (a:=e.1) (s:={e.2})).trans (by simp)
  have hTotals : (∑ v,∑ e∈degreeGateVertexInventory A v,(f e)^2)≤2*(∑ e∈A,(f e)^2) := by
    unfold degreeGateVertexInventory
    simp_rw [sum_filter]
    rw [sum_comm]
    have h (e : V×V) : (∑ v : V,if e.1=v ∨ e.2=v then (f e)^2 else 0)≤2*(f e)^2 := by
      have hEq (v : V) : (if e.1=v ∨ e.2=v then (f e)^2 else 0)=
        (if e.1=v ∨ e.2=v then (1:ℝ) else 0)*(f e)^2 := by split_ifs <;> simp
      simp_rw [hEq]
      rw [←sum_mul]
      exact mul_le_mul_of_nonneg_right (hOne e) (sq_nonneg _)
    rw [mul_sum]
    exact sum_le_sum (fun e _=>h e)
  refine (sum_le_sum (fun v _=>hRows v)).trans ?_
  rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left hTotals h₀).trans_eq (by ring)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
