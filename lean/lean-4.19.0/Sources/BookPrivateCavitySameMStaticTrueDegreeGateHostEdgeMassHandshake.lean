module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostEdgeMassSchedule
public import CriticalQueryActualLateNativeCriticalNominalEdgeCarrier
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Finset Filter JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.CriticalQuery JSP960.CriticalQuery.Predictable JSP960.CriticalQuery.FixedSample
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalDegreeAdaptive
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.GlobalRankLaw JSP960.CodegreeMomentAssembly
open scoped Classical Topology BigOperators
noncomputable section

theorem degree_gate_edge_sum_handshake (N : ℕ) (g : Graph) (f : Edge→ℝ)
    (hG : ∀ e∈g,e.1<e.2 ∧ e.2<N) :
    (∑ v : Fin N, ∑ e∈degreeGateVertexInventory g.toFinset v.val,f e)=2*(∑ e∈g.toFinset,f e) := by
  unfold degreeGateVertexInventory
  simp_rw [sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro e he
  have H := hG e (List.mem_toFinset.mp he)
  let x : Fin N := ⟨e.1,H.1.trans H.2⟩
  let y : Fin N := ⟨e.2,H.2⟩
  have hxy : x≠y := fun h=>H.1.ne (congrArg Fin.val h)
  have E : (univ.filter fun v : Fin N => e.1=v.val ∨ e.2=v.val)={x,y} := by
    ext v
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton,Fin.ext_iff]
    change (e.1=v.val ∨ e.2=v.val) ↔ (v.val=e.1 ∨ v.val=e.2)
    rw [eq_comm (a:=e.1),eq_comm (a:=e.2)]
  rw [←sum_filter,E,sum_insert (by simp [hxy]),sum_singleton]
  ring

theorem degree_gate_edge_mass_predictor_handshake (N : ℕ) (g : Graph) (base : Offer)
    (hG : ∀ e∈g,e.1<e.2 ∧ e.2<N)
    (hLive : (liveProposals (physicalCompleteOffers N) g).Nonempty) :
    (∑ v : Fin N,lateDegreePredictor N g (lateDegreeRootPay N base g) v)/2=
      degreeGateEdgeMassScore N base g := by
  simp_rw [degree_gate_late_actual_predictor_inventory N g base hG hLive]
  rw [degree_gate_edge_sum_handshake N g _ hG]
  unfold degreeGateEdgeMassScore
  ring

theorem degree_gate_edge_mass_actual_handshake (n : ℕ) (G : Graph) :
    (∑ v : Fin n,lateDegreeActual n G v)/2 = (((degreePhysicalGraph n G).edgeFinset.card:ℕ):ℝ) := by
  unfold lateDegreeActual degreeReal
  have H : (∑ v : Fin n,(((degreePhysicalGraph n G).degree v):ℕ):ℝ) =
      2*(((degreePhysicalGraph n G).edgeFinset.card:ℕ):ℝ) := by
    exact_mod_cast (degreePhysicalGraph n G).sum_degrees_eq_twice_card_edges
  have hD (v : Fin n) : (neighbors (degreePhysicalGraph n G) v).card=(degreePhysicalGraph n G).degree v := by
    change _ = ((degreePhysicalGraph n G).neighborFinset v).card
    congr 1
    ext u
    simp [neighbors,hostHits]
  simp_rw [hD]
  rw [H]
  ring

theorem degree_gate_edge_mass_suffix_l2 (n : ℕ) (x y : Fin n→ℝ) (I : ℝ) :
    (((∑ v,x v)/2-I)-((∑ v,y v)/2-I))^2≤(n:ℝ)/4*(∑ v,(x v-y v)^2) := by
  have H := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n)) (fun _=>(1:ℝ)) (fun v=>x v-y v)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin] at H
  rw [sum_sub_distrib] at H
  have E : (((∑ v,x v)/2-I)-((∑ v,y v)/2-I))^2=((∑ v,x v)-(∑ v,y v))^2/4 := by ring
  rw [E]
  exact (div_le_div_of_nonneg_right H (by norm_num : (0:ℝ)≤4)).trans_eq (by ring)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
