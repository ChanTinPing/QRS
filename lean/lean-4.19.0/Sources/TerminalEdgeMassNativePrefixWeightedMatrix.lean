module

public import TerminalEdgeMassNativePrefixWeightedSource
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedWalkGeometry
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def degreeGateWeightedAdj (T : Finset Offer) (h : ℝ)
    (W : Offer→ℝ) (b : Edge→ℝ) (e f : Edge) : ℝ :=
  if f=e then 0 else (b e/h)*∑ q∈T.filter (fun q=>e∈q.edges ∧ f∈q.edges),W q

theorem degree_gate_face_weighted_matrix (G : Graph) (T : Finset Offer)
    (hT : ∀ q∈T,Eligible G q) (h : ℝ) (W : Offer→ℝ) (b F : Edge→ℝ) (e : Edge) :
    degreeGateFaceWeightedAction T h W b F e =
      ∑ f∈G.toFinset,degreeGateWeightedAdj T h W b e f*F f := by
  classical
  have hD (f : Edge) :
      degreeGateWeightedAdj T h W b e f*F f =
      (b e/h)*∑ q∈T,if e∈q.edges ∧ f∈q.edges ∧ f≠e then W q*F f else 0 := by
    unfold degreeGateWeightedAdj
    by_cases hh : f=e
    · simp [hh]
    · rw [ite_eq_right hh,mul_assoc,Finset.sum_mul,←sum_filter]
      simp [hh]
  simp_rw [hD,←mul_sum]
  rw [sum_comm]
  unfold degreeGateFaceWeightedAction
  congr 1
  rw [sum_filter]
  apply sum_congr rfl
  intro q hq
  by_cases he : e∈q.edges
  · simp only [he,true_and,ite_true]
    rw [←sum_filter,←mul_sum]
    have hE : q.edges.toFinset.erase e=
        G.toFinset.filter (fun f=>f∈q.edges ∧ f≠e) := by
      ext f
      simp only [mem_erase,List.mem_toFinset,mem_filter]
      exact ⟨fun U=>⟨eligible_iff_edges.mp (hT q hq) f U.2,U.2,U.1⟩,
        fun U=>⟨U.2.2,U.2.1⟩⟩
    rw [hE]
  · simp [he]

theorem degree_gate_weighted_adj_has_support (T : Finset Offer) (h : ℝ)
    (W : Offer→ℝ) (b : Edge→ℝ) (e f : Edge) (hs : ¬degreeGateAdjWitness T e f) :
    degreeGateWeightedAdj T h W b e f=0 := by
  unfold degreeGateWeightedAdj
  by_cases hh : f=e
  · simp [hh]
  · rw [ite_eq_right hh]
    have hE : T.filter (fun q=>e∈q.edges ∧ f∈q.edges)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      exact hs ⟨Ne.symm hh,q,(mem_filter.mp hq).1,(mem_filter.mp hq).2⟩
    simp [hE]

#print axioms degree_gate_face_weighted_matrix
#print axioms degree_gate_weighted_adj_has_support
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
