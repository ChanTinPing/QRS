module

public import TrueFourCycleSameMOrdinaryThickGrid
public import TrueFourCycleSameMOrdinaryPhysicalGradient
public import BookJointSurvivalSharedGraphGuard
@[expose] public section

/-! Source-only exact physical adjacency C4 Euler and accepted-step
linear drift. Both before and after use the current actual grid. -/
namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline
open scoped Classical BigOperators
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def ordinaryThickDifferential (A E : V→V→ℝ) : ℝ :=
  (1/2:ℝ)*(∑ i,∑ j,signedGradient A i j*E i j)

theorem ordinary_thick_Euler (A : V→V→ℝ) (hS : ∀ i j,A i j=A j i) (hD : ∀ i,A i i=0) :
    ordinaryThickDifferential A A=4*signedC4 A := by
  have H := ordinaryC4_marked_gradient A A hD
  have hSum : (∑ a,∑ b,A a b*signedGradient A b a) =
      ∑ a,∑ b,signedGradient A a b*A a b := by
    calc
      _ = ∑ b,∑ a,A a b*signedGradient A b a := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        rw [hS j i,mul_comm]
  have hWeight : ordinaryC4Marked A A=cycleWeight A := rfl
  rw [hWeight,hSum] at H
  unfold ordinaryThickDifferential
  change (1/2:ℝ)*(∑ i,∑ j,signedGradient A i j*A i j)
    =4*(cycleFold (cycleWeight A)/8)
  linarith only [H]

def ordinaryThickOffDiag (V : Type*) [DecidableEq V] (i j : V) : ℝ := if i=j then 0 else 1

def ordinaryThickDeleted (n : ℕ) (t : Offer) (i j : Fin n) : ℝ :=
  if i≠j ∧ canonicalEdge i.val j.val∈t.edges then 1 else 0

theorem ordinary_remove_untouched_iff (G : Graph) (t : Offer) (e : Edge) (he : e∉t.edges) :
    e∈removeOffer G t ↔ e∈G := by
  refine ⟨mem_of_mem_remove,?_⟩
  intro hG
  letI : BEq Edge := instBEqEdge_removalProcess
  have ha : e≠(t.a,t.b) := fun h=>he (by simp [h,Offer.edges])
  have hb : e≠(t.b,t.c) := fun h=>he (by simp [h,Offer.edges])
  have hc : e≠(t.a,t.c) := fun h=>he (by simp [h,Offer.edges])
  unfold removeOffer
  exact (List.mem_erase_of_ne hc).mpr ((List.mem_erase_of_ne hb).mpr ((List.mem_erase_of_ne ha).mpr hG))

theorem ordinary_thick_adjacency_step (n : ℕ) (G : Graph) (t : Offer)
    (hG : G.Nodup) (ht : Eligible G t) (p δ : ℝ) (i j : Fin n) :
    signedCenter (prefixAdjacency (removeOffer G t)) (p-δ) i j-
      signedCenter (prefixAdjacency G) p i j =
      δ*ordinaryThickOffDiag (Fin n) i j-ordinaryThickDeleted n t i j := by
  by_cases h : i=j
  · subst j
    simp [prefixAdjacency,signedCenter,ordinaryThickOffDiag,ordinaryThickDeleted]
  · let e := canonicalEdge i.val j.val
    by_cases he : e∈t.edges
    · have hE : e∈G := (eligible_iff_edges.mp ht) e he
      have hR : e∉removeOffer G t := not_mem_remove_of_touched hG he
      simp [e] at he hE hR
      simp [prefixAdjacency,signedCenter,ordinaryThickOffDiag,ordinaryThickDeleted,h,he,hE,hR]
    · have hE : e∈removeOffer G t ↔ e∈G := ordinary_remove_untouched_iff G t e he
      by_cases hC : e∈G
      · have hR := hE.mpr hC
        simp [e] at he hC hR
        simp [prefixAdjacency,signedCenter,ordinaryThickOffDiag,ordinaryThickDeleted,h,he,hC,hR]
      · have hR := fun H=>hC (hE.mp H)
        simp [e] at he hC hR
        simp [prefixAdjacency,signedCenter,ordinaryThickOffDiag,ordinaryThickDeleted,h,he,hC,hR]

theorem ordinary_thick_sum_deleted (n : ℕ) (T : Finset Offer) (G : Graph) (i j : Fin n) :
    (∑ t∈liveProposals T G,ordinaryThickDeleted n t i j) =
      prefixAdjacency G i j*((trackingWedges T G (canonicalEdge i.val j.val)).card:ℝ) := by
  by_cases h : i=j
  · subst j
    simp [ordinaryThickDeleted,prefixAdjacency]
  · let e := canonicalEdge i.val j.val
    by_cases he : e∈G
    · have H : (∑ t∈liveProposals T G,ordinaryThickDeleted n t i j) =
          ∑ t∈(liveProposals T G).filter (fun u=>e∈u.edges),(1:ℝ) := by
        rw [sum_filter]
        exact sum_congr rfl (fun t _=>by simp [ordinaryThickDeleted,h,e])
      have hc : (liveProposals T G).filter (fun u=>e∈u.edges)=trackingWedges T G e := by
        rw [←incidence_live_eq_tracking]
        ext t
        simp [incidence,mem_faceEdges]
      rw [H,hc,sum_const,nsmul_eq_mul,mul_one]
      simp only [e] at he
      simp [prefixAdjacency,h,he,e]
    · have hD (t : Offer) (ht : t∈liveProposals T G) : e∉t.edges :=
        fun hx=>he (eligible_iff_edges.mp (mem_filter.mp ht).2 e hx)
      have hDel (t : Offer) (ht : t∈liveProposals T G) : ordinaryThickDeleted n t i j=0 := by
        have hh : canonicalEdge i.val j.val∉t.edges := hD t ht
        simp [ordinaryThickDeleted,hh]
      rw [sum_eq_zero hDel]
      simp only [e] at he
      simp [prefixAdjacency,h,he,e]

#print axioms ordinary_thick_Euler
#print axioms ordinary_thick_adjacency_step
#print axioms ordinary_thick_sum_deleted
end
end JSP960.TrueFourCycle
