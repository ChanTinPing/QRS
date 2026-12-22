module

public import TrueFourCycleSameMOrdinaryFixedCenter
public import BookPrivateCavitySameMStaticTrueDegreeGateHostEdgeMassHandshake
@[expose] public section

/-! Source-only physical orientation ledger. The factor 1/2 in the
ordered first variation exactly removes the two directed realizations
of EACH live unordered physical edge. -/
namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

theorem ordinary_canonical_edge_comm (a b : ℕ) : canonicalEdge a b=canonicalEdge b a := by
  simp [canonicalEdge,min_comm,max_comm]

def ordinaryOtherEndpoint (i : ℕ) (e : Edge) : ℕ := if e.1=i then e.2 else e.1

theorem ordinary_other_endpoint_canonical (i j : ℕ) :
    ordinaryOtherEndpoint i (canonicalEdge i j)=j := by
  unfold ordinaryOtherEndpoint canonicalEdge
  by_cases h : i≤j
  · simp only [min_eq_left h,max_eq_right h,ite_true]
  · have h' := lt_of_not_ge h
    simp only [min_eq_right h'.le,max_eq_left h'.le,ite_eq_right h'.ne]

def ordinaryVertexEdgeEmbedding (n : ℕ) (i : Fin n) : Fin n ↪ Edge :=
  ⟨fun j=>canonicalEdge i.val j.val,
    fun j k h=>by
      apply Fin.ext
      change canonicalEdge i.val j.val = canonicalEdge i.val k.val at h
      simpa only [ordinary_other_endpoint_canonical] using congrArg (ordinaryOtherEndpoint i.val) h⟩

theorem ordinary_vertex_edge_row_sum (n : ℕ) (G : Graph)
    (hG : ∀ e∈G,e.1<e.2 ∧ e.2<n) (f : Edge→ℝ) (i : Fin n) :
    (∑ j : Fin n,if i≠j ∧ canonicalEdge i.val j.val∈G then f (canonicalEdge i.val j.val) else 0) =
      ∑ e∈degreeGateVertexInventory G.toFinset i.val,f e := by
  classical
  let S := Finset.univ.filter (fun j : Fin n=>i≠j ∧ canonicalEdge i.val j.val∈G)
  let F := ordinaryVertexEdgeEmbedding n i
  have hMap : S.map F=degreeGateVertexInventory G.toFinset i.val := by
    ext e
    simp only [Finset.mem_map,degreeGateVertexInventory,mem_filter,List.mem_toFinset]
    constructor
    · rintro ⟨j,hj,rfl⟩
      have hj' := (Finset.mem_filter.mp hj).2.2
      have hEnds : (F j).1=i.val ∨ (F j).2=i.val := by
        change min i.val j.val=i.val ∨ max i.val j.val=i.val
        by_cases hij : i.val≤j.val
        · exact Or.inl (min_eq_left hij)
        · exact Or.inr (max_eq_left (le_of_not_ge hij))
      exact ⟨hj',hEnds⟩
    · rintro ⟨he,hI⟩
      obtain ⟨hLt,hN⟩ := hG e he
      rcases hI with h|h
      · let j : Fin n := ⟨e.2,hN⟩
        have hNe : i≠j := fun hh=>hLt.ne (h.trans (congrArg Fin.val hh))
        have hE : F j=e := by
          change canonicalEdge i.val e.2=e
          rw [←h]
          exact Prod.ext (min_eq_left hLt.le) (max_eq_right hLt.le)
        exact ⟨j,mem_filter.mpr ⟨mem_univ _,hNe,by change F j∈G; rw [hE]; exact he⟩,hE⟩
      · let j : Fin n := ⟨e.1,hLt.trans hN⟩
        have hNe : i≠j := fun hh=>hLt.ne ((congrArg Fin.val hh).symm.trans h.symm)
        have hE : F j=e := by
          change canonicalEdge i.val e.1=e
          rw [←h]
          exact Prod.ext (min_eq_right hLt.le) (max_eq_left hLt.le)
        exact ⟨j,mem_filter.mpr ⟨mem_univ _,hNe,by change F j∈G; rw [hE]; exact he⟩,hE⟩
  calc
    _ = ∑ j∈S,f (F j) := by rw [Finset.sum_filter]; rfl
    _ = ∑ e∈S.map F,f e := (Finset.sum_map S F f).symm
    _ = _ := by rw [hMap]

theorem ordinary_unordered_physical_edge_sum (n : ℕ) (G : Graph)
    (hG : ∀ e∈G,e.1<e.2 ∧ e.2<n) (f : Edge→ℝ) :
    (1/2:ℝ)*(∑ i : Fin n,∑ j : Fin n,
      if i≠j ∧ canonicalEdge i.val j.val∈G then f (canonicalEdge i.val j.val) else 0) =
      ∑ e∈G.toFinset,f e := by
  simp_rw [ordinary_vertex_edge_row_sum n G hG f]
  rw [degree_gate_edge_sum_handshake n G f hG]
  ring

theorem ordinary_ordered_field_jump_mass (n : ℕ) (G : Graph)
    (hG : ∀ e∈G,e.1<e.2 ∧ e.2<n) (base t : Offer) :
    ordinaryEdgeMass (fun i j=>|ordinaryPrivateFieldJump n base G t i j|) =
      2*(∑ e∈G.toFinset,
        |degreeGatePhysicalRootPay clockMeasure e.1 e.2 base (physicalCompleteOffers n) (removeOffer G t)-
         degreeGatePhysicalRootPay clockMeasure e.1 e.2 base (physicalCompleteOffers n) G|) := by
  let f (e : Edge) :=
    |degreeGatePhysicalRootPay clockMeasure e.1 e.2 base (physicalCompleteOffers n) (removeOffer G t)-
      degreeGatePhysicalRootPay clockMeasure e.1 e.2 base (physicalCompleteOffers n) G|
  have hRead (i j : Fin n) : |ordinaryPrivateFieldJump n base G t i j| =
      if i≠j ∧ canonicalEdge i.val j.val∈G then f (canonicalEdge i.val j.val) else 0 := by
    by_cases h : i=j
    · subst j
      simp [ordinaryPrivateFieldJump,nativePrefixGradientField]
    · by_cases he : canonicalEdge i.val j.val∈G
      · simp only [ordinaryPrivateFieldJump,nativePrefixGradientField,ite_eq_right h,ite_eq_left (show i ≠ j ∧ canonicalEdge i.val j.val ∈ G from ⟨h,he⟩),f]
      · have hAfter : canonicalEdge i.val j.val∉removeOffer G t := fun hh=>he (mem_of_mem_remove hh)
        unfold ordinaryPrivateFieldJump
        rw [ordinary_native_private_vanish n base _ i j hAfter,ordinary_native_private_vanish n base G i j he,sub_zero,abs_zero]
        simp only [he,and_false,ite_false]
  unfold ordinaryEdgeMass
  simp_rw [hRead]
  have hEq := ordinary_unordered_physical_edge_sum n G hG f
  change _ = (2:ℝ)*(∑ e∈G.toFinset,f e)
  linarith only [hEq]

#print axioms ordinary_unordered_physical_edge_sum
#print axioms ordinary_ordered_field_jump_mass
end
end JSP960.TrueFourCycle
