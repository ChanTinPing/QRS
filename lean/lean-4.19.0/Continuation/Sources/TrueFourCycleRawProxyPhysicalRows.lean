module

-- Unverified source: actual physical catalog row, with each role used once.
public import TrueFourCycleRawProxySignedRows
public import TrueFourCycleRawProxyAcceptanceBudget
public import TrueFourCycleNativeOrderedEqualGate
@[expose] public section

/-! The raw pool is the finite set of *eligible* triangles at the
accepted prefix. The three finite positions enumerate its actual
physical edges. At equal horizons only the true connected moment is
rotation invariant: reference kernels can still depend on the output role. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookPrivateCavity JSP960.BookJointSurvival
open Set Finset
open scoped BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def rawProxyPhysicalIncidence (G : Graph) (S : Finset Offer) (hS : ∀ j∈S,Eligible G j)
    (j : S) (i : Fin 3) : HostEdge G :=
  ⟨(nativeOrderedTriangleRoot j.val i).val,List.mem_toFinset.mpr
    ((eligible_iff_edges.mp (hS j.val j.property)) _
      (mem_faceEdges.mp (nativeOrderedTriangleRoot j.val i).property))⟩

theorem raw_proxy_physical_incidence_iff (G : Graph) (S : Finset Offer) (hS : ∀ j∈S,Eligible G j)
    (a : HostEdge G) (j : S) :
    a.val∈j.val.edges ↔ ∃ i : Fin 3,rawProxyPhysicalIncidence G S hS j i=a := by
  constructor
  · intro h
    have he : a.val=(j.val.a,j.val.b) ∨ a.val=(j.val.b,j.val.c) ∨ a.val=(j.val.a,j.val.c) := by
      simpa [Offer.edges,List.mem_cons,or_comm,or_left_comm,or_assoc] using h
    rcases he with h|h|h
    · exact ⟨0,Subtype.ext h.symm⟩
    · exact ⟨1,Subtype.ext h.symm⟩
    · exact ⟨2,Subtype.ext h.symm⟩
  · rintro ⟨i,hi⟩
    have h : (nativeOrderedTriangleRoot j.val i).val=a.val :=
      congrArg (fun z : HostEdge G=>z.val) hi
    rw [←h]
    exact mem_faceEdges.mp (nativeOrderedTriangleRoot j.val i).property

theorem raw_proxy_physical_incidence_injective (G : Graph) (S : Finset Offer)
    (hS : ∀ j∈S,Eligible G j) (j : S) :
    Function.Injective (rawProxyPhysicalIncidence G S hS j) := by
  intro i k h
  apply native_ordered_triangle_root_injective j.val
  apply Subtype.ext
  exact congrArg (fun e : HostEdge G=>e.val) h

theorem raw_proxy_physical_const_row (G : Graph) (S : Finset Offer) (hS : ∀ j∈S,Eligible G j)
    (a : HostEdge G) (F : Offer→ℝ) :
    rawProxySlotRow (rawProxyPhysicalIncidence G S hS) (fun j _=>F j.val) a =
      ∑ j∈S.filter (fun T=>a.val∈T.edges),F j := by
  classical
  unfold rawProxySlotRow
  let map (z : S×Fin 3) : Offer := z.1.val
  refine Finset.sum_bij (fun z _=>map z) ?_ ?_ ?_ (fun _ _=>rfl)
  · intro z hz
    have he := (Finset.mem_filter.mp hz).2
    exact Finset.mem_filter.mpr ⟨z.1.property,(raw_proxy_physical_incidence_iff G S hS a z.1).mpr ⟨z.2,he⟩⟩
  · rintro ⟨j,i⟩ hi ⟨k,l⟩ hl hjk
    have hJ : j=k := Subtype.ext hjk
    subst k
    have h₁ := (Finset.mem_filter.mp hi).2
    have h₂ := (Finset.mem_filter.mp hl).2
    have h : i=l := raw_proxy_physical_incidence_injective G S hS j (h₁.trans h₂.symm)
    subst l
    rfl
  · intro j hj
    obtain ⟨i,hi⟩ := (raw_proxy_physical_incidence_iff G S hS a
      ⟨j,(Finset.mem_filter.mp hj).1⟩).mp (Finset.mem_filter.mp hj).2
    exact ⟨(⟨j,(Finset.mem_filter.mp hj).1⟩,i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩

theorem raw_proxy_physical_weighted_row (G : Graph) (S : Finset Offer) (hS : ∀ j∈S,Eligible G j)
    (a : HostEdge G) (F : Offer→ℝ) :
    rawProxyWeightedRow (rawProxyPhysicalIncidence G S hS) (fun j=>F j.val) a =
      ∑ j∈S.filter (fun T=>a.val∈T.edges),F j :=
  raw_proxy_physical_const_row G S hS a F

theorem raw_proxy_physical_true_derivative (G : Graph) (S : Finset Offer) (hS : ∀ j∈S,Eligible G j)
    (hG : G.Nodup) (a : HostEdge G) {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) :
    HasDerivAt (rawResourceMarginal S G a.val)
      (rawProxySlotRow (rawProxyPhysicalIncidence G S hS)
        (fun j _=>-gateEligibilityMean (S.erase j.val) G j.val t) a) t := by
  rw [raw_proxy_physical_const_row G S hS a (fun T : Offer=>-gateEligibilityMean (S.erase T) G T t),
    Finset.sum_neg_distrib]
  have hEq : physicalMarginalForcing S G a.val t =
      ∑ T∈S.filter (fun T=>a.val∈T.edges),gateEligibilityMean (S.erase T) G T t := by
    unfold physicalMarginalForcing
    exact Finset.sum_congr (by ext T; simp only [Finset.mem_filter]) (fun _ _=>rfl)
  rw [←hEq]
  exact rawResourceMarginal_hasDerivAt S G hG a.val ht.1 ht.2

theorem raw_proxy_physical_true_acceptance_row (G : Graph) (S : Finset Offer)
    (hS : ∀ j∈S,Eligible G j) (hG : G.Nodup) (a : HostEdge G) {t : ℝ} (ht : t≤1) :
    rawProxyWeightedRow (rawProxyPhysicalIncidence G S hS)
      (fun j=>rawPhysicalAcceptanceMean S G j.val t) a≤1 := by
  rw [raw_proxy_physical_weighted_row G S hS a (fun T : Offer=>rawPhysicalAcceptanceMean S G T t)]
  exact raw_physical_acceptance_row_le_one S G hG a.val ht

#print axioms raw_proxy_physical_true_derivative
#print axioms raw_proxy_physical_true_acceptance_row
end
end JSP960.TrueFourCycle
