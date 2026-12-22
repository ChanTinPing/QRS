module

public import CriticalQueryTrueResidualForestActualEditFootprintExact
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
open scoped Classical
noncomputable section
variable {V E : Type*} [Fintype V]

theorem forest_graphic_edgefinset_card (a b : E→V)
    (hI : Function.Injective (fun i=>s(a i,b i))) (hNe : ∀ i,a i≠b i) (S : Finset E) :
    Nat.card (forestGraphicGraph a b S).edgeSet=S.card := by
  classical
  rw [Nat.card_eq_fintype_card,←edgeFinset_card]
  have h : (forestGraphicGraph a b S).edgeFinset=S.image (fun i=>s(a i,b i)) := by
    ext z
    rw [mem_edgeFinset,forestGraphicGraph,edgeSet_fromEdgeSet,Set.mem_sdiff,mem_image]
    constructor
    · exact And.left
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi,rfl⟩,by simpa using hNe i⟩
  rw [h,card_image_of_injective _ hI]

theorem forest_adj_count (G : SimpleGraph V) :
    (∑ i : V,∑ j : V,if G.Adj i j then (1:ℕ) else 0)=2*Nat.card G.edgeSet := by
  classical
  have h (i : V) : (∑ j : V,if G.Adj i j then (1:ℕ) else 0)=G.degree i := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,←card_neighborFinset_eq_degree]
    have he : (univ.filter (G.Adj i))=G.neighborFinset i := by
      ext j
      simp [mem_neighborFinset]
    rw [he]
    rfl
  simp_rw [h]
  rw [Nat.card_eq_fintype_card,←edgeFinset_card]
  exact G.sum_degrees_eq_twice_card_edges

theorem forest_chart_edge_count {P Q : Type*} [Fintype P] [Fintype Q]
    (H : SimpleGraph V) (C : P⊕Q ≃ V) (A : SimpleGraph P) (B : SimpleGraph Q)
    (hA : ∀ i j,H.Adj (C (.inl i)) (C (.inl j))↔A.Adj i j)
    (hB : ∀ i j,H.Adj (C (.inr i)) (C (.inr j))↔B.Adj i j)
    (hNo : ∀ i j,¬H.Adj (C (.inl i)) (C (.inr j))) :
    Nat.card H.edgeSet=Nat.card A.edgeSet+Nat.card B.edgeSet := by
  classical
  have h := forest_adj_count H
  have hCount : (∑ i : V,∑ j : V,if H.Adj i j then (1:ℕ) else 0)=
      ∑ i : P⊕Q,∑ j : P⊕Q,if H.Adj (C i) (C j) then 1 else 0 := by
    rw [←C.sum_comp (fun i=>∑ j : V,if H.Adj i j then (1:ℕ) else 0)]
    apply sum_congr rfl
    intro i _
    exact (C.sum_comp (fun j=>if H.Adj (C i) j then (1:ℕ) else 0)).symm
  have hNo' (i : Q) (j : P) : ¬H.Adj (C (.inr i)) (C (.inl j)) :=
    fun h=>hNo j i h.symm
  rw [hCount] at h
  simp only [Fintype.sum_sum_type,hA,hB,hNo,hNo',ite_false,sum_const_zero,add_zero,zero_add] at h
  rw [forest_adj_count A,forest_adj_count B] at h
  omega

end
end JSP960.CriticalQuery.Predictable

