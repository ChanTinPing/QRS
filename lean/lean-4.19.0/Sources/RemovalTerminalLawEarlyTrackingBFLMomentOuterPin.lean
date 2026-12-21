module

public import RemovalTerminalLawEarlyTrackingBFLMomentOuterGeometry
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

theorem finitePin_canonicalEdge_eq_roles (a b c d : ℕ)
    (h : canonicalEdge a b=canonicalEdge c d) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  unfold canonicalEdge at h
  by_cases hab : a≤b <;> by_cases hcd : c≤d
  · left
    simpa [min_eq_left hab,max_eq_right hab,min_eq_left hcd,max_eq_right hcd] using Prod.mk.inj h
  · right
    simpa [min_eq_left hab,max_eq_right hab,min_eq_right (le_of_not_ge hcd),max_eq_left (le_of_not_ge hcd)]
      using Prod.mk.inj h
  · right
    have H := Prod.mk.inj h
    simp only [min_eq_right (le_of_not_ge hab),max_eq_left (le_of_not_ge hab),
      min_eq_left hcd,max_eq_right hcd] at H
    exact ⟨H.2,H.1⟩
  · left
    have H := Prod.mk.inj h
    simp only [min_eq_right (le_of_not_ge hab),max_eq_left (le_of_not_ge hab),
      min_eq_right (le_of_not_ge hcd),max_eq_left (le_of_not_ge hcd)] at H
    exact ⟨H.2,H.1⟩

noncomputable def bflTypedPinRoster (s : LadderState) (y N : ℕ) (rho : ℕ → Fin N)
    (ed : Fin (s.last+1) × Fin (s.last+1)) (u : Fin N × Fin N) :
    Finset (Fin (s.last+1)→Fin N) := by
  classical
  exact (bflOuterEmbeddingRoster s y N rho).filter
    fun f => bflTypedImage f ed=canonicalEdge u.1.val u.2.val

def bflHostSeenValid {N : ℕ} (u : Fin N×Fin N) (U : Finset (Fin N)) (W : Finset Edge) : Prop :=
  ({u.1,u.2} : Finset (Fin N))⊆U ∧
    ∀ e∈W,∃ a∈U,∃ b∈U,e=canonicalEdge a.val b.val

theorem bflHostSeen_valid_extend (s : LadderState) (hs : LadderGood s) (y N : ℕ)
    (u : Fin N×Fin N) (U : Finset (Fin N)) (W : Finset Edge) (f : Fin (s.last+1)→Fin N)
    (hU : bflHostSeenValid u U W) :
    bflHostSeenValid u (U∪Finset.univ.image f) (W∪bflOuterTestEdges s y f) := by
  refine ⟨hU.1.trans Finset.subset_union_left,?_⟩
  intro e he
  rcases Finset.mem_union.mp he with h|h
  · obtain ⟨a,ha,b,hb,hEq⟩ := hU.2 e h
    exact ⟨a,Finset.mem_union_left _ ha,b,Finset.mem_union_left _ hb,hEq⟩
  · rw [←bflTypedImage_outer_eq s hs y N f] at h
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨f p.1,Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
      f p.2,Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),rfl⟩

theorem bflHostSeen_endpoints {N : ℕ} (u : Fin N×Fin N) (U : Finset (Fin N))
    (W : Finset Edge) (hU : bflHostSeenValid u U W) (a b : Fin N)
    (h : canonicalEdge a.val b.val∈W) : a∈U ∧ b∈U := by
  obtain ⟨a',ha,b',hb,hEq⟩ := hU.2 _ h
  rcases finitePin_canonicalEdge_eq_roles _ _ _ _ hEq with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact ⟨Fin.ext h₁ ▸ ha,Fin.ext h₂ ▸ hb⟩
  · exact ⟨Fin.ext h₁ ▸ hb,Fin.ext h₂ ▸ ha⟩

theorem bflTypedPin_mask_nonempty (s : LadderState) (y N : ℕ) (rho : ℕ→Fin N)
    (ed : Fin (s.last+1) × Fin (s.last+1)) (he : ed∈bflTypedOuterEdges s y)
    (u : Fin N×Fin N) (f : Fin (s.last+1)→Fin N) (hf : f∈bflTypedPinRoster s y N rho ed u)
    (U : Finset (Fin N)) (W : Finset Edge) (hU : bflHostSeenValid u U W) :
    (exposedFreeMask (bflTypedRoots s y) U f).Nonempty := by
  obtain ⟨_,hp⟩ := Finset.mem_filter.mp hf
  have hu₁ : u.1∈U := hU.1 (by simp)
  have hu₂ : u.2∈U := hU.1 (by simp)
  have H (v : Fin (s.last+1)) (hf : f v∈U) (hV : v.val∈bflOuterFree s.last y) :
      v∈exposedFreeMask (bflTypedRoots s y) U f := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩,hf⟩
    intro hv
    exact Finset.disjoint_left.mp (bflOuter_roots_free_disjoint s.last y)
      ((Finset.mem_filter.mp hv).2) hV
  have he' := (Finset.mem_filter.mp he).2
  have he'' : ed.1.val∈bflOuterFree s.last y ∨ ed.2.val∈bflOuterFree s.last y :=
    (Finset.mem_filter.mp he').2
  have hi : (f ed.1)∈U ∧ (f ed.2)∈U := by
    rcases finitePin_canonicalEdge_eq_roles _ _ _ _ hp with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact ⟨Fin.ext h₁ ▸ hu₁,Fin.ext h₂ ▸ hu₂⟩
    · exact ⟨Fin.ext h₁ ▸ hu₂,Fin.ext h₂ ▸ hu₁⟩
  rcases he'' with h|h
  · exact ⟨ed.1,H _ hi.1 h⟩
  · exact ⟨ed.2,H _ hi.2 h⟩

end JSP960.RemovalTerminalLaw
