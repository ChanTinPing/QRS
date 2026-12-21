module

public import TrueFourCycleHigherOffActualRimBlock
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival Finset
open scoped Classical
noncomputable section

private theorem higher_off_rim_not_extra {m : ℕ} (L : BirthLog m)
    (root : Fin 4↪ℕ) (hInit : L.initial=Finset.univ.map root)
    (hSeed : L.seed=within L.initial L.host) (e : Edge) (he : e∈L.extra) :
    ∀ k,higherOffPhysicalRim root k≠e := by
  intro k h
  have hH := (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).1
  have hx : root k∈L.initial := by rw [hInit]; exact Finset.mem_map.mpr ⟨k,Finset.mem_univ _,rfl⟩
  have hy : root (k+1)∈L.initial := by
    rw [hInit]; exact Finset.mem_map.mpr ⟨k+1,Finset.mem_univ _,rfl⟩
  have hXY : e.1∈L.initial ∧ e.2∈L.initial := by
    rw [←h]
    unfold higherOffPhysicalRim
    rcases le_total (root k) (root (k+1)) with hl|hl
    · rw [edge_of_le hl]; exact ⟨hx,hy⟩
    · rw [edge_comm,edge_of_le hl]; exact ⟨hy,hx⟩
  exact (Finset.mem_sdiff.mp he).2 (L.asEnrollment.seedOrdinary (by change e∈L.seed; rw [hSeed]; exact Finset.mem_filter.mpr ⟨hH,hXY.1,hXY.2⟩))

/-- No colour geometry assumptions remain besides the actual BirthLog
with all induced seed edges and at most one genuine surplus edge. -/
theorem higher_off_actual_low_rim_palette_adjacent {m : ℕ} (L : BirthLog m)
    (root : Fin 4↪ℕ) (hInit : L.initial=Finset.univ.map root)
    (hSeed : L.seed=within L.initial L.host) (extra : Edge)
    (hExtra : L.extra⊆{extra}) :
    let B := higherOffActualRimPalette L root extra
    B.card≤2 ∧ ¬isOppositeRimPair B := by
  intro B
  by_cases he : extra∈L.extra
  · have hE : L.extra={extra} := Finset.Subset.antisymm hExtra (Finset.singleton_subset_iff.mpr he)
    obtain ⟨ho,h1,h2⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1
    have hn := (L.hostCanonical _ ho).ne
    have hNo := higher_off_rim_not_extra L root hInit hSeed extra he
    suffices H : ∀ u v, edge u v=extra → u∈L.enrolled → v∈L.enrolled →
      L.rank u≤L.rank v → B.card≤2 ∧ ¬isOppositeRimPair B by
      have hEq : edge extra.1 extra.2=extra := by rw [edge_of_le (L.hostCanonical _ ho).le]
      rcases le_total (L.rank extra.1) (L.rank extra.2) with hr|hr
      · exact H _ _ hEq h1 h2 hr
      · exact H _ _ ((edge_comm _ _).trans hEq) h2 h1 hr
    intro u v hEq hu hv hRank
    have hE' : L.extra={edge u v} := hEq.symm ▸ hE
    have hvNew : v∉L.initial := by
      intro hvI
      have huZero : L.rank u=0 := by rw [L.initRank _ hvI] at hRank; omega
      have huI : u∈L.initial := by
        rcases Finset.mem_union.mp hu with huI|huBirth
        · exact huI
        · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp huBirth
          exact ((L.freshRank j).ne' huZero).elim
      exact (Finset.mem_sdiff.mp he).2 (L.asEnrollment.seedOrdinary (by
        change extra∈L.seed
        rw [hSeed,←hEq]
        apply Finset.mem_filter.mpr
        refine ⟨?_,?_⟩
        · rwa [hEq]
        · rcases le_total u v with hl|hl
          · rw [edge_of_le hl]; exact ⟨huI,hvI⟩
          · rw [edge_comm,edge_of_le hl]; exact ⟨hvI,huI⟩))
    have hvBirth := (Finset.mem_union.mp hv).resolve_left hvNew
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hvBirth
    have hNR (k : Fin 4) : higherOffPhysicalRim root k≠edge u (L.label i) := by
      rw [hEq]
      exact hNo k
    rcases Finset.mem_union.mp hu with huI|huBirth
    · rw [hInit] at huI
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp huI
      have hh := higher_off_root_extra_actual_rim_block L root hInit i j hRank hE' hNR
      simpa [B,hEq] using hh
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp huBirth
      have hh := higher_off_nonroot_extra_actual_rim_block L root hInit i j hRank hE' hNR
      simpa [B,hEq] using hh
  · have hEmpty : B=∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro i hi
      obtain ⟨U,hAd,hBirth,_,_⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨e,_,hMem⟩ := exceptional_has_extra hAd hBirth
      exact he ((Finset.mem_singleton.mp (hExtra hMem)) ▸ hMem)
    rw [hEmpty]
    decide

#print axioms higher_off_actual_low_rim_palette_adjacent
end
end JSP960.TrueFourCycle
