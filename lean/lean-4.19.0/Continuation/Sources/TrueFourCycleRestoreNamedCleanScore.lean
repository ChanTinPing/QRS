module

public import TrueFourCycleRestorePrivateSlots
public import TrueFourCycleRestoreRawIntegrandBound
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.ChronologicalScan
open JSP960.BookSingleSurvival.Catalog JSP960.BookPrivateCavity.SameM
open scoped Classical
noncomputable section

set_option maxHeartbeats 650000 in
/-- Write the physical lifetime chart as one common array before the
    two gate thresholds are read. The raw score and every model
    coordinate have the same source q_H and rim order. -/
theorem restore_named_clean_pathwise_score {n J : ℕ} (a b c d : Fin n) (g : Graph)
    (L : List Offer) (prio : Offer→ℝ) (hd : distinctCycle a b c d)
    (hS : L.Pairwise (fun T U=>prio T<prio U)) (hU : ∀ T∈L,prio T∈Ioo (0:ℝ) 1)
    (T U : Offer) (hT : faceVerts T={a.val,b.val,c.val}) (hV : faceVerts U={a.val,c.val,d.val})
    (hNe : prio T≠prio U) (q : ℝ)
    (es : Fin J ↪ HostEdge g) (life : Fin J→ℝ)
    (hFull : ∀ e : HostEdge g,e.val∈restoreRimSeed g a b c d ↔ ∃ i,es i=e)
    (hOnly : ∀ A∈L,nativeRimInternal a b c d A=true ↔ A=T ∨ A=U)
    (hForce : ∀ e : Edge,coversFocus (restoreRimVertices a b c d) {e} →
      ∀ t≤(1:ℝ),untouched g L prio e t ↔
      restoreForceSafe (nativeRimInternal a b c d) g L prio {e} t ∧
        untouched g (restoreExterior (nativeRimInternal a b c d) L) prio e t)
    (hPrivate : ∀ t∈({1,prio T,prio U}:Finset ℝ),0≤t → t≤1 →
      ∀ i,untouched g (restoreExterior (nativeRimInternal a b c d) L) prio (es i).val t ↔ t<life i) :
    let lifeOf := restorePhysicalPrivateLife es life
    restoreLiteralOrderScore g q a b c d L =
      restorePackedRimScore q (fun i=>decide (nativeRimEdges a b c d i∈g))
        (fun i=>lifeOf (nativeRimEdges a b c d i)) (lifeOf (edge a.val c.val))
        (prio T) (prio U) (decide (T∈L)) (decide (U∈L)) := by
  intro lifeOf
  let off := nativeRimInternal a b c d
  let rim := nativeRimEdges a b c d
  have hCovT (e : Edge) (he : e∈T.edges) : coversFocus (restoreRimVertices a b c d) {e} := by
    intro f hf
    obtain rfl := Finset.mem_singleton.mp hf
    obtain ⟨hL,hR⟩ := restore_internal_endpoints he
    have hET : faceVerts T⊆restoreRimVertices a b c d := by
      rw [hT]
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> simp [restoreRimVertices]
    exact ⟨hET hL,hET hR⟩
  have hCovU (e : Edge) (he : e∈U.edges) : coversFocus (restoreRimVertices a b c d) {e} := by
    intro f hf
    obtain rfl := Finset.mem_singleton.mp hf
    obtain ⟨hL,hR⟩ := restore_internal_endpoints he
    have hEU : faceVerts U⊆restoreRimVertices a b c d := by
      rw [hV]
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> simp [restoreRimVertices]
    exact ⟨hEU hL,hEU hR⟩
  have hCovR (i : Fin 4) : coversFocus (restoreRimVertices a b c d) {rim i} := by
    intro f hf
    obtain rfl := Finset.mem_singleton.mp hf
    exact restore_rim_endpoints_in_labels (a,b,c,d) i
  have hTime (A : Offer) (hA : A∈L) : prio A<1 := (hU A hA).2
  have hP (t : ℝ) (ht : t∈({1,prio T,prio U}:Finset ℝ)) (ht0 : 0≤t) (ht1 : t≤1)
      (e : Edge) (he : coversFocus (restoreRimVertices a b c d) {e}) :
      untouched g (restoreExterior off L) prio e t ↔ t<lifeOf e :=
    restore_private_life_edge_chart a b c d g (restoreExterior off L) prio es life hFull
      t ht0 (hPrivate t ht ht0 ht1) e he
  refine restore_one_diag_pathwise_packed_exact a b c d g L prio hd hS hTime T U hT hV hNe hOnly q
    (fun i=>decide (rim i∈g)) (fun i=>lifeOf (rim i)) (lifeOf (edge a.val c.val))
    (fun i=>by simp [rim]) (fun e he=>hForce e ?_) ?_ ?_ ?_
  · rcases he with h|h|⟨i,rfl⟩
    · exact hCovT e h
    · exact hCovU e h
    · exact hCovR i
  · intro hT'
    have hS := restore_single_diag_left_three a b c T hT hd.1 hd.2.1 hd.2.2.2.1
    have hh := hP (prio T) (by simp) (hU T hT').1.le (hTime T hT').le
    have hAll :
        (∀ e∈T.edges,untouched g (restoreExterior off L) prio e (prio T)) ↔
        (∀ e∈T.edges,prio T<lifeOf e) :=
      ⟨fun h e he=>(hh e (hCovT e he)).mp (h e he),
        fun h e he=>(hh e (hCovT e he)).mpr (h e he)⟩
    rw [hAll]
    simp only [←mem_faceEdges,hS,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
    rfl
  · intro hU'
    have hS := restore_single_diag_right_three a c d U hV hd.2.1 hd.2.2.1 hd.2.2.2.2.2
    have hh := hP (prio U) (by simp) (hU U hU').1.le (hTime U hU').le
    have hAll :
        (∀ e∈U.edges,untouched g (restoreExterior off L) prio e (prio U)) ↔
        (∀ e∈U.edges,prio U<lifeOf e) :=
      ⟨fun h e he=>(hh e (hCovU e he)).mp (h e he),
        fun h e he=>(hh e (hCovU e he)).mpr (h e he)⟩
    rw [hAll]
    simp only [←mem_faceEdges,hS,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
    rfl
  · intro i
    have hO := hP 1 (mem_insert_self _ _) zero_le_one le_rfl (rim i) (hCovR i)
    by_cases hi : rim i∈g
    · simpa [hi] using hO
    · exact ⟨fun h=>(restore_untouched_of_absent g (restoreExterior off L) prio (rim i) 1 hi h).elim,
        fun h=>(hi (of_decide_eq_true h.1)).elim⟩

end
end JSP960.TrueFourCycle
