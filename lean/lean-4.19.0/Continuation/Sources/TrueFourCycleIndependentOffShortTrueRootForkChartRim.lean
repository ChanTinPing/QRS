module

public import TrueFourCycleIndependentOffShortTrueRootForkTerminalAnchor
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem off_short_root_fork_other_edge (e : Edge) (x : ℕ) (hx : x∈offExposeEndpoints e)
    (he : e.1<e.2) :
    offExposeEndpoints e={x,offShortFormalOther x e} ∧
    canonicalEdge x (offShortFormalOther x e)=e ∧ x≠offShortFormalOther x e := by
  simp only [offExposeEndpoints,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with h|h
  · simp [h,offShortFormalOther,offExposeEndpoints,canonicalEdge,min_eq_left he.le,
      max_eq_right he.le,he.ne]
  · simp [h,offShortFormalOther,offExposeEndpoints,canonicalEdge,min_eq_right he.le,
      max_eq_left he.le,he.ne.symm,Finset.pair_comm]

private theorem off_short_root_fork_nodup_painted (U : Finset ℕ) (φ : ℕ→ℕ)
    (hInj : Set.InjOn φ (↑U : Set ℕ)) (R : List ℕ) (hND : R.Nodup) (hU : ∀ v∈R,v∈U) :
    (R.map φ).Nodup := by
  induction R with
  | nil => simp
  | cons x R ih =>
    obtain ⟨hx,hR⟩ := List.nodup_cons.mp hND
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih hR (fun v hv=>hU v (List.mem_cons_of_mem _ hv))⟩
    intro h
    obtain ⟨v,hv,he⟩ := List.mem_map.mp h
    exact hx ((hInj (hU v (List.mem_cons_of_mem _ hv)) (hU x List.mem_cons_self) he) ▸ hv)

/-- Read the entire ordered wheel directly from the given paired
actual chart, including the true closing edge at the shared mark. -/
theorem off_short_true_root_fork_chart_rim
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (hUnique : ∀ t∈C.roster,∀ u∈C.roster,t.c=u.c→t=u)
    (t u : Offer) (ht : t∈C.roster) (hu : u∈C.roster)
    (hType : C.physical t=C.physical u)
    (hInj : Set.InjOn C.φ (↑(offShortFormalPairSupport C hs t u ht hu) : Set ℕ))
    (hDistinct : degreeGateBirthParent t≠degreeGateBirthParent u)
    (hCut : ∀ j,¬DegreeGateSharedIndex
      (degreeGateResourceAddress C hs (degreeGateBirthParent t) (C.live t ht).1)
      (degreeGateResourceAddress C hs (degreeGateBirthParent u) (C.live u hu).1) j) :
    ∃ (x s y z : ℕ) (A B : List ℕ),
      degreeGatePaintEdge C.φ (0,1)=edge x s ∧
      OffShortAliasRimTrace x s A (degreeGateOfferAddress C hs t ht).1 ∧
      OffShortAliasRimTrace x s B (degreeGateOfferAddress C hs u hu).1 ∧
      (s::A).getLast?=some y ∧ (s::B).getLast?=some z ∧
      faceVerts (C.physical t)={x,y,z} ∧ edge y z∈faceEdges (C.physical t) ∧
      x∉s::A ∧ x∉s::B ∧ (x::offShortRootForkRim s A B).Nodup := by
  let e := degreeGateBirthParent t
  let f := degreeGateBirthParent u
  let he : e∈C.graph := (C.live t ht).1
  let hf : f∈C.graph := (C.live u hu).1
  let U := offShortFormalPairSupport C hs t u ht hu
  obtain ⟨v,hve,hvf⟩ := off_short_root_fork_actual_terminal_anchor C hs t u ht hu hType hInj
  obtain ⟨W,V,hW,hV,hPW,hPV,hv₀,hvW,hvV,hDis⟩ :=
    off_short_true_root_fork_two_arms C hs hUnique e f he hf v hCut hve hvf
  let s := offShortFormalOther v (0,1)
  let y := offShortFormalOther v e
  let z := offShortFormalOther v f
  let A := W.map (fun q=>q.1.c)
  let B := V.map (fun q=>q.1.c)
  have heO : e.1<e.2 := t.ab
  have hfO : f.1<f.2 := u.ab
  obtain ⟨hvSet,hRoot,hvs⟩ := off_short_root_fork_other_edge (0,1) v hv₀ (by decide)
  obtain ⟨hySet,hyEdge,_hvy⟩ := off_short_root_fork_other_edge e v hve heO
  obtain ⟨hzSet,hzEdge,_hvz⟩ := off_short_root_fork_other_edge f v hvf hfO
  have hyz : y≠z := by
    intro h
    apply hDistinct
    calc
      e = canonicalEdge v y := hyEdge.symm
      _ = canonicalEdge v z := congrArg (canonicalEdge v) h
      _ = f := hzEdge
  have hs₀ : (0,1)∈C.graph := hs.root_mem
  have hvU : v∈U := off_short_root_fork_support_root C hs t u ht hu hv₀
  have hsM : s∈offExposeEndpoints (0,1) := by
    rw [hvSet]
    simp [s]
  have hsU : s∈U := off_short_root_fork_support_root C hs t u ht hu hsM
  have hyU : y∈U := off_short_root_fork_support_terminal C hs t u ht hu (by rw [hySet]; simp [y])
  have hzU : z∈U := by
    have h := off_short_root_fork_support_terminal C hs u t hu ht (show z∈offExposeEndpoints f by rw [hzSet]; simp [z])
    simpa only [U,offShortFormalPairSupport,Finset.union_comm] using h
  have hUL : ∀ j∈A,j∈U := off_short_old_actual_rim_top_mem_support C hs (0,1) e f W hW hs₀ he hf
  have hUR : ∀ j∈B,j∈U := by
    intro k hk
    have h := off_short_old_actual_rim_top_mem_support C hs (0,1) f e V hV hs₀ hf he k hk
    simpa only [U,offShortFormalPairSupport,Finset.union_comm] using h
  have hvle : v≤1 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv₀
    omega
  have hsle : s≤1 := by
    have h := hsM
    simp only [offExposeEndpoints,Finset.mem_insert,Finset.mem_singleton] at h
    omega
  have hNDL := (off_short_actual_atlas_arm_tops C (0,1) e W hW).1
  have hNDR := (off_short_actual_atlas_arm_tops C (0,1) f V hV).1
  have hBigL (j : ℕ) (hj : j∈A) : 1<j := by
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hj
    exact (off_short_actual_atlas_arm_tops C (0,1) e W hW).2 w hw
  have hBigR (j : ℕ) (hj : j∈B) : 1<j := by
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hj
    exact (off_short_actual_atlas_arm_tops C (0,1) f V hV).2 w hw
  have hEach (l : List ℕ) (hL : ∀ j∈l,j∈U) (hBig : ∀ j∈l,1<j) : C.φ v∉C.φ s::l.map C.φ := by
    intro hm
    rcases List.mem_cons.mp hm with hm|hm
    · exact hvs (hInj hvU hsU hm)
    · obtain ⟨j,hj,hjv⟩ := List.mem_map.mp hm
      exact not_le_of_gt (hBig j hj) ((hInj (hL j hj) hvU hjv).symm ▸ hvle)
  have hAll (j : ℕ) (hj : j∈v::offShortRootForkRim s A B) : j∈U := by
    rcases List.mem_cons.mp hj with rfl|hj
    · exact hvU
    rcases List.mem_append.mp hj with hj|hj
    · rcases List.mem_cons.mp (List.mem_reverse.mp hj) with rfl|hj
      · exact hsU
      · exact hUL j hj
    · exact hUR j hj
  have hN : (v::offShortRootForkRim s A B).Nodup := by
    unfold offShortRootForkRim
    apply List.nodup_cons.mpr
    constructor
    · intro hv
      rcases List.mem_append.mp hv with hv|hv
      · rcases List.mem_cons.mp (List.mem_reverse.mp hv) with h|h
        · exact hvs h
        · exact not_le_of_gt (hBigL v h) hvle
      · exact not_le_of_gt (hBigR v hv) hvle
    · apply List.nodup_append'.mpr
      refine ⟨List.nodup_reverse.mpr (List.nodup_cons.mpr ⟨fun h=>not_le_of_gt (hBigL s h) hsle,hNDL⟩),
        hNDR,?_⟩
      intro j hJ hK
      rcases List.mem_cons.mp (List.mem_reverse.mp hJ) with h|h
      · exact not_le_of_gt (hBigR j hK) (h.symm ▸ hsle)
      · exact Finset.disjoint_left.mp hDis (List.mem_toFinset.mpr h) (List.mem_toFinset.mpr hK)
  have hLv := off_short_old_atlas_rim_is_top_list C (0,1) e W hW v hv₀ hvW
  have hRv := off_short_old_atlas_rim_is_top_list C (0,1) f V hV v hv₀ hvV
  have hTraceL := off_short_actual_atlas_arm_rim_readout C (0,1) e W hW v hv₀ hvW
  have hTraceR := off_short_actual_atlas_arm_rim_readout C (0,1) f V hV v hv₀ hvV
  have hYL := off_short_old_actual_atlas_last_painted C (0,1) e W hW v hv₀ hvW
  have hZR := off_short_old_actual_atlas_last_painted C (0,1) f V hV v hv₀ hvV
  have hPaint (g : Edge) (x : ℕ) (hx : x∈offExposeEndpoints g) (hg : g.1<g.2) :
      degreeGatePaintEdge C.φ g=edge (C.φ x) (C.φ (offShortFormalOther x g)) := by
    simp only [offExposeEndpoints,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with h|h <;>
      simp [h,offShortFormalOther,degreeGatePaintEdge,edge,canonicalEdge,min_comm,max_comm,hg.ne.symm]
  have hFace (r : Offer) (hr : r∈C.roster) (hh : v∈offExposeEndpoints (degreeGateBirthParent r)) :
      edge (C.φ v) (C.φ (offShortFormalOther v (degreeGateBirthParent r)))∈faceEdges (C.physical r) := by
    rw [←hPaint _ _ hh r.ab,off_short_old_painted_sigma_edges C r hr]
    simp [degreeGatePaintEdge,degreeGateBirthParent,edge,canonicalEdge]
  have hEy := edge_mem_faceEdges_iff.mp (hFace t ht hve)
  have hOther := hFace u hu hvf
  rw [←hType] at hOther
  have hEz := edge_mem_faceEdges_iff.mp hOther
  have hYZ : C.φ y≠C.φ z := fun h=>hyz (hInj hyU hzU h)
  have hSet : faceVerts (C.physical t)={C.φ v,C.φ y,C.φ z} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro k hk
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with rfl|rfl|rfl
      · exact hEy.1
      · exact hEy.2.1
      · exact hEz.2.1
    · have hVY : C.φ v≠C.φ y := hEy.2.2
      have hVZ : C.φ v≠C.φ z := hEz.2.2
      simp [faceVerts_card,hVY,hVZ,hYZ]
  refine ⟨C.φ v,C.φ s,C.φ y,C.φ z,A.map C.φ,B.map C.φ,hPaint _ _ hv₀ (by decide),?_ ,?_ ,
    hYL,hZR,hSet,edge_mem_faceEdges_iff.mpr ⟨hEy.2.1,hEz.2.1,hYZ⟩,
    hEach A hUL hBigL,hEach B hUR hBigR,?_⟩
  · dsimp only at hTraceL
    rw [hPW] at hTraceL
    have hLabels : (W.map (fun q=>offShortFormalOther v q.2)).map C.φ = A.map C.φ :=
      congrArg (List.map C.φ) hLv
    rw [←hLabels]
    simp only [s,List.map_map,Function.comp_def]
    exact hTraceL
  · dsimp only at hTraceR
    rw [hPV] at hTraceR
    have hLabels : (V.map (fun q=>offShortFormalOther v q.2)).map C.φ = B.map C.φ :=
      congrArg (List.map C.φ) hRv
    rw [←hLabels]
    simp only [s,List.map_map,Function.comp_def]
    exact hTraceR
  · simpa only [offShortRootForkRim,List.map_cons,List.map_append,List.map_reverse] using
      off_short_root_fork_nodup_painted U C.φ hInj _ hN hAll

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
