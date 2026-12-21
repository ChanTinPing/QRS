module

public import CriticalQueryActualLateNativeCyclicPGWRowBound
public import CriticalQueryActualLateNativeCyclicPGWChartChildren
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
open scoped Classical
noncomputable section

theorem native_pgw_closed_finish_width (s W T r : ℕ) (w : Path (Option (Fin (W+3))) T)
    (h : nativeCyclicCanonicalForestLegal r W T s w) :
    forestPlantedVisibleWidth s W (finalHistory T [] w)=0 := by
  have hV := (native_pgw_frame_path_valid s W [] T w
    (by simp [nativePGWFrame,forestPlantedOrdinalDecode,ForestPlantedOrdinalFrame.empty,forestPlantedVisibleWidth])
    (by simp [nativePGWFrame,forestPlantedOrdinalDecode,ForestPlantedOrdinalFrame.empty])
    (by simp [nativePGWFrame,forestPlantedOrdinalDecode,ForestPlantedOrdinalFrame.empty,ForestPlantedOrdinalParentGood])
    h.1).1
  let D := forestPlantedOrdinalFromTape s W T w
  change D.processed+forestPlantedVisibleWidth s W (finalHistory T [] w)=D.known at hV
  have he : D.processed=D.known := h.2.1
  omega

theorem native_pgw_index_row_nodup_children (p k : ℕ) (ts : List (Option ℕ))
    (x : ℕ×List ℕ) (h : x∈nativePgwIndexRows p k ts) : x.2.Nodup := by
  induction ts generalizing p k with
  | nil => cases h
  | cons a ts ih =>
    cases a with
    | none => exact ih p k h
    | some a =>
      change x∈(p,List.range' k a)::nativePgwIndexRows (p+1) (k+a) ts at h
      rcases List.mem_cons.mp h with he|he
      · rw [he]; exact List.nodup_range'
      · exact ih _ _ he

def nativePgwVisibleVertices {r : ℕ} (G : SimpleGraph (Fin r)) : Finset (Fin r) :=
    univ.filter (fun x=>∃ y,G.Adj x y)

set_option maxHeartbeats 6300000 in
theorem native_pgw_chart_replay_data {r W T : ℕ} {G : SimpleGraph (Fin r)}
    (F : NativePgwGraphChart G) (d : Fin r) (w : Path (Option (Fin (W+3))) T)
    (h : nativeCyclicCanonicalForestLegal r W T F.ls.sum w)
    (hD : F.D=forestPlantedOrdinalFromTape F.ls.sum W T w) :
    let ts := nativePgwTraceLetters W T w
    let L := nativePgwIndexRows 0 F.ls.sum ts
    let f := F.labelNat d
    ∃ D : NativePgwReplayData (nativePgwVisibleVertices G) F.children,
      D.roots=(List.range' 0 F.ls.sum).map f ∧
      D.rows=nativePgwMapRows f L ∧
      D.roots.length=F.ls.sum ∧
      nativePgwFifoCountList D.rows=nativePgwLiteralSizes W T w ∧
      D.roots++nativePgwFifoBirthLabelList D.rows=(List.range' 0 F.D.known).map f := by
  intro ts L f
  have hEnd := native_pgw_closed_finish_width F.ls.sum W T r w h
  obtain ⟨hQ,hCount,hPairs'⟩:=native_pgw_closed_tape_index_rows F.ls.sum W T w h.1 hEnd
  have hPairs : nativePgwIndexParentPairs L=F.D.parentPairs := hPairs'.trans (congrArg ForestPlantedOrdinalFrame.parentPairs hD.symm)
  have hFrame : ts.foldl ForestPlantedOrdinalFrame.step (ForestPlantedOrdinalFrame.empty F.ls.sum)=F.D := by
    rw [hD]
    change _=((finalHistory T [] w).reverse.map (Option.map Fin.val)).foldl
      ForestPlantedOrdinalFrame.step (ForestPlantedOrdinalFrame.empty F.ls.sum)
    rw [native_pgw_trace_from_final_history]
    rfl
  have hCounters := native_pgw_fold_count_counters (ForestPlantedOrdinalFrame.empty F.ls.sum) ts
  dsimp only at hCounters
  rw [hFrame] at hCounters
  have hP := hCounters.1
  have hK := hCounters.2
  simp only [ForestPlantedOrdinalFrame.empty,zero_add] at hP
  change F.D.known=F.ls.sum+(nativePgwCountLetters ts).sum at hK
  have hClose : F.D.processed=F.D.known := by rw [hD]; exact h.2.1
  have hP' : (L.map Prod.fst)=List.range' 0 F.D.known := by
    rw [←hClose,hP]
    exact native_pgw_index_rows_parent_labels _ _ _
  have hInj (i j : ℕ) (hi : i<r) (hj : j<r) (he : f i=f j) : i=j := by
    have hh := congrArg F.rank he
    exact (F.rank_labelNat d hi).symm.trans (hh.trans (F.rank_labelNat d hj))
  have hRows : ((nativePgwMapRows f L).map Prod.fst)=(List.range' 0 F.D.known).map f := by
    unfold nativePgwMapRows
    rw [←hP',List.map_map,List.map_map]
    rfl
  have hParents : ((nativePgwMapRows f L).map Prod.fst).toFinset=nativePgwVisibleVertices G := by
    rw [hRows]
    ext x
    simp only [List.mem_toFinset,nativePgwVisibleVertices,mem_filter,mem_univ,true_and,
      F.visible_iff_seen,List.mem_map,List.mem_range'_1,zero_le,zero_add]
    constructor
    · rintro ⟨a,ha,hx⟩
      have haR := ha.trans_le F.hR
      have he := F.rank_labelNat d haR
      rw [←hx,he]
      exact ha
    · intro hx
      exact ⟨F.rank x,hx,F.labelNat_rank d x⟩
  have hN : ((nativePgwMapRows f L).map Prod.fst).Nodup := by
    rw [hRows]
    apply (List.nodup_range' (s:=0) (n:=F.D.known)).map_on
    intro x hx y hy hxy
    have hx' := (List.mem_range'_1.mp hx).2
    have hy' := (List.mem_range'_1.mp hy).2
    exact hInj x y ((Nat.zero_add _ ▸ hx').trans_le F.hR) ((Nat.zero_add _ ▸ hy').trans_le F.hR) hxy
  have hC (x : ℕ) (ys : List ℕ) (hxy : (x,ys)∈L) (y : ℕ) (hy : y∈ys) : y<r := by
    have hh := (native_pgw_index_row_children L (native_pgw_index_rows_nodup _ _ _) _ hxy y).2 hy
    rw [hPairs] at hh
    exact (F.hD.2.2 _ hh).2.2.trans_le F.hR
  let DR : NativePgwReplayData (nativePgwVisibleVertices G) F.children := {
    roots := (List.range' 0 F.ls.sum).map f
    rows := nativePgwMapRows f L
    hFIFO := native_pgw_map_rows_fifo _ _ _ hQ
    hParentSet := hParents
    hParentNodup := hN
    hChildSet := by
      intro x ys hxy
      obtain ⟨⟨a,bs⟩,hMem,he⟩:=List.mem_map.mp hxy
      have hEq : (f a,bs.map f)=(x,ys) := he
      cases hEq
      have ha : a∈L.map Prod.fst := List.mem_map.mpr ⟨(a,bs),hMem,rfl⟩
      rw [hP'] at ha
      have ha' := (List.mem_range'_1.mp ha).2
      exact F.row_children d L (native_pgw_index_rows_nodup _ _ _) hPairs a bs hMem
        ((Nat.zero_add _ ▸ ha').trans_le F.hR)
    hChildNodup := by
      intro x ys hxy
      obtain ⟨⟨a,bs⟩,hMem,he⟩:=List.mem_map.mp hxy
      have hEq : (f a,bs.map f)=(x,ys) := he
      cases hEq
      apply (native_pgw_index_row_nodup_children _ _ _ _ hMem).map_on
      intro b hb c hc hbc
      exact hInj b c (hC a bs hMem b hb) (hC a bs hMem c hc) hbc }
  refine ⟨DR,rfl,rfl,by simp [DR],?_,?_⟩
  · change nativePgwFifoCountList (nativePgwMapRows f L)=_
    rw [native_pgw_map_rows_counts]
    exact hCount
  · change (List.range' 0 F.ls.sum).map f++nativePgwFifoBirthLabelList (nativePgwMapRows f L)=_
    rw [native_pgw_map_rows_births,native_pgw_index_rows_birth_labels,←List.map_append,hK]
    congr 1
    simpa only [Nat.one_mul,Nat.zero_add] using (List.range'_append (s:=0) (m:=F.ls.sum)
      (n:=(nativePgwCountLetters ts).sum) (step:=1))

#print axioms native_pgw_chart_replay_data
end
end JSP960.CriticalQuery.FixedSample

