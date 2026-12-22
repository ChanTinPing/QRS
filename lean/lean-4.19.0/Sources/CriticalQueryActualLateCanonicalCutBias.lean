module

public import CriticalQueryActualLateCalendarSupport
public import CriticalQueryActualLateShallowPopRows
public import CriticalQueryActualLatePositivePhysicalCut
public import CriticalQueryActualLateMaskMeanRate
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem ordinal_script_good_from_final_list {W : ℕ} (cap n : ℕ)
    (h : List (IntegerAction W)) (a : Path (IntegerAction W) n)
    (hh : ordinalCountListGood cap (finalHistory n h a)) :
    ordinalCountListGood cap h ∧ ordinalCountScriptGood cap n h a := by
  induction n generalizing h with
  | zero => exact ⟨hh,True.intro⟩
  | succ n ih =>
    have H := ih (a.1::h) a.2 hh
    exact ⟨H.1.1,⟨H.1.2,H.2⟩⟩

theorem literal_layer_width_flat_bound {W : ℕ} (cap B : ℕ)
    (h : List (IntegerAction W)) (hGood : ordinalCountListGood cap h)
    (hW : literalLayerWidthGood B h) :
    (ordinalFromCounts h).queue.length≤B := by
  cases h with
  | nil => simp [ordinalFromCounts]
  | cons a h => rw [←(layer_ordinal_matches_flat_on_good cap _ hGood).2.1]; exact hW.2

def castFrozenPath {C : Type*} {i j : ℕ} (h : i=j) (w : Path C i) : Path C j :=
  Eq.rec (motive:=fun j _=>Path C j) w h

theorem cast_frozen_path_succ_pair {C : Type*} {i j : ℕ} (h : i=j)
    (x : C) (w : Path C i) :
    castFrozenPath (C:=C) (i:=i+1) (j:=j+1) (congrArg Nat.succ h)
      ((x,w) : Path C (i+1))=((x,castFrozenPath h w) : Path C (j+1)) := by cases h; rfl

theorem frozen_append_empty_normalized {C : Type*} (k : ℕ) (w : Path C k) :
    castFrozenPath (Nat.zero_add k) (appendFrozenTape 0 k w PUnit.unit)=w := by
  induction k with
  | zero => cases w; rfl
  | succ k ih =>
    change castFrozenPath (C:=C) (i:=0+k+1) (j:=k+1) (congrArg Nat.succ (Nat.zero_add k))
      ((w.1,appendFrozenTape 0 k w.2 PUnit.unit) : Path C (0+k+1))=w
    rw [cast_frozen_path_succ_pair (Nat.zero_add k),ih]
    cases w
    rfl

def frozen_keep_all_old {C : Type*} {k : ℕ} (w : Path C k) : FrozenRawCalendarCut w :=
  ⟨k,0,w,PUnit.unit,Nat.zero_add k,frozen_append_empty_normalized k w⟩

set_option maxHeartbeats 600000 in
theorem actual_canonical_late_cut_bias_family
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G) (W : ℕ)
    (d : V) (hr : Wh.r≤(univ : Finset V).card)
    (p : ℝ) (hp : 0<p) (hp1 : p<1) (K B s depth radius : ℕ)
    (hK : K≤Wh.K) (hDepth : s≤depth) (hR : 2*s+1≤radius)
    (c : ℕ→IntegerAction W)
    (hSupport : 0<(pathLaw (cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)) [] K).mass
      (chronologicalFixedCounts c K))
    (hWidth : ∀ k≤K,literalLayerWidthGood B (finalHistory k [] (chronologicalFixedCounts c k)))
    (ε β : ℝ) (hε : 0≤ε) (hβ : 0≤β) (hβ1 : β≤1)
    (hB : ((Wh.cap*B:ℕ):ℝ)*Wh.B/(FixedRawHostWindow.mean G)≤β)
    (hω : FixedRawHostWindow.ω G Wh≤1)
    (hMix : (FixedRawHostWindow.ω G Wh)^s*(2*(Fintype.card V:ℝ))≤ε) :
    let D := FixedRawHostWindow.mean G
    let T := initCanonical (univ : Finset V) Wh.r hr
    let M := fun h=>orderedCursorUpdate G W (canonicalArrival (orderedFineCursor G T W h))
    let marks := actualLateMaskMarkSet G W Wh.r depth radius d
    let raw := actualLateMaskRawLaw G W Wh.r depth radius d D β Wh.mean_pos.le hβ1
    let U := fixedCountCausalMarkKernel M
      (fixedCountMaximalRawAttachment M (fun h a z=>soleMark (marks h a z)) raw none)
    let target := fun k=>lateOrdinalMaskTarget Wh.r depth radius (finalHistory k [] (chronologicalFixedCounts c k))
      (c k) (D/((Fintype.card V:ℝ)-1))
    ∃ cuts : ∀ k,FrozenRawCalendarCut (chronologicalFixedCounts c k),
      ∀ k<K, (cuts k).recent≤B*(s+1) ∧
      (∀ z : Path (OrderedArrival W V×Option (Fin (W+3)×Fin Wh.r)) (cuts k).early,
        0<(fixedCountExplicitUpdates U (cuts k).early [] (cuts k).older).mass z→
        let old := (finalHistory (cuts k).early [] (zipCountLabels (cuts k).early (cuts k).older z)).map eraseCountMark
        hazardL1 (hazardMean (fixedCountExplicitUpdates M (cuts k).recent old (cuts k).window)
          (rawCurrentRates raw (cuts k).recent old (cuts k).window (c k))) (target k)≤
          ((lateOrdinalSurplusMask Wh.r depth radius (finalHistory k [] (chronologicalFixedCounts c k)) (c k)).card:ℝ)*
          FixedRawHostWindow.rateBill G Wh (2*s+1) ε) := by
  classical
  let D := FixedRawHostWindow.mean G
  let T := initCanonical (univ : Finset V) Wh.r hr
  let M := fun h=>orderedCursorUpdate G W (canonicalArrival (orderedFineCursor G T W h))
  let marks := actualLateMaskMarkSet G W Wh.r depth radius d
  let raw := actualLateMaskRawLaw G W Wh.r depth radius d D β Wh.mean_pos.le hβ1
  let U := fixedCountCausalMarkKernel M
    (fixedCountMaximalRawAttachment M (fun h a z=>soleMark (marks h a z)) raw none)
  let target := fun k=>lateOrdinalMaskTarget Wh.r depth radius (finalHistory k [] (chronologicalFixedCounts c k))
    (c k) (D/((Fintype.card V:ℝ)-1))
  let L := cappedIntegerReference (W:=W) p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)
  let H := fun k=>finalHistory k [] (chronologicalFixedCounts c k)
  let Γ := fun k=>(layerOrdinalFromCounts (H k)).queue.generation
  let η := fun k=>((lateOrdinalSurplusMask Wh.r depth radius (H k) (c k)).card:ℝ)*
    FixedRawHostWindow.rateBill G Wh (2*s+1) ε
  have hPos (k : ℕ) (hk : k≤K) : 0<(pathLaw L [] k).mass (chronologicalFixedCounts c k) :=
    chronological_count_prefix_positive L c K k hk hSupport
  have hGood (k : ℕ) (hk : k≤K) : ordinalCountListGood Wh.cap (H k) :=
    ordinal_count_list_good_of_script Wh.cap k [] (chronologicalFixedCounts c k) True.intro
      (literal_reference_good_full_script Wh.r Wh.cap p hp hp1 k [] (chronologicalFixedCounts c k) (hPos k hk))
  have hFresh (k : ℕ) (hk : k<K) : ordinalCountActionGood (ordinalFromCounts (H k)) Wh.cap (c k) := by
    have H' := hGood (k+1) hk
    change ordinalCountListGood Wh.cap (finalHistory (k+1) []
      (snocMarkPath k (chronologicalFixedCounts c k) (c k))) at H'
    have hEq (k : ℕ) (l : List (IntegerAction W)) (w : Path (IntegerAction W) k) (a : IntegerAction W) :
        finalHistory (k+1) l (snocMarkPath k w a)=a::finalHistory k l w := by
      induction k generalizing l with
      | zero => rfl
      | succ k ih => exact ih (w.1::l) w.2
    rw [hEq] at H'
    exact H'.2
  let OK := fun k (Kc : FrozenRawCalendarCut (chronologicalFixedCounts c k))=>
    Kc.recent≤B*(s+1) ∧
      (∀ z : Path (OrderedArrival W V×Option (Fin (W+3)×Fin Wh.r)) Kc.early,
        0<(fixedCountExplicitUpdates U Kc.early [] Kc.older).mass z→
        let old := (finalHistory Kc.early [] (zipCountLabels Kc.early Kc.older z)).map eraseCountMark
        hazardL1 (hazardMean (fixedCountExplicitUpdates M Kc.recent old Kc.window)
          (rawCurrentRates raw Kc.recent old Kc.window (c k))) (target k)≤η k)
  have hE (k : ℕ) (hk : k<K) : ∃ Kc : FrozenRawCalendarCut (chronologicalFixedCounts c k), OK k Kc := by
    by_cases hZero : lateOrdinalSurplusMask Wh.r depth radius (H k) (c k)=∅
    · let Kc : FrozenRawCalendarCut (chronologicalFixedCounts c k) :=
        frozen_keep_all_old (chronologicalFixedCounts c k)
      refine ⟨Kc,Nat.zero_le _,?_⟩
      intro z _
      let z' : Path (OrderedArrival W V × Option (Fin (W+3) × Fin Wh.r)) k := z
      let old := (finalHistory k [] (zipCountLabels k (chronologicalFixedCounts c k) z')).map eraseCountMark
      have hOldCount : old.map Prod.fst=H k := by
        unfold old
        rw [erase_final_frozen_marks,finalHistory_zipped_counts]
        rfl
      have hRates : actualLateMaskRates G W Wh.r depth radius d D old (c k)=fun _=>0 := by
        funext i
        unfold actualLateMaskRates
        rw [hOldCount,hZero]
        simp [maskedOrdinalRates]
      have hTar : target k=fun _=>0 := by
        unfold target lateOrdinalMaskTarget
        rw [hZero]
        funext i
        simp [maskedOrdinalRates]
      have hFit : (∑ i,actualLateMaskRates G W Wh.r depth radius d D old (c k) i)≤β := by simp [hRates,hβ]
      have hw : rawCurrentRates raw 0 old PUnit.unit (c k)= (fun _ _=>0) := by
        funext w i
        change (raw old (c k)).mass (some i)=0
        unfold raw
        rw [actual_late_mask_raw_law_some G W Wh.r depth radius d D β Wh.mean_pos.le hβ1 old (c k) hFit,hRates]
      change hazardL1 (hazardMean (fixedCountExplicitUpdates M 0 old PUnit.unit)
        (rawCurrentRates raw 0 old PUnit.unit (c k))) (target k)≤η k
      rw [hw,hTar]
      unfold hazardMean hazardL1 η
      rw [hZero]
      simp
    · obtain ⟨m,hm⟩ : ∃ m : Fin (W+3),c k=some m := by
        cases he : c k with
        | none => exact (hZero (by rw [he]; rfl)).elim
        | some m => exact ⟨m,rfl⟩
      have hg : depth≤Γ k := by
        apply Classical.byContradiction
        intro hh
        apply hZero
        rw [hm]
        change ¬depth≤(layerOrdinalFromCounts (H k)).queue.generation at hh
        simp only [lateOrdinalSurplusMask,ite_eq_right hh]
      have hgs : s≤Γ k := hDepth.trans hg
      obtain ⟨Kc,hGen,hReady,hNon,hRec⟩:=literal_raw_calendar_clean_layer_split Wh.cap B
        (chronologicalFixedCounts c k) (hGood k hk.le) (hWidth k hk.le) (Γ k-s) (Nat.sub_le _ _)
      have hRec' : Kc.recent≤B*(s+1) := by
        change Kc.recent+(layerOrdinalFromCounts (H k)).queue.current.length≤B*(Γ k-(Γ k-s)+1) at hRec
        have ht : Γ k-(Γ k-s)=s := by omega
        rw [ht] at hRec
        omega
      refine ⟨Kc,hRec',?_⟩
      intro z hz
      let old := (finalHistory Kc.early [] (zipCountLabels Kc.early Kc.older z)).map eraseCountMark
      have hOldCount : old.map Prod.fst=finalHistory Kc.early [] Kc.older := by
        unfold old
        rw [erase_final_frozen_marks,finalHistory_zipped_counts]
        rfl
      have hFull : finalHistory Kc.recent (old.map Prod.fst) Kc.window=H k := by
        rw [hOldCount,physical_calendar_cut_full_history]
      have hLen : old.length+Kc.recent≤Wh.K := by
        have hOldLen : old.length=Kc.early := by simp [old,length_finalHistory_ordinal]
        have hCe := Kc.covers
        omega
      have hCutPositive : 0<(pathLaw L [] Kc.early).mass Kc.older := by
        rw [physical_calendar_cut_older_is_prefix]
        have hCe := Kc.covers
        exact hPos _ (by omega)
      have hI := positive_raw_cut_has_literal_physical_history G Wh T W d p hp hp1 Kc.early [] Kc.older
        (fun h a z=>soleMark (marks h a z)) raw z (by simpa only [List.length_nil,zero_add] using (show Kc.early≤Wh.K by have hh := Kc.covers; omega))
        (actual_literal_late_initial_invariant G Wh W d hr) (actual_late_root_safety_initial G Wh.r W hr)
        hCutPositive hz
      have hScript := ordinal_script_good_from_final_list Wh.cap Kc.recent (old.map Prod.fst) Kc.window
        (by rw [hFull]; exact hGood k hk.le)
      have hCgen : (layerOrdinalFromCounts (finalHistory Kc.recent (old.map Prod.fst) Kc.window)).queue.generation=
          (layerOrdinalFromCounts (old.map Prod.fst)).queue.generation+s := by
        rw [hFull,hOldCount,hGen]
        change Γ k=Γ k-s+s
        omega
      have h00 := actual_late_mask_mean_after_clean_cut G Wh T W d old Kc.recent s depth radius B ε β hε hβ1 hB
        Kc.window m hI.1.1 hLen hScript.2 hScript.1 (hFull.symm ▸ hGood k hk.le) hNon
        (hOldCount.symm ▸ hReady) hCgen
        (hFull.symm ▸ ordinal_count_good_yields_queue_suffix Wh.cap _ (hGood k hk.le))
        (hFull.symm ▸ literal_layer_width_flat_bound Wh.cap B _ (hGood k hk.le) (hWidth k hk.le))
        (hFull.symm ▸ hm ▸ hFresh k hk) hR hω hMix
      change hazardL1 (hazardMean (fixedCountExplicitUpdates M Kc.recent old Kc.window)
        (rawCurrentRates raw Kc.recent old Kc.window (c k))) (target k)≤η k
      unfold target η
      rw [hm]
      dsimp only at h00
      rw [hFull] at h00
      exact h00
  let cuts := fun k=>if hk : k<K then Classical.choose (hE k hk)
    else frozen_keep_all_old (chronologicalFixedCounts c k)
  refine ⟨cuts,?_⟩
  intro k hk
  have H' : OK k (cuts k) := by
    unfold cuts
    rw [dite_eq_left hk]
    exact Classical.choose_spec (hE k hk)
  exact H'

#print axioms actual_canonical_late_cut_bias_family
end
end JSP960.CriticalQuery.FixedSample

