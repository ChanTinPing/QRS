module

public import CriticalQueryActualLateMaskPhysicalLaw
public import CriticalQueryActualLateRetainedMaskBias
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def lateOrdinalMaskTarget {W : ℕ} (r depth radius : ℕ) (h : List (IntegerAction W))
    (a : IntegerAction W) (q : ℝ) : (Fin (W+3)×Fin r)→ℝ :=
  maskedOrdinalRates (lateOrdinalSurplusMask r depth radius h a) (fun _=>q)

/-- The genuine causal raw kernel and the reference row use the same
global literal indices. Two private arms of length s or s+1 suffice,
even for markers in the next-generation queue. -/
theorem actual_late_mask_mean_after_clean_cut
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V)) (n s depth radius B : ℕ)
    (ε β : ℝ) (hε : 0≤ε) (hβ : β≤1)
    (hb : ((Wh.cap*B:ℕ):ℝ)*Wh.B/(FixedRawHostWindow.mean G)≤β)
    (a : Path (IntegerAction W) n) (m : Fin (W+3))
    (hReplay : PairReplayLedger G T W d Wh.r Wh.cap h)
    (hLen : h.length+n≤Wh.K)
    (hCounts : ordinalCountScriptGood Wh.cap n (h.map Prod.fst) a)
    (hOld : ordinalCountListGood Wh.cap (h.map Prod.fst))
    (hGood : ordinalCountListGood Wh.cap (finalHistory n (h.map Prod.fst) a))
    (hNon : ∀ b∈finalHistory n [] a,b≠none)
    (hReady : (layerOrdinalFromCounts (h.map Prod.fst)).queue.next=[])
    (hGen : (layerOrdinalFromCounts (finalHistory n (h.map Prod.fst) a)).queue.generation=
      (layerOrdinalFromCounts (h.map Prod.fst)).queue.generation+s)
    (hQ : ordinalQueueSuffix (ordinalFromCounts (finalHistory n (h.map Prod.fst) a))
      (ordinalPopCount (finalHistory n (h.map Prod.fst) a)))
    (hWidth : (ordinalFromCounts (finalHistory n (h.map Prod.fst) a)).queue.length≤B)
    (hAction : ordinalCountActionGood (ordinalFromCounts (finalHistory n (h.map Prod.fst) a)) Wh.cap (some m))
    (hRadius : 2*s+1≤radius) (hω : FixedRawHostWindow.ω G Wh≤1)
    (hMix : (FixedRawHostWindow.ω G Wh)^s*(2*(Fintype.card V:ℝ))≤ε) :
    let D := FixedRawHostWindow.mean G
    let Q := orderedFixedReferenceCounts G T W n h a
    let raw := actualLateMaskRawLaw G W Wh.r depth radius d D β Wh.mean_pos.le hβ
    let target := lateOrdinalMaskTarget Wh.r depth radius (finalHistory n (h.map Prod.fst) a)
      (some m) (D/((Fintype.card V:ℝ)-1))
    hazardL1 (hazardMean Q (rawCurrentRates raw n h a (some m))) target≤
      ((lateOrdinalSurplusMask Wh.r depth radius (finalHistory n (h.map Prod.fst) a) (some m)).card:ℝ)*
        FixedRawHostWindow.rateBill G Wh (2*s+1) ε := by
  classical
  let C := finalHistory n (h.map Prod.fst) a
  let F := ordinalFromCounts C
  let L := layerOrdinalFromCounts C
  let old := h.map Prod.fst
  let x := ordinalPopCount C
  let M := lateOrdinalSurplusMask Wh.r depth radius C (some m)
  let D := FixedRawHostWindow.mean G
  let y := fun i : ↥M=>i.val.2.val
  have hLenQ : F.queue≠[] := hAction.1
  have hH : F.queue.head?=some x := actual_ordinal_queue_head hQ hLenQ
  have hFlat := (layer_ordinal_matches_flat_on_good Wh.cap C hGood).2.1
  have hNonC : L.queue.current ≠ [] := by
    intro hh
    change (layerOrdinalFromCounts C).queue.current=[] at hh
    have hN := (layer_ordinal_matches_flat_on_good Wh.cap C hGood).2.2 hh
    exact hLenQ (by rw [←hFlat]; simp [active,hh,hN])
  obtain ⟨xp,xs,hL⟩:=List.exists_cons_of_ne_nil hNonC
  have hXp : xp=x := by
    rw [←hFlat,active,hL,List.cons_append,List.head?_cons] at hH
    exact Option.some.inj hH
  have hx' : x∈L.queue.current := by simp [hL,hXp]
  have hx : x∈F.queue := by rw [←hFlat]; exact List.mem_append_left _ hx'
  have hy (i : ↥M) : y i∈F.queue :=
    literal_masked_old_slot_is_active Wh.r depth radius C m i.val hQ i.property
  let v := fun i : ↥M=>if y i∈L.queue.current then s else s+1
  have hDV := (frozen_birth_depth_correct Wh.cap C hGood).2
  have hu : frozenBirthOrdinalDepth C x = (layerOrdinalFromCounts old).queue.generation+s :=
    (hDV.1 _ hx').trans hGen
  have hv (i : ↥M) :
      frozenBirthOrdinalDepth C (y i)=(layerOrdinalFromCounts old).queue.generation+v i := by
    by_cases hc : y i∈L.queue.current
    · simpa only [v,ite_eq_left hc] using (hDV.1 _ hc).trans hGen
    · have hn : y i∈L.queue.next := by
        have hy' : y i∈active L.queue := hFlat.symm ▸ hy i
        exact (List.mem_append.mp hy').resolve_left hc
      have hd := hDV.2 _ hn
      change frozenBirthOrdinalDepth C (y i)=L.queue.generation+1 at hd
      rw [hd]
      change (layerOrdinalFromCounts C).queue.generation+1=_
      rw [hGen]
      simp [v,hc,Nat.add_assoc,old]
  have hFar (i : ↥M) : y i∉ordinalClosedBall F radius x :=
    (literal_surplus_mask_positional Wh.r depth radius C m i.val i.property).2.2.2.1
  have hs (i : ↥M) : s+v i≤2*s+1 := by
    unfold v
    split <;> omega
  have hm (i : ↥M) : (FixedRawHostWindow.ω G Wh)^(v i)*(2*(Fintype.card V:ℝ))≤ε := by
    unfold v
    split
    · exact hMix
    · rw [pow_succ]
      apply le_trans _ hMix
      have hNN : 0≤(FixedRawHostWindow.ω G Wh)^s := by
        apply pow_nonneg
        unfold FixedRawHostWindow.ω
        positivity
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hNN hω) (by positivity)
  have hB := fixed_count_clean_cut_masked_surplus_bias G Wh T W d h n (2*s+1) radius ε hε a
    hReplay hLen hCounts hOld hGood hNon hReady M x y s v hx hy hu hv hFar
    (fun i=>(hs i).trans hRadius) hs (fun i=>⟨hMix,hm i⟩)
  let raw := actualLateMaskRawLaw G W Wh.r depth radius d D β Wh.mean_pos.le hβ
  have hSame : rawCurrentRates raw n h a (some m)=
      (fun z=>maskedOrdinalRates M (fun i=>
        let labels := chronologicalOrderedBirths (finalHistory n h (zipCountLabels n a z))
        codegreeOff G (labels.getD x d) (labels.getD (y i) d)/D)) := by
    funext z i
    let history := finalHistory n h (zipCountLabels n a z)
    have hC : history.map Prod.fst=C := finalHistory_zipped_counts n h a z
    have hSize : (lateOrdinalSurplusMask Wh.r depth radius C (some m)).card≤Wh.cap*B :=
      literal_surplus_mask_card_bound Wh.r depth radius Wh.cap B C (some m) hQ hWidth hAction
    have hFit : (∑ j,actualLateMaskRates G W Wh.r depth radius d D history (some m) j)≤β := by
      apply (actual_late_mask_rates_sum_bound G Wh W Wh.r depth radius d D Wh.mean_pos history (some m)).trans
      rw [hC]
      apply le_trans _ hb
      apply div_le_div_of_nonneg_right _ Wh.mean_pos.le
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hSize) (by positivity)
    change (raw history (some m)).mass (some i)=_
    unfold raw
    rw [actual_late_mask_raw_law_some G W Wh.r depth radius d D β Wh.mean_pos.le hβ history (some m) hFit]
    unfold actualLateMaskRates
    rw [hC]
  dsimp only
  change hazardL1 (hazardMean _ (rawCurrentRates raw n h a (some m))) _≤_
  rw [hSame]
  exact hB

#print axioms actual_late_mask_mean_after_clean_cut
end
end JSP960.CriticalQuery.FixedSample

