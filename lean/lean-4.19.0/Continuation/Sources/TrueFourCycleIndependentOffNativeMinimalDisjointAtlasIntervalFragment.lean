module

public import TrueFourCycleIndependentOffNativeMinimalDisjointCommonSupport
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem off_native_actual_atlas_end_mem
    (C : DegreeGateCoverChart) (s e : Edge) (W : List (Offer×Edge))
    (hW : OffShortAtlasArm C s W e) (hs : s∈C.graph) : e∈C.graph := by
  induction hW with
  | empty => exact hs
  | step hm hc hV ih =>
    rename_i m t e V
    have hLive := C.live m hm
    apply ih
    rcases hc with ht|ht
    · exact ht.symm ▸ hLive.2.2
    · exact ht.symm ▸ hLive.2.1

/-- Cut at j and then at i; no new choices are made in the middle
fragment. The nested cut still refers to the original word W. -/
theorem off_native_actual_atlas_middle_fragment
    (C : DegreeGateCoverChart) (s e : Edge) (W : List (Offer×Edge))
    (hW : OffShortAtlasArm C s W e) (i j : ℕ) (hi : i≤j) (hj : j≤W.length) :
    let v := offNativeAtlasCutResource s W i
    let w := offNativeAtlasCutResource s W j
    OffShortAtlasArm C s (W.take i) v ∧
      OffShortAtlasArm C v ((W.take j).drop i) w ∧ OffShortAtlasArm C w (W.drop j) e := by
  intro v w
  obtain ⟨hJ,hLast⟩ := off_native_actual_atlas_cut_resource C s e W hW j hj
  have hBound : i≤(W.take j).length := by
    rw [List.length_take,Nat.min_eq_left hj]
    exact hi
  obtain ⟨hI,hMiddle⟩ := off_native_actual_atlas_cut_resource C s w (W.take j) hJ i hBound
  have hCut : offNativeAtlasCutResource s (W.take j) i=v := by
    by_cases h0 : i=0
    · simp [h0,v,offNativeAtlasCutResource]
    · have hLt : i-1<j := by omega
      simp only [v,offNativeAtlasCutResource,ite_eq_right h0,List.getElem?_take_of_lt hLt]
  rw [hCut,List.take_take,Nat.min_eq_left hi] at hI
  rw [hCut] at hMiddle
  exact ⟨hI,hMiddle,hLast⟩

/-- Convert actual local positions to full original clock positions
and retain the exact older-anchor forced interval. Empty intervals
vanish by the strict inequalities. -/
theorem off_native_actual_atlas_local_forced_interval
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (s e : Edge) (hs₀ : s∈C.graph) (he : e∈C.graph)
    (W : List (Offer×Edge)) (hW : OffShortAtlasArm C s W e)
    (i j x : ℕ) (hi : i≤j) (hj : j≤W.length)
    (hxOld : x≤(offNativeAtlasCutResource s W i).2)
    (hxEnd : x∈offExposeEndpoints (offNativeAtlasCutResource s W j))
    (root : Edge) (h0 : C.φ 0=root.1) (h1 : C.φ 1=root.2) :
    let d := (degreeGateResourceAddress C hs s hs₀).length
    ∀ t, i<t → t<j → ∀ b,
      (degreeGateOrientedWords root (degreeGateResourceAddress C hs e he))[d+t]?=some b→b.2=true := by
  intro d t ht₁ ht₂ b hb
  let v := offNativeAtlasCutResource s W i
  let w := offNativeAtlasCutResource s W j
  obtain ⟨hI,hMid,hTail⟩ := off_native_actual_atlas_middle_fragment C s e W hW i j hi hj
  obtain ⟨hJ,_⟩ := off_native_actual_atlas_cut_resource C s e W hW j hj
  have hv := off_native_actual_atlas_end_mem C s v (W.take i) hI hs₀
  have hw := off_native_actual_atlas_end_mem C s w (W.take j) hJ hs₀
  have hLen (z : Edge) (hz : z∈C.graph) (B : List (Offer×Edge)) (hB : OffShortAtlasArm C s B z) :
      (degreeGateResourceAddress C hs z hz).length=d+B.length := by
    rw [off_short_actual_atlas_arm_address C hs s z B hB hs₀ hz,List.length_append]
    simp [d,offShortAtlasPaintArm]
  have hiLen := hLen v hv _ hI
  have hjLen := hLen w hw _ hJ
  simp only [List.length_take,Nat.min_eq_left (hi.trans hj)] at hiLen
  simp only [List.length_take,Nat.min_eq_left hj] at hjLen
  exact off_native_atlas_old_anchor_interval_lock C hs v w e hv hw he _ _ hMid hTail
    x hxOld hxEnd root h0 h1 (d+t) (by omega) (by omega) b hb

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
