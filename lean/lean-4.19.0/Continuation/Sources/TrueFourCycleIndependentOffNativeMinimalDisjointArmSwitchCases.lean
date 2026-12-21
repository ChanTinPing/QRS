module

public import TrueFourCycleIndependentOffNativeMinimalDisjointAtlasIntervalFragment
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

private theorem off_native_actual_atlas_last_cut
    (C : DegreeGateCoverChart) (s e : Edge) (W : List (Offer×Edge))
    (hW : OffShortAtlasArm C s W e) :
    offNativeAtlasCutResource s W W.length=e := by
  obtain ⟨_,h⟩ := off_native_actual_atlas_cut_resource C s e W hW W.length le_rfl
  rw [List.drop_length] at h
  generalize offNativeAtlasCutResource s W W.length = t at h ⊢
  cases h
  rfl

/-- No switches: this includes a length-zero arm. -/
theorem off_native_actual_arm_zero_switch
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (s e : Edge) (hs₀ : s∈C.graph) (he : e∈C.graph)
    (W : List (Offer×Edge)) (hW : OffShortAtlasArm C s W e)
    (x : ℕ) (hx : x≤s.2) (hxe : x∈offExposeEndpoints e)
    (root : Edge) (h0 : C.φ 0=root.1) (h1 : C.φ 1=root.2) :
    let d := (degreeGateResourceAddress C hs s hs₀).length
    ∀ j<W.length, j≠0 → ∀ b,
      (degreeGateOrientedWords root (degreeGateResourceAddress C hs e he))[d+j]?=some b→b.2=true := by
  intro d j hj hJ b hb
  exact off_native_actual_atlas_local_forced_interval C hs s e hs₀ he W hW
    0 W.length x (Nat.zero_le _) le_rfl
    (by simpa [offNativeAtlasCutResource] using hx)
    (by rwa [off_native_actual_atlas_last_cut C s e W hW]) root h0 h1 j (by omega) hj b hb

/-- One true named switch birth, with both of its possible false
slots retained. Old parent incidence and new terminal incidence
are the only endpoint tests. -/
theorem off_native_actual_arm_one_switch
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (s e : Edge) (hs₀ : s∈C.graph) (he : e∈C.graph)
    (W : List (Offer×Edge)) (hW : OffShortAtlasArm C s W e)
    (x i : ℕ) (y : Offer) (c : Edge)
    (hy : W[i]?=some (y,c)) (hx : x≤s.2)
    (hxy : x∈offExposeEndpoints (degreeGateBirthParent y)) (hyE : y.c∈offExposeEndpoints e)
    (root : Edge) (h0 : C.φ 0=root.1) (h1 : C.φ 1=root.2) :
    let d := (degreeGateResourceAddress C hs s hs₀).length
    ∀ j<W.length, j≠0 → j≠i → j≠i+1 → ∀ b,
      (degreeGateOrientedWords root (degreeGateResourceAddress C hs e he))[d+j]?=some b→b.2=true := by
  intro d j hj hj₀ hj₁ hj₂ b hb
  have hi : i<W.length := (List.getElem?_eq_some_iff.mp hy).choose
  obtain ⟨hPrev,hNext,hTop⟩ := off_native_atlas_literal_birth_cuts C s e W hW i y c hy
  by_cases h : j< i
  · exact off_native_actual_atlas_local_forced_interval C hs s e hs₀ he W hW
      0 i x (Nat.zero_le _) hi.le (by simpa [offNativeAtlasCutResource] using hx)
      (by rwa [hPrev]) root h0 h1 j (by omega) h b hb
  · exact off_native_actual_atlas_local_forced_interval C hs s e hs₀ he W hW
      (i+1) W.length y.c (by omega) le_rfl (by rw [hNext,hTop])
      (by rwa [off_native_actual_atlas_last_cut C s e W hW]) root h0 h1 j (by omega) hj b hb

/-- Two true named switch births on one arm. The middle interval
is forced by the literal attachment y∈parent(z). -/
theorem off_native_actual_arm_two_switch
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (s e : Edge) (hs₀ : s∈C.graph) (he : e∈C.graph)
    (W : List (Offer×Edge)) (hW : OffShortAtlasArm C s W e)
    (x i l : ℕ) (y z : Offer) (c f : Edge)
    (hy : W[i]?=some (y,c)) (hz : W[l]?=some (z,f)) (hi : i<l) (hx : x≤s.2)
    (hxy : x∈offExposeEndpoints (degreeGateBirthParent y))
    (hyz : y.c∈offExposeEndpoints (degreeGateBirthParent z)) (hzE : z.c∈offExposeEndpoints e)
    (root : Edge) (h0 : C.φ 0=root.1) (h1 : C.φ 1=root.2) :
    let d := (degreeGateResourceAddress C hs s hs₀).length
    ∀ j<W.length, j≠0 → j≠i → j≠i+1 → j≠l → j≠l+1 → ∀ b,
      (degreeGateOrientedWords root (degreeGateResourceAddress C hs e he))[d+j]?=some b→b.2=true := by
  intro d j hj hj₀ hj₁ hj₂ hj₃ hj₄ b hb
  have hl : l<W.length := (List.getElem?_eq_some_iff.mp hz).choose
  obtain ⟨hPrev,hNext,hTop⟩ := off_native_atlas_literal_birth_cuts C s e W hW i y c hy
  obtain ⟨hPrev',hNext',hTop'⟩ := off_native_atlas_literal_birth_cuts C s e W hW l z f hz
  by_cases h : j< i
  · exact off_native_actual_atlas_local_forced_interval C hs s e hs₀ he W hW
      0 i x (Nat.zero_le _) (by omega) (by simpa [offNativeAtlasCutResource] using hx)
      (by rwa [hPrev]) root h0 h1 j (by omega) h b hb
  by_cases h' : j<l
  · exact off_native_actual_atlas_local_forced_interval C hs s e hs₀ he W hW
      (i+1) l y.c (by omega) hl.le (by rw [hNext,hTop])
      (by rwa [hPrev']) root h0 h1 j (by omega) h' b hb
  · exact off_native_actual_atlas_local_forced_interval C hs s e hs₀ he W hW
      (l+1) W.length z.c (by omega) le_rfl (by rw [hNext',hTop'])
      (by rwa [off_native_actual_atlas_last_cut C s e W hW]) root h0 h1 j (by omega) hj b hb

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
