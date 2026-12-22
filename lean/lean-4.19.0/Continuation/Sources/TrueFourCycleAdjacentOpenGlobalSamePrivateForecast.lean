module

-- Source only. The live-faces proxy and sorted suffix literally share private survival.
public import TrueFourCycleRawProxyNativeReferenceRows
public import TrueFourCycleAdjacentOpenLocalBoxSupport
public import TrueFourCycleAdjacentNativeGramFromField
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set Finset MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookSingleSurvival.FirstMoment (suffixCatalog_eligible)
open scoped Classical Topology BigOperators
noncomputable section

private theorem adjacent_limit_survive_of_catalogue_eq (g : Graph) (A B : Finset Offer)
    (hA : ∀ a∈A,Eligible g a) (hB : ∀ b∈B,Eligible g b) (h : A=B) :
    let Γ₀ := physicalCatalog g A hA
    let Γ₁ := physicalCatalog g B hB
    ∀ (K₀ : C(ClockWindow,(CutEdge g×CutFace A)→ℝ))
      (K₁ : C(ClockWindow,(CutEdge g×CutFace B)→ℝ)),
      Tendsto Γ₀.depthMap atTop (𝓝 K₀) → Tendsto Γ₁.depthMap atTop (𝓝 K₁) →
      Γ₀.survive (extendMap K₀)=Γ₁.survive (extendMap K₁) := by
  subst B
  intro Γ₀ Γ₁ K₀ K₁ h₀ h₁
  have he : Γ₀=Γ₁ := rfl
  rw [←he] at h₁ ⊢
  rw [tendsto_nhds_unique h₀ h₁]

/-- No assumption identifying two approximately calibrated fields.
The exact same eligible face set is used; uniqueness of the depth-map
limit therefore identifies the terminal and all-physical-time tails. -/
theorem adjacent_raw_proxy_private_survival_eq_suffix {n : ℕ}
    (hist : PrefixTrace (lowerCommonSteps n)) :
    let G := rawProxyHost n hist
    let os := suffixCatalog (physicalCompleteOffers n) G
    let Γ := physicalCatalog G os.toFinset (fun _ hq=>suffixCatalog_eligible _ _ _ hq)
    ∀ (K₀ : C(ClockWindow,(RawProxyEdge n hist×RawProxyFace n hist)→ℝ))
      (K₁ : C(ClockWindow,(CutEdge G×CutFace os.toFinset)→ℝ)),
      Tendsto (rawProxyRefCatalog n hist).depthMap atTop (𝓝 K₀) →
      Tendsto Γ.depthMap atTop (𝓝 K₁) →
      (rawProxyRefCatalog n hist).survive (extendMap K₀)=Γ.survive (extendMap K₁) := by
  intro G os Γ
  have hCat : rawProxyFaces n hist=os.toFinset := by simp [rawProxyFaces,os,G,suffixCatalog]
  exact adjacent_limit_survive_of_catalogue_eq G (rawProxyFaces n hist) os.toFinset
    (raw_proxy_faces_eligible n hist) (fun _ hq=>suffixCatalog_eligible _ _ _ hq) hCat

/-- Also identify the exact zero-diagonal, common-forecast matrix used
in the local box and the private signed Gram. Nothing is recentered
during conformance of the face carriers. -/
theorem adjacent_local_centered_eq_private_signed_center {n : ℕ} (g : Graph)
    (m : CutEdge g→ℝ) (c : ℝ) :
    adjacentLocalCentered (n:=n) g m c=signedCenter (adjacentNativePrivateAdjacency n g m) c := by
  funext i j
  by_cases h : i=j
  · simp [adjacentLocalCentered,signedCenter,adjacentNativePrivateAdjacency,h]
  · by_cases hG : edge i.val j.val∈g.toFinset
    · have hG' : canonicalEdge i.val j.val∈g.toFinset := hG
      simp only [adjacentLocalCentered,signedCenter,adjacentNativePrivateAdjacency,ite_eq_right h,
        dite_eq_left hG,dite_eq_left (show i≠j ∧ canonicalEdge i.val j.val∈g.toFinset from ⟨h,hG'⟩),sub_zero]
      rfl
    · have hG' : canonicalEdge i.val j.val∉g.toFinset := hG
      simp only [adjacentLocalCentered,signedCenter,adjacentNativePrivateAdjacency,ite_eq_right h,
        dite_eq_right hG,dite_eq_right (show ¬(i≠j ∧ canonicalEdge i.val j.val∈g.toFinset) from fun h=>hG' h.2),sub_zero]

#print axioms adjacent_raw_proxy_private_survival_eq_suffix
#print axioms adjacent_local_centered_eq_private_signed_center
end
end JSP960.TrueFourCycle
