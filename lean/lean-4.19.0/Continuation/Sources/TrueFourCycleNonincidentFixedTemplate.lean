module

public import TrueFourCycleNonincidentNativeDoubleRoster
public import TrueFourCycleNonincidentSeedFacts
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookPrivateCavity JSP960.BookJointSurvival MeasureTheory Set
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

/-- Fixed numeric input for one of the at most two nonincident internal
triangles in a chosen four-root placement. The seed entering its
canonical witness always contains this pivot's own three live edges. -/
structure NativeNonincidentTemplate (n : ℕ) (roots : Finset ℕ)
    (e : Edge) (live : Finset Edge) where
  pivot : Offer
  complete : pivot∈physicalCompleteOffers n
  y : ℕ
  yNot : y∉faceVerts pivot
  yEnd : y=e.1 ∨ y=e.2
  rootsEq : faceVerts pivot∪{y}=roots
  partner : Edge
  partnerFace : partner∈faceEdges pivot
  four : ({e.1,e.2,partner.1,partner.2}:Finset ℕ).card=4
  pivIn : faceVerts pivot⊆roots

def NativeNonincidentTemplate.seed {n : ℕ} {roots : Finset ℕ} {e : Edge} {live : Finset Edge}
    (T : NativeNonincidentTemplate n roots e live) : Finset Edge :=
  live∪faceEdges T.pivot

def NativeNonincidentTemplate.off {n : ℕ} {roots : Finset ℕ} {e : Edge} {live : Finset Edge}
    (T : NativeNonincidentTemplate n roots e live) :
    OfferType (physicalCompleteOffers n).toList×Bool :=
  (⟨T.pivot,by simpa using T.complete⟩,false)

theorem native_pivot_faceEdges_within
    (g : Graph) (z : Offer) (roots : Finset ℕ) (hT : Eligible g z)
    (hR : faceVerts z⊆roots) :
    faceEdges z⊆within roots g.toFinset := by
  intro u hu
  obtain ⟨h₁,h₂⟩ := face_edge_endpoints hu
  exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
    ((eligible_iff_edges.mp hT) u (mem_faceEdges.mp hu)),hR h₁,hR h₂⟩

/-- Fixed ingredients choose a unique ambient catalogue and partner;
nothing in the numeric shape code is chosen after the prefix. -/
def NativeNonincidentTemplate.config {n : ℕ} {roots : Finset ℕ} {e : Edge}
    {live : Finset Edge} (T : NativeNonincidentTemplate n roots e live)
    (g : Graph) (H : NativeTerminalEndpoint n nativeC4CutA (physicalCompleteOffers n) g)
    (he : e∈g.toFinset) (hLive : live⊆within roots g.toFinset)
    (hT : Eligible g T.pivot) :
    NativeNonincidentCase _ T.off T.pivot g T.seed T.y n := by
  have hf : T.partner∈g.toFinset := (Finset.mem_filter.mp
    ((native_pivot_faceEdges_within g T.pivot roots hT T.pivIn) T.partnerFace)).1
  have hSeed : T.seed⊆within (faceVerts T.pivot∪{T.y}) g.toFinset := by
    rw [T.rootsEq]
    exact Finset.union_subset hLive (native_pivot_faceEdges_within g T.pivot roots hT T.pivIn)
  exact real_nonincident_native_config T.complete H hT ⟨e,he⟩ ⟨T.partner,hf⟩
    T.partnerFace T.yNot T.yEnd hSeed T.four

theorem native_template_config_roster {n : ℕ} {roots : Finset ℕ} {e : Edge}
    {live : Finset Edge} (T : NativeNonincidentTemplate n roots e live) (g : Graph)
    (H : NativeTerminalEndpoint n nativeC4CutA (physicalCompleteOffers n) g)
    (he : e∈g.toFinset) (hLive : live⊆within roots g.toFinset) (hT : Eligible g T.pivot) :
    (T.config g H he hLive hT).os=
      nativeNonincidentMask (suffixCatalog (physicalCompleteOffers n) g) roots T.pivot := by
  change nativeNonincidentMask (suffixCatalog (physicalCompleteOffers n) g)
    (faceVerts T.pivot∪{T.y}) T.pivot=_
  rw [T.rootsEq]

theorem native_no_pivot_in_suffix {n : ℕ} (g : Graph) (z : Offer) (h : ¬Eligible g z) :
    z∉suffixCatalog (physicalCompleteOffers n) g := fun hZ=>h (c4_suffix_catalog_eligible _ _ z hZ)

end
end JSP960.TrueFourCycle
