module

public import TrueFourCycleSeedDisabledCalibration
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathEnvelope
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open JSP960.BookPrivateCavity Filter
open scoped Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem banned_private_disable_finite_mask {g : Graph} {os : List Offer}
    {B D J : ℕ} {d eta : ℝ} (h : BannedPrivateUpper g os B D d eta (J+16))
    (mask : Finset Offer) (hMask : mask.card≤16) :
    BannedPrivateUpper g (trimOffers os mask) B D d eta J := by
  intro ban hb
  have hMore (e : Edge) (he : e∈g.toFinset) : (incidence (mask ∪ ban) e).card ≤ J+16 := by
    have hsub : incidence (mask ∪ ban) e ⊆ mask ∪ incidence ban e := by
      intro U hU
      obtain ⟨hMem,hFace⟩ := Finset.mem_filter.mp hU
      rcases Finset.mem_union.mp hMem with hM|hB
      · exact Finset.mem_union_left _ hM
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hB,hFace⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by
      have := hb e he
      omega))
  let Bnd (os' : List Offer) : Prop :=
    (∀ e : HostEdge g, (callMass (rootCall (os := os') (L := B) () {e}) D 1).toReal ≤
      (1+eta)*benchmark d 1) ∧
    (∀ e f : HostEdge g, e ≠ f → ∀ U : Offer, U ∉ os'.toFinset →
      e.val ∈ faceEdges U → f.val ∈ faceEdges U → ∀ v ∈ Set.Icc (0:ℝ) 1,
      (callMass (rootCall (os := os') (L := B) () {e,f}) D v).toReal ≤ (1+eta)^2*weight d v)
  change Bnd (trimOffers (trimOffers os mask) ban)
  rw [trimOffers_twice]
  exact h (mask ∪ ban) hMore

def higherOffInternalMask (all : Finset Offer) (seen : Finset ℕ) : Finset Offer :=
  all.filter (fun U => faceVerts U⊆seen)

theorem higher_off_internal_mask_card (all : Finset Offer) (seen : Finset ℕ)
    (hSeen : seen.card≤4) : (higherOffInternalMask all seen).card≤16 := by
  have h := Finset.card_le_card_of_injOn (s:=higherOffInternalMask all seen)
    (t:=seen.powerset) faceVerts
    (fun U hU => Finset.mem_powerset.mpr ((Finset.mem_filter.mp hU).2))
    (fun _ _ _ _ hUV => offer_eq_of_verts_eq hUV)
  rw [Finset.card_powerset] at h
  exact h.trans ((Nat.pow_le_pow_right (by decide : 0<2) hSeen).trans (by decide))

theorem eventually_native_higher_off_mask_banned {a : ℝ} (ha : 0<a)
    (haε : a≤2*(1/10000000000:ℝ)) (J : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀ (all : Finset Offer) (g : Graph),
      NativeTerminalEndpoint n a all g → ∀ mask : Finset Offer, mask.card≤16 →
       BannedPrivateUpper g (trimOffers (suffixCatalog all g) mask)
         (nativeTerminalDepth n) (nativeTerminalDepth n) (lowerCommonD n)
           (3*(n:ℝ)^(-a/4)) J := by
  filter_upwards [eventually_native_terminal_banned_private ha haε (J+16),
    native_terminal_integer_bounds] with n hB hI
  intro all g hG mask hMask
  let os := suffixCatalog all g
  let D := lowerCommonD n
  let k := nativeTerminalDepth n
  have hEqD : D=wheelCutDensity n (n.choose 2:ℝ) (actualCut (1/10000000000:ℝ) n) := by
    unfold D lowerCommonD actualCodegreeTarget wheelCutDensity wheelCutMass
    rfl
  have hRows (e : Edge) (he : e∈g.toFinset) :
      |((edgeHitChoices os.toFinset e).card:ℝ)-
        wheelCutDensity n (n.choose 2:ℝ) (actualCut (1/10000000000:ℝ) n)|≤
          (n:ℝ)^(-a)*wheelCutDensity n (n.choose 2:ℝ) (actualCut (1/10000000000:ℝ) n) := by
    rw [←hEqD,show os.toFinset=liveProposals all g from by simp [os,suffixCatalog]]
    exact hG.live e he
  obtain ⟨_,_,_,_,_,hK,_,_,_,_⟩ := hI
  have hPrice := hB g os k k (c4_suffix_catalog_eligible all g) hG.full_pool
    (fun e he => hG.canonical e (List.mem_toFinset.mp he)) hG.bounded hRows hG.wheels
    (by rw [←hEqD]; exact hK) le_rfl
  rw [←hEqD] at hPrice
  exact banned_private_disable_finite_mask hPrice mask hMask


theorem eventually_native_higher_off_four_root_price {a : ℝ} (ha : 0<a)
    (haε : a≤2*(1/10000000000:ℝ)) (J : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (all : Finset Offer) (g : Graph) (seen : Finset ℕ),
      seen.card≤4 → NativeTerminalEndpoint n a all g →
      BannedPrivateUpper g (trimOffers (suffixCatalog all g) (higherOffInternalMask all seen))
        (nativeTerminalDepth n) (nativeTerminalDepth n) (lowerCommonD n)
        (3*(n:ℝ)^(-a/4)) J := by
  filter_upwards [eventually_native_higher_off_mask_banned ha haε J] with n hPrice
  intro all g seen hSeen hEnd
  exact hPrice all g hEnd _ (higher_off_internal_mask_card all seen hSeen)

#print axioms eventually_native_higher_off_four_root_price
#print axioms eventually_native_higher_off_mask_banned
end
end JSP960.TrueFourCycle
