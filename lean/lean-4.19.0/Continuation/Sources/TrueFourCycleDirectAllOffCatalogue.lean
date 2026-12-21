module

public import TrueFourCycleNonincidentNativeCatalogueBudget
public import TrueFourCycleActualClipClean
public import TrueFourCycleNativeTerminalPhysicalEndpoint
public import BookPrivateCavityIntegerBanned
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity Set Filter
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def nativeAllInternalOff (full : List Offer) (roots : Finset ℕ) : List Offer :=
  full.filter fun T=>decide (¬faceVerts T⊆roots)

theorem native_allOff_removed_card (full : List Offer) (roots : Finset ℕ)
    (hR : roots.card≤4) :
    (full.toFinset \ (nativeAllInternalOff full roots).toFinset).card≤4 := by
  classical
  let B := full.toFinset \ (nativeAllInternalOff full roots).toFinset
  have hM (u : B) : faceVerts u.val∈roots.powersetCard 3 := by
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_,faceVerts_card _⟩
    obtain ⟨hF,hN⟩ := Finset.mem_sdiff.mp u.property
    by_contra h
    exact hN (by
      apply List.mem_toFinset.mpr
      exact List.mem_filter.mpr ⟨List.mem_toFinset.mp hF,decide_eq_true h⟩)
  let j : B → roots.powersetCard 3 := fun u=>⟨faceVerts u.val,hM u⟩
  have hj : Function.Injective j := fun _ _ h=>Subtype.ext
    (offer_eq_of_verts_eq (congrArg Subtype.val h))
  have h := Fintype.card_le_of_injective j hj
  rw [Fintype.card_coe,Fintype.card_coe,Finset.card_powersetCard] at h
  exact h.trans ((Nat.choose_le_choose 3 hR).trans_eq (by decide : Nat.choose 4 3=4))

/-- The all-off genuine native suffix has precisely the same deterministic
presence row and available wheel endpoint as the original complete
suffix, losing at most four retained offer types per row. Gives every
tag's private singleton at every fixed cutoff, not just time 1. -/
theorem eventually_direct_all_off_calibrated :
    ∀ᶠ n : ℕ in atTop, ∀ (g : Graph) (roots : Finset ℕ) (_hR : roots.card≤4)
      (_H : NativeTerminalEndpoint n nativeC4CutA (physicalCompleteOffers n) g),
      let os := nativeAllInternalOff (suffixCatalog (physicalCompleteOffers n) g) roots
      let k := nativeTerminalDepth n
      let D := lowerCommonD n
      let η := 3*(n:ℝ)^(-nativeC4CutA/4)
      (∀ T∈os,Eligible g T) ∧
      os.toFinset.card≤n^3 ∧
      (∀ e,(incidence os.toFinset e).card≤sharedUpperRows n) ∧
      BannedPrivateUpper g os k k D η 40 ∧
      ∀ (Root : Type*) [Fintype Root] (r : Root) (e : HostEdge g)
        (s : ℝ),s∈Icc (0:ℝ) 1 →
        (callMass (rootCall (os:=os) (L:=k) r {e}) k s).toReal≤(1+η)*benchmark D s := by
  have hv : 0<nativeC4CutA/4 := by linarith [native_c4_cut_a_pos]
  have hC := (tendsto_rpow_atTop hv).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)
  filter_upwards [eventually_native_masked_terminal_banned_private native_c4_cut_a_pos
    native_c4_cut_a_thin 40,eventually_sharedIntegerCut_banned_singleton native_c4_cut_a_pos
    native_c4_cut_a_thin,native_terminal_integer_bounds,
    hC.eventually_ge_atTop (4:ℝ),eventually_ge_atTop (1:ℕ)] with n hPrice hCal hNum hC hn
  intro g roots hR H os k D η
  obtain ⟨_,_,_,_,_,hK,_,_,_,_⟩ := hNum
  let full := suffixCatalog (physicalCompleteOffers n) g
  have hin : os.toFinset⊆full.toFinset := by
    intro T hT
    exact List.mem_toFinset.mpr (List.mem_of_mem_filter (List.mem_toFinset.mp hT))
  have hFull : full.toFinset⊆physicalCompleteOffers n := by
    intro T ht
    have hT : T∈liveProposals (physicalCompleteOffers n) g := by simpa [full,suffixCatalog] using ht
    exact (Finset.mem_filter.mp hT).1
  have hF : ∀ t∈full,Eligible g t := c4_suffix_catalog_eligible _ _
  have hS : ∀ t∈os,Eligible g t := fun t ht=>hF t (List.mem_of_mem_filter ht)
  have hP : ∀ t,Eligible g t → t∈full.toFinset := H.full_pool
  have hCanon : ∀ e∈g.toFinset,e.1<e.2 := fun e he=>H.canonical e (List.mem_toFinset.mp he)
  have hD : D=wheelCutDensity n (n.choose 2:ℝ) (actualCut (1/10000000000:ℝ) n) := by
    simpa only [D,wheel_completeMass_choose,lowerCommonSteps,sharedCutEta] using
      lowerCommonD_matches_wheelDensity n
  have hRows : ∀ e∈g.toFinset,
      |((edgeHitChoices full.toFinset e).card:ℝ)-D|≤(n:ℝ)^(-nativeC4CutA)*D := by
    intro e he
    simpa [full,suffixCatalog,D] using H.live e he
  have hMask (e : CutEdge g) : (incidence (full.toFinset\os.toFinset) e.val).card≤4 :=
    (Finset.card_filter_le _ _).trans (native_allOff_removed_card full roots hR)
  refine ⟨hS,(Finset.card_le_card (hin.trans hFull)).trans (physicalCompleteOffers_card_le n),
    (fun e=>(Finset.card_le_card (Finset.filter_subset_filter _ hin)).trans
      (H.rows native_c4_cut_a_pos.le hn e)),?_,?_⟩
  · have h := hPrice g full os k k hF hin hMask hP hCanon H.bounded
      (by simpa only [←hD] using hRows)
      (by simpa [lowerCommonM₀,lowerCommonSteps,sharedCutEta] using H.wheels)
      (by simpa only [←hD] using hK) le_rfl
    simpa only [←hD] using h
  · intro Root hRoot r e s hs
    have h := hCal g full os
      (fun t ht=>hF t (List.mem_toFinset.mp ht))
      (fun t ht=>hS t (List.mem_toFinset.mp ht)) hin hP hCanon H.bounded
      (by simpa only [←hD] using hRows)
      (by simpa [lowerCommonM₀,lowerCommonSteps,sharedCutEta] using H.wheels)
      e 4 (by norm_num) hC (fun u=>by exact_mod_cast hMask u)
      Root k k (by simpa only [←hD] using hK)
      (rootCall (os:=os) (L:=k) r {e}) e rfl rfl (Or.inr (by
        simp [rootCall,History.empty])) s hs
    simpa only [←hD] using h.2

end
end JSP960.TrueFourCycle
