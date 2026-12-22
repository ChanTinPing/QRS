module

public import TrueFourCycleNativeLateNamedPivotEffectiveActual
@[expose] public section

/-! Implementation of the tetrahedral named roster in the original
full physical suffix. The degree of a row is calibrated on the
shared integer cut; no separate model of an induced K4 is used. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.PrefixExpectation
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open JSP960.BookPrivateCavity MeasureTheory Filter
open scoped Topology BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def tetraNativeNamedRoster (n : ℕ) (V : TetraNativeV n) : Finset Offer :=
  (physicalCompleteOffers n).filter (fun t=>faceVerts t⊆V.val)

theorem tetra_native_named_roster_card (n : ℕ) (V : TetraNativeV n) :
    (tetraNativeNamedRoster n V).card≤4 := by
  classical
  let A := tetraNativeNamedRoster n V
  have hd (T : Offer) (hT : T∈A) : ∃ z,V.val\faceVerts T={z} := by
    have hs := (Finset.mem_filter.mp hT).2
    have hC : (V.val\faceVerts T).card=1 := by
      rw [Finset.card_sdiff_of_subset hs,faceVerts_card,V.property.1]
    exact Finset.card_eq_one.mp hC
  choose v hv using hd
  have h := Finset.card_le_card_of_injOn (s:=A) (t:=V.val)
    (fun T => if hT : T∈A then v T hT else 0) ?_ ?_
  · exact h.trans V.property.1.le
  · intro T hT
    change T∈A at hT
    dsimp only
    rw [dite_eq_left hT]
    have hh : v T hT∈V.val\faceVerts T := by rw [hv T hT]; simp
    exact (Finset.mem_sdiff.mp hh).1
  · intro T hT U hU hEq
    change T∈A at hT
    change U∈A at hU
    dsimp only at hEq
    rw [dite_eq_left hT,dite_eq_left hU] at hEq
    have hD : V.val\faceVerts T=V.val\faceVerts U := by
      rw [hv T hT,hv U hU,hEq]
    have hS := (Finset.mem_filter.mp hT).2
    have hQ := (Finset.mem_filter.mp hU).2
    apply offer_eq_of_verts_eq
    rw [←Finset.sdiff_sdiff_eq_self hS,←Finset.sdiff_sdiff_eq_self hQ,hD]

theorem eventually_native_tetra_banned_local :
    ∀ᶠ n : ℕ in atTop,∀ g : Graph,
      let all := physicalCompleteOffers n
      let os := suffixCatalog all g
      let k := nativeTerminalDepth n
      NativeTerminalEndpoint n nativeC4CutA all g →
      BannedPrivateUpper g os k k (lowerCommonD n) (3*(n:ℝ)^(-nativeC4CutA/4)) 40 := by
  have ha : 0<nativeC4CutA := native_c4_cut_a_pos
  have hThin : nativeC4CutA≤2*(1/10000000000:ℝ) := by
    simpa only [sharedCutEta] using native_c4_cut_a_thin
  filter_upwards [eventually_native_terminal_banned_private ha hThin 40,native_terminal_integer_bounds]
    with n hB hN
  intro g all os k hG
  obtain ⟨_,_,_,_,_,hk,_,_,_,_⟩ := hN
  have hEqD : lowerCommonD n=wheelCutDensity n (n.choose 2:ℝ) (actualCut (1/10000000000:ℝ) n) := rfl
  have hRows (e : Edge) (he : e∈g.toFinset) :
      |((edgeHitChoices os.toFinset e).card:ℝ)-wheelCutDensity n (n.choose 2:ℝ)
        (actualCut (1/10000000000:ℝ) n)|≤(n:ℝ)^(-nativeC4CutA)*wheelCutDensity n
          (n.choose 2:ℝ) (actualCut (1/10000000000:ℝ) n) := by
    rw [←hEqD,show os.toFinset=liveProposals all g from by simp [os,suffixCatalog]]
    exact hG.live e he
  have hCal := hB g os k k (c4_suffix_catalog_eligible all g) hG.full_pool
    (fun e he=>hG.canonical e (List.mem_toFinset.mp he)) hG.bounded hRows hG.wheels
    (by rw [←hEqD]; exact hk) le_rfl
  rw [←hEqD] at hCal
  exact hCal

def nativeTetraNamedHost {n : ℕ} (V : TetraNativeV n) (g : Graph)
    (hG : NativeTerminalEndpoint n nativeC4CutA (physicalCompleteOffers n) g)
    (hSeed : tetraNamedSeed V.val⊆g.toFinset)
    (roots : Fin 3→{e // e∈tetraNamedSeed V.val}) (t : Fin 3→ℝ)
    (pivot : OfferType (suffixCatalog (physicalCompleteOffers n) g))
    (hLocal : BannedPrivateUpper g (suffixCatalog (physicalCompleteOffers n) g)
      (nativeTerminalDepth n) (nativeTerminalDepth n) (lowerCommonD n) (3*(n:ℝ)^(-nativeC4CutA/4)) 40) :
    TetraNamedPivotHost Unit g (suffixCatalog (physicalCompleteOffers n) g)
      (nativeTerminalDepth n) (nativeTerminalDepth n) n (tetraNamedSeed V.val) V.val
      (lowerCommonD n) (3*(n:ℝ)^(-nativeC4CutA/4)) where
  init := c4_suffix_catalog_eligible _ g
  pivot := pivot
  r := fun i=>nativeTerminalRoot (nativeTerminalDepth n) ⟨(roots i).val,hSeed (roots i).property⟩
  t := t
  focus := by
    intro i
    rw [nativeTerminalRoot_focus]
    exact Finset.singleton_subset_iff.mpr (roots i).property
  start := fun _=>⟨rfl,rfl⟩
  canonical := fun e he=>hG.canonical e (List.mem_toFinset.mp he)
  bound := hG.bounded
  induced := tetraNamedSeed_induced (fun e he=>hG.canonical e (List.mem_toFinset.mp he)) hSeed
  kinds := fun T _=>tetraNamedSeed_kinds T
  localPrice := hLocal

theorem tetraNamedEffectivePrefixMass_nonneg (n : ℕ) (V : TetraNativeV n) (cfg : TetraNativeCfg n V) :
    0≤tetraNamedEffectivePrefixMass n V cfg := by
  classical
  unfold tetraNamedEffectivePrefixMass
  apply Finset.sum_nonneg
  intro h hh
  apply mul_nonneg ((prefixLaw _ _ _).weight_nonneg h hh)
  split
  next _ => cases cfg h <;> simp only [le_refl,ENNReal.toReal_nonneg]
  next _ => exact le_rfl

set_option maxHeartbeats 2600000 in
theorem eventually_native_tetra_effective_actual_roster :
    ∀ᶠ n : ℕ in atTop, ∀ (V : Fin n→TetraNativeV n),
      let T i := ↑(tetraNativeNamedRoster n (V i))
      ∀ (cfg : ∀ i : Fin n,T i→TetraNativeCfg n (V i)),
      (∑ i : Fin n,∑ p : T i,tetraNamedEffectivePrefixMass n (V i) (cfg i p)) ≤
        (4:ℝ)*((n:ℝ)^(-9/4:ℝ)+2*(n:ℝ)^(-19:ℝ)) := by
  classical
  filter_upwards [eventually_native_tetra_named_effective_sum 4] with n h
  intro V T cfg
  let e (i : Fin n) : T i↪Fin 4 := Classical.choice
    (Function.Embedding.nonempty_of_card_le
      (by rw [Fintype.card_fin]; simpa only [T,Fintype.card_coe] using
        tetra_native_named_roster_card n (V i)))
  let step (i : Fin n) (j : Fin 4) : TetraNativeCfg n (V i) :=
    if hh : ∃ p,e i p=j then cfg i (Classical.choose hh) else fun _=>none
  have he (i : Fin n) (p : T i) : step i (e i p)=cfg i p := by
    unfold step
    let hh : ∃ q,e i q=e i p := ⟨p,rfl⟩
    rw [dite_eq_left hh,(e i).injective (Classical.choose_spec hh)]
  refine le_trans ?_ (h V step)
  apply Finset.sum_le_sum
  intro i _
  let F (j : Fin 4) := tetraNamedEffectivePrefixMass n (V i) (step i j)
  calc
    _ = ∑ p : T i,F (e i p) := by simp only [F,he]
    _ = ∑ j ∈ Finset.univ.map (e i),F j := (Finset.sum_map _ _ _).symm
    _ ≤ ∑ j : Fin 4,F j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
        intro j _ _
        exact tetraNamedEffectivePrefixMass_nonneg n (V i) (step i j))

end
end JSP960.TrueFourCycle
