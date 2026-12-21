module

public import CriticalQueryTrueResidualForestActualAcyclicERLaw
public import CriticalQueryTrueResidualForestActualCyclicCostAverage
public import CriticalQueryTrueResidualForestActualCyclicTVScoreExact
public import CriticalQueryActualLateNativeCyclicFrozenOriginalHole
public import CriticalQueryTrueResidualForestActualUniformRetained
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Topology Predictable Poissonization Reference SimpleGraph
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000 in
theorem native_cyclic_stopped_forest_local_bound (β : ℝ) (hβ : 0<β) (hβ' : β≤1/100) :
    ∃ C > (0:ℝ), ∃ pow > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    let R := √(n:ℝ)
    let d := ⌈(n:ℝ)^pow⌉₊
    let w := 2*d+5
    let eH := 40*(w:ℝ)^2*R^(-93/100:ℝ)
    let eC := C*R^(-17/20:ℝ)
    (w:ℝ)≤R^(1/100:ℝ) ∧
    ∀ (z : OriginalRank n) (P : Finset (Fin n)) (Λ : Finset ℕ) (k Δ B K m : ℕ) (M E : ℝ) (d₀ : Fin n),
      let N := (univ : Finset (Fin n))
      let G := terminalSampleHost n z
      let U := residualClosedHole G N P
      let q := M/((n:ℝ)-1)
      let Q := fun S=>forestOriginalSliceDensityError G N (P∪S) Δ K (M/(n:ℝ)) E ((n:ℝ)/8)+1/(n:ℝ)
      let bad := fun S=>forestOriginalBadSource G N (P∪S) R M E (R^(1-β)) K
      nativeFIFOSpectralBad n z=false → (k:ℝ)≤2*R →
      (K:ℝ)≤R^(21/50:ℝ) → 2*m≤K → (Δ:ℝ)≤2*R → (B:ℝ)≤R^(1/200:ℝ) →
      (∀ x,(N.filter (G.Adj x)).card≤Δ) →
      (∀ x y,y≠x → (N.filter (fun v=>G.Adj x v∧G.Adj y v)).card≤B) →
      R/2≤M → M≤3*R/4 → 0≤E →
      ∀ (hk : k≤U.card) (hq : 0<q) (h1 : q<1), ∀ [Fintype (Fin k↪↥U)] [Nonempty (Fin k↪↥U)],
      let L := nativeHostHoleLabelledLaw G U k hk d₀
      let ref := fun C'=>nativeAcyclicERForestLaw k C' q hq h1
      nativeCycleConditionalTV k L (nativeLabelledCycleKey k Λ) ref ≤
        Real.sqrt (pathMean (retainedSliceLaw U k hk)
          (nativeCyclicPhysicalLocalScore G Q bad R eH eC d m)) +
        eventProb (uniformFinite (Fin k↪↥U)) (fun e=>(nativeCyclicFineInjectionKey G U k Λ e).2.2≠true) := by
  classical
  obtain ⟨C,hC,pow,hpow,hKernel⟩ := native_actual_forest_frozen_kernel.{0} β hβ hβ'
  refine ⟨C,hC,pow,hpow,?_⟩
  filter_upwards [hKernel] with n hKernel
  try dsimp only
  refine ⟨hKernel.1,?_⟩
  intro z P Λ k Δ B K m M E d₀ hSpec hkR hK hKm hΔ hB hDeg hCode hML hMU hE hk hq h1
  intro _ _
  try dsimp only
  let R := √(n:ℝ)
  let d := ⌈(n:ℝ)^pow⌉₊
  let w := 2*d+5
  let eH := 40*(w:ℝ)^2*R^(-93/100:ℝ)
  let eC := C*R^(-17/20:ℝ)
  let N := (univ : Finset (Fin n))
  let G := terminalSampleHost n z
  let U := residualClosedHole G N P
  let q := M/((n:ℝ)-1)
  let Q := fun S=>forestOriginalSliceDensityError G N S Δ K (M/(n:ℝ)) E ((n:ℝ)/8)+1/(n:ℝ)
  let bad := fun S=>forestOriginalBadSource G N S R M E (R^(1-β)) K
  let ref := fun C'=>nativeAcyclicERForestLaw k C' q hq h1
  let score := nativeCyclicPhysicalLocalScore G (fun S=>Q (P∪S)) (fun S=>bad (P∪S)) R eH eC d m
  have hs : ∀ S,0≤score S := native_cyclic_physical_local_score_nonneg _ _ _ _ _ _ (Real.sqrt_nonneg _) _ _
  have hPiece (V : Type) [LinearOrder V] [Fintype V]
      (i : DecidableEq (Finset (V×V))) (J H : Finset (Fin n))
      (hH : H=residualClosedHole G N (P∪J)) (hV : (Fintype.card V:ℝ)≤2*R)
      (W : FiniteLaw (ForestPhysicalRetained (V:=V) H G (fun A=>A.IsAcyclic)))
      (c : ℝ) (hc : 0<c) (hw : ∀ f,W.mass f=c) :
      halfMassL1 (@mapLaw _ (Finset (V×V)) _ _ i W (fun f=>forestCanonicalDirected
        (forestCanonicalRetainedDecode H G f)))
        (@mapLaw _ (Finset (V×V)) _ _ i (forestCanonicalLaw V q hq h1) forestCanonicalDirected)≤
      Real.sqrt (pathMean W (fun f=>score (J∪(univ : Finset V).image f.val))) := by as_aux_lemma =>
    let vI : DecidableEq V := @LinearOrder.toDecidableEq V inferInstance
    have hi : i=(@Finset.decidableEq (V×V) (@instDecidableEqProd V V vI vI)) := Subsingleton.elim _ _
    rw [hi]
    subst H
    have hComp := hKernel.2 V z (P∪J) Δ B K m M E hSpec hV hK hKm hΔ hB hDeg hCode hML hMU hE
    obtain ⟨hq',h1',hTV⟩ := hComp W c hc hw
    exact native_cyclic_forest_TV_local_score_exact G (residualClosedHole G N (P∪J))
      P J Q bad R eH eC (Real.sqrt_nonneg _) d m q hq' h1' W hTV
  have h := native_cyclic_forest_average_physical_score G U k hk d₀ Λ ref score hs (by as_aux_lemma =>
    intro e₀ _ C' Y instY _
    let V := nativeForestPositions k C'
    let J := nativeCyclicFrozenPins U k C' e₀
    let H := nativeCyclicFrozenResidue G U k Λ e₀
    have hH : H=residualClosedHole G N (P∪J) := native_cyclic_frozen_original_hole G N P k Λ e₀
    have hVn : Fintype.card V≤k := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective (fun x : V=>x.val) Subtype.val_injective
    have hV : (Fintype.card V:ℝ)≤2*R := (by exact_mod_cast hVn : (Fintype.card V:ℝ)≤k).trans hkR
    have hInst : instY=forestPhysicalRetainedFintype H G (fun A : SimpleGraph V=>A.IsAcyclic) :=
      Subsingleton.elim _ _
    subst instY
    let W := uniformFinite Y
    let c := 1/(Fintype.card Y:ℝ)
    have hc : 0<c := by unfold c; positivity
    have hw : ∀ f,W.mass f=c := fun _=>rfl
    exact hPiece V inferInstance J H hH hV W c hc hw)
  have hS := forest_injection_image_mean U k hk score
  rw [←pathMean_sliceLaw] at hS
  change pathMean (uniformFinite (Fin k↪↥U)) (fun e=>score (nativeCyclicInjectionRange U k e)) =
    pathMean (retainedSliceLaw U k hk) score at hS
  dsimp only at h
  rw [hS] at h
  exact h

#print axioms native_cyclic_stopped_forest_local_bound
end
end JSP960.CriticalQuery.FixedSample
