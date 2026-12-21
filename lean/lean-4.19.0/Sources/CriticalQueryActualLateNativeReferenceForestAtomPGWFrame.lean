module

public import CriticalQueryActualLateNativeReferenceForestAtomPGWOverflow
public import CriticalQueryActualLateNativeCyclicPGWCanonical
public import CriticalQueryTrueResidualForestNativeCorePlantedOrdinalEdgeCount
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference
open scoped Classical
noncomputable section
private abbrev Mark (W : ℕ) := Option (Fin (W+3))

def nativePGWFrame (s W : ℕ) (h : List (Mark W)) :=
  forestPlantedOrdinalDecode s (h.reverse.map (Option.map Fin.val))

theorem native_pgw_frame_cons (s W : ℕ) (h : List (Mark W)) (a : Mark W) :
    nativePGWFrame s W (a::h)=(nativePGWFrame s W h).step (a.map Fin.val) := by
  simp [nativePGWFrame,forestPlantedOrdinalDecode,List.reverse_cons,List.foldl_append]

theorem native_pgw_frame_step_valid (s W : ℕ) (h : List (Mark W)) (a : Mark W)
    (hLeft : (nativePGWFrame s W h).processed+forestPlantedVisibleWidth s W h=(nativePGWFrame s W h).known)
    (hProc : (nativePGWFrame s W h).processed≤h.length)
    (hParent : ForestPlantedOrdinalParentGood s (nativePGWFrame s W h))
    (ha0 : a=none→forestPlantedVisibleWidth s W h=0)
    (ha1 : a≠none→0<forestPlantedVisibleWidth s W h) :
    ((nativePGWFrame s W (a::h)).processed+forestPlantedVisibleWidth s W (a::h)=(nativePGWFrame s W (a::h)).known) ∧
    ((nativePGWFrame s W (a::h)).processed≤(a::h).length) ∧
    ForestPlantedOrdinalParentGood s (nativePGWFrame s W (a::h)) := by
  rw [native_pgw_frame_cons]
  refine ⟨?_,?_,forest_planted_ordinal_parent_good_step s _ _ hParent ?_⟩
  · cases a with
    | none => simpa [ForestPlantedOrdinalFrame.step,forestPlantedVisibleWidth,show forestPlantedVisibleWidth s W h=0 from ha0 rfl] using hLeft
    | some a =>
      have hpos := ha1 (by simp)
      simp only [Option.map_some',ForestPlantedOrdinalFrame.step,forestPlantedVisibleWidth]
      omega
  · cases a <;> simp [ForestPlantedOrdinalFrame.step] <;> omega
  · cases a with
    | none => simp
    | some a =>
      have hpos := ha1 (by simp)
      simp
      omega

theorem native_pgw_frame_path_valid (s W : ℕ) (h : List (Mark W)) (n : ℕ) (tr : Path (Mark W) n)
    (hLeft : (nativePGWFrame s W h).processed+forestPlantedVisibleWidth s W h=(nativePGWFrame s W h).known)
    (hProc : (nativePGWFrame s W h).processed≤h.length)
    (hParent : ForestPlantedOrdinalParentGood s (nativePGWFrame s W h))
    (hGood : nativePgwLiteralTapeGood s W h n tr) :
    let g := finalHistory n h tr
    ((nativePGWFrame s W g).processed+forestPlantedVisibleWidth s W g=(nativePGWFrame s W g).known) ∧
    ((nativePGWFrame s W g).processed≤g.length) ∧
    ForestPlantedOrdinalParentGood s (nativePGWFrame s W g) := by
  induction n generalizing h with
  | zero => exact ⟨hLeft,hProc,hParent⟩
  | succ n ih =>
    rcases tr with ⟨a,tr⟩
    have hA0 (he : a=none) : forestPlantedVisibleWidth s W h=0 := by
      subst a
      exact hGood.1
    have hA1 (he : a≠none) : 0<forestPlantedVisibleWidth s W h := by
      cases a with
      | none => contradiction
      | some a => exact hGood.1.1
    obtain ⟨hL,hP,hPar⟩ := native_pgw_frame_step_valid s W h a hLeft hProc hParent hA0 hA1
    exact ih (a::h) tr hL hP hPar hGood.2

theorem native_pgw_literal_good_no_overflow (s W : ℕ) (μ : ℝ) (hμ : 0≤μ)
    (h : List (Mark W)) (T : ℕ) (tr : Path (Mark W) T)
    (hp : 0<(pathLaw (forestPlantedVisibleKernel s W μ hμ) h T).mass tr)
    (hO : ¬nativePGWTapeOverflow W T tr) : nativePgwLiteralTapeGood s W h T tr := by
  induction T generalizing h with
  | zero => trivial
  | succ T ih =>
    rcases tr with ⟨a,tr⟩
    let K := forestPlantedVisibleKernel s W μ hμ
    have hProd : 0<(K h).mass a*(pathLaw K (a::h) T).mass tr := hp
    have ha : 0<(K h).mass a := by
      by_contra! ha
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg ha ((pathLaw K (a::h) T).nonneg _))) hProd
    have ht : 0<(pathLaw K (a::h) T).mass tr := by
      by_contra! ht
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ha.le ht)) hProd
    change ¬(nativePGWOverflow W a∨nativePGWTapeOverflow W T tr) at hO
    refine ⟨?_,ih (a::h) tr ht (not_or.mp hO).2⟩
    cases a with
    | none =>
      change forestPlantedVisibleWidth s W h=0
      by_contra hZ
      have hz : (K h).mass none=0 := by simp [K,forestPlantedVisibleKernel,hZ,mapLaw,pushMass]
      rw [hz] at ha
      exact (lt_irrefl _) ha
    | some a =>
      refine ⟨?_,?_⟩
      · by_contra! hZ
        have hh : forestPlantedVisibleWidth s W h=0 := Nat.eq_zero_of_le_zero hZ
        simp [K,forestPlantedVisibleKernel,hh,dummy] at ha
      · have hne : a.val≠W+2 := fun he=>(not_or.mp hO).1 ⟨a,rfl,he⟩
        have hi := a.isLt
        omega

theorem native_pgw_forest_legal_of_closed (r s W T : ℕ) (hr : T≤r) (μ : ℝ) (hμ : 0≤μ)
    (tr : Path (Mark W) T) (hp : 0<(pathLaw (forestPlantedVisibleKernel s W μ hμ) [] T).mass tr)
    (hO : ¬nativePGWTapeOverflow W T tr)
    (hF : forestPlantedVisibleWidth s W (finalHistory T [] tr)=0) :
    nativeCyclicCanonicalForestLegal r W T s tr := by
  have hG := native_pgw_literal_good_no_overflow s W μ hμ [] T tr hp hO
  obtain ⟨hL,hP,_⟩ := native_pgw_frame_path_valid s W [] T tr
    (by simp [nativePGWFrame,forestPlantedOrdinalDecode,ForestPlantedOrdinalFrame.empty,forestPlantedVisibleWidth])
    (by simp [nativePGWFrame,forestPlantedOrdinalDecode,ForestPlantedOrdinalFrame.empty])
    (by simp [nativePGWFrame,forestPlantedOrdinalDecode,ForestPlantedOrdinalFrame.empty,ForestPlantedOrdinalParentGood])
    hG
  have hLen : ∀ n (h : List (Mark W)) (w : Path (Mark W) n),
      (finalHistory n h w).length=h.length+n := by
    intro n h w
    induction n generalizing h with
    | zero => simp [finalHistory]
    | succ n ih =>
      rw [finalHistory,ih,List.length_cons]
      omega
  rw [hF,Nat.add_zero] at hL
  rw [hLen] at hP
  simp only [List.length_nil,zero_add] at hP
  exact ⟨hG,hL,(hL.symm ▸ hP).trans hr,hL.symm ▸ hP⟩

#print axioms native_pgw_forest_legal_of_closed
end
end JSP960.CriticalQuery.FixedSample
