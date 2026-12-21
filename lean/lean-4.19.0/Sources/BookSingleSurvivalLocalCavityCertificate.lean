module

public import BookSingleSurvivalFirstMoment
public import BookSingleSurvivalUniformCalibration
@[expose] public section

/-! # One physical host certificate supplies all local lower-book fields -/
namespace JSP960.BookSingleSurvival.LocalCavityCertificate
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.BookJointSurvival
open MeasureTheory Set Filter Topology JSP960.BookPrivateCavity
open Catalog Replay Eager PrefixMixture FirstMoment MarkedCover MarkedReplay DepthReady
open scoped ENNReal BigOperators Topology
set_option maxHeartbeats 1400000
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

/-- Use one actual physical incidence matrix, one continuous solution
to its trimmed recursion, and a single depth margin for all collision
branches. A scalar root error simultaneously calibrates the whole
independent canonical book. -/
theorem local_book_input_of_physical_stability
    {J : Type*} [Fintype J] [DecidableEq J]
    (T : Finset Offer) (G : Graph) (hg : G.Nodup)
    (u v : ℕ) (tip : J → ℕ) (hBook : ∀ r, watchedEdge u v tip r ∈ G.toFinset)
    (fuel d n B : ℕ) (hFuel : Fintype.card (OfferType (suffixCatalog T G)) ≤ fuel+1)
    (hDepth : d ≤ fuel+1) (hd : 0 < d)
    (hLabels : ∀ O ∈ suffixCatalog T G, ∀ x ∈ faceVerts O, x < n)
    (D r delta P gamma eps a : ℝ) (hD : 0 < D) (hr0 : 0 < r) (hr1 : r ≤ 1/4)
    (hDelta : 0 ≤ delta) (hP : 0 ≤ P)
    (hE : let C := physicalCatalog G (suffixCatalog T G).toFinset (suffixCatalog_eligible T G)
      ∀ s ∈ Icc 0 (normalizedFinalTime D),
        ‖NormedSpace.exp ((-s) • (C.toPrivateIncidence
          (cutCatalog_incidence _ _ _)).transition D)‖ ≤ P)
    (hCount : ∀ e : HostEdge G, ((physicalCatalog G (suffixCatalog T G).toFinset
      (suffixCatalog_eligible T G)).offers e).card ≤ B)
    (hForce : ∀ e : HostEdge G, |1 - (((physicalCatalog G (suffixCatalog T G).toFinset
      (suffixCatalog_eligible T G)).offers e).card:ℝ)/D| ≤ delta)
    (hMin : ∀ e : HostEdge G, 2 ≤ ((physicalCatalog G (suffixCatalog T G).toFinset
      (suffixCatalog_eligible T G)).offers e).card)
    (hSmall : P * normalizedFinalTime D *
        (delta + ((B:ℝ)/D) * (3 * (8 * normalizedFinalTime D / D) + 400 * r^2)) +
        8 * normalizedFinalTime D / D < r)
    (hγ : 0 ≤ gamma) (hγsq : gamma^2 ≤ (9:ℝ)/8)
    (hN : 2*(B:ℝ) ≤ ((fuel+1-d+1:ℕ):ℝ)+2)
    (hPair : Real.exp r/(1-r) + (B:ℝ)*depthEnvelope (B:ℝ) (fuel+1-d+1) / benchmark D 1 ≤ gamma)
    (hFail : r + depthEnvelope (B:ℝ) (fuel+1-d+1) ≤ 1/4)
    (hErr : 2*r*benchmark D 1 +
      (B:ℝ)*((2*(B:ℝ))^(fuel+1)/((fuel+2).factorial:ℝ)) ≤ eps*benchmark D 1)
    (hε1 : eps ≤ 1)
    (ha : a ≤ ((1-eps)*benchmark D 1)^(2*Fintype.card J)) :
    Nonempty (LocalBookInput T G u v tip hBook d n B D a) := by
  classical
  let os := suffixCatalog T G
  let hw := suffixCatalog_eligible T G
  let C := physicalCatalog G os.toFinset hw
  have hB₀ : 0 ≤ (B:ℝ) := by positivity
  have hC : ∀ e : HostEdge G, (C.offers e).card ≤ B := hCount
  have hB : ∀ e : HostEdge G, ((C.offers e).card:ℝ) ≤ (B:ℝ) :=
    fun e => by exact_mod_cast hC e
  have hCnt : ∀ e : HostEdge G, ((C.offers e).card:ℝ)/D ≤ (B:ℝ)/D :=
    fun e => div_le_div_of_nonneg_right (hB e) hD.le
  obtain ⟨M,hM,hV,_,_⟩ := exists_continuous_pairedOnUnit C hB₀ hB
  have hchild := cutCatalog_child_nonempty (os.toFinset.attach)
    (physicalFace G os.toFinset hw) (physicalFace_card G os.toFinset hw) hMin
  have hWin : ∀ s ∈ Icc 0 (normalizedFinalTime D), ‖incZ C M D s‖+‖incU C M D s‖ ≤ r :=
    fun s hs => (true_cavity_logtime_stable C (cutCatalog_incidence _ _ _) hchild M hM hV
      hD hr0 hr1 hDelta (div_nonneg hB₀ hD.le) hP hE hCnt hForce hSmall s hs).trans hSmall.le
  let f := realRootFocus u v tip hBook
  have hF (x : Tags J) : (f x).card = 1 := by simp [f,realRootFocus]
  have hAll := all_actual_calibration (L:=fuel) (fuel:=fuel+1) (d:=d)
    (by omega) (by omega) hd allTags f hF hw C rfl M hM hV hchild
    hD (by linarith) hB₀ hB hWin hγ hγsq hN hPair hFail 1 (by norm_num)
  have hDepth' : (fuel+1=0 ∨ fuel+1-1≤fuel) := Or.inr (by omega)
  let e (tag : Tags J) : CutEdge G := ⟨watchedEdge u v tip tag,hBook tag⟩
  have hε : 2*r*benchmark D 1 + ((B:ℝ)/D*D)*
      ((2*((B:ℝ)/D*D))^(fuel+1)/((fuel+1+1).factorial:ℝ)) ≤ eps*benchmark D 1 := by
    simpa only [div_mul_cancel₀ _ hD.ne'] using hErr
  have hBookCal := (canonical_private_book_calibrated (L:=fuel) hw allTags e (fuel+1) hDepth'
    hD hr0 hr1 hDelta (div_nonneg hB₀ hD.le) hP hE hCnt hForce hMin hSmall hε hε1).1
  have hTags : (allTags (J:=J)).toFinset.card = 2*Fintype.card J := by
    simp [allTags,Fintype.card_prod]
  rw [hTags] at hBookCal
  have hQ := benchmark_pos hD.le (by norm_num : (0:ℝ) ≤ 1)
  have hm := (le_div_iff₀ (pow_pos hQ (2*Fintype.card J))).mp hBookCal
  rw [←mul_pow] at hm
  exact ⟨{
    L := fuel
    fuel := fuel
    goodNodup := hg
    fuelCap := le_rfl
    fuelLong := hFuel
    depthCap := hDepth
    labels := hLabels
    calibrate := fun _ => hC
    sites := hAll.1
    keep := by simpa using hAll.2
    privateLower := ha.trans hm }⟩

end
end JSP960.BookSingleSurvival.LocalCavityCertificate

