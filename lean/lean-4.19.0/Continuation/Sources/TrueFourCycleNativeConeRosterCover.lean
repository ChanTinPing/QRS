module

public import TrueFourCycleNativeConeCanonicalAnchored
@[expose] public section

/-! A cone's anchor and two ordered ends belong to the same
three labels of the real seed triangle. Hence 27 fixed-triple
budget invocations cover every nonzero cone cell. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P
local instance (N L v a b : ℕ) : Fintype (ValidAnchoredInitialLink N L v a b) := Fintype.ofFinite _

theorem native_sum_le_sum_finite_cover {α β : Type*} [Fintype β] (S : Finset α)
    (A : Finset β) (f : β→α) (w : α→ℝ) (hw : ∀ x,0≤w x)
    (hcover : ∀ x∈S,w x≠0→∃ y∈A,f y=x) :
    (∑ x∈S,w x)≤∑ y∈A,w (f y) := by
  classical
  calc
    _≤∑ x∈S,∑ y∈A with f y=x,w (f y) := by
      apply Finset.sum_le_sum
      intro x hx
      by_cases h0 : w x=0
      · rw [h0]
        exact Finset.sum_nonneg (fun _ _=>hw _)
      · obtain ⟨y,hy,hyx⟩ := hcover x hx h0
        have hmem : y∈A.filter (fun b=>f b=x) := Finset.mem_filter.mpr ⟨hy,hyx⟩
        have hs := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.singleton_subset_iff.mpr hmem) (f:=fun z=>w (f z)) (fun _ _ _=>hw _)
        simpa only [Finset.sum_singleton,hyx] using hs
    _=∑ y∈A with f y∈S,w (f y) := Finset.sum_fiberwise_eq_sum_filter A S f _
    _≤_ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>hw _)

abbrev NativeConeTriple (T : Offer) :=
  {v // v∈faceVerts T}×{a // a∈faceVerts T}×{c // c∈faceVerts T}

abbrev NativeConeTripleSlots (n q : ℕ) (T : Offer) :=
  Σ s : NativeConeTriple T, Σ k : Fin (2*q+1),
    ValidAnchoredInitialLink n k.val s.1.val s.2.1.val s.2.2.val

def nativeConeTripleOwner {n q : ℕ} {T : Offer} :
    NativeConeTripleSlots n q T→OwnedMarkedCore :=
  fun d=>.cone d.1.1.val d.2.1.val d.2.2.val.val

theorem native_cone_mem_owned_roster_geometry {n q L v : ℕ} {xs : Fin (L+1)↪ℕ}
    (h : OwnedMarkedCore.cone v L xs∈nativeOwnedCoreRoster n q) :
    L≤2*q∧v<n∧∀ j,xs j<n := by
  classical
  unfold nativeOwnedCoreRoster at h
  rcases Finset.mem_union.mp h with h|h
  · obtain ⟨r,hr,h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨w,hw,h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨ys,hy,hEq⟩ := Finset.mem_image.mp h
    cases hEq
    have hL := Finset.mem_range.mp hr
    have hv := Finset.mem_range.mp hw
    unfold nativeBoundedConeWords at hy
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hy
    refine ⟨by omega,hv,?_⟩
    intro j
    rw [←hu]
    exact (u j).isLt
  · obtain ⟨_,_,he⟩ := Finset.mem_image.mp h
    cases he

theorem native_valid_cone_has_fixed_triple_slot {n q L v : ℕ}
    {T : Offer} {G : Graph} {first : Edge} {xs : Fin (L+1)↪ℕ}
    (hMem : OwnedMarkedCore.cone v L xs∈nativeOwnedCoreRoster n q)
    (hV : (OwnedMarkedCore.cone v L xs).valid T G first) :
    ∃ y : NativeConeTripleSlots n q T,3≤y.2.1.val ∧ nativeConeTripleOwner y=.cone v L xs := by
  obtain ⟨hL,_,hBound⟩ := native_cone_mem_owned_roster_geometry hMem
  obtain ⟨hShort,hAnchor,hVerts,_,_,_,_⟩ := hV
  have hv : v∈faceVerts T := by rw [hVerts]; simp
  have ha : xs 0∈faceVerts T := by rw [hVerts]; simp
  have hc : xs (Fin.last L)∈faceVerts T := by rw [hVerts]; simp
  let d : NativeConeTripleSlots n q T :=
    ⟨(⟨v,hv⟩,⟨xs 0,ha⟩,⟨xs (Fin.last L),hc⟩),
      ⟨L,by omega⟩,⟨⟨xs,rfl,rfl,hBound⟩,hAnchor⟩⟩
  exact ⟨d,hShort,rfl⟩

def nativeOwnedOpenCellError (n : ℕ) (T : Offer)
    (roots : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ)
    (h : PrefixTrace (lowerCommonSteps n)) : OwnedMarkedCore→ℝ
  | .tetra _=>0
  | .cone v _ xs=>|nativeConeCanonicalOwnCell n T v xs roots t h-
      nativeConeCanonicalEffectiveCell n T v xs roots t h|

theorem native_owned_open_error_invalid (n : ℕ) (T : Offer)
    (roots : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ)
    (h : PrefixTrace (lowerCommonSteps n)) (C : OwnedMarkedCore)
    (hBad : ¬ C.valid T (host (physicalCompleteGraph n) h) (roots 0).val) :
    nativeOwnedOpenCellError n T roots t h C=0 := by
  cases C with
  | tetra _=>rfl
  | cone v L xs=>
    change |nativeConeCanonicalOwnCell n T v xs roots t h -
      nativeConeCanonicalEffectiveCell n T v xs roots t h| = 0
    rw [actual_native_cone_own_cell_is_closed_of_invalid n T v xs roots t h hBad]
    unfold nativeConeCanonicalEffectiveCell
    dsimp only
    have hTriple : ¬ (traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h ∧
        Eligible (host (physicalCompleteGraph n) h) T ∧
        (OwnedMarkedCore.cone v L xs).valid T (host (physicalCompleteGraph n) h) (roots 0).val) :=
      fun hGood => hBad hGood.2.2
    rw [ite_eq_right hTriple,sub_zero,abs_zero]

set_option maxHeartbeats 28000000 in
theorem eventually_native_owned_open_roster_annealed (W : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ (T : Offer) (roots : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ),
      let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
      let q := nativeTerminalDepth n
      Function.Injective roots → (∀ j,t j≤1) →
      (∑ C∈nativeOwnedCoreRoster n q,
        ∑ h∈Q.outcomes,Q.weight h*nativeOwnedOpenCellError n T roots t h C)≤
        27*((n:ℝ)^(-9/4:ℝ)+6*(n:ℝ)^(-W)) := by
  classical
  filter_upwards [eventually_native_canonical_anchored_cone_transfer W] with n hAnch
  intro T roots t Q q hRoot ht
  let D := NativeConeTripleSlots n q T
  let S := (Finset.univ : Finset D).filter (fun d=>3≤d.2.1.val)
  let w (C : OwnedMarkedCore) := ∑ h∈Q.outcomes,Q.weight h*nativeOwnedOpenCellError n T roots t h C
  have hW (C : OwnedMarkedCore) : 0≤w C := by
    unfold w
    apply Finset.sum_nonneg
    intro z hz
    apply mul_nonneg (Q.weight_nonneg z hz)
    cases C <;> simp [nativeOwnedOpenCellError]
  have hCov (C : OwnedMarkedCore) (hC : C∈nativeOwnedCoreRoster n q) (hPos : w C≠0) :
      ∃ d∈S,nativeConeTripleOwner d=C := by
    cases C with
    | tetra _=>exfalso; exact hPos (by simp [w,nativeOwnedOpenCellError])
    | cone v L xs=>
      have hValid : ∃ h∈Q.outcomes,(OwnedMarkedCore.cone v L xs).valid T
          (host (physicalCompleteGraph n) h) (roots 0).val := by
        by_contra! hNo
        apply hPos
        unfold w
        apply Finset.sum_eq_zero
        intro h hh
        rw [native_owned_open_error_invalid n T roots t h _ (hNo h hh),mul_zero]
      obtain ⟨h,_,hV⟩ := hValid
      obtain ⟨d,hd,he⟩ := native_valid_cone_has_fixed_triple_slot (T:=T) hC hV
      exact ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩,he⟩
  refine (native_sum_le_sum_finite_cover (nativeOwnedCoreRoster n q) S nativeConeTripleOwner w hW hCov).trans ?_
  have hSum (s : NativeConeTriple T) :
      (∑ k : Fin (2*q+1),if 3≤k.val then
        ∑ y : ValidAnchoredInitialLink n k.val s.1.val s.2.1.val s.2.2.val,
          w (OwnedMarkedCore.cone s.1.val k.val y.val.val) else 0)≤
        (n:ℝ)^(-9/4:ℝ)+6*(n:ℝ)^(-W) := by
    let F (L : ℕ) := if 3≤L then
      ∑ y : ValidAnchoredInitialLink n L s.1.val s.2.1.val s.2.2.val,
        w (OwnedMarkedCore.cone s.1.val L y.val.val) else 0
    change (∑ k : Fin (2*q+1),F k.val)≤_
    rw [Fin.sum_univ_eq_sum_range F]
    exact hAnch T s.1.val s.2.1.val s.2.2.val roots t hRoot ht
  have hCard : Fintype.card (NativeConeTriple T)=27 := by
    simp only [NativeConeTriple,Fintype.card_prod,Fintype.card_coe,faceVerts_card]
  calc
    _=(∑ s : NativeConeTriple T,∑ k : Fin (2*q+1),if 3≤k.val then
        ∑ y : ValidAnchoredInitialLink n k.val s.1.val s.2.1.val s.2.2.val,
          w (OwnedMarkedCore.cone s.1.val k.val y.val.val) else 0) := by
        unfold S D
        simp only [Finset.sum_filter,Fintype.sum_sigma,nativeConeTripleOwner]
        apply Finset.sum_congr rfl
        intro s _
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : 3≤k.val <;> simp [hk]
    _≤∑ _ : NativeConeTriple T,((n:ℝ)^(-9/4:ℝ)+6*(n:ℝ)^(-W)) :=
      Finset.sum_le_sum (fun s _=>hSum s)
    _=_ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hCard,Nat.cast_ofNat]

end
end JSP960.TrueFourCycle
