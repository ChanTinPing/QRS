module

public import TrueFourCycleDirectLiteralMasks
public import TrueFourCycleNormalizedGate
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.GlobalRankLaw
open JSP960.BookJointSurvival JSP960.BookPrivateCavity MeasureTheory Set
open scoped BigOperators
noncomputable section
open JSP960.BookJointSurvival.Timeline
local instance : DecidableEq Offer := Classical.decEq _

def directChosenFaces {n : ℕ} (v : DirectFourLabels n) (j : Fin 4) :
    DirectOrdinaryFaces (rotatedRoot v j 0) (rotatedRoot v j 1)
      (rotatedRoot v j 2) (rotatedRoot v j 3) :=
  Classical.choice (direct_literal_rotated_faces v j)

def directPairPay (n : ℕ) (v : DirectFourLabels n) (j : Fin 4)
    (h : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  let F := (suffixCatalog (physicalCompleteOffers n) (host (physicalCompleteGraph n) h)).toFinset
  let X := directChosenFaces v j
  let g := host (physicalCompleteGraph n) h
  let e := labelledOrdinaryRimEdge v.val j
  directEnabledResidual (F.erase X.bd) X.ac g e 1+
    directEnabledResidual (F.erase X.ac) X.bd g e 1

def directBackgroundPay (n : ℕ) (v : DirectFourLabels n) (j : Fin 4)
    (h : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  let X := directChosenFaces v j
  let e := labelledOrdinaryRimEdge v.val j
  nativeDirectNuisanceDiff n (directNamedRoots v) X.nA e 1 h+
    nativeDirectNuisanceDiff n (directNamedRoots v) X.nB e 1 h

def directClipU (n : ℕ) : ℝ :=
  (1+3*(n:ℝ)^(-nativeC4CutA/4))*benchmark (lowerCommonD n) 1

def directPositiveClip (n : ℕ) (v : DirectFourLabels n) (j : Fin 4)
    (h : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  max 0 (nativeDirectLiteralRimOff n v j h-directClipU n)

def directActualLiveRims (n : ℕ) (v : DirectFourLabels n)
    (h : PrefixTrace (lowerCommonSteps n)) (j : Fin 4) : Bool :=
  decide (labelledOrdinaryRimEdge v.val j∈(host (physicalCompleteGraph n) h).toFinset)

def directActualHasFace (n : ℕ) (v : DirectFourLabels n)
    (h : PrefixTrace (lowerCommonSteps n)) : Prop :=
  ∃ T∈suffixCatalog (physicalCompleteOffers n) (host (physicalCompleteGraph n) h),
    faceVerts T⊆directNamedRoots v

def directActualFiniteCharge (n : ℕ) (v : DirectFourLabels n)
    (h : PrefixTrace (lowerCommonSteps n)) (p b : ℝ) : ℝ := by
  classical
  let live := directActualLiveRims n v h
  exact p^(4-liveRimCount live)*b^(liveRimCount live-1)*
    (∑ j,if live j then directPairPay n v j h+directBackgroundPay n v j h else 0)+
      (if directActualHasFace n v h then p^(Finset.univ.filter fun j=>live j=false).card*
        (∑ j,if live j then 2*directPositiveClip n v j h+directBackgroundPay n v j h else 0) else 0)

private theorem direct_raw_resource_nonneg (S : Finset Offer) (g : Graph) (e : Edge) (s : ℝ) :
    0≤rawResourceMarginal S g e s := by
  unfold rawResourceMarginal offSurvival
  apply integral_nonneg
  intro x
  unfold pind
  simp only [Pi.zero_apply]
  split <;> norm_num

private theorem direct_raw_resource_absent (S : Finset Offer) (g : Graph) (e : Edge) (s : ℝ)
    (hE : e∉g) : rawResourceMarginal S g e s=0 := by
  have h (x : S→ℝ) : ¬e∈(scan g (openedOrder S.toList (rosterClock S x) s)).1 :=
    fun he=>hE (mem_of_mem_scan _ _ he)
  unfold rawResourceMarginal offSurvival
  simp [h,pind]

/-- Literal raw product pointwise domination under a common allowed
density. No stopping or independence premise is asserted about p. -/
theorem native_direct_literal_product_dominated (n : ℕ) (p b : ℝ)
    (hp : 0≤p) (hp₁ : p≤1) (hU : 0≤directClipU n) (hb : max p (directClipU n)≤b)
    (h : PrefixTrace (lowerCommonSteps n)) :
    nativeDirectLiteralProductDebt n p h ≤
      ∑ v : DirectFourLabels n,directActualFiniteCharge n v h p b := by
  classical
  unfold nativeDirectLiteralProductDebt
  apply Finset.sum_le_sum
  intro v _
  let g := host (physicalCompleteGraph n) h
  let full := suffixCatalog (physicalCompleteOffers n) g
  let F := full.toFinset
  let V := directNamedRoots v
  let m := fun j=>nativeDirectLiteralRimOn n v j h
  let z := fun j=>nativeDirectLiteralRimOff n v j h
  let noInc := fun j=>
    let C := directChosenFaces v j
    rawResourceMarginal ((F.erase C.ac).erase C.bd) g (labelledOrdinaryRimEdge v.val j) 1
  let live := directActualLiveRims n v h
  let hasFace := directActualHasFace n v h
  have hg : g.Nodup := host_nodup _ (completeInitial_nodup n) _
  have hNI (j : Fin 4) : |noInc j-z j|≤directBackgroundPay n v j h := by
    let a := rotatedRoot v j 0
    let b := rotatedRoot v j 1
    let c := rotatedRoot v j 2
    let d := rotatedRoot v j 3
    let X := directChosenFaces v j
    have hTab : ∀ t : Fin 4,t+0≠t+1 ∧ t+0≠t+2 ∧ t+0≠t+3 ∧
      t+1≠t+2 ∧ t+1≠t+3 ∧ t+2≠t+3 := by decide
    have hDis {u w : Fin 4} (h : j+u≠j+w) :
        rotatedRoot v j u≠rotatedRoot v j w :=
      fun he=>h (v.property (Fin.val_injective he))
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hTab j
    have hMask := direct_literal_erase_both_incident X (hDis h₁) (hDis h₂) (hDis h₃)
      (hDis h₄) (hDis h₅) (hDis h₆) full
    have hV : V=({a,b,c,d}:Finset ℕ) := direct_rotated_roots v j
    have hAv : faceVerts X.nA⊆V := by rw [hV,X.nA_verts]; intro u hu; simp at hu ⊢; tauto
    have hBv : faceVerts X.nB⊆V := by rw [hV,X.nB_verts]; intro u hu; simp at hu ⊢; tauto
    have hOA : edge c d∈X.nA.edges := by
      apply List.mem_toFinset.mp; rw [X.nA_edges]; simp [c,d]
    have hOB : edge c d∈X.nB.edges := by
      apply List.mem_toFinset.mp; rw [X.nB_edges]; simp [c,d]
    have hN := native_direct_proxy_difference_budget n V h X.nA X.nB X.distinct_non
      hAv hBv (edge c d) (labelledOrdinaryRimEdge v.val j) hOA hOB 1 hg
    change |rawResourceMarginal ((F.erase X.ac).erase X.bd) g (labelledOrdinaryRimEdge v.val j) 1-
      nativeDirectLiteralRimOff n v j h|≤_
    rw [hMask,←hV]
    exact hN
  have hRaw (j : Fin 4) : m j≤noInc j ∧ |m j-z j|≤directPairPay n v j h+directBackgroundPay n v j h := by
    let X := directChosenFaces v j
    let e := labelledOrdinaryRimEdge v.val j
    have he : e=edge (rotatedRoot v j 0) (rotatedRoot v j 1) := by simp [e,labelledOrdinaryRimEdge,rotatedRoot]
    have hE₁ : e∈X.ac.edges := by apply List.mem_toFinset.mp; rw [X.ac_edges,he]; simp
    have hE₂ : e∈X.bd.edges := by apply List.mem_toFinset.mp; rw [X.bd_edges,he]; simp
    have hP := direct_raw_versus_reference F (nativeDirectOffRoster n V h).toFinset
      X.ac X.bd X.distinct_inc g hg e hE₁ hE₂ (t:=1) le_rfl
    exact ⟨hP.1,hP.2.trans (add_le_add_right (hNI j) _)⟩
  have hEmpty j (hj : live j=false) : m j=0 ∧ z j=0 := by
    have hE : labelledOrdinaryRimEdge v.val j∉g := by
      have hE : ¬labelledOrdinaryRimEdge v.val j∈g.toFinset := of_decide_eq_false hj
      simpa using hE
    exact ⟨direct_raw_resource_absent _ _ _ _ hE,direct_raw_resource_absent _ _ _ _ hE⟩
  have hNoFace (hF : ¬hasFace) : m=z := by
    have hEq : nativeDirectOffRoster n V h=full := by
      unfold nativeDirectOffRoster nativeAllInternalOff
      apply List.filter_eq_self.mpr
      intro T hT
      exact decide_eq_true (fun hx=>hF ⟨T,hT,hx⟩)
    funext j
    unfold m z nativeDirectLiteralRimOn nativeDirectLiteralRimOff
    rw [hEq]
  have hRange (R : Finset Offer) (e : Edge) :
      0≤rawResourceMarginal R g e 1 ∧ rawResourceMarginal R g e 1≤1 :=
    ⟨direct_raw_resource_nonneg _ _ _ _,
      (le_abs_self _).trans (rawResourceMarginal_abs_le_one _ _ _ _)⟩
  exact direct_four_rim_native_charge m noInc z (fun _=>directClipU n)
    (fun j=>directPairPay n v j h) (fun j=>directBackgroundPay n v j h)
    (fun j=>directPositiveClip n v j h)
    live hasFace p b hp hp₁ (fun j=>hRange _ _) (fun j=>hRange _ _)
    (fun _=>hU) (fun _=>hb) hEmpty hNoFace hRaw hNI (fun _=>le_rfl)
    (fun j=>(abs_nonneg _).trans (hNI j))

end
end JSP960.TrueFourCycle
