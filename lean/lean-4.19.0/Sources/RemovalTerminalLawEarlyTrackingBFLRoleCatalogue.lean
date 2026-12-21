module

public import RemovalTerminalLawEarlyTrackingBFLRoleClassify
public import RemovalTerminalLawEarlyTrackingCritical
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

def bflWordBall : ℕ→Finset (List LadderLetter)
  | 0 => {[]}
  | n+1 =>
    {[]} ∪ (((bflWordBall n).image (List.cons .escape) ∪
      (bflWordBall n).image (List.cons .zero)) ∪
      (bflWordBall n).image (List.cons .one))

theorem mem_bflWordBall (n : ℕ) (w : List LadderLetter) :
    w∈bflWordBall n ↔ w.length≤n := by
  induction n generalizing w with
  | zero => simp [bflWordBall]
  | succ n ih =>
    cases w with
    | nil => simp [bflWordBall]
    | cons c w =>
      cases c <;> simp [bflWordBall,Finset.mem_image,ih]

noncomputable def bflTrackedWords (M : ℕ) : Finset (List LadderLetter) := by
  classical
  exact (bflWordBall (3*M-1)).filter fun w => BFLBoundedWord M w ∧ w≠[]

theorem mem_bflTrackedWords (M : ℕ) (hM : 3≤M) (w : List LadderLetter) :
    w∈bflTrackedWords M ↔ BFLBoundedWord M w ∧ w≠[] := by
  classical
  rw [bflTrackedWords,Finset.mem_filter,mem_bflWordBall]
  exact ⟨And.right,fun h => ⟨BFLBoundedWord_length_le M hM h.1,h⟩⟩

/-- Both signs, all ordered host root pairs, and every nonempty tracked
word. At fixed M this catalogue is only quadratic in host size. -/
noncomputable def bflStripCatalogue (N M : ℕ) :
    Finset (List LadderLetter×(Fin N×Fin N)×Bool) := by
  classical
  exact ((bflTrackedWords M) ×ˢ ((Finset.univ ×ˢ Finset.univ) ×ˢ Finset.univ)).filter
    fun j => j.2.1.1≠j.2.1.2

theorem card_bflStripCatalogue (N M : ℕ) :
    (bflStripCatalogue N M).card ≤ (bflTrackedWords M).card*(N*N*2) := by
  classical
  have h := Finset.card_filter_le
    (s:=(bflTrackedWords M) ×ˢ (((Finset.univ : Finset (Fin N)) ×ˢ
      (Finset.univ : Finset (Fin N))) ×ˢ (Finset.univ : Finset Bool)))
    (fun j => j.2.1.1≠j.2.1.2)
  simpa [bflStripCatalogue,Finset.card_product] using h

theorem bflStrip_catalogue_union {I : Type*} (P : Finset I) (T : Finset Offer)
    (stop : TrackingState→Prop) (score : I→TrackingState→ℝ)
    (b : I→ℝ) (J θ : ℝ) (q : ℕ→ℝ) (n : ℕ) (s : TrackingState)
    (hθ : 0≤θ) (hq : ∀ i,0≤q i) (hb : ∀ j∈P,b j≤1)
    (hInit : ∀ j∈P,score j s<b j)
    (hStep : ∀ j∈P,∀ z,¬stop z → z.index<n → b j≤score j z → score j z<1 →
      (ordinaryChoices T z.graph ∅).Nonempty →
      (∑ u∈ordinaryChoices T z.graph ∅,
        Real.exp (θ*(score j (trackingNext T ∅ z u)-score j z)))/
        ((ordinaryChoices T z.graph ∅).card:ℝ)≤Real.exp (q z.index))
    (hJump : ∀ j∈P,∀ z,¬stop z → z.index<n → score j z<b j →
      ∀ u∈ordinaryChoices T z.graph ∅,score j (trackingNext T ∅ z u)≤b j+J) :
    trackingHit T ∅ (fun z => stop z ∨ n≤z.index)
      (fun z => ∃ j∈P,z.index≤n ∧ 1≤score j z) n s ≤
      ∑ j∈P,(n:ℝ)*Real.exp (-θ*(1-b j-J)+∑ i∈Finset.range n,q i) := by
  refine (trackingHit_union P T ∅ _ _ n s).trans ?_
  apply Finset.sum_le_sum
  intro j hj
  exact trackingHit_critical_interval T ∅ stop (score j) (b j) 1 J θ q n s
    (hb j hj) hθ hq (hInit j hj) (hStep j hj) (hJump j hj)

end JSP960.RemovalTerminalLaw
