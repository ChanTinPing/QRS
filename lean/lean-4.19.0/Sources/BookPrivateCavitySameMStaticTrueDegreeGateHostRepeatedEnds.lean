module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostRepeatedAdmitted
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

def degreeGateForkMatches (A : Finset Offer) (e : ℕ×ℕ) (l r k : ℕ)
    (D : ℕ → Bool) (b : Bool) (Z : List ℕ) (O : List ℕ)
    (pair : DegreeGateWord×DegreeGateWord) : Prop :=
  let V := pair.1
  let W := pair.2
  V.length=l ∧ W.length=r ∧
  degreeGateAllowedWord A (degreeGateOrderedState e) none V ∧
  degreeGateAllowedWord A (degreeGateOrderedState e) none W ∧
  (∀ i<k,DegreeGateSharedIndex V W i) ∧
  ((degreeGatePhysicalForkMergedLabels e V W k).map Prod.snd = (List.range (l+(r-k))).map D) ∧
  (degreeGateOrientedLastBit e (k-1) W=b) ∧
  (degreeGateReindexTrace (degreeGatePhysicalForkMergedTrace e V W k) Z).map Prod.snd=O

def degreeGateCountDecodedEnds {N s : ℕ} (A : Finset Offer) (l r k : ℕ)
    (D : ℕ → Bool) (b : Bool) (Z : List ℕ) (I : DegreeGatePlanLabels N s) (O : List ℕ) : Edge×Edge :=
  let e := degreeGateCountRoot I
  if h : ∃ pair, degreeGateForkMatches A e l r k D b Z O pair then
    (degreeGateWordEnd (degreeGateOrderedState e) h.choose.1,
     degreeGateWordEnd (degreeGateOrderedState e) h.choose.2)
  else ((0,0),(0,0))

theorem degree_gate_fork_match_unique (A : Finset Offer) (e : ℕ×ℕ) (l r k : ℕ)
    (hk : k ≤ l) (D : ℕ → Bool) (b : Bool) (q : ℕ) (R : Finset ℕ)
    (hq : q < l+(r-k)) (hR : R⊆range (l+(r-k))) (O : List ℕ)
    (V W V' W' : DegreeGateWord)
    (h₁ : degreeGateForkMatches A e l r k D b (degreeGateRepeatSchedule (l+(r-k)) q R) O (V,W))
    (h₂ : degreeGateForkMatches A e l r k D b (degreeGateRepeatSchedule (l+(r-k)) q R) O (V',W')) :
    V=V' ∧ W=W' := by
  obtain ⟨hV,hW,hVA,hWA,hS,hD,hBit,hZ⟩ := h₁
  obtain ⟨hV',hW',hVA',hWA',hS',hD',hBit',hZ'⟩ := h₂
  let F := degreeGatePhysicalForkMergedTrace e V W k
  have hLen : F.length=l+(r-k) := by
    simp [F,degreeGatePhysicalForkMergedTrace,degree_gate_oriented_trace_length,hV,hW]
  have hk₁ : k≤V.length := hV ▸ hk
  have hk₂ : k≤V'.length := hV' ▸ hk
  have hQ : q<F.length := hLen ▸ hq
  have hR' : R⊆range F.length := hLen ▸ hR
  apply degree_gate_repeat_fork_decode A e none V W V' W' k hVA hWA hVA' hWA'
    (hV.trans hV'.symm) (hW.trans hW'.symm) hk₁ hk₂ hS hS' q R hQ hR'
  · intro i j hIJ
    let X := degreeGatePhysicalForkMergedLabels e V W k
    let Y := degreeGatePhysicalForkMergedLabels e V' W' k
    have hi : i.val<X.length := (degree_gate_fork_merge_labels_length e V W k hk₁).symm ▸ i.isLt
    have hj : j.val<Y.length := (degree_gate_fork_merge_labels_length e V' W' k hk₂).symm ▸ j.isLt
    have hBits := congrArg (fun L : List Bool => L[i.val]?) (hD.trans hD'.symm)
    change (X.map Prod.snd)[i.val]?=(Y.map Prod.snd)[i.val]? at hBits
    have hRight : (Y.map Prod.snd)[i.val]?=(Y.map Prod.snd)[j.val]? :=
      congrArg (fun n : ℕ => (Y.map Prod.snd)[n]?) hIJ
    have hResult := hBits.trans hRight
    rw [List.getElem?_map,List.getElem?_map,
      List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] at hResult
    change some X[i.val].2=some Y[j.val].2 at hResult
    exact Option.some.inj hResult
  · exact hBit.trans hBit'.symm
  · change (degreeGateReindexTrace F (degreeGateRepeatSchedule F.length q R)).map Prod.snd =
      (degreeGateReindexTrace _ (degreeGateRepeatSchedule F.length q R)).map Prod.snd
    rw [hLen]
    exact hZ.trans hZ'.symm

theorem degree_gate_count_decoded_ends_exact {N s : ℕ} (A : Finset Offer) (l r k : ℕ)
    (hk : k ≤ l) (D : ℕ → Bool) (b : Bool) (q : ℕ) (R : Finset ℕ)
    (hq : q < l+(r-k)) (hR : R⊆range (l+(r-k))) (O : List ℕ)
    (I : DegreeGatePlanLabels N s) (V W : DegreeGateWord)
    (h : degreeGateForkMatches A (degreeGateCountRoot I) l r k D b
      (degreeGateRepeatSchedule (l+(r-k)) q R) O (V,W)) :
    degreeGateCountDecodedEnds A l r k D b (degreeGateRepeatSchedule (l+(r-k)) q R) I O =
      (degreeGateWordEnd (degreeGateOrderedState (degreeGateCountRoot I)) V,
       degreeGateWordEnd (degreeGateOrderedState (degreeGateCountRoot I)) W) := by
  unfold degreeGateCountDecodedEnds
  dsimp only
  rw [dite_eq_left (show ∃ pair, degreeGateForkMatches A (degreeGateCountRoot I) l r k D b
    (degreeGateRepeatSchedule (l+(r-k)) q R) O pair from ⟨(V,W),h⟩)]
  let H : ∃ pair, degreeGateForkMatches A (degreeGateCountRoot I) l r k D b
    (degreeGateRepeatSchedule (l+(r-k)) q R) O pair := ⟨(V,W),h⟩
  have hu := degree_gate_fork_match_unique A (degreeGateCountRoot I) l r k hk D b q R hq hR O
    H.choose.1 H.choose.2 V W (by simpa only [Prod.eta] using H.choose_spec) h
  apply Prod.ext
  · exact congrArg (degreeGateWordEnd (degreeGateOrderedState (degreeGateCountRoot I))) hu.1
  · exact congrArg (degreeGateWordEnd (degreeGateOrderedState (degreeGateCountRoot I))) hu.2

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
