module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostRepeatedEnds
public import BookPrivateCavitySameMStaticTrueDegreeGateHostArbitraryForkDecodeCompat
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_fork_generic_match_unique (A : Finset Offer) (e : ℕ×ℕ) (l r k : ℕ)
    (hk : k ≤ l) (D : ℕ → Bool) (b : Bool) (Z : List ℕ)
    (hAll : ∀ i < l+(r-k), i ∈ Z) (O : List ℕ)
    (V W V' W' : DegreeGateWord)
    (h₁ : degreeGateForkMatches A e l r k D b Z O (V,W))
    (h₂ : degreeGateForkMatches A e l r k D b Z O (V',W')) :
    V=V' ∧ W=W' := by
  obtain ⟨hV,hW,hVA,hWA,hS,hD,hBit,hZ⟩ := h₁
  obtain ⟨hV',hW',hVA',hWA',hS',hD',hBit',hZ'⟩ := h₂
  let F := degreeGatePhysicalForkMergedTrace e V W k
  have hLen : F.length=l+(r-k) := by
    simp [F,degreeGatePhysicalForkMergedTrace,degree_gate_oriented_trace_length,hV,hW]
  have hk₁ : k≤V.length := hV ▸ hk
  have hk₂ : k≤V'.length := hV' ▸ hk
  have hZall (i : ℕ) (hi : i < F.length) : i ∈ Z := hAll i (hLen ▸ hi)
  apply degree_gate_arbitrary_fork_decode A e none V W V' W' k hVA hWA hVA' hWA'
    (hV.trans hV'.symm) (hW.trans hW'.symm) hk₁ hk₂ hS hS' Z hZall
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
  · exact hZ.trans hZ'.symm

theorem degree_gate_count_generic_decoded_ends_exact {N s : ℕ} (A : Finset Offer) (l r k : ℕ)
    (hk : k ≤ l) (D : ℕ → Bool) (b : Bool) (Z : List ℕ)
    (hAll : ∀ i < l+(r-k), i ∈ Z) (O : List ℕ)
    (I : DegreeGatePlanLabels N s) (V W : DegreeGateWord)
    (h : degreeGateForkMatches A (degreeGateCountRoot I) l r k D b
      Z O (V,W)) :
    degreeGateCountDecodedEnds A l r k D b Z I O =
      (degreeGateWordEnd (degreeGateOrderedState (degreeGateCountRoot I)) V,
       degreeGateWordEnd (degreeGateOrderedState (degreeGateCountRoot I)) W) := by
  unfold degreeGateCountDecodedEnds
  dsimp only
  rw [dite_eq_left (show ∃ pair, degreeGateForkMatches A (degreeGateCountRoot I) l r k D b
    Z O pair from ⟨(V,W),h⟩)]
  let H : ∃ pair, degreeGateForkMatches A (degreeGateCountRoot I) l r k D b
    Z O pair := ⟨(V,W),h⟩
  have hu := degree_gate_fork_generic_match_unique A (degreeGateCountRoot I) l r k hk D b Z hAll O
    H.choose.1 H.choose.2 V W (by simpa only [Prod.eta] using H.choose_spec) h
  apply Prod.ext
  · exact congrArg (degreeGateWordEnd (degreeGateOrderedState (degreeGateCountRoot I))) hu.1
  · exact congrArg (degreeGateWordEnd (degreeGateOrderedState (degreeGateCountRoot I))) hu.2

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
