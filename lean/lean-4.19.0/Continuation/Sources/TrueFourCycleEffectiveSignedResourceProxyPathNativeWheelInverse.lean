module

public import TrueFourCycleEffectiveSignedResourceProxyPathNativeWheelRoster
public import TrueFourCycleNativeOwnedCoreRoster
public import BookSingleSurvivalAllPairPool
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookSingleSurvival.AllPairPool
open Finset
open scoped Classical
noncomputable section

/-- Reverse the occupied chart for a retained induced path: each ordered
rim gives a distinct valid native named offer from its actual three
labels. The membership proof uses the genuine finite native roster,
not a path that was merely found in an enlarged matrix sum.
Repeat and extra-edge failures are the separately paid exclusions. -/
theorem effective_proxy_native_cone_of_induced_path
    {N q L v : ℕ} {g : Graph} {T : Offer} {first : Edge}
    (xs : Fin (L+1)↪ℕ)
    (hL : 3≤L) (hDepth : L≤2*q)
    (hV : v<N) (hLabels : ∀ i,xs i<N)
    (hNe : ∀ i,v≠xs i)
    (hSeed : faceVerts T={v,xs 0,xs (Fin.last L)})
    (hFirst : first=coneSpoke v xs 0)
    (hInduced : within (conePathVertices v xs) g.toFinset=conePathCore v xs) :
    (OwnedMarkedCore.cone v L xs).valid T g first ∧
      OwnedMarkedCore.cone v L xs∈nativeOwnedCoreRoster N q := by
  have hEnd : xs (Fin.last L)≠xs 0 := by
    intro H
    have H' := congrArg Fin.val (xs.injective H)
    change L=0 at H'
    omega
  have hEdges : faceEdges T=conePathSeed v xs := by
    rw [face_edges_three T v (xs 0) (xs (Fin.last L)) (hNe 0)
      (hNe (Fin.last L)).symm hEnd hSeed]
    unfold conePathSeed conePathClosure
    ext e
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  have hFace (j : Fin L) : ∃ τ : Offer,faceVerts τ={v,xs j.castSucc,xs j.succ} := by
    have hR : xs j.succ≠xs j.castSucc := by
      intro H
      have E := congrArg Fin.val (xs.injective H)
      change j.val + 1 = j.val at E
      omega
    exact offer_exists_on_three v (xs j.castSucc) (xs j.succ)
      (hNe j.castSucc) (hNe j.succ).symm hR
  choose τ hτ using hFace
  exact ⟨⟨hL,hNe,hSeed,hEdges,hInduced,hFirst,⟨τ,hτ⟩⟩,
    native_owned_roster_mem_cone xs hDepth hV hLabels⟩

#print axioms effective_proxy_native_cone_of_induced_path
end
end JSP960.TrueFourCycle
