module

-- Source-only: common private forecast centered field on literal occupied labels.
public import TrueFourCycleAdjacentOpenOccupiedPower
public import TrueFourCycleAdjacentNativeGramFromField
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

theorem adjacent_open_native_private_entry_envelope {n : ℕ}
    (g : Graph) (m : CutEdge g→ℝ) {c β : ℝ} (hc : 0≤c) (hβ : 0≤β)
    (hm : ∀ e,|m e|≤β) (x y : Fin n) :
    |signedCenter (adjacentNativePrivateAdjacency n g m) c x y|≤
      c+(if edge x.val y.val∈g then β else 0) := by
  have hR : 0≤c+(if edge x.val y.val∈g then β else 0) := add_nonneg hc (ite_nonneg hβ le_rfl)
  by_cases hxy : x=y
  · have h0 : signedCenter (adjacentNativePrivateAdjacency n g m) c x y=0 := by
      subst y
      simp [signedCenter,adjacentNativePrivateAdjacency]
    rw [h0,abs_zero]
    exact hR
  · by_cases hG : edge x.val y.val∈g
    · have hF : canonicalEdge x.val y.val∈g.toFinset := List.mem_toFinset.mpr hG
      have hLive : x≠y ∧ canonicalEdge x.val y.val∈g.toFinset := ⟨hxy,hF⟩
      rw [ite_eq_left hG]
      simp only [signedCenter,hxy,ite_false,sub_zero,adjacentNativePrivateAdjacency,dite_eq_left hLive]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg hc,add_comm c]
      exact add_le_add_left (hm ⟨_,hF⟩) _
    · have hF : canonicalEdge x.val y.val∉g.toFinset := fun h=>hG (List.mem_toFinset.mp h)
      simp [signedCenter,adjacentNativePrivateAdjacency,hF,hxy,hG,abs_of_nonneg hc]

/-- Exact dummy-free occupied correction at the physical prefix,
using the very same private field that enters the signed Gram. -/
theorem adjacent_open_native_private_mask_same_field {n : ℕ}
    (g : Graph) (w : AdjacentWedgeKey n) (m : CutEdge g→ℝ)
    (hG : Canonical g) (hnd : g.Nodup) (hBounds : ∀ e∈g,e.2<n)
    {D p c : ℝ} (hn : 0<(n:ℝ)) (hD : 0<D) (hp : 0≤p) (hE : D=(n:ℝ)*p^2)
    (hc : 0≤c ∧ c≤1/Real.sqrt (n:ℝ)) (hm : ∀ e,|m e|≤2/Real.sqrt D)
    (hDeg : (degree g w.v.val:ℝ)≤2*(n:ℝ)*p)
    (hPair : ∀ x : Fin n,x≠w.v → signedSquare (prefixAdjacency g) w.v x≤2*D)
    (hTriple : ∀ r : Fin 3↪Fin n,(tripleNeighbourFinset g r).card≤20) :
    let B := signedCenter (adjacentNativePrivateAdjacency n g m) c
    (∑ z,if edge w.v.val z.val∈g then |B w.c z*B z w.a| else 0) ≤ 10*p+80/D := by
  intro B
  have hβ : 0≤2/Real.sqrt D := by positivity
  have h := adjacent_open_private_occupied_profile_counts g w B hG hnd hBounds hβ hc.1
    (adjacent_open_native_private_entry_envelope g m hc.1 hβ hm) hDeg hPair 20 hTriple
  exact h.trans (adjacent_open_private_occupied_numeric hn hD hp hE hc ⟨hβ,le_rfl⟩ le_rfl le_rfl)

#print axioms adjacent_open_native_private_mask_same_field
end
end JSP960.TrueFourCycle
