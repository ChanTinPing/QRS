module

public import CriticalQueryTrueResidualForestActualChordLateScale
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
open scoped Classical
noncomputable section
variable {V E X : Type*} [Fintype V] [DecidableEq E]

/-- Physical hShape premise of the local rate theorem, for each side
of a genuine edit, discharged using the same width and footprint
caps and the explicit fixed-order chord rates. -/
theorem forest_actual_edit_local_shape_from_box
    (a b : E→V) (S T W : Finset E) (hNear : edgeBirthNeighbor S T ∨ edgeBirthNeighbor T S)
    (hNe : ∀ i,a i≠b i) (hW : W=S ∨ W=T)
    (H : Finset X) (d K L m B₁ B₂ : ℕ)
    (p δ D ω R : ℝ)
    (hDeg : ∀ x,(forestGraphicGraph a b W).degree x≤d)
    (hK : (forestEditRegion a b S T).card≤K)
    (hp : 0≤p) (hδ : 0≤δ) (hD : 0<D) (hω : 0≤ω) (hN : 0<(H.card:ℝ)) :
    let w := max 2 d
    let N := (H.card:ℝ)
    let k := (K:ℝ)
    let u := max ((B₁:ℝ)*(2/N)) ((B₂:ℝ)*(5/(3*D)))
    let ε := 2*N*(4352*ω)^L
    let C := 2*(((w+3)^L:ℕ):ℝ)*(5/3)+14+2*(∑ j∈range (m+2),forestChordPolylogCoeff w L j)
    k^2*p≤1/2 → k^2*u≤1 →
    ((8*(m+1):ℕ):ℝ)*ε≤1/4 → ((m+1:ℕ):ℝ)*δ≤1/4 →
    1/D≤R → k/N≤R → k*p*ε≤R → k*p*δ≤R → p≤R → u≤R →
    k*p*(k^2*p)^m≤R → (C*R)*k≤1/2 →
    ∀ (t : ForestShape) (f : ForestPosition t ≃ ForestEditInside a b S T),
      (∀ i j,forestPosAdj t i j ↔ (forestGraphicGraph a b W).Adj (f i).val (f j).val) →
      t.maxWidth≤w ∧ 0<t.mass ∧ (C*R)*(t.mass:ℝ)≤1/2 ∧
      ((Fintype.card (ForestPosition t):ℝ)^2*u≤1) ∧
      ((forestChordPairs t).card:ℝ)*p≤1/2 ∧
      forestLocalChordCost H t w L m p δ D B₁ B₂ ω≤(C*R)*(t.mass:ℝ) := by
  dsimp only
  intro hWin hWu hεm hδm h1 h2 h3 h4 h5 h6 h7 hLast t f hAdjacent
  obtain ⟨hWidth,hMass,hMassCap⟩ := forest_actual_edit_both_shape_geometry a b S T W
    hNear hNe hW d K hDeg hK t f hAdjacent
  exact ⟨hWidth,hMass,forest_actual_chord_cost_all_small_shapes H t (max 2 d) L m B₁ B₂
    K p δ D ω R hMass hMassCap hp hδ hD hω hN hWin hWu hεm hδm h1 h2 h3 h4 h5 h6 h7 hLast⟩

end
end JSP960.CriticalQuery.Predictable

