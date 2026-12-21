module

public import CriticalQueryTrueResidualForestActualHoleSignedTail
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

def forestHoleRowsBad (G : SimpleGraph V) [DecidableRel G.Adj]
   (R S : Finset V) (K : ℕ) (p E : ℝ) : Prop :=
  ∃ J⊆S,J.card≤K ∧ ∃ v∈residualClosedHole G R (S\J),
    E≤|(∑ y∈residualClosedHole G R (S\J),forestAdjMatrix G v y)-
      p*((residualClosedHole G R (S\J)).card:ℝ)|

def forestHoleDensity (G : SimpleGraph V) (H : Finset V) : ℝ :=
  (∑ x∈H,∑ y∈H,forestAdjMatrix G x y)/(H.card:ℝ)^2

theorem forest_hole_density_omissions_event (G : SimpleGraph V) [DecidableRel G.Adj]
    (R S : Finset V) (hSR : S⊆R) (D K : ℕ) (p E h t : ℝ)
    (hp : 0≤p) (hE : 0≤E) (hh : 0<h) (ht : 0<t)
    (hDeg : ∀ x∈R,(R.filter (G.Adj x)).card≤D)
    (hStar : ∀ z x y,G.Adj z x → G.Adj z y → ¬G.Adj x y)
    (hSize : h≤(residualClosedHole G R S).card)
    (hRows : ¬forestHoleRowsBad G R S K p E)
    (hF : |forestPhysicalDensityDrop G R S p|≤t) :
    ∀ J⊆S,J.card≤K →
    |forestHoleDensity G (residualClosedHole G R (S\J))-p|≤
      (t+K*forestPhysicalSwapBudget D p E)/h^2 := by
  intro J hJS hJK
  have hM := (forest_hole_size_omit_lipschitz G R S J hSR D hDeg).1
  have hSize' : h≤((residualClosedHole G R (S\J)).card:ℝ) :=
    hSize.trans (by exact_mod_cast hM)
  have hRow (I : Finset V) (hIJ : I⊆J) : let H := residualClosedHole G R (S\I)
      ∀ x∈H,|(∑ y∈H,forestAdjMatrix G x y)-p*(H.card:ℝ)|≤E := by
    dsimp only
    intro x hx
    apply le_of_lt
    apply lt_of_not_ge
    exact fun h=>hRows ⟨I,hIJ.trans hJS,(card_le_card hIJ).trans hJK,x,hx,h⟩
  have hO := forest_actual_hole_signed_omit_many G R S J hSR p E hp hE D hDeg hStar hRow
  let L := forestPhysicalSwapBudget D p E
  have hL : 0≤L := by unfold L forestPhysicalSwapBudget; positivity
  change |forestPhysicalDensityDrop G R (S\J) p-forestPhysicalDensityDrop G R S p|≤
    (J.card:ℝ)*L at hO
  have hs (x y : ℝ) : |x|≤|x-y|+|y| := by
    simpa only [sub_add_cancel] using (abs_add_le (x-y) y)
  have hBound := (hs _ _).trans (add_le_add hO hF)
  have hJK' : (J.card:ℝ)≤K := by exact_mod_cast hJK
  have hBound' : |forestPhysicalDensityDrop G R (S\J) p|≤t+(K:ℝ)*L :=
    hBound.trans (by linarith only [mul_le_mul_of_nonneg_right hJK' hL])
  exact forest_hole_normalized_density_transfer G _ p h hh hSize' _ (by positivity) hBound'

end
end JSP960.CriticalQuery.FixedSample

