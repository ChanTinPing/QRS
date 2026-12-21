module

public import CriticalQueryTrueResidualForestActualEditOriginalHole
public import CriticalQueryTrueResidualForestActualOriginalDensityDegree
public import CriticalQueryTrueResidualForestActualOriginalLoopless
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
open scoped Classical
noncomputable section
variable {V E X : Type*} [Fintype V] [DecidableEq V] [DecidableEq X]

/-- Express the actual edit hole after fixing the entire cyclic exterior in
terms of one physical omission from the original sample. The same source
density statistic can be used for both edit orientations. -/
theorem forest_edit_original_density_geometry
    (a b : E→V) (S T : Finset E) (G : SimpleGraph X) [DecidableRel G.Adj]
    (R frozen : Finset X) (f : V→X)
    (hInj : Function.Injective f) (hRoster : ∀ v,f v∈residualClosedHole G R frozen)
    (K Δ : ℕ) (hRegion : (forestEditRegion a b S T).card≤K) (hs : frozen⊆R)
    (r M E₀ : ℝ) (hr : 1<r) (hN : (R.card:ℝ)=r^2)
    (hM : r/2≤M) (hE : 0≤E₀)
    (hDeg : ∀ x∈R,(R.filter (G.Adj x)).card≤Δ)
    (hStar : ∀ z x y,G.Adj z x → G.Adj z y → ¬G.Adj x y) :
    let Z := frozen∪(univ : Finset V).image f
    let p := M/(R.card:ℝ)
    let p₀ := M/((R.card:ℝ)-1)
    let Q := forestOriginalSliceDensityError G R Z Δ K p E₀ ((R.card:ℝ)/8)
    Q+1/(R.card:ℝ)≤1/2 → ¬forestHoleRowsBad G R Z K p E₀ →
    (R.card:ℝ)/8≤(residualClosedHole G R Z).card →
    let H := forestPhysicalEditHole a b (residualClosedHole G R frozen) G S T f
    let D := forestActualMeanDegree H G
    r^2/8≤(H.card:ℝ) ∧ r/32≤D ∧ |D/(H.card:ℝ)-p₀|≤p₀*(Q+1/(R.card:ℝ)) := by
  dsimp only
  intro hQ hRows hSize
  let Z := frozen∪(univ : Finset V).image f
  let J := (forestEditRegion a b S T).image f
  let H := forestPhysicalEditHole a b (residualClosedHole G R frozen) G S T f
  let D := forestActualMeanDegree H G
  let p := M/(R.card:ℝ)
  let Q := forestOriginalSliceDensityError G R Z Δ K p E₀ ((R.card:ℝ)/8)
  have hr0 : 0<r := zero_lt_one.trans hr
  have hR0 : 0<(R.card:ℝ) := by rw [hN]; positivity
  have hp : 0<p := div_pos ((by positivity : 0<r/2).trans_le hM) hR0
  have hm : 0<M := (by positivity : 0<r/2).trans_le hM
  have hR1 : 1<(R.card:ℝ) := by
    rw [hN]
    nlinarith only [hr,sq_nonneg (r-1)]
  have hZS : Z⊆R := by
    apply union_subset hs
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ((mem_residualClosedHole_iff G R frozen (f i)).mp (hRoster i)).1
  obtain ⟨hJ,hJc,hEdit⟩ := forest_actual_edit_original_whole_sample a b R frozen G S T f hInj hRoster
  change J⊆Z at hJ
  change J.card=(forestEditRegion a b S T).card at hJc
  change H=residualClosedHole G R (Z\J) at hEdit
  have hJK : J.card≤K := hJc ▸ hRegion
  have hH : r^2/8≤(H.card:ℝ) := by
    rw [←hN,hEdit]
    refine hSize.trans ?_
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    obtain ⟨hR,hZ,hA⟩ := (mem_residualClosedHole_iff G R Z x).mp hx
    exact (mem_residualClosedHole_iff G R (Z\J) x).mpr
      ⟨hR,fun hh=>hZ (mem_sdiff.mp hh).1,fun y hy=>hA y (mem_sdiff.mp hy).1⟩
  have hH0 : 0<(H.card:ℝ) := (by positivity : 0<r^2/8).trans_le hH
  have hDens := forest_original_slice_density_guard G R Z hZS Δ K p E₀ ((R.card:ℝ)/8)
    hp hE (by positivity) hDeg hStar hSize hRows J hJ hJK
  rw [←hEdit,forest_holeDensity_meanDegree G H] at hDens
  change |D/(H.card:ℝ)-p|≤p*Q at hDens
  have hQ' : Q≤1/2 := by
    change Q+1/(R.card:ℝ)≤1/2 at hQ
    linarith only [hQ,show 0≤1/(R.card:ℝ) by positivity]
  have hpL : 1/(2*r)≤p := by
    refine (le_of_eq (show 1/(2*r)=(r/2)/(R.card:ℝ) by rw [hN]; field_simp; ring)).trans
      (div_le_div_of_nonneg_right hM hR0.le)
  have hB : p/2≤D/(H.card:ℝ) := by
    have h1 := (abs_le.mp hDens).1
    have h2 := mul_le_mul_of_nonneg_left hQ' hp.le
    linarith only [h1,h2]
  have hD : r/32≤D := by
    have h := (le_div_iff₀ hH0).mp hB
    have h1 : 1/(4*r)≤p/2 :=
      (le_of_eq (show 1/(4*r)=(1/(2*r))/2 by field_simp; ring)).trans
        (div_le_div_of_nonneg_right hpL (show (0:ℝ)≤2 by norm_num))
    refine le_trans ?_ ((mul_le_mul h1 hH (by positivity : 0≤r^2/8)
      (by positivity : 0≤p/2)).trans h)
    exact le_of_eq (by field_simp; ring)
  exact ⟨hH,hD,forest_original_density_nominal_to_loopless R.card M _ Q hR1 hm hDens⟩

#print axioms forest_edit_original_density_geometry
end
end JSP960.CriticalQuery.Predictable

