module

public import CriticalQueryTrueResidualForestActualNativeSupPower
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Filter Finset SimpleGraph Predictable FIFO JSP960.BookJointSurvival.Timeline JSP960.TerminalDegreeAdaptive
open scoped Topology Classical
noncomputable section

/-- Uniform polynomial mixing in *any* compressed physical hole obeying
the actual original-source sup corridor and degree floor, no assertion
of independence between the choice of hole and the terminal graph. -/
theorem native_original_hole_mode_from_source_pow (β : ℝ) (hβ : 0<β) (hβ' : β≤1/100) :
    ∃ α > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ z : OriginalRank n,
      let G := terminalSampleHost n z
      let r := √(n:ℝ)
      nativeFIFOSpectralBad n z=false →
      ∀ H : Finset (Fin n), r/32≤forestActualMeanDegree H G → 0<(H.card:ℝ) →
      (∀ x∈H,|((H.filter (G.Adj x)).card:ℝ)/forestActualMeanDegree H G-1|≤
          64*(2*r^(53/100:ℝ)+9*r^(1-β))/r) →
      let A := forestAdjMatrix G
      let P := forestHostTransition H A
      let π := forestHostStationary H A
      (∀ x∈H,|forestHostDegree H A x/forestActualMeanDegree H G-1|≤r^(-α)) ∧
      r^(-α)≤1/32 ∧
      (∀ g : Fin n→ℝ,forestL2 H π (forestKernelApply H (fun x y=>P x y-π y) g)≤r^(-α)*forestL2 H π g) := by
  let α := min (β/4) (nativeFIFOSpectralEta/12)
  have hα : 0<α := lt_min (by positivity) (by linarith [nativeFIFOSpectralEta_pos])
  have hαβ : α≤β/4 := min_le_left _ _
  have hαη : α≤nativeFIFOSpectralEta/12 := min_le_right _ _
  have Hab (c a b : ℝ) (h : a<b) :
      ∀ᶠ n : ℕ in atTop,c*(√(n:ℝ))^a≤(√(n:ℝ))^b := by
    simp only [native_sqrt_power_to_population]
    exact eventual_const_rpow_absorption (c:=c) (show a/2<b/2 by linarith only [h])
  have hS := Hab 704 (-β) (-2*α) (by linarith only [hαβ,hβ])
  have h32 := Hab 32 (-α) 0 (by linarith only [hα])
  have hQ := Hab (12*4096*13+30) (-4*α) (-2*α) (by linarith only [hα])
  refine ⟨α,hα,?_⟩
  filter_upwards [hS,h32,hQ,eventually_ge_atTop (1:ℕ)] with n hS h32 hQ hn
  intro z
  dsimp only
  intro hz H hD hH hRows
  let G := terminalSampleHost n z
  let r := √(n:ℝ)
  let D := forestActualMeanDegree H G
  let A := forestAdjMatrix G
  let P := forestHostTransition H A
  let π := forestHostStationary H A
  let L := Real.sqrt (nativeFIFOSpectralScale n)
  let σ := r^(-2*α)
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hr : 1≤r := by unfold r; simpa using Real.sqrt_le_sqrt hn1
  have hr0 : 0<r := zero_lt_one.trans_le hr
  have hD0 : 0<D := (by positivity : 0<r/32).trans_le hD
  have r2 : r^2=n := Real.sq_sqrt (Nat.cast_nonneg _)
  have hσ0 : 0≤σ := by unfold σ; positivity
  have hs : σ≤r^(-α) := by
    unfold σ
    exact Real.rpow_le_rpow_of_exponent_le hr (by linarith only [hα])
  have hs32 : r^(-α)≤1/32 := by
    rw [Real.rpow_zero] at h32
    have hx : 32*r^(-α)≤1 := h32
    linarith only [hx]
  have hRow (x : Fin n) (hx : x∈H) : |((H.filter (G.Adj x)).card:ℝ)/D-1|≤σ := by
    refine (hRows x hx).trans ?_
    have he : 64*(2*r^(53/100:ℝ)+9*r^(1-β))/r=128*r^(-47/100:ℝ)+576*r^(-β) := by
      rw [show 64*(2*r^(53/100:ℝ)+9*r^(1-β))/r=
        128*(r^(53/100:ℝ)/r)+576*(r^(1-β)/r) by ring]
      rw [show r^(53/100:ℝ)/r=r^(-47/100:ℝ) by rw [show (-47/100:ℝ)=(53/100)-1 by norm_num,Real.rpow_sub hr0,Real.rpow_one]]
      rw [show r^(1-β)/r=r^(-β) by
        conv_rhs => rw [show -β=(1-β)-1 by ring,Real.rpow_sub hr0,Real.rpow_one]]
    rw [he]
    have hs' := Real.rpow_le_rpow_of_exponent_le hr (show (-47/100:ℝ)≤ -β by linarith only [hβ'])
    exact ((add_le_add_right (mul_le_mul_of_nonneg_left hs' (by norm_num))
      (576*r^(-β))).trans_eq (by ring)).trans hS
  have hO := native_fifo_spectral_gate_extract z hz
  unfold forestSpectralOpOK at hO
  have hL2 : L^2=nativeFIFOSpectralScale n := Real.sq_sqrt (by unfold nativeFIFOSpectralScale; positivity)
  have hA2 : L^2≤13*r^2*r^(-2*nativeFIFOSpectralEta/3) := by
    rw [hL2,nativeFIFOSpectralScale,nativeDegreeScale,Real.sq_sqrt (by positivity),r2,
      ←Real.rpow_mul (Nat.cast_nonneg n),native_sqrt_power_to_population]
    have h : -nativeFIFOSpectralEta*(1/3) = (-2*nativeFIFOSpectralEta/3)/2 := by ring
    rw [h]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hn1]) (by positivity)
  have hD2 := pow_le_pow_left₀ (show 0≤r/32 by positivity) hD 2
  have hD2' : r^2/1024≤D^2 := (le_of_eq (show r^2/1024=(r/32)^2 by ring)).trans hD2
  have hS2 : (2*L/D)^2≤4096*13*r^(-2*nativeFIFOSpectralEta/3) := by
    rw [div_pow,mul_pow]
    refine ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA2 (by norm_num))
      (sq_nonneg _)).trans (div_le_div_of_nonneg_left (by positivity)
        (by positivity : 0<r^2/1024) hD2')).trans_eq ?_
    field_simp; ring
  have hScale : 12*(2*L/D)^2+30*σ^2≤(r^(-α))^2 := by
    have he := Real.rpow_le_rpow_of_exponent_le hr
      (show -2*nativeFIFOSpectralEta/3≤ -4*α by linarith only [hαη,nativeFIFOSpectralEta_pos])
    have ht : σ^2=r^(-4*α) := by unfold σ; rw [←Real.rpow_mul_natCast hr0.le]; congr 1; simp; ring
    rw [ht,←Real.rpow_mul_natCast hr0.le,show -α*(2:ℕ)= -2*α by push_cast; ring]
    have hh := mul_le_mul_of_nonneg_left (hS2.trans (mul_le_mul_of_nonneg_left he (by norm_num)))
      (show (0:ℝ)≤12 by norm_num)
    exact ((add_le_add_right hh (30*r^(-4*α))).trans_eq (by ring)).trans hQ
  have hDef := forest_original_hole_spectral H univ G (subset_univ _) _ L σ hH hD0
    ((hs.trans hs32).trans (by norm_num)) hRow (by
      intro f
      rw [hL2]
      exact hO f)
  refine ⟨fun x hx=>?_,hs32,?_⟩
  · change |forestHostDegree H A x/D-1|≤r^(-α)
    unfold forestHostDegree A
    rw [forest_adj_degree_card H G]
    exact (hRow x hx).trans hs
  · intro g
    have hπ (x : Fin n) (_hx : x∈H) : 0≤π x := by
      have h := forest_adj_degree_card H G x
      unfold π forestHostStationary forestHostDegree A
      exact div_nonneg (by rw [h]; positivity)
        (sum_nonneg (fun y _=>by rw [forest_adj_degree_card H G]; positivity))
    have hE : 0≤forestExpect H π (fun x=>(g x)^2) :=
      sum_nonneg (fun x hx=>mul_nonneg (hπ x hx) (sq_nonneg _))
    have h := Real.sqrt_le_sqrt ((hDef g).trans (mul_le_mul_of_nonneg_right hScale hE))
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity : 0≤r^(-α))] at h
    exact h

#print axioms native_original_hole_mode_from_source_pow
end
end JSP960.CriticalQuery.FixedSample
