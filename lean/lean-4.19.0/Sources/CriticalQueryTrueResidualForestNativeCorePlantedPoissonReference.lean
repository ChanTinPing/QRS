module

public import CriticalQueryTrueResidualForestNativeCorePlantedCostAverage
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section

def forestPoissonCountClip (W : ℕ) (x : Option (Fin (W+2))) : Fin (W+3) :=
  ⟨decodeWindow x,by
    cases x with
    | none => simp [decodeWindow]
    | some z => exact z.isLt.trans (Nat.lt_succ_self _)⟩

theorem forest_planted_map_mass_event {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (p : FiniteLaw X) (f : X→Y) (v : Y) :
    (mapLaw p f).mass v=eventProb p (fun x=>f x=v) := by
  unfold eventProb
  change (∑ x,if f x=v then p.mass x else 0)=_
  apply sum_congr rfl
  intro x _
  by_cases h : f x=v <;> simp [h]

theorem forest_planted_exact_poisson_count_reference (W : ℕ) (μ : ℝ) (hμ : 0≤μ) :
    forestPlantedCountReference W μ hμ =
      mapLaw (window μ hμ (W+2)) (forestPoissonCountClip W) := by
  classical
  apply eqLaw_of_mass
  funext z
  let P := fun _ : Option Empty=>window μ hμ (W+2)
  change (mapLaw (piLaw P) (decodeUncoloredCount W)).mass z = _
  rw [forest_planted_map_mass_event,forest_planted_map_mass_event]
  have he : (fun a=>decodeUncoloredCount W a=z)=(fun a=>forestPoissonCountClip W (a none)=z) := by
    funext a
    have hh : decodeUncoloredCount W a=forestPoissonCountClip W (a none) := rfl
    rw [hh]
  rw [he]
  exact forest_packet_coordinate_event P (none : Option Empty) (fun x=>forestPoissonCountClip W x=z)

theorem forest_planted_rate_fraction_motion (q s N N₀ k k₀ loss B : ℝ)
    (hN : 0<N) (hN₀ : 0<N₀) (hk : 0≤k₀)
    (hq : q=k/N) (hs : s=k₀/N₀) (hK : 0≤k₀-k) (hL : k₀-k≤loss)
    (hNN : 0≤N₀-N) (hB : N₀-N≤B) :
    |q-s|≤(loss+s*B)/N := by
  have he : q-s = ((k-k₀)+s*(N₀-N))/N := by
    rw [hq,hs]
    field_simp
    ring
  rw [he,abs_div,abs_of_pos hN]
  apply div_le_div_of_nonneg_right _ hN.le
  refine (abs_add_le _ _).trans ?_
  have h : 0≤s := by rw [hs]; positivity
  have h' : |s*(N₀-N)|=s*(N₀-N) := abs_of_nonneg (mul_nonneg h hNN)
  rw [h',abs_of_nonpos (by linarith only [hK])]
  have p := mul_le_mul_of_nonneg_left hB h
  linarith only [p,hL]

#print axioms forest_planted_exact_poisson_count_reference
#print axioms forest_planted_rate_fraction_motion
end
end JSP960.CriticalQuery.FixedSample

