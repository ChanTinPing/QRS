module

public import SATDotRayRate
@[expose] public section
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom.Markov.Schur
open Finset Filter Topology
open Response.SAT Response.SATSign.DotMoment 
open Response.SATModel.Boundary (prior rate in_box)
open Response.SATModel (power_budget moment_mem)
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

theorem mass_bound (k : ℕ) : (∑ s ∈ range k, 1 / weight s) ≤ 1 := by
  have he (s : ℕ) : 1 / weight s = 1/((s:ℝ)+1)-1/(((s+1:ℕ):ℝ)+1) := by
    rw [weight,Nat.cast_add,Nat.cast_one,add_assoc,show (1:ℝ)+1=2 by norm_num]
    field_simp
    ring
  simp only [he]
  rw [sum_range_sub' (fun s : ℕ => 1 / ((s:ℝ)+1))]
  norm_num; positivity

theorem coord_bound {ν : ChannelLaw} (hc : Calibrated prior ν) (s t : ℕ) :
    (Flux.response ν s t)^2 ≤ gramOldMoment prior t := by
  have hb := jointDefect_nonneg hc s t
  have ho := calibrated_gram_moment hc (s+2) t
  have hy := (gramOldMoment_nonneg prior _).trans ho
  have hmi : mixed ν (s+2) t ≤ gramOldMoment prior t := by
    have hm : mixed ν 0 t = gramOldMoment prior t := by
      simpa only [mixed,mono,pow_zero,one_mul,gramOldMoment] using
        (hc (fun x => x.val^t) (by fun_prop)).1
    rw [←hm]
    unfold mixed mono
    apply MeasureTheory.integral_mono (compact_int (by fun_prop)) (compact_int (by fun_prop))
    intro x
    simp only [pow_zero,one_mul]
    exact mul_le_of_le_one_left (pow_nonneg x.1.property.1 t)
      (pow_le_one₀ x.2.property.1 x.2.property.2)
  have hm1 : mixed ν (s+2) t ≤ 1 := hmi.trans (moment_mem prior t).2
  have he : jointDefect prior ν s t ≤ mixed ν (s+2) t := by
    rw [jointDefect]
    nlinarith only [sq_nonneg (gramOldMoment prior (s+2+t)),hy,hm1]
  unfold Flux.response
  exact (show (jointDefect prior ν s t)^2 ≤ jointDefect prior ν s t by nlinarith only [hb,he.trans hm1]).trans (he.trans hmi)

theorem bounded (x : Flux.Vec) (hx : ∀ s t, x s t ^ 2 ≤ gramOldMoment prior t) (k : ℕ) :
    Flux.energy k k x ≤ 5 := by
  have hc : ∑ t ∈ range k, gramOldMoment prior t ≤ 5 := power_budget.mpr in_box.2 k
  calc
    _ ≤ ∑ s ∈ range k, 1 / weight s * 5 := by
      apply sum_le_sum
      intro s _
      rw [←sum_div,one_div,inv_mul_eq_div]
      exact div_le_div_of_nonneg_right ((sum_le_sum fun t _ => hx s t).trans hc)
        (by unfold weight;positivity)
    _ ≤ 5 := by rw [←sum_mul];linarith only [mass_bound k]

theorem e_step (x : Flux.Vec) : Monotone (fun k => Flux.energy k k x) := by
  intro a b h
  have he : grid a ⊆ grid b := product_subset_product (range_mono h) (range_mono h)
  have hx := sum_le_sum_of_subset_of_nonneg (f:=fun i : Ix => x i.1 i.2 ^ 2 / weight i.1)
    he (fun _ _ _ => by unfold weight;positivity)
  simp only [grid,sum_product] at hx
  exact hx

theorem terminal (x : Flux.Vec) (hx : ∀ s t, x s t ^ 2 ≤ gramOldMoment prior t) :
    ∃ r : ℝ, 0 ≤ r ∧ (∀ k, Flux.energy k k x ≤ r^2) ∧
      Tendsto (fun k => Flux.energy k k x) atTop (𝓝 (r^2)) := by
  let f := fun k => Flux.energy k k x
  have hb : BddAbove (Set.range f) := ⟨5,by rintro _ ⟨k,rfl⟩;exact bounded x hx k⟩
  have he : 0 ≤ ⨆ k, f k := (Flux.energy_nonneg 0 0 x).trans (le_ciSup hb 0)
  refine ⟨Real.sqrt (⨆ k, f k), Real.sqrt_nonneg _, ?_⟩
  rw [Real.sq_sqrt he]
  exact ⟨fun k => le_ciSup hb k,tendsto_atTop_ciSup (e_step x) hb⟩

theorem bothLimits {ν : ChannelLaw} (hc : Calibrated prior ν) :
    ∃ S T : ℝ, 0 ≤ S ∧ 0 ≤ T ∧ (∀ k, shortE ν k ≤ S^2) ∧ (∀ k, longE ν k ≤ T^2) ∧
      Tendsto (shortE ν) atTop (𝓝 (S^2)) ∧ Tendsto (longE ν) atTop (𝓝 (T^2)) := by
  obtain ⟨s,hs,h₁,h₂⟩ := terminal (Flux.short (Flux.response ν))
    (by intro i j;rw [Flux.short];split <;> first | exact coord_bound hc _ _ | rw [sq,zero_mul];exact gramOldMoment_nonneg prior j)
  obtain ⟨t,ht,h₃,h₄⟩ := terminal (Flux.long (Flux.response ν))
    (by intro i j;rw [Flux.long];split <;> first | exact coord_bound hc _ _ | rw [sq,zero_mul];exact gramOldMoment_nonneg prior j)
  exact ⟨s,t,hs,ht,h₁,h₃,h₂,h₄⟩

#print axioms bothLimits
end Response.SATSign.Middle.NorthFinite.Atom.Markov.Schur

