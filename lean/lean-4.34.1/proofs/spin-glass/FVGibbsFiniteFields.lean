module

public import FVGibbsFields
@[expose] public section

/-!
# Relating interval cutoffs to distance-ordered local fields

For each fixed site the individual weighted bond terms tend to zero
almost surely. Thus each of the two bounded shifts in the endpoints of
the truncation costs a vanishing error. The finite terms that remain
are exactly the incident internal edges.
-/

namespace FVGibbs
open MeasureTheory Filter FVExterior BoundaryGap Real
open InfiniteExterior (Ω naturalCut)
open scoped Topology ENNReal
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {β σ : ℝ} {ω : Ω}
variable {L : ℕ} {j : Selection}

private theorem decay (hσ : 1/2 < σ) (hv : 0 < ∫ x, x^2 ∂ν)
    (key : ℕ → Key) :
    ∀ᵐ ω ∂μ ν, Tendsto (fun k : ℕ => ((1+k:ℕ):ℝ)^(-σ) * ω (key k)) atTop (𝓝 0) := by
  let a := fun k : ℕ => ((1+k:ℕ):ℝ)^(-σ)
  let f := fun k : ℕ => fun ω : Ω => ENNReal.ofReal ((a k * ω (key k))^2)
  have he (k : ℕ) : MeasurePreserving (fun ω : Ω => ω (key k)) (μ ν) ν :=
    ⟨measurable_pi_apply _, Measure.infinitePi_map_eval (fun _ : Key => ν) _⟩
  have hm (k : ℕ) : Measurable (f k) := by unfold f; fun_prop
  have hi : Integrable (fun x : ℝ => x^2) ν := by
    by_contra h
    exact hv.ne' (integral_undef h)
  have hu (k : ℕ) : (∫⁻ ω, f k ω ∂μ ν) = ENNReal.ofReal ((a k)^2 * ∫ x, x^2 ∂ν) := by
    simp only [f,mul_pow]
    rw [(he k).lintegral_comp (f := fun x => ENNReal.ofReal (a k ^ 2 * x ^ 2))
      (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
        (ae_of_all _ fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)), integral_const_mul]
  have hs : (∫⁻ ω, ∑' k, f k ω ∂μ ν) ≠ ∞ := by
    rw [lintegral_tsum (fun k => (hm k).aemeasurable)]
    simp only [hu]
    exact ((ChainExterior.side_sum hσ (by norm_num : 0 < 1)).mul_right _).tsum_ofReal_ne_top
  filter_upwards [ae_lt_top (by fun_prop) hs] with ω hω
  have h := (ENNReal.summable_toReal hω.ne).tendsto_atTop_zero.sqrt
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  simpa only [Function.comp_def,f,a,ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_zero] using h

private def lo (β σ : ℝ) (ω : Ω) (i : ℤ) (s : Config) (k : ℕ) :=
  coeff β σ ω i (i-(k+1:ℕ)) * spin s (i-(k+1:ℕ))

private def hi (β σ : ℝ) (ω : Ω) (i : ℤ) (s : Config) (k : ℕ) :=
  coeff β σ ω i (i+(k+1:ℕ)) * spin s (i+(k+1:ℕ))

private theorem left_coeff (β σ : ℝ) (ω : Ω) (i : ℤ) (k : ℕ) :
    coeff β σ ω i (i-(k+1:ℕ)) = β * ((1+k:ℕ):ℝ)^(-σ) * ω (i-(k+1:ℕ),i) := by
  rw [coeff, min_eq_right (by omega),max_eq_left (by omega),
    show (i-(i-(k+1:ℕ))).natAbs = 1+k by omega]

private theorem right_coeff (β σ : ℝ) (ω : Ω) (i : ℤ) (k : ℕ) :
    coeff β σ ω i (i+(k+1:ℕ)) = β * ((1+k:ℕ):ℝ)^(-σ) * ω (i,i+(k+1:ℕ)) := by
  rw [coeff, min_eq_left (by omega),max_eq_right (by omega),
    show (i-(i+(k+1:ℕ))).natAbs = 1+k by omega]

private theorem spin_abs (s : Config) (i : ℤ) : |spin s i| = 1 := by
  unfold spin
  split <;> norm_num

private theorem decay_sides (hσ : 1/2 < σ) (hv : 0 < ∫ x, x^2 ∂ν) (β : ℝ) :
    ∀ᵐ ω ∂μ ν, ∀ (i : ℤ) (s : Config),
      Tendsto (lo β σ ω i s) atTop (𝓝 0) ∧ Tendsto (hi β σ ω i s) atTop (𝓝 0) := by
  refine ae_all_iff.mpr fun i => ?_
  filter_upwards [decay hσ hv (fun k => (i-(k+1:ℕ),i)),
    decay hσ hv (fun k => (i,i+(k+1:ℕ)))] with ω h₁ h₂
  intro s
  constructor
  · apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    simpa only [lo,Function.comp_def,left_coeff,mul_assoc,abs_mul,spin_abs,
      mul_one,mul_zero,abs_zero] using (h₁.const_mul β).abs
  · apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    simpa only [hi,Function.comp_def,right_coeff,mul_assoc,abs_mul,spin_abs,
      mul_one,mul_zero,abs_zero] using (h₂.const_mul β).abs

private theorem offset {f : ℕ → ℝ} (h : Tendsto f atTop (𝓝 0)) (d : ℕ) :
    Tendsto (fun n => (∑ k ∈ Finset.range n, f k) -
      ∑ k ∈ Finset.range n, f (d+k)) atTop (𝓝 (∑ k ∈ Finset.range d, f k)) := by
  have hs : Tendsto (fun n => ∑ k ∈ Finset.range d, f (n+k)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (a := fun _ => (0:ℝ)) (f := fun k n => f (n+k)) (Finset.range d)
        (fun k _ => h.comp (tendsto_add_atTop_nat k))
  have ht := (tendsto_const_nhds (x := ∑ k ∈ Finset.range d, f k)).sub hs
  rw [sub_zero] at ht
  apply ht.congr
  intro n
  have he := Finset.sum_range_add f d n
  rw [Nat.add_comm d n, Finset.sum_range_add] at he
  linarith

def incident (β σ : ℝ) (ω : Ω) (z : ℤ) (i : Fin L) (x : SpinChain.Spin L) :=
  (∑ a : Fin L with a < i,
    coeff β σ ω (z + a.val) (z + i.val) * SpinChain.sign x a) +
   ∑ b : Fin L with i < b,
    coeff β σ ω (z + i.val) (z + b.val) * SpinChain.sign x b

theorem spin_inside {z : ℤ} (x : SpinChain.Spin L) (i : Fin L) :
    spin (extend z x) (z + i.val) = SpinChain.sign x i := by
  rw [spin_extend, SpinReweight.bit, ite_eq_left (by omega), add_sub_cancel_left,
    Int.toNat_natCast]

private theorem internal (β σ : ℝ) (ω : Ω) (z : ℤ) (i : Fin L) (x : SpinChain.Spin L) :
    (∑ k ∈ Finset.range i.val, lo β σ ω (z + i.val) (extend z x) k) +
    (∑ k ∈ Finset.range (L-i.val-1), hi β σ ω (z + i.val) (extend z x) k) =
      incident β σ ω z i x := by
  unfold incident
  congr 1
  · refine Finset.sum_bij (fun k _ => (⟨i.val-1-k,by omega⟩ : Fin L)) ?_ ?_ ?_ ?_
    · intro k hk
      have := Finset.mem_range.mp hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      omega
    · intro a ha b hb he
      have := Finset.mem_range.mp ha
      have := Finset.mem_range.mp hb
      simp only [Fin.mk.injEq] at he
      omega
    · intro a ha
      have := (Finset.mem_filter.mp ha).2
      exact ⟨i.val-1-a.val,Finset.mem_range.mpr (by omega),Fin.ext (by dsimp; omega)⟩
    · intro k hk
      have := Finset.mem_range.mp hk
      let a : Fin L := ⟨i.val-1-k,by omega⟩
      have ha : z + i.val - (k+1:ℕ) = z + a.val := by dsimp [a]; omega
      rw [lo,ha,spin_inside]
      have he (u v : ℤ) : coeff β σ ω u v = coeff β σ ω v u := by
        rw [coeff,coeff,min_comm,max_comm,show (u-v).natAbs = (v-u).natAbs by omega]
      rw [he]
  · refine Finset.sum_bij
      (fun k hk => (⟨i.val+1+k,by have := Finset.mem_range.mp hk; omega⟩ : Fin L)) ?_ ?_ ?_ ?_
    · intro k _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      omega
    · intro a _ b _ he
      simp only [Fin.mk.injEq] at he
      omega
    · intro b hb
      have := (Finset.mem_filter.mp hb).2
      exact ⟨b.val-i.val-1,Finset.mem_range.mpr (by omega),Fin.ext (by dsimp; omega)⟩
    · intro k hk
      have := Finset.mem_range.mp hk
      let b : Fin L := ⟨i.val+1+k,by omega⟩
      have hb : z + i.val + (k+1:ℕ) = z + b.val := by dsimp [b]; omega
      rw [hi,hb,spin_inside]

private theorem external (β σ : ℝ) (ω : Ω) (z : ℤ) (i : Fin L) (x : SpinChain.Spin L)
    (m : ℕ) :
    (∑ k ∈ Finset.range m, lo β σ ω (z + i.val) (extend z x) (i.val+k)) +
    (∑ k ∈ Finset.range m, hi β σ ω (z + i.val) (extend z x) (L-i.val-1+k)) =
      β * naturalCut z σ i m ω := by
  rw [← Finset.sum_add_distrib,naturalCut,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hl : z + i.val - (i.val+k+1:ℕ) = z-1-k := by omega
  have hr : z + i.val + (L-i.val-1+k+1:ℕ) = z+L+k := by omega
  have h₁ : spin (extend z x) (z-1-k) = 1 := by
    rw [spin_extend,SpinReweight.bit,ite_eq_right (by omega)]
  have h₂ : spin (extend z x) (z+L+k) = 1 := by
    rw [spin_extend,SpinReweight.bit,ite_eq_left (by omega),SpinChain.sign,
      dite_eq_right (by omega)]
  rw [lo,hi,left_coeff,right_coeff,hl,hr,h₁,h₂,
    show 1+(i.val+k) = i.val+1+k by omega,
    show 1+(L-i.val-1+k) = L-i.val+k by omega]
  ring

/-- One common event identifies the full field on every plus-extended
finite configuration, including its dependence on the internal spins. -/
theorem finite_fields (hσ : 1/2 < σ) (hm : (∫ x, x ∂ν) = 0) (hv : 0 < ∫ x, x^2 ∂ν)
    (β : ℝ) :
    ∀ᵐ ω ∂μ ν, ∀ (L : ℕ) (z : ℤ) (i : Fin L) (x : SpinChain.Spin L),
      Tendsto (fun m => trunc β σ ω (z + i.val) m (extend z x)) atTop
        (𝓝 (incident β σ ω z i x + β * (project L z σ ω).2 i)) := by
  filter_upwards [all_exteriors_ae hσ hm hv, decay_sides hσ hv β] with ω hω hd
  intro L z i x
  obtain ⟨h₁,h₂⟩ := hd (z+i.val) (extend z x)
  have ht := ((offset h₁ i.val).add (offset h₂ (L-i.val-1))).add ((hω L z i).const_mul β)
  rw [internal] at ht
  apply ht.congr
  intro m
  rw [← external β σ ω z i x m, trunc, Finset.sum_add_distrib]
  unfold lo hi
  ring

end
end FVGibbs
