module

public import Response.SAT.GCert
@[expose] public section
open MeasureTheory
noncomputable section
namespace Response.SAT.Disk.Geo
open ER (Law)
variable {ρ σ P Q : Law} {d t : ℝ} {i j : ℕ}

def weight (i : ℕ) := avg probes 10000 (fun x => (1-pt 100 x)^i)

theorem weight_eval (i : ℕ) :
    weight i = 0.3095*0.08^i + (0.4971*0.32^i + (0.1888*0.65^i + 0.0046)) := by
  norm_num [weight,avg,pt,price,probes]

theorem weight_min (i : ℕ) : 0.0046 ≤ weight i := by
  rw [weight_eval]
  linarith [show (0:ℝ) ≤ 0.08^i by positivity,show (0:ℝ) ≤ 0.32^i by positivity,
    show (0:ℝ) ≤ 0.65^i by positivity]

theorem low_first (hi : i < 12) : low i = weight i := by
  simp only [low,lower,hi,ite_true]
  unfold weight avg
  generalize hl : probes = L
  have hh : ∀ z ∈ L, z.1 ≤ 100 := hl ▸ probes_ok.2
  clear hl
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_div]
    rw [ih (fun x hx => hh _ (by simp [hx]))]
    congr 1
    unfold price pt
    push_cast [Nat.cast_sub (hh a (by simp))]
    rw [show 1-(a.1:ℝ)/100 = (100-a.1)/100 by ring,div_pow]
    field_simp

theorem floor (i : ℕ) : low (min i 12) ≤ weight i := by
  rcases lt_or_ge i 12 with h|h
  · rw [min_eq_left h.le,low_first h]
  rw [min_eq_right h]
  apply le_trans _ (weight_min i)
  norm_num [low,lower]

theorem row_anti {a b : ℝ} (ha : a ∈ Set.Ioc (0:ℝ) 1) (hb : b ∈ Set.Ioc (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hij : i ≤ j) :
    row j t a b ≤ row i t a b := by
  obtain ⟨hl,hu⟩ := ht
  have hw := sub_nonneg.mpr ha.2
  have hv := sub_nonneg.mpr ((mul_le_of_le_one_left hb.1.le hu).trans hb.2)
  have he := ha.1
  have hf := hb.1
  have hp : 0 < a+(1-a)*t*b := by positivity
  unfold row
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_of_le_one (by positivity) _ hij
  rw [div_le_one hp]
  nlinarith [mul_nonneg hl hf.le]

theorem row_int (hr : Live ρ) (ht : t ∈ Set.Icc (0:ℝ) 1) (n : ℕ) : Integrable (fun p : Input => row n t p.1.val p.2.val)
      (independent ρ ρ) := by
    have hl : ∀ᵐ p ∂independent ρ ρ, 0 < p.1.val := Measure.quasiMeasurePreserving_fst.ae hr
    refine ((test_int (i := n) ht hr hr).re).congr ?_
    filter_upwards [hl] with p ha
    change (pole n t p.1.val p.2.val).re = _
    have he : pole n t p.1.val p.2.val =
        (row n t p.1.val p.2.val:ℂ) := by
      unfold pole den row
      split
      · rename_i h
        simp [h,mul_div_cancel_left₀ _ ha.ne',ha.ne']
      push_cast
      rfl
    rw [he,Complex.ofReal_re]

theorem image_anti (hr : Live ρ) (hij : i ≤ j) : image ρ j ≤ image ρ i := by
  apply avg_mono
  intro z hz
  have hl : ∀ᵐ p ∂independent ρ ρ, 0 < p.1.val := Measure.quasiMeasurePreserving_fst.ae hr
  have hu : ∀ᵐ p ∂independent ρ ρ, 0 < p.2.val := Measure.quasiMeasurePreserving_snd.ae hr
  apply integral_mono_ae (row_int hr (pt_mem hz) j) (row_int hr (pt_mem hz) i)
  filter_upwards [hl,hu] with p ha hb
  exact row_anti ⟨ha,p.1.property.2⟩ ⟨hb,p.2.property.2⟩ (pt_mem hz) hij

end Response.SAT.Disk.Geo
