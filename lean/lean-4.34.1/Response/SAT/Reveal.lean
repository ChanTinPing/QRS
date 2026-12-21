module

public import Response.SAT.PairWt
public import Response.SAT.Improved
public import Response.SAT.Priced
@[expose] public section
open MeasureTheory
noncomputable section
namespace Response.SAT.Reflection
open Shape
variable {ρ : ER.Law} {μ ν : ChannelLaw} {d : ℝ}

theorem gap_order (hr : Regular ρ) (hm : Calibrated ρ μ) (hn : Calibrated ρ ν)
    (h : Four ρ) (hu : Revealing μ) : 0 ≤ gap ν μ ∧ gap ν μ ≤ gap μ ν := by
  have ht := gram (hn.interior hr) (hm.interior hr) hn hm
  constructor
  · refine hasSum_le (f := fun _ : ℕ × ℕ => (0:ℝ)) ?_ hasSum_zero ht
    intro i
    have := paired_moment hn h.pos (i.1+2) i.2
    unfold drift
    positivity
  refine hasSum_le ?_ ht (gram (hm.interior hr) (hn.interior hr) hm hn)
  intro i
  unfold drift
  rw [sub_sq_comm]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (by positivity)
  rw [hu,mean hm,← mean hn]
  exact mixed_anti ν _ (by omega : 1 ≤ i.1+2)

structure Prices (d : ℝ) (μ ν : ChannelLaw) : Prop where
  pair : costPair d μ ν ≤ d*0.9036*∑' i, pairWeight μ ν i
  start : costSingle d μ ν μ ≤ d*0.9036*gap μ ν
  finish : costSingle d μ ν ν ≤ d*1.954*gap μ ν

theorem reveal_bound (hd : 0 ≤ d) (hr : Regular ρ) (hs : SAT.scalar d ρ = ρ)
    (hm : Calibrated ρ μ) (hn : Calibrated ρ ν) (hu : μ = transform d μ)
    (hv : ν = transform d ν) (h : Four ρ) (hf : Revealing μ) (hb : 0.368 ≤ mixed ν 2 0)
    (hp : Prices d μ ν) :
    score d ν - score d μ ≤ -0.00012*d*gap μ ν := by
  obtain ⟨hl,hh⟩ := gap_order hr hm hn h hf
  have hx := mul_nonneg hd hl
  have hy := mul_le_mul_of_nonneg_left hh hd
  have h₁ := hp.pair.trans (mul_le_mul_of_nonneg_left
    (pair_bound hr hm hn h hf hb) (by positivity))
  have h₂ := two_pole_price.improved (q := 0.9036) (by norm_num) hd hr hs hm hn hu hv
    (by linarith only [hp.start,hp.finish,hx,hy])
  unfold penalty at h₂
  linarith only [h₁,h₂,hx,hy]

theorem reveal_face (hd : 0 ≤ d) (hr : Regular ρ) (hs : SAT.scalar d ρ = ρ)
    (hm : Calibrated ρ μ) (hu : μ = transform d μ)
    (h : Four ρ) (hf : Revealing μ) (hz : score d μ ≤ 0)
    (price : ChannelLaw → ℝ)
    (hb : ∀ ν, Calibrated ρ ν → ν = transform d ν → 0.368 ≤ mixed ν 2 0 →
      price ν ≤ 0.74 → Prices d μ ν)
    (ν : ChannelLaw) (hn : Calibrated ρ ν) (hv : ν = transform d ν)
    (hs' : 0.368 ≤ mixed ν 2 0) (hp : price ν ≤ 0.74) : score d ν ≤ 0 := by
  have he := reveal_bound hd hr hs hm hn hu hv h hf hs' (hb ν hn hv hs' hp)
  obtain ⟨hl,hh⟩ := gap_order hr hm hn h hf
  linarith only [he,hz,mul_nonneg hd (hl.trans hh)]
end Response.SAT.Reflection
#print axioms Response.SAT.Reflection.reveal_bound
