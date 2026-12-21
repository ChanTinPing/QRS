module

public import Response.SAT.Four
public import Response.SAT.Prior
@[expose] public section
open MeasureTheory
noncomputable section
namespace Response.SAT.Shape
open Observation
variable {ρ : ER.Law} {μ ν : ChannelLaw}

def Revealing (μ : ChannelLaw) := ∀ n t, mixed μ (n+2) t = mixed μ 1 t

def pairWeight (μ ν : ChannelLaw) (i : ℕ × ℕ) :=
  let c := mixed μ (i.1+2) i.2
  let m := mixed ν (i.1+2) i.2
  coeff i.1 * (c^2-m^2)^2/c

theorem pair_major (hm : Calibrated ρ μ) (hn : Calibrated ρ ν) (h : Four ρ)
    (hu : Revealing μ) (i : ℕ × ℕ) :
    pairWeight μ ν i ≤ 4 * drift μ ν i := by
  let c := mixed μ (i.1+2) i.2
  let m := mixed ν (i.1+2) i.2
  have hc : 0 < c := paired_moment hm h.pos _ _
  have hx : 0 < m := paired_moment hn h.pos _ _
  have hl : m ≤ c := by
    unfold c m
    rw [hu,mean hm,← mean hn]
    exact mixed_anti ν _ (by omega : 1 ≤ i.1+2)
  have he : pairWeight μ ν i = (c+m)^2/c^2 * drift μ ν i := by
    unfold pairWeight drift coeff
    dsimp only [c,m] at *
    field_simp
    ring
  rw [he]
  refine mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr ?_) ?_
  · nlinarith
  unfold drift
  have := paired_moment hm h.pos (i.1+2) i.2
  positivity

theorem pair_summable (hr : Regular ρ) (hm : Calibrated ρ μ) (hn : Calibrated ρ ν)
    (h : Four ρ) (hu : Revealing μ) : Summable (pairWeight μ ν) := by
  refine Summable.of_nonneg_of_le ?_ (pair_major hm hn h hu)
    ((gram (hm.interior hr) (hn.interior hr) hm hn).summable.mul_left 4)
  intro i
  have := paired_moment hm h.pos (i.1+2) i.2
  unfold pairWeight coeff
  positivity

theorem pair_bound (hr : Regular ρ) (hm : Calibrated ρ μ) (hn : Calibrated ρ ν)
    (h : Four ρ) (hu : Revealing μ) (hb : 0.368 ≤ mixed ν 2 0) :
    ∑' i, pairWeight μ ν i ≤ 0.83*gap μ ν + 3.17*gap ν μ := by
  let f (i : ℕ × ℕ) := 0.83*drift μ ν i + 3.17*drift ν μ i - pairWeight μ ν i
  have ht : HasSum f (0.83*gap μ ν + 3.17*gap ν μ - ∑' i, pairWeight μ ν i) :=
    (((gram (hm.interior hr) (hn.interior hr) hm hn).mul_left 0.83).add
      ((gram (hn.interior hr) (hm.interior hr) hn hm).mul_left 3.17)).sub
        (pair_summable hr hm hn h hu).hasSum
  rw [← sub_nonneg,← ht.tsum_eq,← (Equiv.prodComm ℕ ℕ).tsum_eq f]
  change 0 ≤ ∑' i, f (Prod.swap i)
  rw [ht.summable.prod_symm.tsum_prod]
  apply tsum_nonneg
  intro t
  change 0 ≤ ∑' n, f (n,t)
  have hc := paired_moment hn h.pos 1 t
  suffices hh : 0 ≤ (∑' n, f (n,t)) / (mixed ν 1 t)^3 by
    simpa using (le_div_iff₀ (pow_pos hc 3)).mp hh
  apply calibrated h hn hb t
  apply (((ht.summable.prod_symm.prod_factor t).hasSum).div_const ((mixed ν 1 t)^3)).congr_fun
  intro n
  change _ = f (n,t) / (mixed ν 1 t)^3
  unfold f drift pairWeight deficit gain coeff
  dsimp only
  rw [hu,mean hm,← mean hn]
  field_simp
  ring
end Response.SAT.Shape
