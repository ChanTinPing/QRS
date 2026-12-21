module

public import Response.SAT.Interpolate
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
@[expose] public section
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Response.SAT.Reflection
variable {ι : Type} {H : ℝ → ι → ι → ℝ} {p : ℕ → Modes ι}

def budget (H : ℝ → ι → ι → ℝ) (a b : ι) :=
  H 0 a a+H 1 a a+(H 0 b b+H 1 b b)

theorem Fits.cap {P : Modes ι} {n : ℕ} (h : Fits H n P) (a b : ι) :
    P.size a+P.size b ≤ budget H a b :=
  add_le_add (add_le_add (h.left a) (h.right a)) (add_le_add (h.left b) (h.right b))

theorem approx (hp : ∀ n, Fits H (n+1) (p n)) (a b : ι)
    (hc : ContinuousOn (fun t => H t a b) unit) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n => (p n).value t a b) atTop (𝓝 (H t a b)) := by
  let N := fun n : ℕ => ((n+1 : ℕ):ℝ)
  let u := fun n => (⌊t*N n⌋₊:ℝ)/N n
  let δ := min (t/2) (1-t)
  have hd : 0 < δ := lt_min (half_pos ht.1) (sub_pos.mpr ht.2)
  have hdt : δ < t := (min_le_left _ _).trans_lt (half_lt_self ht.1)
  have hn : Tendsto N atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hu : Tendsto u atTop (𝓝 t) := (tendsto_nat_floor_mul_div_atTop ht.1.le).comp hn
  have he := (hc.continuousAt (Icc_mem_nhds ht.1 ht.2)).tendsto.comp hu
  have hh : Tendsto (fun n => (t-u n)/δ*budget H a b) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := t)).sub hu).div_const δ).mul_const (budget H a b)
  have hb : ∀ᶠ n in atTop, |H (u n) a b - (p n).value t a b| ≤ (t-u n)/δ*budget H a b := by
    filter_upwards [hu.eventually (lt_mem_nhds hdt),
      hn.eventually (eventually_ge_atTop (1/t))] with n h hn
    have hz : 0 < N n := by unfold N; positivity
    have hl : 0 < ⌊t*N n⌋₊ := Nat.floor_pos.mpr (by
      rw [mul_comm]; exact (div_le_iff₀ ht.1).mp hn)
    have hr : ⌊t*N n⌋₊ < n+1 := (Nat.floor_lt (mul_nonneg ht.1.le hz.le)).mpr
      (mul_lt_of_lt_one_left hz ht.2)
    have hle : u n ≤ t := (div_le_iff₀ hz).mpr (Nat.floor_le (mul_nonneg ht.1.le hz.le))
    rw [show H (u n) a b = (p n).value (u n) a b from ((hp n).inner _ hl hr a b).symm]
    exact ((p n).slope a b hle h.le (by linarith [show δ ≤ 1-t from min_le_right _ _]) hd).trans
      (mul_le_mul_of_nonneg_left ((hp n).cap a b) (div_nonneg (sub_nonneg.mpr hle) hd.le))
  have hl := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall (fun n => abs_nonneg (H (u n) a b - (p n).value t a b))) hb
  have hz : Tendsto (fun n => H (u n) a b - (p n).value t a b) atTop (𝓝 0) := by
    exact (tendsto_zero_iff_abs_tendsto_zero _).mpr hl
  have hy : Tendsto (fun n => H (u n) a b) atTop (𝓝 (H t a b)) := he
  simpa only [sub_sub_cancel,sub_zero] using hy.sub hz
end Response.SAT.Reflection
