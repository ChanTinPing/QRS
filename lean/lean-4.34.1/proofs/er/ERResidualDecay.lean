module

public import ERResidualFrequency
public import ERReportLateOldBudget
@[expose] public section

/-! Uniform public-frequency replacement along any diverging sequence
of actual late rows. The public macro labels remain in the observation. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool ReportFixed MeasureTheory
open scoped Classical Topology BoundedContinuousFunction

variable {A : Type} [Fintype A]
local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩
open Response.ER.Pins


variable {l k : ℕ} {d : ℝ} {hd : 0 < d} {π : Stars l A k} {rev : A → A}
namespace Trial

theorem blocks_top (z : ℕ → Trial hd π rev) (hz : Tendsto (fun i => (z i).size) atTop atTop) :
    Tendsto (fun i => ((z i).blocks:ℝ)) atTop atTop := by
  suffices h : Tendsto (fun i => (z i).blocks) atTop atTop from tendsto_natCast_atTop_atTop.comp h
  apply tendsto_atTop.2
  intro n
  filter_upwards [(hiddenDepth_top l |>.comp hz).eventually
    (eventually_ge_atTop ((n * B l:ℕ):ℝ))] with i h
  have v : n * B l ≤ hiddenPairs l (z i).size := Nat.cast_le.mp h
  have b := (z i).row.size
  exact Nat.le_of_mul_le_mul_right (v.trans (by omega)) (B_pos l)

def priceError (z : Trial hd π rev) (p₀ : ℝ) :=
  frequencyFee A z.blocks (hiddenPairs l z.size + B l)
    (tolerance z.size) p₀ (lossTail A z.size)

theorem price_decay {p₀ : ℝ} (hp : 0 < p₀) (z : ℕ → Trial hd π rev)
    (hz : Tendsto (fun i => (z i).size) atTop atTop) :
    Tendsto (fun i => (z i).priceError p₀) atTop (𝓝 0) := by
  have nr := (Real.tendsto_sqrt_atTop.comp (blocks_top z hz)).inv_tendsto_atTop
  have hH : Tendsto (fun i => (reserveSlots l (z i).size:ℝ)) atTop atTop := by
    refine tendsto_atTop_mono ?_ ((hiddenDepth_top l).comp hz)
    intro i
    exact Nat.cast_le.mpr (by dsimp only [reserveSlots]; omega)
  have h := (Real.tendsto_sqrt_atTop.comp hH).inv_tendsto_atTop.const_mul (Fintype.card A:ℝ)
  have tol := tolerance_limit.comp hz
  have tail : Tendsto (fun i => lossTail A (z i).size) atTop (𝓝 0) := by
    simpa only [Function.comp_def,pow_zero,one_mul] using (loss_rapid A 0).comp hz
  have u := (tol.add tol).div (tendsto_const_nhds.sub tol) (by simpa using hp.ne' : p₀ - 0 ≠ 0)
  have v := (tail.const_mul 2).div (tendsto_const_nhds.sub tail) (by norm_num : (1:ℝ)-0 ≠ 0)
  simpa only [priceError,frequencyFee,reserveSlots,Pi.div_apply,mul_div_assoc,Real.sqrt_div_self,Function.comp_apply,zero_add,
    mul_zero,zero_div,add_zero,Pi.inv_apply] using (((h.add u).add nr).add v)

#print axioms price_decay
end Trial
end Response.ERLower.Macro
