module

public import Response.SAT.Square
public import Response.SAT.Density
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT
open ER (UnitInterval Law)
open Observation

def fee (A B : ChannelLaw) := ∫ p, logCost (like p) ∂coupled A B
def seriesFee (A B : ChannelLaw) := ∫ p, bill p ∂coupled A B
def charge (p : Input) := (1-log (applyVal alive p)) / applyVal alive p
def baseline (ρ σ : Law) :=
  (∫ p, applyVal alive p * charge p ∂independent ρ σ) -
  ∫ p, (applyVal alive p)⁻¹ ∂independent ρ σ

variable {ρ σ : Law} {A B : ChannelLaw}

theorem charge_eq (p : Arms) (hp : 0 < p.1.1.val) :
    logCost (like p) - bill p + (denom p)⁻¹ =
      applyVal alive (after p) * charge (before p) := by
  have hh : lost (before p) < 1 :=
    (lost_limits _).2.1.trans_lt (sub_lt_self _ hp)
  have hx := change_eq (z := lost (after p)) hh
  unfold change raw offset linearPart at hx
  rw [closed,closed] at hx
  unfold like bill denom charge
  rw [hx,← closed (after p)]
  simp only [div_eq_mul_inv]
  ring

theorem fee_offset (ha : Calibrated ρ A) (hb : Calibrated σ B) (hra : safe ρ) (hrb : safe σ) :
    fee A B - seriesFee A B = baseline ρ σ := by
  have a := ha.safe hra
  have b := hb.safe hrb
  obtain ⟨hf,hg,hi⟩ := fees_integrable a b
  have hg' : Measurable charge := by unfold charge applyVal alive W; fun_prop
  have he := projection ha hb alive_cont alive_affine hg'
  let k := fun _ _ : UnitInterval => fullValue
  have hk : Continuous (Function.uncurry k) := continuous_const
  have hf' : AffinePair k :=
    ⟨fun _ => ⟨1,0,fun _ => by simp [k,fullValue]⟩,
     fun _ => ⟨1,0,fun _ => by simp [k,fullValue]⟩⟩
  have hi' := projection ha hb hk hf' (show Measurable
    (fun p => (applyVal alive p)⁻¹) by unfold applyVal alive W; fun_prop)
  have ho (p : Input) : applyVal k p = 1 := rfl
  simp only [ho,one_mul] at hi'
  rw [fee,seriesFee,baseline,← he,← hi',eq_sub_iff_add_eq,← integral_sub hf hg]
  apply (integral_add (hf.sub hg) hi).symm.trans
  apply integral_congr_ae
  have hx : ∀ᵐ p ∂coupled A B, 0 < p.1.1.val := Measure.quasiMeasurePreserving_fst.ae a.1
  exact hx.mono charge_eq
theorem series_total (ha : SafeArm A) (B : ChannelLaw) :
    HasSum (partialBill A B) (seriesFee A B) := by
  have hx : ∀ᵐ p ∂coupled A B, 0 < p.1.1.val := Measure.quasiMeasurePreserving_fst.ae ha.1
  have hy : Integrable (fun p => (1-(1-p.1.1.val))⁻¹) (coupled A B) := by
    simpa only [sub_sub_cancel] using! ha.2.comp_fst B.toMeasure
  have h : ∀ᵐ p ∂coupled A B,
      lost (after p) ∈ Set.Icc (0:ℝ) 1 ∧ 0 ≤ lost (before p) ∧
      lost (before p) ≤ 1-p.1.1.val ∧ 1-p.1.1.val < 1 := by
    filter_upwards [hx] with p hp
    have ht := lost_limits (after p)
    have hs := lost_limits (before p)
    exact ⟨⟨ht.1,ht.2.1.trans (sub_le_self _ (after p).1.property.1)⟩,hs.1,hs.2.1,sub_lt_self _ hp⟩
  apply (integrated (z := fun p => lost (after p)) (u := fun p => lost (before p))
    (by unfold lost after; fun_prop) (by unfold lost before; fun_prop) h hy).congr_fun
  intro i
  let f := fun p : Input => (1-p.2.val)^(i.1+2)*(1-p.1.val)^i.2
  have he (p : Arms) : point i (lost (after p)) (lost (before p)) =
      coeff i.1 * (f p.1 * f p.2) := by
    simp only [point,lost,after,before,f,mul_pow]
    ring
  simp only [he,integral_const_mul,coupled]
  rw [integral_prod_mul f f,← mul_assoc]
  rfl
end Response.SAT
#print axioms Response.SAT.series_total
