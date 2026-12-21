module

public import Response.Observation.LogPrice
public import Response.SAT.Fee
@[expose] public section

/-!
# SAT site entropy under a logarithmic prior budget

We center at full disclosure before summation. The series consists only of
nonnegative gaps, instead of a difference of two possibly divergent totals.
-/

open MeasureTheory Real
noncomputable section
namespace Response.SAT
open ER (UnitInterval Law)
open Observation

variable {ρ σ : Law} {A B : ChannelLaw}

theorem arms_fair (ha : Calibrated ρ A) (hb : Calibrated σ B) :
    FairGate (coupled A B) (lost ∘ after) (lost ∘ before) := by
  intro f hf
  let k := fun _ _ : UnitInterval => fullValue
  have hk : Continuous (Function.uncurry k) := continuous_const
  have hk' : AffinePair k :=
    ⟨fun _ => ⟨1,0,fun _ => by simp [k,fullValue]⟩,
     fun _ => ⟨1,0,fun _ => by simp [k,fullValue]⟩⟩
  have he := projection ha hb alive_cont alive_affine
    (show Measurable (fun p => f (lost p)) by unfold lost; fun_prop)
  have hi := projection ha hb hk hk'
    (show Measurable (fun p => applyVal alive p * f (lost p)) by
      unfold lost applyVal alive W; fun_prop)
  have ho (p : Input) : applyVal k p = 1 := rfl
  simp only [ho,one_mul] at hi
  simp only [Function.comp_apply,closed]
  exact he.trans hi.symm

def siteGap (A B : ChannelLaw) (i : Index) :=
  coeff i.1 * (fail A 1 i.2 * fail B 1 i.2 -
    fail A (i.1+2) i.2 * fail B (i.1+2) i.2)

theorem gap_factor (A B : ChannelLaw) (i : Index) :
    (∫ p, gapItem i (lost (after p)) (lost (before p)) ∂coupled A B) = siteGap A B i := by
  let f := fun (j : ℕ) (x : Input) => (1-x.2.val)^j * (1-x.1.val)^i.2
  have h (j : ℕ) : Integrable (fun p : Arms => f j p.1 * f j p.2) (coupled A B) :=
    compact_int (by unfold f; fun_prop)
  have he (p : Arms) : gapItem i (lost (after p)) (lost (before p)) =
      coeff i.1 * (f 1 p.1 * f 1 p.2 - f (i.1+2) p.1 * f (i.1+2) p.2) := by
    simp only [gapItem,lost,after,before,f,mul_pow]
    ring
  simp only [he,integral_const_mul]
  rw [integral_sub (h 1) (h (i.1+2)),coupled,integral_prod_mul,integral_prod_mul]
  rfl

theorem site_log_price (ha : Calibrated ρ A) (hb : Calibrated σ B)
    (ha0 : ∀ᵐ p ∂coupled A B, 0 < denom p)
    (hp : Integrable (fun p => -log (denom p)) (coupled A B)) :
    Integrable (fun p => logCost (like p)) (coupled A B) ∧
    HasSum (siteGap A B) ((∫ p, -log (denom p) ∂coupled A B) - fee A B) := by
  have h : ∀ᵐ p ∂coupled A B, lost (after p) ∈ Set.Icc (0:ℝ) 1 ∧
      lost (before p) ∈ Set.Ico (0:ℝ) 1 := by
    filter_upwards [ha0] with p hx
    have ht := lost_limits (after p)
    have hs := lost_limits (before p)
    rw [denom,← closed] at hx
    exact ⟨⟨ht.1,ht.2.1.trans (sub_le_self _ (after p).1.property.1)⟩,
      hs.1,sub_pos.mp hx⟩
  have h' := log_price (by unfold lost after; fun_prop)
    (by unfold lost before; fun_prop) h (arms_fair ha hb)
    (by simpa only [Function.comp_apply,closed,denom] using hp)
  simpa only [Function.comp_apply,liveRatio,closed,denom,like,gap_factor,fee] using h'
end Response.SAT
#print axioms Response.SAT.arms_fair
#print axioms Response.SAT.site_log_price
