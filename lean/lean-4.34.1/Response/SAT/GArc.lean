module

public import Response.SAT.GCore
@[expose] public section
open MeasureTheory
noncomputable section
namespace Response.SAT.Frame
open Green (unit)
open ER (Law)
open Observation

theorem arc (s : ℕ) {p : ℝ} (hp : p ∈ unit) :
    (∫ x in Set.Ioc (0:ℝ) 1, Green.kernel p x * (1-x)^s) =
      Green.loss s p / size s := by
  let f (x : ℝ) := (1-x)^(s+2)
  let g (x : ℝ) := -((s:ℝ)+2)*(1-x)^(s+1)
  have he : Green.Two f g (fun x => size s * (1-x)^s) := by
    constructor
    · intro x _
      have h := ((hasDerivAt_id' x).const_sub 1).pow (s+2)
      convert h using 1
      simp only [g,Nat.cast_add,Nat.cast_ofNat,show s+2-1=s+1 by omega]
      ring
    · intro x _
      have h := (((hasDerivAt_id' x).const_sub 1).pow (s+1)).const_mul (-((s:ℝ)+2))
      convert h using 1
      simp only [size,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
      ring
    fun_prop
  have hh := he.formula hp
  rw [intervalIntegral.integral_of_le zero_le_one] at hh
  simp only [Green.gap,f,sub_zero,one_pow,sub_self,zero_pow (by omega : s+2 ≠ 0),
    mul_zero,add_zero,mul_one] at hh
  have hs : 0 < size s := by unfold size; positivity
  rw [eq_div_iff hs.ne',← integral_mul_const,Green.loss,← hh]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)

abbrev Node := Input × ℝ
def line : Measure ℝ := volume.restrict (Set.Ioc (0:ℝ) 1)
instance : IsProbabilityMeasure line := by
  constructor
  simp [line]
def cloud (ν : ChannelLaw) : Measure Node := ν.toMeasure.prod line
instance (ν : ChannelLaw) : IsProbabilityMeasure (cloud ν) := by
  unfold cloud; infer_instance

def mass (z : Node) := Green.kernel (1-z.1.2.val) z.2
def shape (i : ℕ × ℕ) (z : Node) := mass z * (1-z.2)^i.1 * z.1.1.val^i.2
def ok (z : Node) := z.2 ∈ Set.Ioc (0:ℝ) 1 ∧ z.1.1.val < 1

theorem ok_ae {ν : ChannelLaw} {ρ : Law} (hr : Regular ρ) (hn : Calibrated ρ ν) :
    ∀ᵐ z ∂cloud ν, ok z :=
  (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)).and
    (Measure.quasiMeasurePreserving_fst.ae (hn.interior hr).1)

theorem mass_mem {z : Node} (h : z.2 ∈ Set.Ioc (0:ℝ) 1) : mass z ∈ unit :=
  let hr := Green.range (Green.flip_unit z.1.2.property) (Set.Ioc_subset_Icc_self h)
  ⟨hr.1,hr.2.trans h.2⟩

end Response.SAT.Frame
