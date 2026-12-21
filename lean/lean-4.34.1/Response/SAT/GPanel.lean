module

public import Response.SAT.GSumTwo
public import Response.SAT.GCost
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Frame
open ER (Law UnitInterval)
open Reflection (State)
variable {ρ : Law} {A : ChannelLaw} {g h : ℝ → ℝ} {d c : ℝ}

def field (g : ℝ → ℝ) (D : ℝ) (s : State) :=
  let a := s.1.1.val
  let b := s.2.1.val
  let A := s.1.2.val
  let B := s.2.2.val
  let q := g (side true a b D)
  let p := g (side false a b D)
  √(A*B)/base a b D * (q+1.073*(1-√B)*max (p-q) 0)

def Rows (A : ChannelLaw) (d : ℝ) (g h : ℝ → ℝ) :=
  ∀ D ∈ Set.Ioc (0:ℝ) 1, 2*d*(∫ s, field g D s ∂coupled A A) ≤ 1.954*h (1-D)

def Average (ρ : Law) (g h : ℝ → ℝ) :=
  ∀ y ∈ Set.Ico (0:ℝ) 1, (∫ Z, Z.val*h (y*Z.val) ∂ρ.toMeasure) ≤ g y

theorem panel_live (ha : SafeArm A) (ρ : Law) : ∀ᵐ z ∂panel A ρ, Live z.1 :=
  Measure.quasiMeasurePreserving_fst.ae
    ((Measure.quasiMeasurePreserving_fst.ae ha.1).and
      (Measure.quasiMeasurePreserving_snd.ae ha.1))

theorem Profile.integrable (hg : Profile g) (hc : 0 ≤ c) (ha : SafeArm A)
    (ρ : Law) (j : Domain) :
    Integrable (fun z => simple c g j z.1 z.2) (panel A ρ) := by
  refine (((ha.2.comp_snd A.toMeasure).comp_fst ρ.toMeasure).const_mul (3*c)).mono'
    (hg.meas_simple _ _).aestronglyMeasurable ?_
  exact (panel_live ha ρ).mono fun _ hz => hg.cost hc hz _ _

theorem Profile.price (hg : Profile g) (hd : 0 ≤ d) (ha : SafeArm A)
    (hh : Continuous h) (hr : Rows A d g h) (hm : Average ρ g h) (j : Domain) :
    (∫ z, simple (2*d/1.954) g j z.1 z.2 ∂panel A ρ) ≤ 1 := by
  have hi := hg.integrable (show 0 ≤ 2*d/1.954 by positivity) ha ρ j
  have : IsFiniteMeasure (coupled A A) := by unfold coupled; infer_instance
  have hp := zero_lt_one.trans_le (hg.bound (v j) j.2.property).1
  have ht : Integrable (fun Z => Z.val*h (v j*Z.val)/g (v j)) ρ.toMeasure :=
    compact_int (by fun_prop)
  unfold panel at hi ⊢
  rw [integral_prod_symm _ hi]
  apply le_trans (b := ∫ Z, Z.val*h (v j*Z.val)/g (v j) ∂ρ.toMeasure)
  · apply integral_mono hi.integral_prod_right ht
    intro Z
    have he (s : State) : simple (2*d/1.954) g j s Z =
        Z.val/g (v j)/1.954 * (2*d*field g (1-v j*Z.val) s) := by
      simp only [simple,field]
      ring
    simp only [he,integral_const_mul]
    apply le_trans (mul_le_mul_of_nonneg_left (hr _ (prior_mem j Z))
      (div_nonneg (div_nonneg Z.property.1 hp.le) (by norm_num)))
    rw [sub_sub_cancel]
    exact le_of_eq (by ring)
  rw [integral_div]
  exact (div_le_one hp).mpr (hm _ j.2.property)

theorem Profile.budget (hg : Profile g) (hd : 0 ≤ d) (ha : SafeArm A)
    (hh : Continuous h) (hr : Rows A d g h) (hm : Average ρ g h) :
    Budget ρ A (2*d/1.954) (polar g) := by
  let c := 2*d/1.954
  have hc : 0 ≤ c := by unfold c; positivity
  have he (j : Domain) : Integrable (rate c (polar g) j) (pool A ρ) ∧
      (∫ z, rate c (polar g) j z ∂pool A ρ) ≤ 1 := by
    refine sum_two (fun o z => splitRate c g j o z.1 z.2) _
      (hg.integrable hc ha ρ j) (hg.price hd ha hh hr hm j) (hg.meas_rate c j) ?_
    filter_upwards [panel_live ha ρ] with z hz
    exact ⟨fun o => split_rate c g j o hz z.2,fun o => hg.each hc hz j o z.2,
      hg.both hc hz j z.2⟩
  exact ⟨fun j => (he j).1,fun j => (he j).2⟩

end Response.SAT.Frame
#print axioms Response.SAT.Frame.Profile.budget