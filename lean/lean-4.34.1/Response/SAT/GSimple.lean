module

public import Response.SAT.GPolar
public import Response.SAT.GBow
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Frame
open ER (UnitInterval)
open Reflection (State)
open Green (model Coeff)
variable {g : ℝ → ℝ} {a b U : ℝ} {s : State}

def side (o : Bool) (a b U : ℝ) := 1-slope (model o a b) U

def simple (c : ℝ) (g : ℝ → ℝ) (j : Domain) (s : State) (Z : UnitInterval) :=
  let D := 1-v j*Z.val
  let a := s.1.1.val
  let b := s.2.1.val
  let A := s.1.2.val
  let B := s.2.2.val
  let q := g (side true a b D)
  let p := g (side false a b D)
  c*Z.val/g (v j)/base a b D * √(A*B) *
    (q+1.073*(1-√B)*max (p-q) 0)

def splitRate (c : ℝ) (g : ℝ → ℝ) (j : Domain) (o : Bool) (s : State) (Z : UnitInterval) :=
  c*Z.val/g (v j)/base s.1.1.val s.2.1.val (1-v j*Z.val) *
  tax (model o s.1.2.val s.2.2.val) (u j) *
  g (side o s.1.1.val s.2.1.val (1-v j*Z.val))

theorem split_rate (c : ℝ) (g : ℝ → ℝ) (j : Domain) (o : Bool) (h : Live s)
    (Z : UnitInterval) :
    rate c (polar g) j ((o,s),Z) = splitRate c g j o s Z := by
  have hp := live_good (b := (o,s)) h j Z
  by_cases hk : Good (post (o,s)) (u j)
  · have hh : Viable j ((o,s),Z) := ⟨hk,hp⟩
    simp only [rate,ite_eq_left hh,jump,dite_eq_left hh,polar,step,splitRate,tax,side]
    change c*(Z.val*det (post (o,s))^2 /
        (right (post (o,s)) (u j)^3*right (pre (o,s)) (1-v j*Z.val)) *
        (g (1-slope (pre (o,s)) (1-v j*Z.val))/√(slope (post (o,s)) (u j))^3) /
        (g (v j)/√(u j)^3)) = _
    simp only [pre,post,Green.priors,Green.planes,right_eq,div_eq_mul_inv,
      mul_inv,inv_inv]
    ring
  have hh : ¬Viable j ((o,s),Z) := fun hv => hk hv.1
  have hz := (real_or_zero s.1.2.property s.2.2.property j.1.property o).resolve_left hk
  simp [rate,hh,splitRate,tax,hz]

structure Profile (g : ℝ → ℝ) : Prop where
  meas : Measurable g
  bound : ∀ t ∈ Set.Ico (0:ℝ) 1, g t ∈ Set.Icc (1:ℝ) 1.9

theorem Profile.side_mem (hg : Profile g) (o : Bool) (h : Live s) (j : Domain)
    (Z : UnitInterval) :
    g (side o s.1.1.val s.2.1.val (1-v j*Z.val)) ∈ Set.Icc (1:ℝ) 1.9 := by
  have hh := (live_good (b := (o,s)) h j Z).mem
  exact hg.bound _ ⟨sub_nonneg.mpr hh.2,sub_lt_self _ hh.1⟩

theorem Profile.both {c : ℝ} (hg : Profile g) (hc : 0 ≤ c) (h : Live s) (j : Domain)
    (Z : UnitInterval) :
    splitRate c g j true s Z + splitRate c g j false s Z ≤ simple c g j s Z := by
  have hq := (hg.side_mem true h j Z).1
  have hp := hg.side_mem false h j Z
  have h₁ : 0 < g (v j) := zero_lt_one.trans_le (hg.bound _ j.2.property).1
  have h₂ := base_pos s.1.1.property ⟨h.2,s.2.1.property.2⟩
    (Set.Ioc_subset_Icc_self (prior_mem j Z))
  have hz := Z.property.1
  simp only [splitRate,simple]
  rcases s.1.2.property.1.eq_or_lt with he|ha
  · simp [← he,tax,det,model]
  rcases s.2.2.property.1.eq_or_lt with he|hb
  · simp [← he,tax,det,model]
  have hu : u j ∈ Set.Ioc (0:ℝ) 1 := j.1.property
  have hx : s.1.2.val ∈ Set.Ioc (0:ℝ) 1 := ⟨ha,s.1.2.property.2⟩
  have hy : s.2.2.val ∈ Set.Ioc (0:ℝ) 1 := ⟨hb,s.2.2.property.2⟩
  rw [tax_plus hx hy hu,tax_minus hx hy hu]
  apply le_trans _ (mul_le_mul_of_nonneg_left (bracket s.2.2.property
    (Frame.side_mem s.1.2.property hy (Set.Ioc_subset_Icc_self hu)) hq hp) (by positivity))
  exact le_of_eq (by ring)
end Response.SAT.Frame