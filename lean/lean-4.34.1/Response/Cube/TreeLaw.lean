module

public import Response.Cube.Inverse
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Response.Cube

open scoped Classical
namespace Ideal
def uniform : Measure ℝ := volume.restrict (Ioc 0 1)

instance uniform_prob : IsProbabilityMeasure uniform := by
  constructor
  simp [uniform,Real.volume_Ioc]

structure Space where
  Ω : Type
  ms : MeasurableSpace Ω
  μ : @Measure Ω ms
  prob : @IsProbabilityMeasure Ω ms μ

attribute [instance] Space.ms Space.prob

abbrev iid (n : ℕ) (X : Space) : Space where
  Ω := Fin n → X.Ω
  ms := inferInstance
  μ := Measure.pi fun _ => X.μ
  prob := by infer_instance

def atAll (X : Space) (n : ℕ) (A : Set X.Ω) : Set (Fin n → X.Ω) :=
  Set.univ.pi (fun _ => A)

theorem iid_event (n : ℕ) (X : Space) (A : Set X.Ω) :
    (iid n X).μ.real (atAll X n A) = (X.μ.real A)^n := by
  change (Measure.pi (fun _ : Fin n => X.μ)).real (Set.univ.pi fun _ => A) = _
  simp [Measure.real,Measure.pi_pi]

theorem measurable_all (X : Space) (n : ℕ) (A : Set X.Ω) (h : MeasurableSet A) :
    MeasurableSet (atAll X n A) := MeasurableSet.pi (Set.to_countable _) (fun _ _ => h)

def pass (X : Space) (n : ℕ) (A : Set X.Ω) : Set (Fin n → Fin 3 → X.Ω) :=
  atAll (iid 3 X) n (atAll X 3 A)ᶜ

theorem survival (X : Space) (n : ℕ) {A : Set X.Ω} (h : MeasurableSet A) :
    (iid n (iid 3 X)).μ.real (pass X n A) = (1-(X.μ.real A)^3)^n := by
  unfold pass
  rw [iid_event,measureReal_compl (measurable_all X 3 A h),iid_event]
  simp [Measure.real]

theorem integral_by_clock (X : Space) (E : Set (ℝ × X.Ω)) (he : MeasurableSet E)
    (g : ℝ → ℝ) {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1)
    (section_eq : ∀ s ∈ Ioc (0:ℝ) 1, X.μ.real (Prod.mk s ⁻¹' E) =
      (Ioc 0 t).indicator g s) :
    (uniform.prod X.μ).real E = ∫ s in (0:ℝ)..t, g s := by
  rw [← integral_indicator_one he,integral_prod]
  · rw [intervalIntegral.integral_of_le lo]
    apply Eq.trans (b := ∫ s, (Ioc 0 t).indicator g s ∂uniform)
    · apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with s hs
      have hm : Measurable (Prod.mk s : X.Ω → ℝ × X.Ω) := measurable_const.prodMk measurable_id
      rw [← section_eq _ hs,← integral_indicator_one (he.preimage hm)]
      apply integral_congr_ae
      filter_upwards with y
      simp [Set.indicator]
    · rw [integral_indicator measurableSet_Ioc,uniform,Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_self_of_subset_left (Ioc_subset_Ioc_right hi)]
  · exact (integrable_const _).indicator he

structure Tree where
  X : Space
  atTime : ℝ → Set X.Ω
  joint : MeasurableSet {p : ℝ × X.Ω | p.2 ∈ atTime p.1}

theorem Tree.meas (T : Tree) (t : ℝ) : MeasurableSet (T.atTime t) :=
  T.joint.preimage (show Measurable (Prod.mk t : T.X.Ω → ℝ × T.X.Ω) from
    measurable_const.prodMk measurable_id)

def Tree.cdf (T : Tree) (t : ℝ) := T.X.μ.real (T.atTime t)

abbrev timed (X : Space) : Space where
  Ω := ℝ × X.Ω
  ms := inferInstance
  μ := uniform.prod X.μ
  prob := inferInstance

def node (X : Space) (B : Set (ℝ × X.Ω)) (h : MeasurableSet B) : Tree where
  X := timed X
  atTime t := {p | p.1 ≤ t} ∩ B
  joint := (measurableSet_le measurable_snd.fst measurable_fst).inter (h.preimage measurable_snd)

theorem node_cdf (X : Space) (B : Set (ℝ × X.Ω)) (h : MeasurableSet B)
    (g : ℝ → ℝ) {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1)
    (section_eq : ∀ s ∈ Ioc 0 t, X.μ.real (Prod.mk s ⁻¹' B) = g s) :
    (node X B h).cdf t = ∫ s in (0:ℝ)..t, g s := by
  apply integral_by_clock X _ ((node X B h).meas t) g lo hi
  intro s hs
  change X.μ.real (Prod.mk s ⁻¹' ({p : ℝ × X.Ω | p.1 ≤ t} ∩ B)) = _
  by_cases hst : s ≤ t
  · have hh : s ∈ Ioc 0 t := ⟨hs.1,hst⟩
    rw [indicator_of_mem hh,← section_eq s hh]
    congr 1
    ext y
    simp [hst]
  · have hh : s ∉ Ioc 0 t := fun h => hst h.2
    rw [indicator_of_notMem hh]
    have empty : Prod.mk s ⁻¹' ({p : ℝ × X.Ω | p.1 ≤ t} ∩ B) = ∅ := by
      ext y
      simp [hst]
    rw [empty]
    simp

def safe (T : Tree) (n : ℕ) : Set (ℝ × (Fin n → Fin 3 → T.X.Ω)) :=
  {p | p.2 ∈ pass T.X n (T.atTime p.1)}

theorem safe_meas (T : Tree) (n : ℕ) : MeasurableSet (safe T n) := by
  let E := fun (i : Fin n) (j : Fin 3) =>
    {p : ℝ × (Fin n → Fin 3 → T.X.Ω) | p.2 i j ∈ T.atTime p.1}
  have meas : ∀ i j, MeasurableSet (E i j) := by
    intro i j
    exact T.joint.preimage (measurable_fst.prodMk
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)))
  have eq : safe T n = ⋂ i, (⋂ j, E i j)ᶜ := by
    ext p
    simp [safe,pass,atAll,E,Set.mem_pi]
  rw [eq]
  exact MeasurableSet.iInter fun i => (MeasurableSet.iInter (meas i)).compl

def layer (T : Tree) (n : ℕ) := node (iid n (iid 3 T.X)) (safe T n) (safe_meas T n)

set_option maxHeartbeats 400000 in
theorem layer_cdf (T : Tree) (n : ℕ) {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) :
    (layer T n).cdf t = ∫ s in (0:ℝ)..t, (1-T.cdf s^3)^n := by
  refine node_cdf (iid n (iid 3 T.X)) (safe T n) (safe_meas T n)
    (fun s => (1-T.cdf s^3)^n) lo hi ?_
  intro s _
  have eq : Prod.mk s ⁻¹' safe T n = pass T.X n (T.atTime s) := rfl
  rw [eq]
  change (iid n (iid 3 T.X)).μ.real (pass T.X n (T.atTime s)) =
    (1-(T.X.μ.real (T.atTime s))^3)^n
  exact survival T.X n (T.meas s)

abbrev coin : Space := {Ω := ℝ, ms := inferInstance, μ := uniform, prob := uniform_prob}

/-- The boundary resource is independently accepted with its exact
cavity survival probability at its own clock. No infinite product is
needed to interpret a bounded query. -/
def boundaryEvent (d : ℕ) : Set (ℝ × ℝ) :=
  {p | p.2 ≤ (1-cavityA d p.1 ^ 3)^(d-2)}

theorem boundary_meas (d : ℕ) : MeasurableSet (boundaryEvent d) := by
  have h : Continuous (cavityA d) := (clockIso d).symm.continuous
  exact measurableSet_le measurable_snd
    (show Continuous (fun p : ℝ × ℝ => (1-cavityA d p.1 ^ 3)^(d-2)) by fun_prop).measurable

def boundary (d : ℕ) := node coin (boundaryEvent d) (boundary_meas d)

theorem uniform_below {p : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1) :
    uniform.real (Iic p) = p := by
  have eq : Iic p ∩ Ioc (0:ℝ) 1 = Ioc 0 p := by
    ext x
    simp only [mem_inter_iff,mem_Iic,mem_Ioc]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans hi⟩⟩
  rw [Measure.real,uniform,Measure.restrict_apply measurableSet_Iic,eq,
    Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal lo]

theorem primitive_eq (d : ℕ) {t : ℝ} (lo : 0 ≤ t) (small : t^3 ≤ 1/2) :
    (∫ s in (0:ℝ)..t, (1-cavityA d s ^ 3)^(d-2)) = cavityA d t := by
  have a : Continuous (cavityA d) := (clockIso d).symm.continuous
  have f : Continuous (fun s => (1-cavityA d s ^ 3)^(d-2)) := by fun_prop
  have der := (cavity_law d small).derivative
  rw [← uIcc_of_le lo] at der
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der (f.intervalIntegrable _ _),
    cavity_zero,sub_zero]

theorem boundary_cdf (d : ℕ) {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) (small : t^3 ≤ 1/2) :
    (boundary d).cdf t = cavityA d t := by
  rw [← primitive_eq d lo small]
  apply node_cdf _ _ _ _ lo hi
  intro s hs
  obtain ⟨a,b⟩ := cavity_range d hs.1.le
  have e := (pow_le_pow_left₀ a (b.trans hs.2) 3).trans small
  have p : 0 ≤ 1-cavityA d s^3 := by linarith
  exact uniform_below (pow_nonneg p _) (pow_le_one₀ p (by linarith [pow_nonneg a 3]))

def subtree (d : ℕ) : ℕ → Tree
  | 0 => boundary d
  | n+1 => layer (subtree d n) (d-2)

def root (d n : ℕ) := layer (subtree d n) (d-1)

theorem subtree_cdf (d n : ℕ) {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) (small : t^3 ≤ 1/2) :
    (subtree d n).cdf t = cavityA d t := by
  induction n generalizing t with
  | zero => exact boundary_cdf d lo hi small
  | succ n ih =>
    rw [subtree,layer_cdf _ _ lo hi,← primitive_eq d lo small]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le lo]
    intro s hs
    dsimp only
    rw [ih hs.1 (hs.2.trans hi) ((pow_le_pow_left₀ hs.1 hs.2 3).trans small)]

theorem root_cdf (d n : ℕ) {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) (small : t^3 ≤ 1/2) :
    (root d n).cdf t = cavityR d t := by
  rw [root,layer_cdf _ _ lo hi,cavityR]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le lo]
  intro s hs
  dsimp only
  rw [subtree_cdf _ _ hs.1 (hs.2.trans hi) ((pow_le_pow_left₀ hs.1 hs.2 3).trans small)]

def active (d n : ℕ) (t : ℝ) : Set (root d n).X.Ω := {p | p.1 ≤ t}

theorem active_mass (d n : ℕ) {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) :
    (root d n).X.μ.real (active d n t) = t := by
  let X := iid (d-1) (iid 3 (subtree d n).X)
  change (uniform.prod X.μ).real {p | p.1 ≤ t} = _
  have eq : {p : ℝ × X.Ω | p.1 ≤ t} = Iic t ×ˢ univ := by ext p; simp
  rw [eq]
  rw [Measure.real,Measure.prod_prod,measure_univ,mul_one]
  exact uniform_below lo hi

theorem conditional_roots (d n k : ℕ) {t : ℝ} (lo : 0 < t) (hi : t ≤ 1)
    (small : t^3 ≤ 1/2) :
    let T := root d n
    let allActive := atAll T.X k (active d n t)
    let allAccepted := atAll T.X k (T.atTime t)
    (iid k T.X).μ.real (allActive ∩ allAccepted) / (iid k T.X).μ.real allActive =
      (cavityR d t / t)^k := by
  intro T allActive allAccepted
  have h : allAccepted ⊆ allActive := fun _ ha i hi => (ha i hi).1
  rw [inter_eq_self_of_subset_right h]
  unfold allAccepted allActive T
  rw [iid_event,iid_event,active_mass d n lo.le hi,div_pow]
  exact congrArg (fun x => x^k/t^k) (root_cdf d n lo.le hi small)

end Ideal
end Response.Cube
