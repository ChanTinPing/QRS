module

public import ERHistoryProjection
public import ERWarningSocket
@[expose] public section

/-! Extend each half-history by one root degree and an ordered
list of previous histories, carrying the exact conditional law of
the scalar message at the new root. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe
open scoped Classical

variable {k l : ℕ} {d : ℝ} {J : Type} [Fintype J] (hk : 2 ≤ k)
    (ν : Probe.Law J) (U : J → ER.Law) (hd : 0 < d) (B : Builder J l)

abbrev Layer (J : Type) (l : ℕ) := Σ j : Macro.Z l, Fin j.val → J

def grow (l : ℕ) : Probe.Law (Layer J l) where
  w x := (Macro.tag hd l).w x.1 * (tensor (fun _ : Fin x.1.val => ν)).w x.2
  nonneg x := mul_nonneg (Probe.Law.nonneg _ _) (Probe.Law.nonneg _ _)
  total := by
    rw [Fintype.sum_sigma]
    refine Eq.trans ?_ (Macro.tag hd l).total
    refine sum_congr rfl fun j _ => ?_
    change (∑ y, (Macro.tag hd l).w j * (tensor (fun _ : Fin j.val => ν)).w y) = _
    rw [← mul_sum]
    exact (congrArg (fun r => (Macro.tag hd l).w j * r)
      (tensor (fun _ : Fin j.val => ν)).total).trans (mul_one _)

def messageLaw (x : Layer J l) : ER.Law :=
  (ProbabilityMeasure.pi (U ∘ x.2)).map (message hk)

def trim (x : Layer J l) : J := B x.1 x.2

def extend : Builder (Layer J l) l := fun j h => ⟨j,trim B ∘ h⟩

theorem grow_read (f : Layer J l → UnitInterval → ℝ) (cf : ∀ i, Continuous (f i)) :
    avg (grow ν hd l) (fun x => ∫ t, f x t ∂(messageLaw hk U x).toMeasure) =
      avg (Macro.tag hd l) (fun j => raw ν U (fun h u => f ⟨j,h⟩ (message hk u))) := by
  rw [avg,Fintype.sum_sigma,avg]
  refine sum_congr rfl fun j _ => ?_
  rw [raw,avg,mul_sum]
  refine sum_congr rfl fun h _ => ?_
  simp only [grow,messageLaw,ProbabilityMeasure.toMeasure_map,mul_assoc]
  rw [integral_map (continuous_message hk j.val).measurable.aemeasurable
    (cf ⟨j,h⟩).aestronglyMeasurable]
  rfl

theorem grow_pick (i : Layer J l) (f : UnitInterval → ℝ) (cf : Continuous f) :
    avg (Macro.tag hd l) (fun j => raw ν U (fun h u =>
      if (⟨j,h⟩ : Layer J l) = i then f (message hk u) else 0)) =
      (grow ν hd l).w i * ∫ s, f s ∂(messageLaw hk U i).toMeasure := by
  let G (x : Layer J l) (s : UnitInterval) := if x = i then f s else 0
  have cg (x) : Continuous (G x) := by
    unfold G
    split
    · exact cf
    exact continuous_const
  rw [← grow_read hk ν U hd G cg,avg,sum_eq_single i]
  · simp [G]
  · intro j _ ne
    simp [G,ne]
  simp

theorem grow_projects (hs : Stationary hk ν U hd B) :
    Projects ν U (grow ν hd l) (messageLaw hk U) (trim B) := by
  intro f cf
  rw [grow_read hk ν U hd (fun x => f (trim B x)) (fun x => cf _)]
  conv_rhs => rw [avg]
  let F (i : J) (j : Macro.Z l) (h : Fin j.val → J) (u : Inputs j.val) :=
    if B j h = i then f i (message hk u) else 0
  have eq (i) : ν.w i * (∫ t, f i t ∂(U i).toMeasure) =
      avg (Macro.tag hd l) (fun j => raw ν U (F i j)) := (hs i (f i) (cf i)).symm
  simp only [eq]
  rw [← avg_finset_sum']
  apply congrArg (avg (Macro.tag hd l))
  funext j
  have cc (i h) : Continuous (F i j h) := by
    unfold F
    split
    · exact (cf i).comp (continuous_message hk j.val)
    exact continuous_const
  rw [← raw_sum ν U univ (fun i => F i j) cc]
  simp [F,trim]

theorem grow_mixture {P : ER.Law} (mix : Mixture ν U P) (hs : Stationary hk ν U hd B) :
    Mixture (grow ν hd l) (messageLaw hk U) P := by
  intro f cf
  exact (grow_projects hk ν U hd B hs (fun _ => f) (fun _ => cf)).trans (mix f cf)

theorem grow_stationary (hs : Stationary hk ν U hd B) :
    Stationary hk (grow ν hd l) (messageLaw hk U) hd (extend B) := by
  intro i f cf
  refine Eq.trans ?_ (grow_pick hk ν U hd i f cf)
  apply congrArg (avg (Macro.tag hd l))
  funext j
  let F (h : Fin j.val → J) (u : Inputs j.val) :=
    if (⟨j,h⟩ : Layer J l) = i then f (message hk u) else 0
  have cc (h) : Continuous (F h) := by
    unfold F
    split
    · exact cf.comp (continuous_message hk _)
    exact continuous_const
  refine Eq.trans ?_ (project_list ν U _ _ _ (grow_projects hk ν U hd B hs) F cc)
  apply congrArg (raw _ _)
  funext h u
  by_cases he : (⟨j,trim B ∘ h⟩ : Layer J l) = i <;> simp [extend,F,he]

#print axioms grow_mixture
#print axioms grow_stationary
end Response.ERLower.WordKernel
