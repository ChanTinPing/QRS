module

public import ERWarningPair
@[expose] public section

/-! A finite history attached to a conditional scalar law. The scalar
can have any distribution, including an atom at either endpoint. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe
open scoped Classical

variable {n : ℕ} {J : Type} [Fintype J] (ν : Probe.Law J) (U : J → ER.Law)

def raw (F : (Fin n → J) → Inputs n → ℝ) :=
  avg (tensor (fun _ : Fin n => ν)) (fun h => ∫ u, F h u ∂ER.joint (U ∘ h))

theorem raw_mono {F G : (Fin n → J) → Inputs n → ℝ}
    (cf : ∀ h, Continuous (F h)) (cg : ∀ h, Continuous (G h)) (le : ∀ h u, F h u ≤ G h u) :
    raw ν U F ≤ raw ν U G :=
  Probe.mono _ fun h => integral_mono
    ((cf h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((cg h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (le h)

theorem raw_nonneg {F : (Fin n → J) → Inputs n → ℝ} (le : ∀ h u, 0 ≤ F h u) :
    0 ≤ raw ν U F := Probe.nonneg _ fun h => integral_nonneg (le h)

theorem raw_const (a : ℝ) :
    raw ν U (fun (_ : Fin n → J) _ => a) = a := by
  simp [raw]

theorem raw_scale (a : ℝ) (F : (Fin n → J) → Inputs n → ℝ) :
    raw ν U (fun h u => a * F h u) = a * raw ν U F := by
  simp only [raw,integral_const_mul,Probe.scale]

theorem raw_sum {A : Type} (s : Finset A) (F : A → (Fin n → J) → Inputs n → ℝ)
    (cf : ∀ i h, Continuous (F i h)) :
    raw ν U (fun h u => ∑ i ∈ s, F i h u) = ∑ i ∈ s, raw ν U (F i) := by
  unfold raw
  rw [← avg_finset_sum']
  apply congrArg (avg _)
  funext h
  exact integral_finsetSum _ fun i _ =>
    (cf i h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [Fintype J] in
theorem split_scalar (h : Fin (n+1) → J) (b : Fin (n+1))
    (F : Inputs n → UnitInterval → ℝ)
    (cf : Continuous (fun x : Inputs n × UnitInterval => F x.1 x.2)) :
    (∫ u, F (tail b u) (u b) ∂ER.joint (U ∘ h)) =
      ∫ v, ∫ t, F v t ∂(U (h b)).toMeasure ∂ER.joint (U ∘ tail b h) := by
  let G := fun z : UnitInterval × Inputs n => F z.2 z.1
  have hc : Continuous G := cf.comp continuous_swap
  have hi : Integrable G ((U (h b)).toMeasure.prod (ER.joint (U ∘ tail b h))) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine Eq.trans ?_ (integral_prod_symm G hi)
  unfold ER.joint
  rw [ProbabilityMeasure.toMeasure_pi, ← ((measurePreserving_piFinSuccAbove
    (α := fun _ => UnitInterval) (fun i => ((U ∘ h) i).toMeasure) b).symm).integral_comp']
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
    Equiv.coe_fn_mk,G,Fin.insertNth_apply_same]
  congr 1
  funext i
  simp [tail]

theorem raw_pick (b : Fin (n+1)) (p : J) (F : (Fin n → J) → Inputs n → UnitInterval → ℝ)
    (cf : ∀ h, Continuous (fun x : Inputs n × UnitInterval => F h x.1 x.2)) :
    raw ν U (fun h u => if h b = p then F (tail b h) (tail b u) (u b) else 0) =
      ν.w p * raw ν U (fun h u => ∫ t, F h u t ∂(U p).toMeasure) := by
  let e := Fin.insertNthEquiv (fun _ => J) b
  rw [raw,avg,← Equiv.sum_comp e,Fintype.sum_prod_type,sum_eq_single p]
  · rw [raw,avg,mul_sum]
    apply sum_congr rfl
    intro h _
    have eq : tail b (e (p,h)) = h := by ext; simp [tail,e]
    have atb : e (p,h) b = p := by simp [e]
    have wt : (tensor (fun _ : Fin (n+1) => ν)).w (e (p,h)) =
        ν.w p * (tensor (fun _ : Fin n => ν)).w h := by
      change (∏ i, ν.w (e (p,h) i)) = ν.w p * ∏ i, ν.w (h i)
      rw [Fin.prod_univ_succAbove _ b]
      simp [e]
    simp only [atb,↓reduceIte,eq,wt,split_scalar U _ b (F h) (cf h),mul_assoc]
  · intro j _ ne
    simp [e,ne]
  · simp

#print axioms raw_pick
end Response.ERLower.WordKernel
