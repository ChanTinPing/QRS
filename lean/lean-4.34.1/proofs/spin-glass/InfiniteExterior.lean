module

public import GaussianSeries
public import ChainExterior
public import SpinChain
@[expose] public section

/-!
# One disorder on ℤ for every finite interval

An unordered pair of distinct integers uses the increasing ordered key.
The extra diagonal and decreasing keys are auxiliary independent noise.
Their only use is to fill coordinates of the finite model with zero amplitude
and to group coordinates into equally shaped rows for the product argument.

The interval starts at z and has length L. The exterior field at z+i
uses the left ray z-1-k and the right ray z+L+k with their true distances.
All cutoffs converge in L² on the original probability space.
-/

namespace InfiniteExterior
noncomputable section
open MeasureTheory ProbabilityTheory Filter GaussianSeries SpinChain
open scoped Topology

abbrev Ω := ℤ × ℤ → ℝ

def μ : Measure Ω := Measure.infinitePi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure μ := by unfold μ; infer_instance

variable {L : ℕ}

def coeff (σ : ℝ) (i : Fin L) (p : Idx) : ℝ :=
  if p.2 then (((i.val + 1 + p.1 : ℕ) : ℝ) ^ (-σ))
  else (((L - i.val + p.1 : ℕ) : ℝ) ^ (-σ))

private theorem coeff_sum {σ : ℝ} (hσ : 1/2 < σ) (i : Fin L) :
    Summable (fun p => coeff σ i p ^ 2) := by
  apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
  refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  simpa only [tsum_fintype, Fintype.sum_bool, coeff, reduceCtorEq, ↓reduceIte]
    using ChainExterior.square_sum hσ i

private theorem coeff_var {σ : ℝ} (hσ : 1/2 < σ) (i : Fin L) :
    ∑' p, coeff σ i p ^ 2 = ChainExterior.var σ i := by
  rw [(coeff_sum hσ i).tsum_prod]
  simp only [tsum_fintype, Fintype.sum_bool, coeff, reduceCtorEq, ↓reduceIte, ChainExterior.var]

def ray (z : ℤ) (i : Fin L) (p : Idx) : ℤ × ℤ :=
  if p.2 then (z - 1 - p.1, z + i.val) else (z + i.val, z + L + p.1)

private abbrev Index (L : ℕ) := Edge L ⊕ Fin L

private def key (L : ℕ) (z : ℤ) : Index L × Idx → ℤ × ℤ
  | (.inl e, p) =>
    if p = (0, false) then (z + e.1.val, z + e.2.val)
    else (z + L + (Encodable.encode (e,p) : ℤ), z - 1)
  | (.inr i, p) => ray z i p

private theorem key_inj (L : ℕ) (z : ℤ) : Function.Injective (key L z) := by
  rintro ⟨e,p⟩ ⟨e',p'⟩ h
  cases e with
  | inl e =>
    cases e' with
    | inl e' =>
      simp only [key] at h
      split_ifs at h with hp hp' hp'
      · subst p p'
        simp only [Prod.mk.injEq, add_right_inj, Int.ofNat_inj] at h
        rw [Prod.ext (Fin.ext h.1) (Fin.ext h.2)]
      · have := congrArg Prod.snd h
        simp only at this
        omega
      · have := congrArg Prod.snd h
        simp only at this
        omega
      · have he : Encodable.encode (e,p) = Encodable.encode (e',p') := by
          simpa using congrArg Prod.fst h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Encodable.encode_injective he)
        rfl
    | inr i =>
      simp only [key, ray] at h
      split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega
  | inr i =>
    cases e' with
    | inl e' =>
      simp only [key, ray] at h
      split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega
    | inr i' =>
      simp only [key, ray] at h
      split_ifs at h with hp hp' hp' <;> simp only [Prod.mk.injEq] at h
      · rw [show i = i' from Fin.ext (by omega), Prod.ext (show p.1 = p'.1 by omega)
          (hp.trans hp'.symm)]
      · omega
      · omega
      · simp only [Bool.not_eq_true] at hp hp'
        rw [show i = i' from Fin.ext (by omega), Prod.ext (show p.1 = p'.1 by omega)
          (hp.trans hp'.symm)]

private def rows (L : ℕ) (z : ℤ) (ω : Ω) (a : Index L) (p : Idx) : ℝ :=
  ω (key L z (a, p))

private theorem rows_preserving (L : ℕ) (z : ℤ) :
    MeasurePreserving (rows L z) μ (Measure.pi fun _ => source) := by
  let f := fun (ω : Ω) (p : Index L × Idx) => ω (key L z p)
  let g := MeasurableEquiv.curry (Index L) Idx ℝ
  have hf : MeasurePreserving f μ
      (Measure.infinitePi (fun _ : Index L × Idx => gaussianReal 0 1)) :=
    ⟨by unfold f; fun_prop, Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : ℤ × ℤ => gaussianReal 0 1) (key_inj L z)⟩
  have hg : MeasurePreserving g (Measure.infinitePi fun _ => gaussianReal 0 1)
      (Measure.pi fun _ => source) := by
    refine ⟨g.measurable, ?_⟩
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.infinitePi_map_curry (fun (_ : Index L) (_ : Idx) => gaussianReal 0 1)
  exact hg.comp hf

private def evalRow (σ : ℝ) : Index L → Row → ℝ
  | .inl _ => fun x => x (0, false)
  | .inr i => value (coeff σ i)

private theorem measurable_evalRow (σ : ℝ) (a : Index L) : Measurable (evalRow σ a) := by
  cases a
  · exact measurable_pi_apply _
  · exact measurable_value _

private theorem columns_preserving (L : ℕ) (σ : ℝ) :
    MeasurePreserving (fun (x : Index L → Row) a => evalRow σ a (x a))
      (Measure.pi fun _ => source) (Measure.pi fun a => source.map (evalRow σ a)) := by
  refine ⟨Measurable.of_eval (fun a => (measurable_evalRow σ a).comp
    (measurable_pi_apply a)), ?_⟩
  exact Measure.pi_map_pi (μ := fun _ => source) (f := evalRow σ)
    (fun i => (measurable_evalRow σ i).aemeasurable)

/-- The exterior coordinates are taken on the original space. -/
def exterior (z : ℤ) (σ : ℝ) (i : Fin L) (ω : Ω) : ℝ :=
  value (coeff σ i) (fun p => ω (ray z i p))

def project (L : ℕ) (z : ℤ) (σ : ℝ) (ω : Ω) : (Edge L → ℝ) × (Fin L → ℝ) :=
  (fun e => ω (z + e.1.val, z + e.2.val), fun i => exterior z σ i ω)

theorem measurable_project (L : ℕ) (z : ℤ) (σ : ℝ) : Measurable (project L z σ) := by
  refine Measurable.prodMk (Measurable.of_eval (fun _ => measurable_pi_apply _))
    (Measurable.of_eval (fun i => ?_))
  exact (measurable_value (coeff σ i)).comp
    (Measurable.of_eval (fun p => measurable_pi_apply (ray z i p)))

theorem project_law (L : ℕ) (z : ℤ) {σ : ℝ} (hσ : 1/2 < σ) :
    μ.map (project L z σ) = (FiniteField.std (Edge L)).prod
      (Measure.pi fun i : Fin L => gaussianReal 0 (ChainExterior.var σ i).toNNReal) := by
  have h := (measurePreserving_sumPiEquivProdPi
    (fun a : Index L => source.map (evalRow σ a))).comp
      ((columns_preserving L σ).comp (rows_preserving L z))
  have hi (e : Edge L) : source.map (evalRow σ (.inl e)) = gaussianReal 0 1 :=
    Measure.infinitePi_map_eval (fun _ : Idx => gaussianReal 0 1) _
  have ho (i : Fin L) : source.map (evalRow σ (.inr i)) =
      gaussianReal 0 (ChainExterior.var σ i).toNNReal := by
    change source.map (value (coeff σ i)) = _
    rw [value_law (coeff_sum hσ i), coeff_var hσ i]
  exact h.map_eq.trans (by simp only [hi, ho]; rfl)

theorem exterior_eq {z : ℤ} {σ : ℝ} {ω ω' : Ω} {e : ℤ × ℤ}
    (h₁ : z ≤ e.1) (h₂ : e.2 < z + L) (h : ∀ p, p ≠ e → ω p = ω' p) :
    (project L z σ ω).2 = (project L z σ ω').2 := by
  funext i
  apply congrArg (value (coeff σ i))
  funext p
  apply h
  intro he
  unfold ray at he
  split at he
  · rw [← he] at h₁
    simp only at h₁
    omega
  · rw [← he] at h₂
    simp only at h₂
    omega

private theorem ray_preserving (z : ℤ) (i : Fin L) :
    MeasurePreserving (fun (ω : Ω) p => ω (ray z i p)) μ source := by
  have hi : Function.Injective (ray z i) := by
    intro p q hp
    have h := key_inj L z (a₁ := (.inr i, p)) (a₂ := (.inr i, q)) hp
    exact congrArg Prod.snd h
  exact ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : ℤ × ℤ => gaussianReal 0 1) hi⟩

theorem exterior_limit (z : ℤ) {σ : ℝ} (hσ : 1/2 < σ) (i : Fin L) :
    Tendsto (fun s : Finset Idx => eLpNorm (fun ω => (∑ p ∈ s, coeff σ i p * ω (ray z i p)) -
      (project L z σ ω).2 i) 2 μ) atTop (𝓝 0) := by
  apply (l2_limit (coeff_sum hσ i)).congr
  intro s
  exact (eLpNorm_comp_measurePreserving (p := 2)
    ((measurable_trunc (coeff σ i) s).sub (measurable_value _)).aestronglyMeasurable
    (ray_preserving z i)).symm

end
end InfiniteExterior
