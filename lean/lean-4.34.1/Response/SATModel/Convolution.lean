module

public import Response.SATModel.Gram
@[expose] public section

/-!
# From finite Gram sums to probability mixtures

The order of averaging matters: the two arguments below are independent
copies of the *same* mixing law. The diagonal is only a comparison bound,
not a replacement for the product law.
-/

noncomputable section
namespace Response.SATModel.Field
open MeasureTheory Finset Real
open SAT (Input)
open scoped BigOperators

section Sample
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {K : X → X → ℝ} {P : X → Prop} {L : X → ℝ}

/-- Empirical replication for a real symmetric Gram comparison.
Only unweighted finite sums on the good support are needed. -/
theorem empirical_nonneg (hp : ∀ᵐ u ∂μ, P u)
    (hK : ∀ u v, K u v = K v u)
    (hint : Integrable (fun p : X × X => K p.1 p.2) (μ.prod μ))
    (hsec : ∀ u, P u → Integrable (K u) μ)
    (hL : Integrable L μ) (hdiag : ∀ u, P u → K u u ≤ L u)
    (hpos : ∀ (n : ℕ) (x : Fin n → X), (∀ i, P (x i)) → 0 ≤ ∑ i, ∑ j, K (x i) (x j)) :
    0 ≤ ∫ u, ∫ v, K u v ∂μ ∂μ := by
  let f := fun u => ∫ v, K u v ∂μ
  let Z := ∫ u, L u ∂μ
  let C := ∫ u, f u ∂μ
  have hf : Integrable f μ := hint.integral_prod_left
  have aux (r n : ℕ) (x : Fin n → X) (hx : ∀ i, P (x i)) :
      0 ≤ (∑ i, ∑ j, K (x i) (x j)) + 2*r * (∑ i, f (x i)) + r*Z + r*((r:ℝ)-1)*C := by
    induction r generalizing n with
    | zero => simpa using hpos n x hx
    | succ r ih =>
      let D := (∑ i, ∑ j, K (x i) (x j)) + 2*r * (∑ i, f (x i)) + r*Z + r*((r:ℝ)-1)*C
      have hn : ∀ᵐ v ∂μ, 0 ≤ D + L v + 2 * (∑ i, K (x i) v) + 2*r * f v := by
        filter_upwards [hp] with v hv
        let y : Fin (n+1) → X := Fin.cons v x
        have hy : ∀ i, P (y i) := by
          intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa [y]
          · simpa [y] using hx j
        have ha := ih (n+1) y hy
        have hs : (∑ i, K v (x i)) = ∑ i, K (x i) v := sum_congr rfl fun i _ => hK _ _
        simp only [Fin.sum_univ_succ,y,Fin.cons_zero,Fin.cons_succ,sum_add_distrib,hs] at ha
        dsimp [D]
        linarith only [ha,hdiag v hv]
      have hi := integral_nonneg_of_ae
        (show 0 ≤ᵐ[μ] fun v => D + L v + 2 * (∑ i, K (x i) v) + 2*r * f v from hn)
      have ht := integrable_finsetSum univ fun i _ => hsec (x i) (hx i)
      have htl : Integrable (fun v => D + L v) μ := (integrable_const D).add hL
      have htc : Integrable (fun v => D + L v + 2 * ∑ i, K (x i) v) μ :=
        htl.add (ht.const_mul 2)
      rw [integral_add htc (hf.const_mul (2*r)),
        integral_add htl (ht.const_mul 2), integral_add (integrable_const D) hL,
        integral_const, probReal_univ,
        one_smul,integral_const_mul,integral_const_mul,
        integral_finsetSum _ (fun i _ => hsec (x i) (hx i))] at hi
      change 0 ≤ D + Z + 2*(∑ i, f (x i)) + 2*r*C at hi
      simp only [Nat.cast_succ]
      dsimp [D] at hi
      linarith only [hi]
  change 0 ≤ C
  by_contra! hn
  obtain ⟨r,hr⟩ := exists_nat_gt (Z / (-C))
  have ht := aux (r+1) 0 Fin.elim0 (fun i => Fin.elim0 i)
  simp only [Finset.univ_eq_empty,sum_empty,mul_zero,zero_add,Nat.cast_succ,
    add_sub_cancel_right] at ht
  have h1 : Z + r*C < 0 := by linarith only [(div_lt_iff₀ (neg_pos.mpr hn)).mp hr]
  have h2 := mul_neg_of_pos_of_neg (show (0:ℝ) < r+1 by positivity) h1
  linarith only [ht,h2]

end Sample

variable {ι : Type} [Fintype ι] {c : ι → ℝ} {x : ι → Input} {u v : Input}

def cross (c : ι → ℝ) (x : ι → Input) (u v : Input) :=
  quad c fun i j => cost 1 (step u (x i)) (step v (x j))

theorem cost_symm (u v : Input) : cost 1 u v = cost 1 v u := by
  unfold cost join
  congr 2
  ring

theorem cross_symm (c : ι → ℝ) (x : ι → Input) (u v : Input) : cross c x u v = cross c x v u := by
  unfold cross quad
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  dsimp only
  rw [cost_symm,mul_comm (c j) (c i)]

theorem cross_combined (hc : ∑ i, c i = 0) (hx : ∀ i, Pos (x i))
    {γ : Type} [Fintype γ] (b : γ → ℝ) (y : γ → Input) (hy : ∀ i, Pos (y i)) :
    0 ≤ ∑ i, ∑ j, b i * b j * cross c x (y i) (y j) := by
  have hb : ∑ i : γ × ι, b i.1 * c i.2 = 0 := by
    simp only [Fintype.sum_prod_type,← mul_sum,hc,mul_zero,sum_const_zero]
  have hn := energy_nonneg hb (x := fun i => step (y i.1) (x i.2))
    (fun i => (hy i.1).step (hx i.2)) (show (1:ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  convert hn using 1
  simp only [cross,quad,energy,Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i' _
  apply sum_congr rfl
  intro j' _
  ring

theorem cross_bound (hc : ∑ i, c i = 0) (hx : ∀ i, Pos (x i)) (hu : Pos u) (hv : Pos v) :
    |cross c x u v| ≤ energy c x 1 := by
  have h (d : ℝ) := cross_combined hc hx ![1,d] ![u,v] (by
    intro i
    fin_cases i
    · exact hu
    · exact hv)
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,cross_symm c x v u] at h
  have hu' : cross c x u u ≤ energy c x 1 := contraction hc hx hu
  have hv' : cross c x v v ≤ energy c x 1 := contraction hc hx hv
  rw [abs_le]
  constructor
  · linarith only [h 1,hu',hv']
  · linarith only [h (-1),hu',hv']

@[fun_prop]
theorem cross_measurable (c : ι → ℝ) (x : ι → Input) :
    Measurable (fun p : Input × Input => cross c x p.1 p.2) := by
  unfold cross quad cost join step SAT.mult
  fun_prop

/-- Contractivity and positivity after independent multiplication in both halves.
There is no integrability assumption on the logarithm of the extra field. -/
theorem averaged (hc : ∑ i, c i = 0) (hx : ∀ i, Pos (x i))
    {μ : Measure Input} [IsProbabilityMeasure μ] (hp : ∀ᵐ u ∂μ, Pos u) :
    (∫ u, ∫ v, cross c x u v ∂μ ∂μ) ∈ Set.Icc (0:ℝ) (energy c x 1) := by
  have hb : ∀ᵐ p ∂(μ.prod μ), ‖cross c x p.1 p.2‖ ≤ energy c x 1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp,Measure.quasiMeasurePreserving_snd.ae hp]
      with p hp hq
    rw [Real.norm_eq_abs]
    exact cross_bound hc hx hp hq
  have hi : Integrable (fun p : Input × Input => cross c x p.1 p.2) (μ.prod μ) :=
    (integrable_const _).mono' (cross_measurable c x).aestronglyMeasurable hb
  constructor
  · apply empirical_nonneg hp (cross_symm c x) hi _ (integrable_const (energy c x 1))
      (fun _ h => contraction hc hx h)
    · intro n p hy
      simpa only [one_mul] using cross_combined hc hx (fun _ => 1) p hy
    · intro u hu
      have hm : Measurable (cross c x u) := by
        unfold cross quad cost join step SAT.mult
        fun_prop
      apply (integrable_const (energy c x 1)).mono' hm.aestronglyMeasurable
      filter_upwards [hp] with v hv
      rw [Real.norm_eq_abs]
      exact cross_bound hc hx hu hv
  · rw [← integral_prod _ hi]
    have h := norm_integral_le_of_norm_le_const hb
    rw [probReal_univ,mul_one,Real.norm_eq_abs] at h
    exact (abs_le.mp h).2

#print axioms averaged

end Response.SATModel.Field
