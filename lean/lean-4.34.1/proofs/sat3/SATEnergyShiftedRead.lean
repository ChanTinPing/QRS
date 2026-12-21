module

public import SATEnergyPortableTest
public import SATReverseActualFiniteWordLimit
@[expose] public section

/-! Adding three times the likelihood makes the perspective monotone in
the *joint* weights. The extra mass will cancel when comparing ±g.
This removes a separate uniform tail estimate from the fixed-point proof. -/
noncomputable section
open scoped Classical NNReal BoundedContinuousFunction
open Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph
namespace Response.SATModel.ReverseReport
variable {A X J W : Type} [Fintype A] [Fintype X] [Fintype W]

def shiftedRead (f : UnitTest A) (a : A → ℝ) : ℝ :=
  (∑ i,a i) * (3 + f.val (fun i => a i / ∑ j,a j))

theorem shifted_as_projection [Nonempty A] (f : UnitTest A) (a : A → ℝ) :
    shiftedRead f a = 3 * ∑ i, a i +
      f.project (Probe.uniform A) id (fun i => Fintype.card A * a i) := by
  have hn : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold shiftedRead UnitTest.project
  simp only [avg,Probe.uniform,atom,id_eq,inv_mul_cancel_left₀ hn,
    mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
  ring

theorem shiftedRead_mono [Nonempty A] (f : UnitTest A) {a b : A → ℝ}
    (ha : ∀ i, 0 ≤ a i) (h : ∀ i, a i ≤ b i) : shiftedRead f a ≤ shiftedRead f b := by
  rw [shifted_as_projection,shifted_as_projection]
  have hn : (0 : ℝ) < Fintype.card A := by positivity
  have hm := f.project_lip (Probe.uniform A) id (L:=fun i => Fintype.card A * a i)
    (R:=fun i => Fintype.card A * b i) (fun i => mul_nonneg hn.le (ha i))
    (fun i => mul_nonneg hn.le ((ha i).trans (h i)))
  have hrew (i : A) : |(Fintype.card A : ℝ)*a i - (Fintype.card A : ℝ)*b i| =
      (Fintype.card A : ℝ)*(b i - a i) := by
    rw [← mul_sub,abs_mul,abs_of_pos hn,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (h i))]
  have hs : avg (Probe.uniform A) (fun i => |(Fintype.card A : ℝ)*a i -
      (Fintype.card A : ℝ)*b i|) = (∑ i,b i) - ∑ i,a i := by
    simp only [avg,Probe.uniform,hrew,inv_mul_cancel_left₀ hn.ne',sum_sub_distrib]
  rw [hs] at hm
  linarith [le_trans (le_abs_self _) hm]

def marginal (μ : Probe.Law X) (r : X → A) (L : X → ℝ) (i : A) : ℝ :=
  avg μ (fun x => L x * (atom (r x)).w i)

theorem shifted_marginal (f : UnitTest A) (t : ℝ) (μ : Probe.Law X) (r : X → A)
    (L : X → ℝ) : shiftedRead f (fun i => t * marginal μ r L i) =
      t * (3 * avg μ L + f.project μ r L) := by
  have hs : ∑ i,marginal μ r L i = avg μ L := by
    simp only [marginal,← SATGraph.avg_sum,← mul_sum,Probe.Law.total,mul_one]
  rw [shiftedRead,← mul_sum,hs,UnitTest.project]
  by_cases ht : t = 0
  · simp [ht]
  simp only [mul_div_mul_left _ _ ht,marginal]
  ring

def headMarginal (e : W → A) (a : W → ℝ≥0) (i : A) : ℝ :=
  ∑ w, if e w=i then (a w : ℝ) else 0

omit [Fintype A] in
theorem headMarginal_nn (e : W → A) (a : W → ℝ≥0) (i : A) : 0 ≤ headMarginal e a i :=
  sum_nonneg fun w _ => by split <;> positivity

theorem shifted_head (f : UnitTest A) (u : A → Option J) (g : CompactPosterior J →ᵇ ℝ)
    (hf : ∀ q : SimplexRow A, 3 + f.val q.val = g (cutRow u q))
    (r : W → J) (e : W → A) (a : W → ℝ≥0) (he : ∀ w, u (e w) = some (r w)) :
    shiftedRead f (headMarginal e a) = finiteLikelihoodWeightedReport r g a := by
  have ht : ∑ i,headMarginal e a i = finiteLikelihoodTotal a := by
    unfold headMarginal finiteLikelihoodTotal
    rw [sum_comm]
    simp
  rw [shiftedRead,ht,finiteLikelihoodWeightedReport]
  by_cases h0 : finiteLikelihoodTotal a = 0
  · simp [h0]
  let q : SimplexRow A := ⟨fun i => headMarginal e a i / finiteLikelihoodTotal a,
    fun i => div_nonneg (headMarginal_nn _ _ _) (finiteLikelihoodTotal_nonneg _),
    by rw [← sum_div,ht,div_self h0]⟩
  have hq : cutRow u q = finiteOutgoingPosterior r a := by
    apply Subtype.ext
    funext j
    apply Subtype.ext
    change fibreWeight u q.val (some j) =
       finiteLikelihoodAt r j a / finiteLikelihoodTotal a
    unfold fibreWeight
    dsimp only [q]
    rw [← sum_div]
    unfold headMarginal finiteLikelihoodAt
    rw [sum_comm]
    simp [he]
  rw [← hq,← hf]

#print axioms shiftedRead_mono
#print axioms shifted_head
end Response.SATModel.ReverseReport
