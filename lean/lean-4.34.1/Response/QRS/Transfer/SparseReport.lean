module

public import Response.QRS.Transfer.DyadicReport
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
@[expose] public section

/-!
# An unconditional finite binary compression bound

Carathéodory selects original records, reweighted so that every dyadic
cell keeps its first m+1 moments and mass. The resulting message is
small *before* any continuation is specified. One and the same
(noncomputably selected) compressor works for every finite valid tree.
-/
open scoped NNReal Classical
open Finset Polynomial
noncomputable section
namespace Response.QRS.PaidPath.Dyadic

variable {J m k : ℕ}

/-- A conic sum with a bounded number of original summands, rescaled. -/
theorem sparse_sum {I D : Type} [Fintype I] [Fintype D] (f : I → D → ℝ) :
    ∃ (S : Type) (_ : Fintype S) (u : S → I) (c : S → ℝ≥0),
      Fintype.card S ≤ Fintype.card D + 1 ∧
      (∑ i, f i) = ∑ s, (c s : ℝ) • f (u s) := by
  cases isEmpty_or_nonempty I with
  | inl h => exact ⟨I, inferInstance, id, fun _ => 1, by simp⟩
  | inr h =>
    let N := (Fintype.card I : ℝ)
    have hN : 0 < N := by unfold N; exact_mod_cast Fintype.card_pos (α := I)
    have hc : (∑ i, N⁻¹ • f i) ∈ convexHull ℝ (Set.range f) := by
      apply (convex_convexHull ℝ _).sum_mem
      · exact fun _ _ => inv_nonneg.mpr hN.le
      · rw [sum_const, card_univ, nsmul_eq_mul]
        exact mul_inv_cancel₀ hN.ne'
      · exact fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i)
    obtain ⟨S, inst, z, w, hs, hi, hw, _, he⟩ := eq_pos_convex_span_of_mem_convexHull hc
    choose u hu using fun s : S => hs (Set.mem_range_self s)
    refine ⟨S, inst, u, fun s => ⟨N * w s, (mul_pos hN (hw s)).le⟩, ?_, ?_⟩
    · exact hi.card_le_finrank_succ.trans (Nat.add_le_add_right
        ((Submodule.finrank_le _).trans (Module.finrank_pi ℝ).le) _)
    · have hh := congrArg (fun v => N • v) he
      simp only [smul_sum, smul_smul, mul_inv_cancel₀ hN.ne', one_smul] at hh
      change (∑ i, f i) = ∑ s, (N * w s) • f (u s)
      simpa only [hu] using hh.symm

abbrev Index (J m : ℕ) := Cell J × Fin (m+2)

def feature (m : ℕ) (z : Point J) (a : Index J m) : ℝ :=
  if z.cell = a.1 then (z.t : ℝ) ^ a.2.val else 0

theorem feature_eval (g : Cell J → ℝ[X]) (hd : ∀ i, (g i).natDegree ≤ m+1)
    (z : Point J) :
    (g z.cell).eval (z.t : ℝ) =
      ∑ a : Index J m, (g a.1).coeff a.2.val * feature m z a := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (hd _)), Fintype.sum_prod_type]
  simp only [feature, mul_ite, mul_zero, ← ite_sum_zero, sum_ite_eq, mem_univ, ite_true]
  exact (Fin.sum_univ_eq_sum_range
    (fun j => (g z.cell).coeff j * (z.t : ℝ)^j) (m+2)).symm

theorem feature_match {p p' : Cloud J}
    (h : (∑ i, (p.wt i : ℝ) • feature m (p.val i)) =
      ∑ i, (p'.wt i : ℝ) • feature m (p'.val i)) : Match m p p' := by
  intro g hg
  have e (q : Cloud J) :
      q.sumAt (fun z => (g z.cell).eval (z.t : ℝ)) =
        ∑ a : Index J m, (g a.1).coeff a.2.val *
          (∑ i, (q.wt i : ℝ) • feature m (q.val i)) a := by
    simp only [Cloud.sumAt, feature_eval g hg, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [e p, e p', h]

/-- One can preserve the dyadic polynomial report with this many atoms. -/
def capacity (J m : ℕ) : ℕ := 2 * (J+1) * (m+2) + 1

theorem sparse (p : Cloud J) (m : ℕ) :
    ∃ p' : Cloud J, Fintype.card p'.record ≤ capacity J m ∧ Match m p p' := by
  obtain ⟨S, inst, u, c, hcard, he⟩ :=
    sparse_sum fun i => (p.wt i : ℝ) • feature m (p.val i)
  let p' : Cloud J := ⟨S, fun i => p.val (u i), fun i => c i * p.wt (u i)⟩
  refine ⟨p', ?_, feature_match ?_⟩
  · simpa [p', Index, Cell, capacity] using hcard
  · simpa only [p', NNReal.coe_mul, smul_smul] using he

theorem compress_one (x : Msg Bool) (J m : ℕ) :
    ∃ y : Msg Bool, Fintype.card y.record ≤ capacity J m ∧
      ∀ k : ℕ, Close (k+1) (budget J m k) x.joint y.joint := by
  obtain ⟨p, he, hw⟩ := encode J x
  obtain ⟨p', hc, h⟩ := sparse p m
  refine ⟨p'.atPrior x.prior, hc, ?_⟩
  intro k
  have hh := h.close k (q := x.prior) (by rw [he]) hw
  rw [he] at hh
  exact hh

/-- One compressor works at every node, including leaves. It is chosen
before the continuation, the tree, and even the number of queried
replicas. Its support bound is uniform; its error varies with that number.
The conclusion concerns existence, not executable construction. -/
theorem tree_compressor (J m : ℕ) :
    ∃ C : Msg Bool → Msg Bool,
      (∀ x, Fintype.card (C x).record ≤ capacity J m) ∧
      (∀ t : Tree Bool, Fintype.card (t.approx C).record ≤ capacity J m) ∧
      ∀ (t : Tree Bool), t.Valid →
        (t.approx C).prior = t.eval.prior ∧
        ∀ k : ℕ, (∑ u, |(∑ a, (paid (k+1) (t.eval.joint a) u : ℝ)) -
          ∑ b, (paid (k+1) ((t.approx C).joint b) u : ℝ)|) / 2 ≤
          t.size * budget J m k := by
  choose C hc he using fun x => compress_one x J m
  refine ⟨C, hc, ?_, ?_⟩
  · intro t
    cases t with
    | leaf p => exact hc p
    | fork K l u => exact hc (Msg.join K (l.approx C) (u.approx C))
  · intro t ht
    have cert (k : ℕ) : Tree.Certified (k+1) (budget J m k) C := fun x _ => he x k
    exact ⟨(Tree.root_error (cert 0) t ht).1, fun k => (Tree.root_error (cert k) t ht).2⟩

theorem tuned_budget (d R : ℕ) (hk : k ≤ R) :
    budget (d+2) (4*(R+d+1)) k ≤ (1/2 : ℝ)^d := by
  have h : (5/6 : ℝ)^(4 * (R+d+1)) ≤ (1/2 : ℝ)^(R+d+1) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  have hz : (2 : ℝ)^R * (1/2 : ℝ)^R = 1 := by
    rw [← mul_pow]
    norm_num
  have h₁ : (2 : ℝ)^k * (5/6 : ℝ)^(4 * (R+d+1)) ≤
      (2 : ℝ)^R * (1/2 : ℝ)^(R+d+1) :=
    mul_le_mul (pow_le_pow_right₀ (by norm_num) hk) h (by positivity) (by positivity)
  rw [add_assoc, pow_add (1/2 : ℝ) R, ← mul_assoc, hz, one_mul] at h₁
  unfold budget Binomial.tail cut
  simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  refine le_trans (add_le_add le_rfl h₁) ?_
  rw [pow_add, pow_succ]
  ring_nf
  exact le_rfl

/-- With d bits of local accuracy, one report simultaneously covers
up to R+1 replicas; the root pays at most one 2⁻ᵈ per node. -/
theorem tuned_compressor (d R : ℕ) :
    ∃ C : Msg Bool → Msg Bool,
      (∀ t : Tree Bool, Fintype.card (t.approx C).record ≤
        2 * (d+3) * (4 * (R+d+1) + 2) + 1) ∧
      ∀ (t : Tree Bool), t.Valid →
        (t.approx C).prior = t.eval.prior ∧
        ∀ k : ℕ, k ≤ R → (∑ u, |(∑ a, (paid (k+1) (t.eval.joint a) u : ℝ)) -
          ∑ b, (paid (k+1) ((t.approx C).joint b) u : ℝ)|) / 2 ≤
          t.size * (1/2 : ℝ)^d := by
  obtain ⟨C, _, hc, he⟩ := tree_compressor (d+2) (4*(R+d+1))
  exact ⟨C, hc, fun t ht => ⟨(he t ht).1, fun k hk =>
    ((he t ht).2 k).trans (mul_le_mul_of_nonneg_left (tuned_budget d R hk) (by positivity))⟩⟩

end Response.QRS.PaidPath.Dyadic
