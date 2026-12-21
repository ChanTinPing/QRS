module

public import SATEnergyTableComparison
@[expose] public section

/-! The tag charge is paid once per reported socket.  The same signed
unit charges occur on vertices and on edges, under the same likelihood. -/
noncomputable section
open scoped Classical Topology ENNReal
open Finset MeasureTheory Response.SATGraph Filter Real
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge Reveal
variable {I : Type} [Fintype I] {d n : ℕ} {Γ : SignedReports d}
  {K : HalfReader d} {m a : I → ℝ}
set_option maxHeartbeats 600000

def tagLog (s : Bool) (j : L d) : ℝ := log (tagMass (d:=d) s (tag s j)).toReal

def coin (Γ : SignedReports d) (side : Fin n → Bool) (x : Trial n (Q d))
    (w : Fin n → L d) (b : Fin n → Bool) : ℝ :=
  singleDifference Γ side x w b + ∑ k,tagLog (side k) (w k)

def hiddenPrice (j : L d) : ℝ := tagLog true j + tagLog false j - log (portPrior j)

def damage (h : CountableFixed d Γ) (K : HalfReader d) (side : Fin n → Bool)
    (W : I → Fin n → L d) (a : I → ℝ) :=
  |actualInfo h side W a - inputInfo K side W a|

theorem compare_edge (h : CountableFixed d Γ) (j : I → L d) (hj : Function.Injective j)
    (hl : ∀ i,a i ≠ 0 → portPrior (j i) ≠ 0)
    {x : Trial 2 (Q d)} {b : I → Fin 2 → Bool}
    (hm : Matches x K edgeSide (fun i => dup d (j i)) b m a) :
    (∑ i,a i * coin Γ edgeSide x (dup d (j i)) (b i)) + x.price b m + hrow a ≤
      (∑ i,a i * (edgePrice Γ (j i) + hiddenPrice (j i))) +
      damage h K edgeSide (fun i => dup d (j i)) a := by
  have h₁ := edge_local h j hj hm.nn hm.one hl
  have h₂ := (abs_sub_le_iff.mp (hm.comparison h le_rfl)).2
  have h₃ (j : L d) : ∑ k,tagLog (edgeSide k) (dup d j k) = tagLog true j + tagLog false j := by
    rw [Fin.sum_univ_two]
    rfl
  unfold damage coin hiddenPrice
  simp_rw [h₃,mul_add,mul_sub,mul_add,sum_add_distrib,sum_sub_distrib,sum_add_distrib]
  simp_rw [mul_sub,sum_sub_distrib] at h₁
  linarith only [h₁,h₂]

theorem compare_star (h : CountableBayes d Γ) (hf : FreshTags) (s : Bool) (t : PublicType)
    (W : I → words d t) (ℓ : Fin t.1 → Tag d (!s))
    (hl : ∀ i,a i ≠ 0 → raw d s t (W i) ≠ 0)
    (ht : ∀ i,a i ≠ 0 → tags (!s) (W i) = ℓ)
    (hr : 0 < (typeRate d s t * ∏ i,tagMass (d:=d) (!s) (ℓ i)).toReal)
    {x : Trial t.1 (Q d)} {b : I → Fin t.1 → Bool}
    (hm : Matches x K (up s t) W b m a) :
    (∑ i,a i * (starPrice Γ s t (W i) - log (typeRate d s t).toReal)) ≤
      (∑ i,a i * coin Γ (up s t) x (W i) (b i)) + x.price b m + damage h.fixed K (up s t) W a := by
  have h₁ := star_local h hf s t W ℓ hm.nn hm.one hl ht hr
  have h₂ := (abs_sub_le_iff.mp (hm.comparison h.fixed le_rfl)).1
  rw [ENNReal.toReal_mul, ENNReal.toReal_prod] at hr h₁
  obtain ⟨htp,hpr⟩ := mul_ne_zero_iff.mp hr.ne'
  rw [log_mul htp hpr, log_prod (fun i hi => (prod_ne_zero_iff.mp hpr) i hi)] at h₁
  have h₃ : (∑ i,a i * (∑ k,tagLog (up s t k) (W i k))) =
      ∑ k,log (tagMass (d:=d) (!s) (ℓ k)).toReal := by
    conv_rhs => rw [← one_mul (∑ k,log (tagMass (d:=d) (!s) (ℓ k)).toReal), ← hm.one, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : a i = 0
    · simp [hi]
    refine congrArg (a i * ·) (sum_congr rfl fun k _ => ?_)
    change log (tagMass (d:=d) (!s) (tags (!s) (W i) k)).toReal = _
    rw [ht i hi]
  unfold damage coin
  simp_rw [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  rw [←sum_mul,hm.one,one_mul,h₃]
  linarith only [h₁,h₂]

#print axioms compare_edge
#print axioms compare_star
end Response.SATModel.ReverseReport.Cavity
