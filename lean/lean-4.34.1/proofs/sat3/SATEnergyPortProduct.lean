module

public import SATEnergyRedrawPortAvg
public import SATEnergyCountableFixed
@[expose] public section

/-! One incoming probability factor per non-entrance slot. The extra
copy of the entrance report on the full product contributes exactly one. -/
noncomputable section
open scoped Classical
open Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph
namespace Response.SATModel.ReverseReport.PortHead
variable {A X : Type} [Fintype A] [Fintype X] {n : ℕ}
    (μ : Probe.Law X) (w : X → Fin n → A) (p : Probe.Law A) (i : Fin n)

def punctured (x : X) (k : Fin n) (q : SimplexRow A) : ℝ :=
  if k=i then (1 : ℝ) else q.val (w x k) / p.w (w x k)

omit [Fintype X] in
theorem punctured_cont (x : X) (k : Fin n) : Continuous (punctured w p i x k) := by
  unfold punctured
  by_cases h : k=i
  · simp only [h,ite_true]; exact continuous_const
  · simp only [h,ite_false]
    exact (SimplexRow.continuous_at _).div_const _

omit [Fintype X] in
theorem punctured_nn (x : X) (k : Fin n) (q : SimplexRow A) :
    0 ≤ punctured w p i x k q := by
  unfold punctured
  split
  · exact zero_le_one
  · exact div_nonneg (q.property.1 _) (p.nonneg _)

def likelihood (q : Fin n → SimplexRow A) (x : X) : ℝ :=
  ∏ k, punctured w p i x k (q k)

omit [Fintype X] in
theorem likelihood_cont (x : X) : Continuous (fun q => likelihood w p i q x) :=
  continuous_finsetProd _ fun k _ => (punctured_cont w p i x k).comp (continuous_apply k)

omit [Fintype X] in
theorem likelihood_nn (q : Fin n → SimplexRow A) (x : X) : 0 ≤ likelihood w p i q x :=
  prod_nonneg fun k _ => punctured_nn w p i x k (q k)

omit [Fintype X] in
theorem likelihood_product (q : Fin n → SimplexRow A) (x : X) :
    likelihood w p i q x = ∏ k : OtherSlots i, (q k.val).val (w x k.val) / p.w (w x k.val) := by
  rw [← prod_subtype (univ.erase i) (fun k => by simp) (fun k => (q k).val (w x k) / p.w (w x k))]
  unfold likelihood
  rw [← mul_prod_erase _ _ (mem_univ i)]
  simp only [punctured,ite_true,one_mul]
  refine prod_congr rfl fun k hk => ?_
  exact ite_eq_right (mem_erase.mp hk).1

theorem norm_cont : Continuous (fun q => avg μ (likelihood w p i q)) :=
  continuous_avg μ (fun x q => likelihood w p i q x) (likelihood_cont w p i)

theorem norm_one (v : ProbabilityMeasure (SimplexRow A))
    (hb : ∀ a, (∫ q,q.val a ∂(v : Measure (SimplexRow A))) = p.w a)
    (hp : ∀ a, 0 < p.w a) :
    (∫ q,avg μ (likelihood w p i q) ∂Measure.pi (fun _ => (v : Measure _))) = 1 := by
  have h1 (x : X) (k : Fin n) :
      (∫ q,punctured w p i x k q ∂(v : Measure (SimplexRow A))) = 1 := by
    by_cases h : k=i
    · simp [punctured,h]
    · simp only [punctured,h,ite_false,integral_div,hb,div_self (hp _).ne']
  unfold avg
  have hi (x : X) : Integrable (fun q => μ.w x * likelihood w p i q x)
      (Measure.pi (fun _ : Fin n => (v : Measure _))) :=
    (likelihood_cont w p i x).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) |>.const_mul _
  rw [integral_finsetSum _ (fun x _ => hi x)]
  refine Eq.trans (sum_congr rfl ?_) μ.total
  intro x _
  unfold likelihood
  rw [integral_const_mul,integral_fintype_prod_eq_prod (punctured w p i x)]
  simp only [h1,prod_const_one,mul_one]

theorem read_as_likelihood (f : UnitTest A) (x : Fin n → SimplexRow A) :
    fromWords μ w p i f x = f.project μ (fun z => w z i) (likelihood w p i x) := by
  unfold fromWords
  apply congrArg (f.project _ _)
  funext z
  refine prod_congr rfl fun k _ => ?_
  by_cases h : k=i <;> simp [punctured,h]

theorem read_cont (f : UnitTest A) :
    Continuous (fromWords μ w p i f) := by
  apply continuous_by_cost (fun x y => 3 * avg μ (fun z =>
    |likelihood w p i x z - likelihood w p i y z|))
  · intro y
    exact continuous_const.mul (continuous_avg μ
      (fun z x => |likelihood w p i x z - likelihood w p i y z|)
      (fun z => ((likelihood_cont w p i z).sub continuous_const).abs))
  · intro x; simp [avg]
  · intro x y
    rw [read_as_likelihood,read_as_likelihood]
    exact f.project_lip μ (fun z => w z i) (likelihood_nn w p i x) (likelihood_nn w p i y)

#print axioms norm_one
#print axioms read_cont
end Response.SATModel.ReverseReport.PortHead
