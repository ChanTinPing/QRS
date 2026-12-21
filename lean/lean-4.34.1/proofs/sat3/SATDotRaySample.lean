module

public import SATDotRayCompared
public import SATDotRayColumn
@[expose] public section
open Finset MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Response.SAT.Reflection.Ray
open SATSign.Schur hiding coeff
open Observation
open ER (Law UnitInterval)
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

def acts (M : ChannelLaw) (f : ℕ → ℝ) (s t : ℕ) : ℝ :=
  ∫ z, sample f z.2.val z.1.val s t ∂M.toMeasure

theorem sample_cont (f : ℕ → ℝ) (s t : ℕ) :
    Continuous (fun z : Input => sample f z.2.val z.1.val s t) := by
  unfold sample binTest binMass
  fun_prop

theorem acts_sub (M : ChannelLaw) (f g : ℕ → ℝ) (s t : ℕ) :
    acts M (fun i => f i-g i) s t = acts M f s t - acts M g s t := by
  rw [acts,acts,acts,←integral_sub (compact_int (sample_cont _ _ _))
    (compact_int (sample_cont _ _ _))]
  simp only [sample,binTest,sub_mul,sum_sub_distrib]

theorem sample_pows (p q x : ℝ) (s t : ℕ) :
    sample (fun h => (1-x)^h) p q s t = (1-p*x)^s*(1-q*x)^t := by
  simp only [sample,pow_add,bin_pow_right]
  rw [show (fun i => (1-x)^i*(1-q*x)^t) = (fun i => (1-q*x)^t*(1-x)^i)
    by funext i;ring,bin_pow_right,mul_comm]

theorem sample_int (p q : ℝ) (A : ChannelLaw) (s t : ℕ) :
    sample (fail A 0) p q s t =
      ∫ x, (1-p*x.1.val)^s * (1-q*x.1.val)^t ∂A.toMeasure := by
  have hi (i j : ℕ) : Integrable (fun x : Input => (1-x.1.val)^(i+j))
      A.toMeasure := compact_int (by fun_prop)
  simp_rw [←sample_pows]
  simp only [sample,binTest,fail,pow_zero,one_mul]
  rw [integral_finsetSum _ (by intro i _;exact (integrable_finsetSum _
    (fun j _ => (hi i j).mul_const _)).mul_const _)]
  apply sum_congr rfl
  intro i _
  rw [integral_mul_const,integral_finsetSum _ (fun j _ => (hi i j).mul_const _)]
  simp_rw [integral_mul_const]

theorem sample_merge (A M : ChannelLaw) (h : Live A) (s t : ℕ) :
    fail (merge A M) s t = acts M (fail A 0) s t := by
  obtain ⟨_,_,_,he⟩ := h
  have hM : (merge M A).toMeasure = (coupled M A).map (pairWith mult) := rfl
  have hc : Continuous (fun x : Input => (1-x.2.val)^s * (1-x.1.val)^t) := by fun_prop
  rw [merge_comm,fail,hM,integral_map (pair_cont mult_cont).measurable.aemeasurable
    hc.aestronglyMeasurable,coupled,integral_prod (fun x : Input × Input =>
      (1-(pairWith mult x).2.val)^s * (1-(pairWith mult x).1.val)^t)
      (compact_int (hc.comp (pair_cont mult_cont))),acts]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  dsimp only
  rw [sample_int]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  simp only [pairWith,mult,hx]

def light (M : ChannelLaw) := ∀ n : ℕ, ∑ i ∈ range n, fail M 0 i ≤ 1.41

def gap (A B : ChannelLaw) (d : ℝ) :=
  ∀ n : ℕ, ∑ i ∈ range n, (fail A 0 i - fail B 0 i)^2 ≤ d^2

theorem acts_near (M : ChannelLaw) (h : light M) (n : ℕ) (f : ℕ → ℝ)
    (d : ℝ) (he : ∀ m : ℕ, ∑ i ∈ range m, f i^2 ≤ d^2) :
    charge n (acts M f) ≤ 1.41 * d^2 := by
  refine (charge_Jensen M.toMeasure (fun z => sample f z.2.val z.1.val)
    (sample_cont f) n).trans ?_
  have hi : Integrable (fun z : Input => charge n (sample f z.2.val z.1.val)) M.toMeasure := by
    apply compact_int
    unfold charge sample binTest binMass
    fun_prop
  have hj : Integrable (fun z : Input => geo z.1.val n * d^2) M.toMeasure := by
    apply compact_int
    unfold geo
    fun_prop
  refine (integral_mono hi hj (fun z => sample_near _ _ z.2.property z.1.property n f d he)).trans ?_
  rw [integral_mul_const]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold geo
  rw [integral_finsetSum _ (fun i _ => compact_int (by fun_prop))]
  simpa only [fail,pow_zero,one_mul] using h n

def off (M N A B : ChannelLaw) (s t : ℕ) :=
  propagated M N A s t - propagated M N B s t

theorem off_near (M N A B : ChannelLaw) (hm : light M) (hn : light N)
    (ha : Live A) (hb : Live B) {d : ℝ} (hd : gap A B d) (n : ℕ) :
    charge n (off M N A B) ≤ (2*1.19*d)^2 := by
  let f := fun i => fail A 0 i - fail B 0 i
  have eq (s t : ℕ) : off M N A B s t = acts N f s t - acts M f s t := by
    unfold off propagated deltaF f
    rw [sample_merge A N ha,sample_merge B N hb,sample_merge A M ha,sample_merge B M hb,
      acts_sub,acts_sub]
    ring
  have h₂ : charge n (off M N A B) ≤
      2 * charge n (acts N f) + 2 * charge n (acts M f) := by
    simp only [charge,eq,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    rw [mul_left_comm 2 (Observation.coeff i),mul_left_comm 2 (Observation.coeff i),←mul_add]
    apply mul_le_mul_of_nonneg_left _ (by unfold Observation.coeff;positivity)
    nlinarith only [sq_nonneg (acts N f (i+2) j + acts M f (i+2) j)]
  nlinarith only [h₂,acts_near N hn n f d hd,acts_near M hm n f d hd,sq_nonneg d]

#print axioms off_near
end Response.SAT.Reflection.Ray
