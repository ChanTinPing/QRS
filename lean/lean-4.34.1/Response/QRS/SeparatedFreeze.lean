module

public import Response.QRS.SeparatedGates
public import Response.QRS.SeparatedWitness
@[expose] public section
open Finset Polynomial
open Response.ER.Probe (Law avg)
open scoped Classical NNReal
noncomputable section
namespace Response.QRS.Separated

variable {J ι κ : Type} {A : J → Type} [Fintype J] [∀ j, Fintype (A j)]
  [Fintype ι] [Fintype κ]

abbrev Inputs (A : J → Type) [∀ j, Fintype (A j)] := ∀ j, Posterior (A j)
def Full (p : Inputs A) : Prop := ∀ j a, 0 < (p j).val a

def value (K : Table A κ) (p : Inputs A) (b : κ) : ℝ :=
  ∑ a : (∀ j, A j), (∏ j, (p j).val (a j)) * (K a b:ℝ)

def total (K : Table A κ) (p : Inputs A) : ℝ := ∑ b, value K p b

def Live (K : Table A κ) : Prop := ∃ a b, 0 < K a b

def point (a : ι) : Posterior ι :=
  ⟨fun i => if i=a then 1 else 0, fun i => by dsimp only; split <;> simp, by simp⟩

omit [Fintype κ] in
lemma at_point (K : Table A κ) (a : ∀ j, A j) (b : κ) :
    value K (fun j => point (a j)) b = (K a b:ℝ) := by
  unfold value
  rw [sum_eq_single_of_mem a (mem_univ _) ]
  · simp [point]
  intro x _ h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  rw [prod_eq_zero (mem_univ j) (by simp [point,hj]), zero_mul]

omit [Fintype κ] in
lemma value_nonneg (K : Table A κ) (p : Inputs A) (b : κ) :
    0 ≤ value K p b :=
  sum_nonneg fun a _ => mul_nonneg (prod_nonneg fun j _ =>
    (p j).property.1 (a j)) (K a b).coe_nonneg

omit [Fintype κ] in
lemma value_positive {K : Table A κ} {p : Inputs A} {a : ∀ j, A j} {b : κ}
    (ha : 0 < K a b) (hp : ∀ j, 0 < (p j).val (a j)) :
    0 < value K p b :=
  sum_pos' (fun x _ => mul_nonneg (prod_nonneg fun j _ =>
    (p j).property.1 (x j)) (K x b).coe_nonneg)
    ⟨a,mem_univ _,mul_pos (prod_pos fun j _ => hp j) (show 0 < (K a b:ℝ) from ha)⟩

lemma total_pos {K : Table A κ} (hk : Live K) {p : Inputs A} (hp : Full p) :
    0 < total K p := by
  obtain ⟨a,b,hb⟩ := hk
  exact sum_pos' (fun o _ => value_nonneg _ _ _) ⟨b,mem_univ _,
    value_positive hb (fun j => hp j _)⟩

def freeze (K : Table A κ) (j : J) (p : Inputs A) : MomentWT (A j) κ where
  coef o i := value K (Function.update p j (point i)) o
  nonneg _ _ := value_nonneg _ _ _

omit [Fintype κ] in
lemma live_freeze {K : Table A κ} (hk : Live K) (j : J)
    {p : Inputs A} (hp : Full p) : FeeLive (freeze K j p) := by
  obtain ⟨a,b,hb⟩ := hk
  refine ⟨b,a j,value_positive hb ?_⟩
  intro l
  by_cases hh : l=j
  · subst l; simp [point]
  · rw [Function.update_of_ne hh]
    exact hp l _

omit [Fintype κ] in
lemma freeze_eval (K : Table A κ) (j : J) (p : Inputs A)
    (q : Posterior (A j)) (o : κ) :
    (freeze K j p).out q.val o = value K (Function.update p j q) o := by
  unfold MomentWT.out form freeze
  simp only [value,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single_of_mem (a j) (mem_univ _)]
  · have h (z : Posterior (A j)) :
        (∏ l, (Function.update p j z l).val (a l)) =
        z.val (a j) * ∏ l ∈ univ.erase j, (p l).val (a l) := by
      rw [←mul_prod_erase _ _ (mem_univ j),Function.update_self]
      congr 1
      refine prod_congr rfl fun l hl => ?_
      rw [Function.update_of_ne (mem_erase.mp hl).1]
    rw [h,h]; simp [point];ring
  intro i _ hi
  rw [prod_eq_zero (mem_univ j) (by simp [point,Ne.symm hi]),zero_mul,zero_mul]

lemma freeze_total (K : Table A κ) (j : J) (p : Inputs A)
    (q : Posterior (A j)) :
    (freeze K j p).mass q.val = total K (Function.update p j q) := by
  rw [MomentWT.mass_sum]
  simp only [freeze_eval,total]

end Response.QRS.Separated
