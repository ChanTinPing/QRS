module

public import Response.QRS.Foundation
public import Response.QRS.MomentFinite
@[expose] public section

open Finset
open Response.ER.Probe (Law avg)
open scoped NNReal Classical
noncomputable section
namespace Response.QRS.Separated

variable {J B : Type} {A X Y : J → Type} [Fintype J] [Fintype B]
  [∀ j, Fintype (A j)] [∀ j, Fintype (X j)] [∀ j, Fintype (Y j)]

/-- Independent input records. Dependence among fee-only inputs will be
allowed separately: these can form a single additional, joint record. -/
def independent (μ : ∀ j, Law (X j)) : Law (∀ j, X j) where
  w x := ∏ j, (μ j).w (x j)
  nonneg x := prod_nonneg fun j _ => (μ j).nonneg (x j)
  total := by
    rw [←Fintype.prod_sum (fun j x => (μ j).w x)]
    simp only [Law.total,prod_const_one]

def payload {U : Type} [Fintype U] (p : Posterior U) (a : U) : ℝ≥0 :=
  ⟨p.val a, p.property.1 a⟩

lemma payload_val {U : Type} [Fintype U] (p : Posterior U) (a : U) :
    (payload p a:ℝ) = p.val a := rfl

/-- The answering table is the original QRS table on the effective slots. -/
def response (K : Table A B) (p : ∀ j, X j → Posterior (A j)) (x : ∀ j, X j) : Mass B :=
  evalTable K (fun j a => payload (p j (x j)) a)

def Stochastic (K : Table A B) : Prop := ∀ a, massTotal (K a) = 1

omit [∀ j, Fintype (X j)] in
lemma response_total {K : Table A B} (h : Stochastic K)
    (p : ∀ j, X j → Posterior (A j)) (x : ∀ j, X j) :
    massTotal (response K p x) = 1 := by
  unfold massTotal response evalTable
  rw [sum_comm]
  simp only [←mul_sum,show ∀ a, ∑ b, K a b = 1 from h,mul_one]
  apply NNReal.eq
  simp only [NNReal.coe_sum,NNReal.coe_prod,payload_val,NNReal.coe_one]
  rw [←Fintype.prod_sum (fun j a => (p j (x j)).val a)]
  simp only [show ∀ j, ∑ a, (p j (x j)).val a = 1 from
    fun j => (p j (x j)).property.2, prod_const_one]

/-- Ordered r-copy probability after forgetting the independent records. -/
def words (K : Table A B) (μ : ∀ j, Law (X j)) (p : ∀ j, X j → Posterior (A j))
    {r : ℕ} (w : Fin r → B) : ℝ :=
  avg (independent μ) fun x => ∏ l, (response K p x (w l):ℝ)

omit [Fintype B] in
theorem expand (K : Table A B) (μ : ∀ j, Law (X j)) (p : ∀ j, X j → Posterior (A j))
    {r : ℕ} (w : Fin r → B) :
    words K μ p w =
      ∑ a : Fin r → (∀ j, A j), (∏ l, (K (a l) (w l):ℝ)) *
        ∏ j, avg (μ j) (fun x => ∏ l, (p j x).val (a l j)) := by
  unfold words avg response evalTable
  simp only [NNReal.coe_sum,NNReal.coe_prod,NNReal.coe_mul,payload_val]
  simp_rw [Fintype.prod_sum, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro x _
  simp only [independent,prod_mul_distrib]
  rw [prod_comm (s := (univ:Finset (Fin r))) (t := (univ:Finset J))]
  ring

omit [Fintype B] in
theorem words_eq {K : Table A B} {μ : ∀ j, Law (X j)} {ν : ∀ j, Law (Y j)}
    {p : ∀ j, X j → Posterior (A j)} {q : ∀ j, Y j → Posterior (A j)}
    {k r : ℕ} (h : ∀ j, FiniteMomentMatch k (μ j) (ν j) (p j) (q j))
    (hr : r ≤ k) (w : Fin r → B) :
    words K μ p w = words K ν q w := by
  rw [expand,expand]
  refine sum_congr rfl fun a _ => congrArg (_ * ·) ?_
  exact prod_congr rfl fun j _ => h j r hr (fun l => a l j)

variable {U V : Type} [Fintype U] [Fintype V]

/-- U is the joint record of all the fee-only slots. Its law need not
factor further. Before selection U is independent of the answering slots. -/
def selected (K : Table A B) (μ : ∀ j, Law (X j)) (p : ∀ j, X j → Posterior (A j))
    (η : Law U) (fee : U → ℝ≥0) {r : ℕ} (w : Fin r → B) : ℝ :=
  let y := fun u x b => fee u * response K p x b
  (avg η fun u => avg (independent μ) fun x =>
    (massTotal (y u x):ℝ) * ∏ l, (normalizeMass (y u x) (w l):ℝ)) /
  (avg η fun u => avg (independent μ) fun x => (massTotal (y u x):ℝ))

lemma row_cancel (b : Mass B) (ht : massTotal b = 1) (s : ℝ≥0)
    {r : ℕ} (w : Fin r → B) :
    let y := fun i => s*b i
    (massTotal y:ℝ) * (∏ l, (normalizeMass y (w l):ℝ)) =
      (s:ℝ) * ∏ l, (b (w l):ℝ) := by
  have h : massTotal (fun i => s*b i) = s := by
    unfold massTotal at *
    rw [←mul_sum, ht,mul_one]
  dsimp only
  unfold normalizeMass
  rw [h]
  by_cases hs : s = 0
  · simp [hs]
  simp only [mul_div_cancel_left₀ _ hs]

theorem cancel {K : Table A B} (hK : Stochastic K)
    (μ : ∀ j, Law (X j)) (p : ∀ j, X j → Posterior (A j))
    (η : Law U) (fee : U → ℝ≥0) (hs : 0 < avg η fun u => (fee u:ℝ))
    {r : ℕ} (w : Fin r → B) :
    selected K μ p η fee w = words K μ p w := by
  have ht (u : U) (x : ∀ j, X j) :
      massTotal (fun i => fee u * response K p x i) = fee u := by
    have h := response_total hK p x
    unfold massTotal at *
    rw [←mul_sum,h,mul_one]
  unfold selected
  dsimp only
  simp_rw [row_cancel _ (response_total hK p _) _ w, ht, Response.ER.Probe.avg_const,
    Response.ER.Probe.scale]
  unfold words
  rw [avg]
  simp only [←mul_assoc,←sum_mul]
  exact mul_div_cancel_left₀ _ hs.ne'

theorem closes {K : Table A B} (hK : Stochastic K)
    {μ : ∀ j, Law (X j)} {ν : ∀ j, Law (Y j)}
    {p : ∀ j, X j → Posterior (A j)} {q : ∀ j, Y j → Posterior (A j)}
    {k r : ℕ} (h : ∀ j, FiniteMomentMatch k (μ j) (ν j) (p j) (q j))
    {η : Law U} {θ : Law V} {f : U → ℝ≥0} {g : V → ℝ≥0}
    (hf : 0 < avg η fun u => (f u:ℝ)) (hg : 0 < avg θ fun v => (g v:ℝ))
    (hr : r ≤ k) (w : Fin r → B) :
    selected K μ p η f w = selected K ν q θ g w := by
  rw [cancel hK _ _ _ _ hf, cancel hK _ _ _ _ hg]
  exact words_eq h hr w


variable {C : Type} [Fintype C]

/-- Direct evaluation of a row table after collecting the fee-only
hidden variables in C. The conditional law on C need not be a product. -/
def raw (H : C → Table A B) (p : ∀ j, X j → Posterior (A j))
    (z : U → Posterior C) (u : U) (x : ∀ j, X j) : Mass B :=
  fun b => ∑ c, payload (z u) c * response (H c) p x b

def cost (s : C → ℝ≥0) (z : U → Posterior C) (u : U) :=
  ∑ c, payload (z u) c * s c

omit [Fintype U] [Fintype B] [∀ j, Fintype (X j)] in
theorem factor {H : C → Table A B} {K : Table A B} {s : C → ℝ≥0}
    (split : ∀ c a b, H c a b = s c * K a b)
    (p : ∀ j, X j → Posterior (A j)) (z : U → Posterior C)
    (u : U) (x : ∀ j, X j) :
    raw H p z u x = fun b => cost s z u * response K p x b := by
  funext b
  unfold raw cost
  rw [sum_mul]
  refine sum_congr rfl fun c _ => ?_
  unfold response evalTable
  rw [mul_assoc,mul_sum, mul_sum, mul_sum]
  exact sum_congr rfl fun a _ => by rw [split]; ring

/-- The original, unseparated formula: evaluate H first, then divide
the paid word numerator by the total expected mass. -/
def read (H : C → Table A B) (μ : ∀ j, Law (X j)) (p : ∀ j, X j → Posterior (A j))
    (η : Law U) (z : U → Posterior C) {r : ℕ} (w : Fin r → B) : ℝ :=
  (avg η fun u => avg (independent μ) fun x =>
    (massTotal (raw H p z u x):ℝ) * ∏ l, (normalizeMass (raw H p z u x) (w l):ℝ)) /
  (avg η fun u => avg (independent μ) fun x => (massTotal (raw H p z u x):ℝ))

theorem read_eq {H : C → Table A B} {K : Table A B} {s : C → ℝ≥0}
    (split : ∀ c a b, H c a b = s c * K a b)
    (μ : ∀ j, Law (X j)) (p : ∀ j, X j → Posterior (A j))
    (η : Law U) (z : U → Posterior C) {r : ℕ} (w : Fin r → B) :
    read H μ p η z w = selected K μ p η (cost s z) w := by
  unfold read selected
  simp only [factor split]

/-- Whole-table sufficiency, all independent effective inputs, all
joint fee-only experiments with positive expected fee, all word orders.
Neither individual fees nor the averaged fees need agree. -/
theorem table_closes {H : C → Table A B} {K : Table A B} {s : C → ℝ≥0}
    (split : ∀ c a b, H c a b = s c * K a b) (hK : Stochastic K)
    {μ : ∀ j, Law (X j)} {ν : ∀ j, Law (Y j)}
    {p : ∀ j, X j → Posterior (A j)} {q : ∀ j, Y j → Posterior (A j)}
    {k r : ℕ} (h : ∀ j, FiniteMomentMatch k (μ j) (ν j) (p j) (q j))
    {η : Law U} {θ : Law V} {z : U → Posterior C} {z' : V → Posterior C}
    (hf : 0 < avg η fun u => (cost s z u:ℝ))
    (hg : 0 < avg θ fun v => (cost s z' v:ℝ))
    (hr : r ≤ k) (w : Fin r → B) :
    read H μ p η z w = read H ν q θ z' w := by
  rw [read_eq split,read_eq split]
  exact closes hK h hf hg hr w

end Response.QRS.Separated
