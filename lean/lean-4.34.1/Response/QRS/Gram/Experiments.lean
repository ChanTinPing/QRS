module

public import Response.QRS.Gram.RawConverse
@[expose] public section

/-!
# Conditional selection on one prior fibre

A signed calibrated list has zero vector sum. It can be rescaled to
probability columns before an insertion. Either normalization introduces
two one-end log terms, which vanish by the vector relation.
-/

noncomputable section
namespace Response.QRS.Gram.Probe
open Matrix Real Finset Filter Topology Scale

variable {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι]
variable {A P : Matrix I I ℝ} {C : Matrix J J ℝ} {M : Matrix J I ℝ}
variable {x v : I → ℝ} {s : J → ℝ} {u c : ι → ℝ} {p : ι → I → ℝ}

def calibrated (p : ι → I → ℝ) (c : ι → ℝ) : Prop := ∀ k, ∑ i, c i * p i k = 0

def price (A : Matrix I I ℝ) (x : I → ℝ) (p : ι → I → ℝ) (c : ι → ℝ) :=
  ∑ i, ∑ j, c i * c j * entropy (form A (p i) (p j) / q A x)

theorem column_cancel (h : calibrated p c) (F : ι → ℝ) (A : Matrix I I ℝ) (x : I → ℝ) :
    (∑ i, ∑ j, c i*c j*(form A (p i) (p j) / q A x)*F j) = 0 := by
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  have hx : ∑ i, c i * form A (p i) (p j) = 0 := by
    simp only [form,dotProduct,mul_sum]
    rw [sum_comm]
    exact sum_eq_zero fun k _ => by simp only [←mul_assoc,←sum_mul,h k,zero_mul]
  rw [show (∑ i, c i*c j*(form A (p i) (p j) / q A x)*F j) =
      (∑ i, c i * form A (p i) (p j)) * (c j*F j/q A x) from by
        rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring,hx,zero_mul]

theorem row_cancel (h : calibrated p c) (F : ι → ℝ) (A : Matrix I I ℝ) (x : I → ℝ) :
    (∑ i, ∑ j, c i*c j*(form A (p i) (p j) / q A x)*F i) = 0 := by
  have he := column_cancel h F Aᵀ x
  rw [sum_comm] at he
  have ht (u v : I → ℝ) : form Aᵀ u v = form A v u := by
    rw [form,form,mulVec_transpose,dotProduct_comm,←Matrix.dotProduct_mulVec]
  rw [show q Aᵀ x = q A x from ht x x] at he
  rw [←he]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [ht,mul_comm (c i)]

theorem scaled_price (h : calibrated p c) (A : Matrix I I ℝ) (x : I → ℝ)
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) :
    (∑ i, ∑ j, c i*r i*(c j*r j)*entropy
      ((form A (p i) (p j)/q A x)/(r i*r j))) = price A x p c := by
  have he (w y z : ℝ) (i j : ι) :
      y*r i*(z*r j)*entropy (w/(r i*r j)) =
        y*z*entropy w - y*z*w*log (r i) - y*z*w*log (r j) := by
    by_cases hw : w = 0
    · simp [hw,entropy]
    unfold entropy
    rw [log_div hw (mul_pos (hr i) (hr j)).ne',log_mul (hr i).ne' (hr j).ne']
    have hi := (hr i).ne'
    have hj := (hr j).ne'
    field_simp
    ring
  simp only [he,sum_sub_distrib,row_cancel h,column_cancel h,sub_zero,price]

def weights (M : Matrix J I ℝ) (x : I → ℝ) (p : ι → I → ℝ) (c : ι → ℝ) :=
  fun i => c i * (retained M (p i) / retained M x)

theorem insertion_price (h : calibrated p c) (C : Matrix J J ℝ)
    (hx : 0 < retained M x) (hp : ∀ i, 0 < retained M (p i)) :
    price C (update M x) (update M ∘ p) (weights M x p c) = price (Mᵀ*C*M) x p c := by
  rw [←scaled_price h _ x (fun i => retained M (p i)/retained M x)
    (fun i => div_pos (hp i) hx)]
  have e := normalized_form (M:=M) (C:=C) (r:=1) (B:=Mᵀ*C*M) (one_smul _ _).symm
  unfold price weights q
  simp only [Function.comp_apply]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [show update M x ⬝ᵥ C *ᵥ update M x = form C (update M x) (update M x) from rfl,
    e,e,one_mul,one_mul,div_div_div_comm,div_mul_div_comm (retained M (p i))]
  rfl

def normCol (r : ι → ℝ) (p : ι → I → ℝ) (i : ι) := (r i)⁻¹ • (p i)
def wtCol (r c : ι → ℝ) (i : ι) := c i * r i

theorem normalized_price (h : calibrated p c) (A : Matrix I I ℝ)
    (x : I → ℝ) (r : ι → ℝ) (hr : ∀ i, 0 < r i) :
    price A x (normCol r p) (wtCol r c) = price A x p c := by
  rw [←scaled_price h A x r hr]
  simp only [price,normCol,wtCol,form,mulVec_smul,dotProduct_smul,smul_dotProduct,smul_eq_mul,
    div_eq_mul_inv,mul_inv]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by congr 2; ring

omit [Fintype I] in
theorem normalized_cal (h : calibrated p c) (r : ι → ℝ) (hr : ∀ i, 0 < r i) :
    calibrated (normCol r p) (wtCol r c) := by
  intro j
  rw [←h j]
  apply sum_congr rfl
  intro i _
  simp only [wtCol,normCol,Pi.smul_apply,smul_eq_mul]
  have hi := (hr i).ne'
  field_simp

theorem selected_price (h : calibrated p c) (C : Matrix J J ℝ)
    (hx : 0 < retained M x) (hp : ∀ i, 0 < retained M (p i))
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) :
    price C (update M x) (update M ∘ normCol r p)
      (weights M x (normCol r p) (wtCol r c)) = price (Mᵀ*C*M) x p c := by
  refine (insertion_price (normalized_cal h r hr) C hx ?_).trans (normalized_price h _ x r hr)
  intro i
  simp only [normCol,retained,mulVec_smul,Pi.smul_apply,smul_eq_mul,←mul_sum]
  exact mul_pos (inv_pos.mpr (hr i)) (hp i)

def law (x : I → ℝ) : Prop := (∀ k, 0 < x k) ∧ ∑ k, x k = 1

def experiment (x : I → ℝ) (p : ι → I → ℝ) (w : ι → ℝ) : Prop :=
  (∀ i, law (p i)) ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∀ k, ∑ i, w i * p i k = x k

def extend (y : I → ℝ) (p : ι → I → ℝ) (i : Option ι) := i.elim y p

def fill (r : ℝ) (w : ι → ℝ) (i : Option ι) := i.elim r w

/-- Lift any signed balanced list to the difference of two experiments.
They share one strictly positive extra report. -/
theorem completion (h : calibrated p c) (xp : law x) (pp : ∀ i, law (p i)) :
    ∃ (ε : ℝ) (y : I → ℝ) (w₀ w₁ : Option ι → ℝ), 0 < ε ∧
      experiment x (extend y p) w₀ ∧ experiment x (extend y p) w₁ ∧
      w₁-w₀ = fill 0 (fun i => ε*c i) := by
  have hc : ∑ i, c i = 0 := by
    calc
      _ = ∑ i, ∑ k, c i*p i k := by
        exact sum_congr rfl fun i _ => by rw [←mul_sum,(pp i).2,mul_one]
      _ = 0 := by rw [sum_comm]; exact sum_eq_zero fun k _ => h k
  let W := fun z : ℝ => fun i => z*|c i|
  let E := fun z : ℝ => 1-∑ i, W z i
  let R := fun z : ℝ => fun k => x k - ∑ i, W z i * p i k
  have he : ∀ᶠ z in 𝓝 (0:ℝ), 0 < E z := by
    apply (show ContinuousAt E 0 by unfold E W; fun_prop).eventually
    exact lt_mem_nhds (by simp [E,W])
  have hr : ∀ᶠ z in 𝓝 (0:ℝ), ∀ k, 0 < R z k := by
    rw [eventually_all]
    intro k
    apply (show ContinuousAt (fun z => R z k) 0 by unfold R W; fun_prop).eventually
    exact lt_mem_nhds (by simpa [R,W] using xp.1 k)
  have hp : ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z := self_mem_nhdsWithin
  obtain ⟨ε,hε,hE,hR⟩ := (hp.and ((he.and hr).filter_mono nhdsWithin_le_nhds)).exists
  let y := fun k => R ε k/E ε
  let w := fun i => W ε i + ε*c i
  have hy : law y := by
    refine ⟨fun k => div_pos (hR k) hE,?_⟩
    simp only [y,R,←sum_div,sum_sub_distrib,xp.2]
    rw [sum_comm]
    simp only [←mul_sum,fun i => (pp i).2,mul_one]
    exact div_self hE.ne'
  have py : ∀ i, law (extend y p i) := by rintro (_|i); exact hy; exact pp i
  refine ⟨ε,y,fill (E ε) (W ε),fill (E ε) w,hε,⟨py,?_,?_,?_⟩,⟨py,?_,?_,?_⟩,?_⟩
  · rintro (_|i)
    · exact hE.le
    · exact mul_nonneg hε.le (abs_nonneg _)
  · rw [Fintype.sum_option]
    exact sub_add_cancel 1 _
  · intro k
    rw [Fintype.sum_option]
    change E ε*(R ε k/E ε) + ∑ i, W ε i*p i k = x k
    rw [mul_div_cancel₀ _ hE.ne']
    exact sub_add_cancel _ _
  · rintro (_|i)
    · exact hE.le
    · change ε*|c i|+ε*c i ≥ 0
      rw [←mul_add]
      exact mul_nonneg hε.le (by linarith [neg_le_abs (c i)])
  · rw [Fintype.sum_option]
    change E ε + ∑ i, (W ε i + ε*c i) = 1
    rw [sum_add_distrib,←Finset.mul_sum (f:=c),hc,mul_zero,add_zero]
    exact sub_add_cancel _ _
  · intro k
    rw [Fintype.sum_option]
    change E ε*(R ε k/E ε) + ∑ i, (W ε i+ε*c i)*p i k = x k
    simp only [mul_div_cancel₀ _ hE.ne',add_mul,sum_add_distrib,mul_assoc,←mul_sum,h k,
      mul_zero,add_zero]
    exact sub_add_cancel _ _
  · funext i
    cases i with
    | none => exact sub_self _
    | some i => exact add_sub_cancel_left _ _

def Trials (A : Matrix I I ℝ) (C : Matrix J J ℝ) (M : Matrix J I ℝ) (x : I → ℝ)
    (K : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (p : ι → I → ℝ) (w₀ w₁ : ι → ℝ),
    experiment x p w₀ → experiment x p w₁ →
    price C (update M x) (update M ∘ p) (weights M x p (w₁-w₀)) ≤
      K * price A x p (w₁-w₀)

theorem price_fill (A : Matrix I I ℝ) (p : ι → I → ℝ) (x y : I → ℝ)
    (ε : ℝ) (c : ι → ℝ) :
    price A x (extend y p) (fill 0 (fun i => ε*c i)) = ε^2 * price A x p c := by
  simp only [price,Fintype.sum_option,extend,fill,Option.elim_none,Option.elim_some,
    zero_mul,mul_zero,sum_const_zero,zero_add,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem price_selected_fill (C : Matrix J J ℝ) (M : Matrix J I ℝ) (p : ι → I → ℝ) (x y : I → ℝ)
    (ε : ℝ) (c : ι → ℝ) :
    price C (update M x) (update M ∘ extend y p)
      (weights M x (extend y p) (fill 0 (fun i => ε*c i))) =
    ε^2 * price C (update M x) (update M ∘ p) (weights M x p c) := by
  simp only [price,weights,Function.comp_apply,Fintype.sum_option,extend,fill,Option.elim_none,
    Option.elim_some,zero_mul,mul_zero,sum_const_zero,zero_add,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem Trials.signed {K : ℝ} (h : Trials A C M x K) (xp : law x)
    (pp : ∀ i, law (p i)) (hc : calibrated p c) :
    price C (update M x) (update M ∘ p) (weights M x p c) ≤ K * price A x p c := by
  obtain ⟨ε,y,w₀,w₁,hε,h₀,h₁,he⟩ := completion hc xp pp
  have hi := h _ _ _ _ h₀ h₁
  rw [he,price_fill,price_selected_fill,mul_left_comm K] at hi
  exact le_of_mul_le_mul_left hi (pow_pos hε _)

theorem Trials.pulled {K : ℝ} (h : Trials A C M x K) (xp : law x)
    (pp : ∀ i j, 0 < p i j) (hc : calibrated p c)
    (hx : 0 < retained M x) (hp : ∀ i, 0 < retained M (p i)) :
    price (Mᵀ*C*M) x p c ≤ K * price A x p c := by
  let r := fun i => ∑ j, p i j
  have hne : (univ : Finset I).Nonempty := by
    by_contra he
    have hz := not_nonempty_iff_eq_empty.mp he
    have hh := xp.2
    rw [hz,sum_empty] at hh
    norm_num at hh
  have hr : ∀ i, 0 < r i := fun i => sum_pos (fun j _ => pp i j) hne
  have hl : ∀ i, law (normCol r p i) := by
    intro i
    refine ⟨fun j => mul_pos (inv_pos.mpr (hr i)) (pp i j),?_⟩
    simp only [normCol,Pi.smul_apply,smul_eq_mul,←mul_sum]
    exact inv_mul_cancel₀ (hr i).ne'
  have hi := h.signed xp hl (normalized_cal hc r hr)
  rwa [selected_price hc _ hx hp r hr,normalized_price hc _ _ r hr] at hi

theorem experiment.selected {w : ι → ℝ} (h : experiment x p w)
    (mm : ∀ j k, 0 ≤ M j k) (hx : 0 < retained M x) :
    let d := weights M x p w
    (∀ i, 0 ≤ d i) ∧ (∑ i, d i) = 1 ∧ ∀ j, ∑ i, d i * update M (p i) j = update M x j :=
  response_balance mm p x w (fun i k => ((h.1 i).1 k).le) h.2.1 h.2.2.2 hx

omit [Fintype ι] in
theorem weights_sub (M : Matrix J I ℝ) (x : I → ℝ) (p : ι → I → ℝ) (a b : ι → ℝ) :
    weights M x p (a-b) = weights M x p a - weights M x p b := by
  funext i
  exact sub_mul _ _ _

end Response.QRS.Gram.Probe
#print axioms Response.QRS.Gram.Probe.completion
#print axioms Response.QRS.Gram.Probe.Trials.pulled
