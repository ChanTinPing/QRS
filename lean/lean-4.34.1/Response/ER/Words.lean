import Response.ER.Free
open Finset Real MeasureTheory
noncomputable section
namespace Response.ER
variable {I V : Type} {k : ℕ}

theorem free_start [Fintype V] [DecidableEq V] : freeAt (initial (univ : Solutions V k)) univ 1 := by
  classical
  intro a
  change admitted univ a univ = _
  by_cases h : ∀ i, (a i).Nonempty
  · choose σ hσ using h
    have he : ∃ f ∈ (univ : Solutions V k), ∀ i ∈ (univ : Finset V), f i ∈ a i :=
      ⟨σ,mem_univ _,fun i _ => hσ i⟩
    have hl (i : V) : live (a i) = 1 := by
      have hx : (a i).Nonempty := ⟨_,hσ i⟩
      simp only [live,(card_pos.mpr hx).ne',ite_false]
    simp only [admitted,he,ite_true,hl,prod_const_one,one_mul]
  obtain ⟨i,hi⟩ := not_forall.mp h
  have he : ¬ ∃ f ∈ (univ : Solutions V k), ∀ i ∈ (univ : Finset V), f i ∈ a i := by
    rintro ⟨f,_,hf⟩
    exact hi ⟨_,hf i (mem_univ _)⟩
  have hz : live (a i) = 0 := by simp [live,not_nonempty_iff_eq_empty.mp hi]
  simp only [admitted,he,ite_false,prod_eq_zero (f := fun j => live (a j)) (mem_univ i) hz,mul_zero]

theorem free_end (E : Ensemble V k) {x : ℝ} (h : freeAt E ∅ x) : E.run survives = x := by
  classical
  have he : admitted ∅ (fun _ : V => (univ : State k)) = survives := by
    funext t
    have eq : (∃ σ ∈ t, ∀ i ∈ (∅ : Finset V), σ i ∈ (univ : State k)) ↔ t.Nonempty := by
      simp [Finset.Nonempty]
    unfold admitted survives
    exact if_congr eq rfl rfl
  simpa [he] using h (fun _ => univ)

variable [Fintype I]

def words (r : I → ℝ) (u : I → UnitInterval) : ℕ → (List ℝ → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => ∑ a, r a * words r u n (fun vs => f ((u a).val :: vs))

theorem words_le (r : I → ℝ) (u : I → UnitInterval) (hr : ∑ a, r a = 1)
    (hr' : ∀ a, 0 ≤ r a) (n : ℕ) (f : List ℝ → ℝ)
    (hf : ∀ v : Fin n → UnitInterval, f (inputs v) ∈ Set.Icc (0:ℝ) 1) :
    words r u n f ∈ Set.Icc (0:ℝ) 1 := by
  induction n generalizing f with
  | zero => simpa [words,inputs] using hf (fun _ => origin)
  | succ n ih =>
    have h (a : I) := ih (fun vs => f ((u a).val :: vs)) (fun v => by
      simpa [inputs,List.ofFn_succ] using hf (Fin.cons (u a) v))
    rw [words]
    exact ⟨sum_nonneg (fun a _ => mul_nonneg (hr' a) (h a).1),
      le_trans (sum_le_sum fun a _ => mul_le_of_le_one_right (hr' a) (h a).2) hr.le⟩

def powerMean (k m : ℕ) (d : ℝ) (r : I → ℝ) (u : I → UnitInterval) :=
  ∑' j, poissonMass d j * words r u j (fun vs => (Z k vs)^(alpha m))

theorem power_sum (hk : 2 ≤ k) (m : ℕ) {d : ℝ} (hd : 0 ≤ d)
    {r : I → ℝ} {u : I → UnitInterval} (hr : ∑ a, r a = 1) (hr' : ∀ a, 0 ≤ r a) :
    HasSum (fun j => poissonMass d j * words r u j (fun vs => (Z k vs)^(alpha m)))
      (powerMean k m d r u) := by
  apply Summable.hasSum
  apply Summable.of_norm_bounded (mass_total hd).summable
  intro j
  have hw := words_le r u hr hr' j (fun vs => (Z k vs)^(alpha m)) (fun v =>
    ⟨rpow_nonneg (z_pos hk v).le _,rpow_le_one (z_pos hk v).le
      (bounds hk _ (inputs_mem v)).2.2 (alpha_pos m).le⟩)
  rw [Real.norm_of_nonneg (mul_nonneg (mass_nonneg hd j) hw.1)]
  exact mul_le_of_le_one_right (mass_nonneg hd j) hw.2

variable [DecidableEq V]

theorem power_on_site (hk : 2 ≤ k) {s : Finset V} {i : V} (hi : i ∉ s)
    (r : I → ℝ) (u : I → UnitInterval) (m n : ℕ) (f : Obs V k) (b : ℝ)
    (h : ∀ (E : Ensemble V k) (x : ℝ), 0 ≤ x → freeAt E s x → f E = b * x^(alpha m))
    (E : Ensemble V k) {x : ℝ} (hx : 0 ≤ x) (F : State k → ℝ) (hF : ∀ t, 0 ≤ F t)
    (he : carrying E s i x F) :
    ((vertexAction hk i r u)^n) f E =
      b * x^(alpha m) * words r u n (fun vs => (eval vs F)^(alpha m)) := by
  induction n generalizing E F with
  | zero =>
    rw [pow_zero]
    change f E = _
    rw [h E _ (mul_nonneg hx (hF univ)) (end_mark hi he),words,eval,
      mul_rpow hx (hF _),mul_assoc]
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,words,mul_sum]
    change (∑ a, r a • act (unary hk i (u a))) (((vertexAction hk i r u)^n) f) E = _
    simp only [_root_.sum_apply,_root_.smul_apply,BoundedContinuousFunction.sum_apply,
      BoundedContinuousFunction.smul_apply,smul_eq_mul,act_apply]
    apply sum_congr rfl
    intro a _
    have ht (t : State k) : 0 ≤ step (u a).val F t := by
      apply add_nonneg (mul_nonneg (u a).property.1 (hF _))
      exact mul_nonneg (div_nonneg (sub_nonneg.mpr (u a).property.2) (Nat.cast_nonneg _))
        (sum_nonneg fun c _ => hF _)
    rw [ih _ _ ht (step_mark hk hi he (u a)),mul_left_comm]
    rfl
end Response.ER
