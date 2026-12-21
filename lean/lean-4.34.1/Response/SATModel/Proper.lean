module

public import Response.SATModel.Transfer
@[expose] public section

/-!
Conditioning on proper input. A proper clause has three distinct names.
The key of a clause forgets the permutation of its three *signed*
literals. Requiring distinct keys is sampling without replacement; it is
not enough to exclude identical ordered triples. We give both versions.
-/
noncomputable section
namespace Response.SATModel
open Finset Real Filter
open scoped BigOperators Classical Topology

variable {n m k : ℕ}

def proper (c : Fin k → Lit n) := Function.Injective (fun i => (c i).1)

def clauseKey (c : Clause n) : Finset (Lit n) := univ.image c

def admissible (unique : Bool) (F : Formula n m) : Prop :=
  (∀ i, proper (F i)) ∧ (unique = true → Function.Injective (fun i => clauseKey (F i)))

def conditionMass (unique : Bool) (n m : ℕ) : ℝ :=
  𝔼 F : Formula n m, test (admissible unique F)

def properSat (unique : Bool) (n m : ℕ) : ℝ :=
  (𝔼 F : Formula n m, test (admissible unique F ∧ opt F = 0)) / conditionMass unique n m

private theorem mapped_cons {A B : Type} (f : A → B) (a : A) (s : Fin k → A) :
    (fun i => f (Fin.cons (α := fun _ => A) a s i)) =
      Fin.cons (α := fun _ => B) (f a) (fun i => f (s i)) := by
  funext i
  cases i using Fin.cases <;> simp

private theorem test_imp {P Q : Prop} (h : P → Q) : test P ≤ test Q := by
  by_cases p : P
  · simp [test,p,h p]
  · simpa [test,p] using (test_mem Q).1

private theorem test_exists {A : Type} [Fintype A] (p : A → Prop) :
    test (∃ i, p i) ≤ ∑ i, test (p i) := by
  by_cases h : ∃ i, p i
  · rw [show test (∃ i, p i) = 1 by simp [test,h]]
    obtain ⟨i,hi⟩ := h
    rw [← show test (p i) = 1 by simp [test,hi]]
    exact single_le_sum (fun _ _ => (test_mem _).1) (mem_univ _)
  · rw [show test (∃ i, p i) = 0 by simp [test,h]]
    exact sum_nonneg (fun _ _ => (test_mem _).1)

private theorem old_names (c : Fin k → Lit n) :
    (𝔼 l : Lit n, test (∃ i, l.1 = (c i).1)) ≤ k/n := by
  refine (expect_le_expect fun l _ => test_exists (fun i => l.1 = (c i).1)).trans ?_
  rw [expect_sum_comm]
  simp only [test_name,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

private theorem repeated [NeZero n] (k : ℕ) :
    (𝔼 c : Fin k → Lit n, test (¬ proper c)) ≤ (k:ℝ)*(k-1)/(2*n) := by
  induction k with
  | zero =>
    have h (c : Fin 0 → Lit n) : proper c := fun i => Fin.elim0 i
    simp [test,h]
  | succ k ih =>
    rw [expect_cons,expect_comm]
    calc
      _ ≤ 𝔼 c : Fin k → Lit n, (test (¬ proper c) + k/n) := by
        apply expect_le_expect
        intro c _
        refine le_trans ?_ (add_le_add le_rfl (old_names c))
        rw [← Fintype.expect_const (ι := Lit n) (test (¬ proper c)), ← expect_add_distrib]
        apply expect_le_expect
        intro l _
        by_cases hp : proper c
        · rw [show test (¬ proper c) = 0 by simp [test,hp],zero_add]
          apply test_imp
          unfold proper
          rw [mapped_cons Prod.fst,Fin.cons_injective_iff]
          change ¬(l.1 ∉ Set.range (fun i => (c i).1) ∧ proper c) → _
          simp [hp,Set.mem_range,eq_comm]
        · rw [show test (¬ proper c) = 1 by simp [test,hp]]
          exact (test_mem _).2.trans (le_add_of_nonneg_right (test_mem _).1)
      _ ≤ _ := by
        rw [expect_add_distrib,Fintype.expect_const,Nat.cast_succ]
        apply (add_le_add_left ih _).trans
        exact le_of_eq (by ring)

private theorem duplicate [NeZero n] (c : Clause n) :
    (𝔼 z : Clause n, test (clauseKey z = clauseKey c)) ≤ (3/(n:ℝ))^3 := by
  let p := fun l : Lit n => ∃ i, l.1 = (c i).1
  calc
    _ ≤ 𝔼 z : Clause n, test (∀ j, p (z j)) := by
      apply expect_le_expect
      intro z _
      apply test_imp
      intro h j
      have hc : z j ∈ clauseKey c := h ▸ mem_image_of_mem _ (mem_univ j)
      obtain ⟨i,_,hi⟩ := mem_image.mp hc
      exact ⟨i,congrArg Prod.fst hi.symm⟩
    _ ≤ _ := by
      rw [test_all]
      exact pow_le_pow_left₀ (expect_nonneg fun _ _ => (test_mem _).1)
        (by simpa using old_names c) _

private theorem append_good (hn : 216 ≤ n) (hm : 27*m ≤ n^2) (u : Bool) (F : Formula n m) :
    exp (-(8/n)) * test (admissible u F) ≤
      𝔼 c : Clause n, test (admissible u (insertClause c F)) := by
  let : NeZero n := ⟨by omega⟩
  have hp : (0:ℝ) < n := by positivity
  have hn' : (216:ℝ) ≤ n := by exact_mod_cast hn
  by_cases hf : admissible u F
  · have he : exp (-(8/n)) ≤ 1 - 4/(n:ℝ) := by
      rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
      have hnn : 0 ≤ 1 - 4/(n:ℝ) :=
        sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
      have hle := mul_le_mul_of_nonneg_left (add_one_le_exp (8/(n:ℝ))) hnn
      have hle' : 1 ≤ (1 - 4/(n:ℝ)) * (8/n+1) := by
        field_simp
        linarith
      exact hle'.trans hle
    rw [show test (admissible u F) = 1 by simp [test,hf],mul_one]
    let d := fun (c : Clause n) (i : Fin m) => test (clauseKey c = clauseKey (F i))
    have hstep (c : Clause n) :
        1 - test (¬ proper c) - ∑ i, d c i ≤ test (admissible u (insertClause c F)) := by
      have h0 := (test_mem (admissible u (insertClause c F))).1
      by_cases hc : proper c
      · rw [show test (¬ proper c) = 0 by simp [test,hc],sub_zero]
        by_cases hi : ∃ i, clauseKey c = clauseKey (F i)
        · have hle : 1 ≤ ∑ i, d c i := by
            simpa [hi,test,d] using test_exists (fun i => clauseKey c = clauseKey (F i))
          exact (sub_nonpos.mpr hle).trans h0
        have hn : admissible u (insertClause c F) := by
          constructor
          · simp only [insertClause,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ]
            exact ⟨hc,hf.1⟩
          · intro hu
            unfold insertClause
            rw [mapped_cons clauseKey,Fin.cons_injective_iff]
            exact ⟨by simpa [Set.mem_range,eq_comm] using hi,hf.2 hu⟩
        rw [show test (admissible u (insertClause c F)) = 1 by simp [test,hn]]
        exact sub_le_self _ (sum_nonneg fun _ _ => (test_mem _).1)
      · rw [show test (¬ proper c) = 1 by simp [test,hc],sub_self]
        exact (sub_le_self _ (sum_nonneg fun _ _ => (test_mem _).1)).trans h0
    apply he.trans
    refine le_trans ?_ (expect_le_expect fun c _ => hstep c)
    rw [expect_sub_distrib,expect_sub_distrib,Fintype.expect_const,expect_sum_comm]
    have hstep₁ : (𝔼 c : Clause n, test (¬ proper c)) ≤ 3/n := by
      apply (repeated 3).trans_eq
      norm_num; ring
    have hstep₂ : (∑ i, 𝔼 c : Clause n, d c i) ≤ 1/n := by
      have hd := sum_le_sum (s := univ) fun i _ => duplicate (F i)
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hd
      have hm' : 27*(m:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hm
      apply hd.trans
      field_simp
      linarith
    rw [show 4/(n:ℝ) = 3/n + 1/n by ring]
    linarith only [hstep₁,hstep₂]
  · rw [show test (admissible u F) = 0 by simp [test,hf],mul_zero]
    exact expect_nonneg (fun _ _ => (test_mem _).1)

theorem conditionMass_exp (hn : 216 ≤ n) (hm : 27*m ≤ n^2) (u : Bool) :
    exp (m * (-(8/n))) ≤ conditionMass u n m := by
  induction m with
  | zero =>
    have h (F : Formula n 0) : admissible u F :=
      ⟨fun i => Fin.elim0 i, fun _ _ => Fin.elim0 ‹_›⟩
    simp [test,conditionMass,h]
  | succ m ih =>
    have h : 27*m ≤ n^2 := by omega
    rw [Nat.cast_succ,add_mul,one_mul,add_comm,exp_add]
    refine (mul_le_mul_of_nonneg_left (ih h) (exp_pos _).le).trans ?_
    unfold conditionMass
    rw [expect_cons,expect_comm,mul_expect]
    exact expect_le_expect fun F _ => append_good hn h u F

theorem conditionMass_pos (hn : 216 ≤ n) (hm : 27*m ≤ n^2)
    {C : ℝ} (hC : (m:ℝ) ≤ C*n) (u : Bool) :
    exp (-8*C) ≤ conditionMass u n m := by
  apply le_trans _ (conditionMass_exp hn hm u)
  apply exp_le_exp.mpr
  have hp : 0 < (n:ℝ) := by exact_mod_cast show 0 < n by omega
  field_simp
  linarith

theorem condition_loss (hn : 216 ≤ n) (hm : 27*m ≤ n^2)
    {C : ℝ} (hC : (m:ℝ) ≤ C*n) (u : Bool) (t : ℝ) (ht : t = 0 ∨ t = 1) :
    |properSat u n m - t| ≤ |fixedSat n m - t| / exp (-8*C) := by
  let : NeZero n := ⟨by omega⟩
  let f := fun F : Formula n m => test (admissible u F)
  let g := fun F : Formula n m => test (admissible u F ∧ opt F = 0)
  have hh : 0 < conditionMass u n m := (exp_pos _).trans_le (conditionMass_pos hn hm hC _)
  have le : (𝔼 F, g F) ≤ conditionMass u n m := expect_le_expect fun _ _ => test_imp And.left
  have ge : 0 ≤ (𝔼 F, g F) := expect_nonneg fun _ _ => (test_mem _).1
  have bound : |(𝔼 F, g F) - t * conditionMass u n m| ≤ |fixedSat n m - t| := by
    rcases ht with rfl|rfl
    · rw [zero_mul,sub_zero,sub_zero,abs_of_nonneg ge,abs_of_nonneg (fixedSat_mem m).1]
      unfold fixedSat
      apply expect_le_expect
      intro F _
      by_cases hf : admissible u F <;> by_cases hg : opt F = 0 <;> simp [g,test,hf,hg]
    · rw [one_mul,abs_sub_comm,abs_sub_comm (fixedSat n m),abs_of_nonneg (sub_nonneg.mpr le),
        abs_of_nonneg (sub_nonneg.mpr (fixedSat_mem m).2)]
      change (𝔼 F, f F) - (𝔼 F, g F) ≤ _
      rw [← expect_sub_distrib]
      unfold fixedSat
      rw [← Fintype.expect_const (ι := Formula n m) (1:ℝ), ← expect_sub_distrib]
      apply expect_le_expect
      intro F _
      by_cases hf : admissible u F <;> by_cases hg : opt F = 0 <;> simp [f,g,test,hf,hg]
  unfold properSat
  rw [div_sub' hh.ne',mul_comm (conditionMass u n m) t,abs_div,abs_of_pos hh]
  exact div_le_div₀ (abs_nonneg _) bound (exp_pos _) (conditionMass_pos hn hm hC _)

theorem proper_transfer {m : ℕ → ℕ} {a t : ℝ}
    (hm : Tendsto (fun n => (m n:ℝ) / n) atTop (𝓝 a)) (u : Bool)
    (ht : t = 0 ∨ t = 1) (h : Tendsto (fun n => fixedSat n (m n)) atTop (𝓝 t)) :
    Tendsto (fun n => properSat u n (m n)) atTop (𝓝 t) := by
  have h0 : Tendsto (fun n => |fixedSat n (m n) - t| / exp (-8*(a+1))) atTop (𝓝 0) := by
    simpa using (h.sub (tendsto_const_nhds (x := t))).abs.div_const (exp (-8*(a+1)))
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
  · exact Eventually.of_forall fun _ => abs_nonneg _
  have hf : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 216,hm.eventually (gt_mem_nhds (lt_add_one a)),
    hf.eventually (eventually_ge_atTop (27*(a+1)))] with n hn hm' hc
  have hp : 0 < (n:ℝ) := by exact_mod_cast show 0 < n by omega
  have ha := ((div_lt_iff₀ hp).mp hm').le
  have hb : 27*(m n:ℝ) ≤ (n:ℝ)^2 := by
    have h' := mul_le_mul_of_nonneg_right hc hp.le
    linarith
  exact condition_loss hn (by exact_mod_cast hb) ha u t ht

theorem proper_lower {m : ℕ → ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < 8)
    (hm : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 a))
    (hz : Tendsto (fun n => energy n b) atTop (𝓝 0)) (u : Bool) :
    Tendsto (fun n => properSat u n (m n)) atTop (𝓝 1) :=
  proper_transfer hm u (.inr rfl) (strict_lower ha hab hb hm hz)

#print axioms conditionMass_pos
#print axioms proper_transfer
#print axioms proper_lower

end Response.SATModel
