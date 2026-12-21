module

public import Response.QRS.SeparatedEquivalence
@[expose] public section

open Finset
open scoped Classical NNReal
noncomputable section
namespace Response.QRS.Separated

variable {J κ : Type} {A : J → Type} [Fintype J] [∀ j, Fintype (A j)] [Fintype κ]

/-- Check the row sums on *all* rows when computing Marked.
For the output compare only positive rows in each fiber. -/
def Rows (K : Table A κ) : Prop :=
  ∀ (a a' : ∀ j, A j), 0 < massTotal (K a) → 0 < massTotal (K a') →
    (∀ j, ¬ Marked K j → a j = a' j) → ∀ b,
      K a b * massTotal (K a') = K a' b * massTotal (K a)

omit [Fintype J] [∀ j, Fintype (A j)] in
lemma Factors.rows {K : Table A κ} (h : Factors K) : Rows K := by
  obtain ⟨F,_,hF,he⟩ := h
  intro a a' _ _ he' b
  rw [hF a b,hF a' b,he _ _ he']
  ring

omit [∀ j, Fintype (A j)] in
/-- Pick one positive row of the original table, copy its marked
letters and normalize. No assumption on the zero rows is needed. -/
theorem Rows.factors {K : Table A κ} (h : Rows K) (hk : Live K) : Factors K := by
  obtain ⟨a₀,b₀,hpos⟩ := hk
  have h0 : 0 < massTotal (K a₀) :=
    hpos.trans_le (single_le_sum (s:=univ) (f:=K a₀) (fun z _ => zero_le) (mem_univ b₀))
  let base (a : ∀ j,A j) : ∀ j,A j := fun j => if Marked K j then a₀ j else a j
  have hp (a) : massTotal (K (base a)) = massTotal (K a₀) :=
    price_ignores (K:=K) _ _ (fun j hj => by simp [base,hj])
  let F : Table A κ := fun a b => K (base a) b / massTotal (K a₀)
  refine ⟨F,?_,?_,?_⟩
  · intro a
    unfold massTotal F
    simp only [div_eq_mul_inv,←sum_mul]
    exact (congrArg (· * (massTotal (K a₀))⁻¹) (hp a)).trans (mul_inv_cancel₀ h0.ne')
  · intro a b
    rcases eq_or_lt_of_le (show 0 ≤ massTotal (K a) from zero_le) with ha|ha
    · have hle : K a b ≤ massTotal (K a) :=
        single_le_sum (s:=univ) (f:=K a) (fun z _ => zero_le) (mem_univ b)
      rw [←ha,zero_mul]
      exact le_antisymm (hle.trans_eq ha.symm) zero_le
    unfold F
    rw [←mul_div_assoc,eq_div_iff h0.ne',←hp a,mul_comm (massTotal (K a))]
    exact h a (base a) ha (by rw [hp]; exact h0) (fun j hj => by simp [base,hj]) b
  · intro a a' he
    have e : base a = base a' := by
      funext j
      by_cases h : Marked K j
      · simp [base,h]
      · simp [base,h,he j h]
    simp only [F,e]

/-- A pure, finite, division-free test for all independent experiments
at any one fixed full-support prior. -/
theorem rows_iff {K : Table A κ} (hK : Live K) {q : Inputs A} (hq : Full q)
    {k : ℕ} (hk : 2 ≤ k) : Rows K ↔ ∀ j, Tests K q j k :=
  (show Rows K ↔ Factors K from ⟨fun h => h.factors hK,Factors.rows⟩).trans
    (factors_iff hK hq hk)

/-- A single conflicting triple yields an obstruction at every finite
order; positivity of the rows is automatic from the conflict. -/
theorem conflict {K : Table A κ} {q : Inputs A} (hq : Full q)
    (a a' : ∀ j, A j) (he : ∀ j, ¬ Marked K j → a j = a' j) (b : κ)
    (hne : K a b * massTotal (K a') ≠ K a' b * massTotal (K a)) (k : ℕ) :
    ∃ j, ¬Tests K q j k := by
  have hk : Live K := by
    by_contra h
    have hz (x : ∀ j,A j) : K x b = 0 :=
      le_antisymm (not_lt.mp (fun hx => h ⟨x,b,hx⟩)) zero_le
    exact hne (by rw [hz,hz,zero_mul,zero_mul])
  by_contra! ht
  exact hne (row_match hk hq ht _ _ he b)


/-- Two bits. Keep matching letters and return their common value. -/
def equalBits : Table (fun _ : Bool => Bool) Bool :=
  fun x b => if x false = b ∧ x true = b then 1 else 0

theorem equalBits_marked (j : Bool) : Marked equalBits j := by
  refine ⟨fun _ => false,true,?_⟩
  cases j <;> simp [massTotal,equalBits]

/-- Despite both pure slices being constant after survival, every
full-support pair of priors fails the restricted agreement test. -/
theorem equalBits_fails {q : Inputs (fun _ : Bool => Bool)} (hq : Full q) (k : ℕ) :
    ∃ j, ¬Tests equalBits q j k := by
  refine conflict hq (fun _ => false) (fun _ => true)
    (fun j hj => (hj (equalBits_marked j)).elim) false ?_ k
  simp [massTotal,equalBits]

/-- Charge the first bit, return the second. -/
def paidBit : Table (fun _ : Bool => Bool) Bool :=
  fun x b => if x false = true ∧ x true = b then 1 else 0

theorem paidBit_rows : Rows paidBit := by
  have h (x : Bool → Bool) :
      massTotal (paidBit x) = if x false then 1 else 0 := by
    cases hx : x false <;> cases hy : x true <;> simp [massTotal,paidBit,hx,hy]
  have ht : ¬ Marked paidBit true := by
    rintro ⟨a,i,hi⟩
    exact hi (by simp [h])
  intro x y hx hy he b
  have xt : x false = true := by
    by_contra hh
    simp [h,hh] at hx
  have yt : y false = true := by
    by_contra hh
    simp [h,hh] at hy
  simp [h,paidBit,xt,yt,he true ht]

end Response.QRS.Separated
