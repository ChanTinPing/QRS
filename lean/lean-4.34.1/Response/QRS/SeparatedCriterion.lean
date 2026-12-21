module

public import Response.QRS.SeparatedPath
@[expose] public section
open Finset Polynomial
open Response.ER.Probe (Law avg)
open scoped Classical NNReal
noncomputable section
namespace Response.QRS.Separated

variable {J ι κ : Type} {A : J → Type} [Fintype J] [∀ j, Fintype (A j)]
  [Fintype ι] [Fintype κ]

/-- Fixing one inactive coordinate at a time preserves an observable.
This works for dependent alphabets and arbitrary coordinate domains. -/
lemma ignore {P : J → Type} {D : Type} (f : (∀ j,P j) → D) (mark : J → Prop)
    (valid : ∀ j,P j → Prop) (q : ∀ j,P j) (hq : ∀ j, valid j (q j))
    (step : ∀ x, (∀ j, valid j (x j)) → ∀ j, mark j → f x = f (Function.update x j (q j)))
    (x y : ∀ j,P j) (hx : ∀ j, valid j (x j)) (hy : ∀ j, valid j (y j))
    (he : ∀ j, ¬ mark j → x j = y j) : f x = f y := by
  have seen (S : Finset J) (hs : ∀ j ∈ S, mark j)
      (u v : ∀ j,P j) (hu : ∀ j, valid j (u j)) (hv : ∀ j, valid j (v j))
      (eq : ∀ j ∉ S,u j=v j) : f u = f v := by
    induction S using Finset.induction_on generalizing u v with
    | empty => rw [show u = v by funext j;exact eq j (by simp)]
    | @insert j S hj ih =>
      have hm := hs j (by simp)
      have good (w : ∀ j,P j) (hw : ∀ l, valid l (w l)) (l : J) :
          valid l (Function.update w j (q j) l) := by
        by_cases h : l=j
        · subst l;rw [Function.update_self];exact hq _
        · rw [Function.update_of_ne h]; exact hw l
      rw [step u hu _ hm,step v hv _ hm]
      apply ih (fun l hl => hs l (mem_insert_of_mem hl)) _ _ (good _ hu) (good _ hv)
      intro l hl
      by_cases h : l=j
      · subst l;simp
      · rw [Function.update_of_ne h,Function.update_of_ne h]
        exact eq l (by simp [h,hl])
  exact seen (univ.filter mark) (fun j hj => (mem_filter.mp hj).2) x y hx hy
    (fun j hj => he j (by simpa using hj))

omit [∀ j, Fintype (A j)] in
theorem price_ignores {K : Table A κ} (x y : ∀ j, A j)
    (he : ∀ j, Marked K j → x j = y j) : massTotal (K x) = massTotal (K y) := by
  apply ignore (fun a => massTotal (K a)) (fun j => ¬ Marked K j)
    (fun _ _ => True) x (fun _ => trivial) _ x y (fun _ => trivial) (fun _ => trivial)
    (fun j hj => he j (not_not.mp hj))
  intro a _ j hj
  exact Eq.symm (not_not.mp fun h => hj ⟨a,x j,h⟩)

theorem answer_ignores {K : Table A κ} (hk : Live K) {q : Inputs A} (hq : Full q)
    {k : ℕ} (test : ∀ j, Tests K q j k)
    (p r : Inputs A) (hp : Full p) (hr : Full r)
    (he : ∀ j, ¬Marked K j → p j = r j) (b : κ) :
    value K p b / total K p = value K r b / total K r := by
  refine ignore (P:=fun j => Posterior (A j)) (fun x => value K x b / total K x)
    (Marked K) (fun _ u => ∀ a, 0 < u.val a) q hq ?_ p r hp hr he
  intro x hx j hj
  have hg : Full (Function.update x j (q j)) := by
    intro l
    by_cases h : l=j
    · subst l;rw [Function.update_self];exact hq _
    · rw [Function.update_of_ne h];exact hx l
  exact (div_eq_div_iff (total_pos hk hx).ne' (total_pos hk hg).ne').2
    (inactive hk hq hj (test j) x b)

theorem row_match {K : Table A κ} (hk : Live K) {q : Inputs A} (hq : Full q)
    {k : ℕ} (test : ∀ j, Tests K q j k)
    (a a' : ∀ j,A j) (he : ∀ j, ¬Marked K j → a j = a' j) (b : κ) :
    K a b * massTotal (K a') = K a' b * massTotal (K a) := by
  let x := arc q (surface a) q
  let y := arc q (surface a') q
  have wx : Walk x := arc_walk _ _ _
  have wy : Walk y := arc_walk _ _ _
  have wt := ((wx.value K b).mul (wy.total K)).sub ((wy.value K b).mul (wx.total K))
  have hit (t : T) (ht : t.val ∈ Set.Ioo (0:ℝ) 1) :
      value K (x t) b * total K (y t) - value K (y t) b * total K (x t) = 0 := by
    have hx : Full (x t) := arc_full hq _ _ t ht
    have hy : Full (y t) := arc_full hq _ _ t ht
    refine sub_eq_zero.mpr ((div_eq_div_iff (total_pos hk hx).ne' (total_pos hk hy).ne').mp
      (answer_ignores hk hq test _ _ hx hy ?_ b))
    intro j hj
    apply Subtype.ext
    funext i
    simp only [x,y,arc,surface,he j hj]
  have ha := wt.zero hit start
  dsimp only [x,y] at ha
  rw [arc_start,arc_start,total_surface,total_surface,
    show value K (surface a) b = (K a b:ℝ) from at_point _ _ _,
    show value K (surface a') b = (K a' b:ℝ) from at_point _ _ _] at ha
  apply NNReal.eq
  rw [NNReal.coe_mul,NNReal.coe_mul]
  exact sub_eq_zero.mp ha

/-- Mark exactly the slots on which the row sum actually varies.
Zero rows are part of the fee test, and require no division. -/
def Factors (K : Table A κ) : Prop :=
  ∃ F : Table A κ, Stochastic F ∧
    (∀ a b, K a b = massTotal (K a) * F a b) ∧
    (∀ a a', (∀ j, ¬Marked K j → a j = a' j) → F a = F a')

/-- A single full-support prior suffices. Matching just the paid
two-answer agreement on the restricted trials forces the full table
to separate into fee and answer, on disjoint slots. -/
theorem forces_factors {K : Table A κ} (hk : Live K) {q : Inputs A} (hq : Full q)
    {k : ℕ} (test : ∀ j, Tests K q j k) : Factors K := by
  obtain ⟨a₀,b₀,hpos⟩ := show Live K from hk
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
    unfold F
    rw [←mul_div_assoc,eq_div_iff h0.ne',←hp a,mul_comm (massTotal (K a))]
    exact row_match hk hq test a (base a) (fun j hj => by simp [base,hj]) b
  · intro a a' he
    have e : base a = base a' := by
      funext j
      by_cases h : Marked K j
      · simp [base,h]
      · simp [base,h,he j h]
    simp only [F,e]

theorem failure {K : Table A κ} (hk : Live K) {q : Inputs A} (hq : Full q)
    (hf : ¬ Factors K) (k : ℕ) : ∃ j, ¬Tests K q j k := by
  by_contra! h
  exact hf (forces_factors hk hq h)

end Response.QRS.Separated
