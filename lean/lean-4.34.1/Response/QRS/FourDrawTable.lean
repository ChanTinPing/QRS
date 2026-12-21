module

public import Response.QRS.MinimumWordTable
public import Response.QRS.FourDrawAbsorption
@[expose] public section

/-! Evaluating actual deterministic tables supplies the four laws for
the abstract fourth-degree absorption test. -/

namespace Response.QRS.FourDraw
open Finset
open Response.QRS.Corner

variable {A : Type*} [Fintype A] [DecidableEq A] [Nontrivial A]

noncomputable def tablePush (L : A → A → A) (p q : A → ℝ) (z : A) : ℝ :=
  ∑ x, p x * ∑ y, if L x y = z then q y else 0

omit [Nontrivial A] in
theorem tablePush_swap (L : A → A → A) (p q : A → ℝ) :
    tablePush L p q = tablePush (fun x y => L y x) q p := by
  funext z
  unfold tablePush
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  split <;> simp [mul_comm]

omit [Nontrivial A] in
theorem tablePush_point_left (L : A → A → A) (x : A) (q : A → ℝ) (z : A) :
    tablePush L (point x) q z = ∑ y, if L x y = z then q y else 0 := by
  unfold tablePush
  simp_rw [point,ite_mul,one_mul,zero_mul]
  simp only [sum_ite_eq',mem_univ,ite_true]

omit [Nontrivial A] in
theorem tablePush_point_point (L : A → A → A) (x y : A) :
    tablePush L (point x) (point y) = point (L x y) := by
  funext z
  rw [tablePush_point_left]
  have h (j : A) : (if L x j = z then point y j else 0) =
      if j = y then (if L x j = z then 1 else 0) else 0 := by
    by_cases e : j = y <;> simp [e, point]
  simp_rw [h]
  simp only [sum_ite_eq',mem_univ,ite_true,point]
  simp only [eq_comm]

omit [Nontrivial A] [DecidableEq A] in
theorem uvec_total (a : A) : ∑ x : A, uvec x = 1 := by
  let : Nonempty A := ⟨a⟩
  have hn : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [uvec,sum_const,card_univ,nsmul_eq_mul]
  field_simp

omit [Nontrivial A] in
theorem section_const_uvec (g : A → A) (a : A) (h : Const g) (z : A) :
    (∑ y, if g y = z then uvec y else 0) = point (g a) z := by
  simp only [h _ a, sum_ite_irrel,uvec_total a,sum_const_zero,point,eq_comm]

omit [Nontrivial A] in
theorem section_perm_uvec (g : A → A) (h : Function.Bijective g) (z : A) :
    (∑ y, if g y = z then uvec y else 0) = uvec z := by
  obtain ⟨b,hb⟩ := h.2 z
  simp only [←hb,h.1.eq_iff,sum_ite_eq',mem_univ,ite_true,uvec]

omit [Nontrivial A] in
theorem tablePush_point_uniform (L : A → A → A) (x : A)
    (h : Const (L x) ∨ Function.Bijective (L x)) :
    IsFlat (tablePush L (point x) uvec) := by
  rcases h with h | h
  · exact Or.inr ⟨L x x,funext fun z => (tablePush_point_left ..).trans
      (section_const_uvec (L x) x h z)⟩
  · exact Or.inl (funext fun z => (tablePush_point_left ..).trans (section_perm_uvec (L x) h z))

omit [Nontrivial A] in
theorem tablePush_latin (L : A → A → A) (h : Latin L) :
    tablePush L uvec uvec = uvec := by
  funext z
  simp only [tablePush, section_perm_uvec (L _) (h.1 _) z]
  rw [←sum_mul,uvec_total z,one_mul]


theorem tablePush_absorbing {L : A → A → A} (h : Absorbing L) :
    ∃ a, tablePush L uvec uvec = postAtAbsorber a := by
  obtain ⟨i,j,hi,_,hr,_⟩ := h
  refine ⟨L i j,funext fun z => ?_⟩
  have e (x : A) : (∑ y, if L x y = z then uvec y else 0) =
      if x=i then point (L i j) z else uvec z := by
    by_cases hx : x=i
    · subst x
      rw [ite_eq_left rfl,section_const_uvec _ j hi]
    · rw [ite_eq_right hx,section_perm_uvec _ (hr x hx)]
  simp only [tablePush,e]
  have hsum :
      (∑ x : A, (if x=i then point (L i j) z else uvec z)) =
        (Fintype.card A : ℝ) * uvec z + (point (L i j) z - uvec z) := by
    have ee (x : A) :
        (if x=i then point (L i j) z else uvec z) =
          uvec z + if x=i then point (L i j) z - uvec z else 0 := by
      split <;> ring
    simp only [ee, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
       sum_ite_eq', mem_univ, ite_true]
  change (∑ x, (1/(Fintype.card A : ℝ)) * (if x=i then point (L i j) z else uvec z)) = _
  rw [←mul_sum,hsum]
  simp only [uvec,point,postAtAbsorber]
  have hn : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  split <;> field_simp <;> ring

/-- No hypotheses on local output laws remain once the original
table is compressed and uses both input slots. -/
theorem table_penalty_detect {J : Type*} [Fintype J]
    (L : J → A → A → A) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (ht : ∀ j, RowCol (L j)) (hb : ∀ j, Both (L j)) :
    (∑ j, w j * quadraticPenalty (tablePush (L j)) uvec point) = 0 ↔
      ∀ j, 0 < w j → Latin (L j) := by
  have hclass j := compressed_classification (ht j) (hb j)
  have hf j : tablePush (L j) uvec uvec = uvec ∨
      ∃ a, tablePush (L j) uvec uvec = postAtAbsorber a := by
    rcases hclass j with h | h
    · exact Or.inl (tablePush_latin _ h)
    · exact Or.inr (tablePush_absorbing h)
  rw [penalty_detect _ _ hw
    (fun j x => by rw [tablePush_swap]; exact tablePush_point_uniform _ _ ((ht j).2 x))
    (fun j x => tablePush_point_uniform _ _ ((ht j).1 x))
    (fun j x y => Or.inr ⟨_,tablePush_point_point _ _ _⟩) hf]
  constructor
  · intro h j hj
    rcases hclass j with hh | hh
    · exact hh
    · obtain ⟨a,ha⟩ := tablePush_absorbing hh
      have he := (h j hj).symm.trans ha
      have hp := absorber_penalty_pos a
      rw [←he,penalty_uvec] at hp
      exact (lt_irrefl _ hp).elim
  · exact fun h j hj => tablePush_latin _ (h j hj)


/-- Specialization to the tables actually induced from a typed gate
system, on a least nonconstant word retract. The local response has no
remaining table-law assumptions. Weights may be any nonnegative values. -/
theorem actual_table_penalty_detect {I J : Type*} [Fintype J] {E : I → Type*}
    {G : ∀ i j, (E j → E i) → Prop} {F : Gates E}
    {b : I} {e : A → E b} {h : E b → A}
    (he : Function.LeftInverse h e) (hw : Word G b b (e ∘ h))
    (hm : MinRank G A) (hs : HasSections G F)
    (L : J → A → A → A) (w : J → ℝ) (hpos : ∀ j, 0 ≤ w j)
    (ht : ∀ j, projected G F e h (L j)) (hb : ∀ j, Both (L j)) :
    (∑ j, w j * quadraticPenalty (tablePush (L j)) uvec point) = 0 ↔
      ∀ j, 0 < w j → Latin (L j) :=
  table_penalty_detect L w hpos (fun j => compressed_rows_cols he hw hm hs (ht j)) hb

end Response.QRS.FourDraw
