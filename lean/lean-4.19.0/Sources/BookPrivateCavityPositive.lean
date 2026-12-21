module

public import BookPrivateCavityDepth
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory intervalIntegral Set

variable {E T : Type*} [DecidableEq T]

theorem Catalog.pairedOnUnit.hit_zero {C : Catalog (E := E) (T := T)} {hit : E → T → ℝ → ℝ}
    (hr : C.pairedOnUnit hit) (e : E) (a : T) : hit e a 0 = 0 := by
  rw [hr e a 0 ⟨le_rfl, zero_le_one⟩, integral_same]

theorem Catalog.pairedOnUnit.hit_pos {C : Catalog (E := E) (T := T)} {hit : E → T → ℝ → ℝ}
    (hr : C.pairedOnUnit hit) (hc : ∀ e a, Continuous (hit e a))
    (hb : ∀ e a t, t ∈ Icc (0 : ℝ) 1 → 0 ≤ hit e a t ∧ hit e a t ≤ t)
    (e : E) (a : T) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    0 < hit e a t := by
  rw [hr e a t ⟨ht0.le, ht1⟩]
  apply intervalIntegral.integral_pos ht0
  · exact ((continuous_omit C hit hc _ _).mul (continuous_omit C hit hc _ _)).continuousOn
  · intro x hx
    have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.trans ht1⟩
    have hhb (e : E) (a : T) := hb e a x hx'
    exact mul_nonneg (omit_bounds C _ x (fun e a => ⟨(hhb e a).1,(hhb e a).2.trans hx'.2⟩) _ _).1
      (omit_bounds C _ x (fun e a => ⟨(hhb e a).1,(hhb e a).2.trans hx'.2⟩) _ _).1
  · exact ⟨0, ⟨le_rfl, ht0.le⟩, by simp [Catalog.omit, hr.hit_zero]⟩

theorem Catalog.pairedOnUnit.hit_lt_one_at_end {C : Catalog (E := E) (T := T)}
    {hit : E → T → ℝ → ℝ} (hr : C.pairedOnUnit hit) (hc : ∀ e a, Continuous (hit e a))
    (hb : ∀ e a t, t ∈ Icc (0 : ℝ) 1 → 0 ≤ hit e a t ∧ hit e a t ≤ t)
    (e : E) (a : T) (hchild : ((C.offers (C.left e a)).erase a).Nonempty) :
    hit e a 1 < 1 := by
  rw [hr e a 1 ⟨zero_le_one, le_rfl⟩]
  have hCmp (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (r : E) :
      0 ≤ C.omit hit r a x ∧ C.omit hit r a x ≤ 1 :=
    omit_bounds C hit x (fun e a => let h := hb e a x hx; ⟨h.1, h.2.trans hx.2⟩) r a
  have hm := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun x => C.omit hit (C.left e a) a x * C.omit hit (C.right e a) a x)
    (g := fun _ => 1) (zero_lt_one' ℝ)
    ((continuous_omit C hit hc _ _).mul (continuous_omit C hit hc _ _)).continuousOn
    continuousOn_const
    (fun x hx => (mul_le_mul_of_nonneg_right (hCmp x ⟨hx.1.le,hx.2⟩ _).2
        (hCmp x ⟨hx.1.le,hx.2⟩ _).1).trans (by simpa only [one_mul] using (hCmp x ⟨hx.1.le,hx.2⟩ _).2))
  have hstrict : ∃ x ∈ Icc (0 : ℝ) 1,
      C.omit hit (C.left e a) a x * C.omit hit (C.right e a) a x < 1 := by
    rcases hchild with ⟨b,hb'⟩
    let x : ℝ := 1/2
    have hx : x ∈ Icc (0 : ℝ) 1 := by dsimp [x]; norm_num
    have hp := hr.hit_pos hc hb (C.left e a) b (by dsimp [x]; norm_num : 0 < x) hx.2
    have hL : C.omit hit (C.left e a) a x < 1 := by
      unfold Catalog.omit
      rw [← Finset.mul_prod_erase _ _ hb']
      have hpo : (∏ j ∈ ((C.offers (C.left e a)).erase a).erase b,
                       (1 - hit (C.left e a) j x)) ≤ 1 :=
        Finset.prod_le_one₀ (fun j _ => sub_nonneg.mpr ((hb _ j x hx).2.trans hx.2))
          (fun j _ => by linarith [(hb (C.left e a) j x hx).1])
      exact (mul_le_of_le_one_right (sub_nonneg.mpr ((hb _ _ x hx).2.trans hx.2)) hpo).trans_lt (by linarith)
    exact ⟨x, hx, (mul_le_of_le_one_right (hCmp x hx _).1 (hCmp x hx _).2).trans_lt hL⟩
  simpa using hm hstrict

theorem Catalog.pairedOnUnit.survive_pos_on_unit {C : Catalog (E := E) (T := T)}
    {hit : E → T → ℝ → ℝ} (hr : C.pairedOnUnit hit) (hc : ∀ e a, Continuous (hit e a))
    (hb : ∀ e a t, t ∈ Icc (0 : ℝ) 1 → 0 ≤ hit e a t ∧ hit e a t ≤ t)
    (hchild : ∀ e a, a ∈ C.offers e → ((C.offers (C.left e a)).erase a).Nonempty)
    (e : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < C.survive hit e t := by
  apply Finset.prod_pos
  intro a ha
  apply sub_pos.mpr
  rcases lt_or_eq_of_le ht.2 with ht' | rfl
  · exact (hb _ _ _ ht).2.trans_lt ht'
  · exact hr.hit_lt_one_at_end hc hb _ _ (hchild e a ha)

end JSP960.BookPrivateCavity
