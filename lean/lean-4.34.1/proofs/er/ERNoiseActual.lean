module

public import ERNoiseGuard
public import ERNoiseWalk
public import Response.SATGraph.Bulk
public import Response.SATGraph.CrossEntropy
@[expose] public section

/-! The deck comparison on the original experiment. A failed
stock test is charged even if the request prefix happens to fit. -/
noncomputable section
namespace Response.ERLower.Noise
open Equiv Finset Response.ER Response.ER.Profile Response.ER.Probe Response.SATGraph Pairing
open Response.Observation
open scoped Classical

variable {A S X : Type} [Fintype A] [Fintype S] [Fintype X] {m h : ℕ} {rev : A → A}
    (hr : Function.Involutive rev) (w : S → A)

def masked (ok : Prop) (f : Graph S → ℝ) (v : Counts A) :=
  if ok then read hr w f v else f (blank rev w).adj

theorem on_prefix (p : Probe.Law A) (ok : Prop) (good : (Fin m → A) → Prop)
    (buf : ∀ r, good r → ok ∧ ∀ a, demand rev (asks rev r) a + 2*h ≤ (blank rev w).stock a)
    {f : Graph S → ℝ} {c : ℝ} (hc : 0 ≤ c) (short : ShortGraph c f) (s : Fin h → A) :
    |avg (iid p (Fin m)) (fun r => orderRead hr w (Sum.elim r s) f) -
      avg (iid p (Fin m)) (fun r => masked hr w ok f (singleCounts (Sum.elim r s)))| ≤
      bad (iid p (Fin m)) good * ((Fintype.card S:ℝ)^2*c) := by
  rw [bad_avg,← scale_right]
  refine (abs_avg_sub _ _ _).trans (Probe.mono _ fun r => ?_)
  by_cases hg : good r
  · rw [ite_eq_left hg,masked,ite_eq_left (buf r hg).1,
      exact_read hr w _ (room w r s (buf r hg).2),sub_self,abs_zero,zero_mul]
  rw [ite_eq_right hg,one_mul,masked]
  split
  · exact fallback hr w hc short r s
  rw [orderRead]
  split
  next y =>
    let μ := uniform (BlankOrder rev w (Sum.elim r s))
    rw [← avg_const μ (f (blank rev w).adj),← avg_const μ ((Fintype.card S:ℝ)^2*c)]
    refine (abs_avg_sub _ _ _).trans (Probe.mono _ fun d => ?_)
    rw [abs_sub_le_iff,sub_le_iff_le_add',sub_le_iff_le_add']
    exact ⟨diameter hc short _ _,diameter hc short _ _⟩
  rw [sub_self,abs_zero]
  positivity

theorem finite (p : Probe.Law A) (q : Probe.Law X) (s : X → Fin h → A)
    (ok : Prop) (good : (Fin m → A) → Prop)
    (buf : ∀ r, good r → ok ∧ ∀ a, demand rev (asks rev r) a + 2*h ≤ (blank rev w).stock a)
    {f : Graph S → ℝ} {c ε D : ℝ} (hc : 0 ≤ c) (short : ShortGraph c f)
    (hp : ∀ a, 0 < p.w a) (he : 0 ≤ ε)
    (ht : ∀ a, 4*c / Real.sqrt (((m:ℝ)+1) * p.w a) ≤ ε)
    (hd : 0 ≤ D) (drift : ok → (∑ a, |centre q (fun x => List.ofFn (s x)) a - h*p.w a|) ≤ D) :
    avg q (fun x => avg (iid p (Fin m)) (fun r => orderRead hr w (Sum.elim r (s x)) f)) ≤
      avg (iid p (Fin m ⊕ Fin h)) (fun t => orderRead hr w t f) +
      (4*c*D + 4*(h:ℝ)^2*ε + 2 * bad (iid p (Fin m)) good * ((Fintype.card S:ℝ)^2*c)) := by
  let realRead (u : Fin h → A) := avg (iid p (Fin m)) (fun r => orderRead hr w (Sum.elim r u) f)
  let deckRead (u : Fin h → A) :=
    avg (iid p (Fin m)) (fun r => masked hr w ok f (singleCounts (Sum.elim r u)))
  let b := bad (iid p (Fin m)) good * ((Fintype.card S:ℝ)^2*c)
  let z := iid p (Fin h)
  have bound (u : Fin h → A) : |realRead u - deckRead u| ≤ b :=
    on_prefix hr w p ok good buf hc short u
  have cmp : avg q (deckRead ∘ s) ≤ avg z deckRead + (4*c*D + 4*(h:ℝ)^2*ε) := by
    by_cases h₁ : ok
    · have h₂ := common hr w p q s hc short hp he ht
      rw [pair_avg] at h₂
      simp only [deckRead,masked,ite_eq_left h₁,Function.comp_def,z]
      exact h₂.trans (add_le_add le_rfl (add_le_add
        (mul_le_mul_of_nonneg_left (drift h₁) (by positivity)) le_rfl))
    simp only [deckRead,masked,ite_eq_right h₁,Function.comp_def,avg_const]
    exact le_add_of_nonneg_right (by positivity)
  have left : |avg q (realRead ∘ s) - avg q (deckRead ∘ s)| ≤ b :=
    (abs_avg_sub q _ _).trans ((Probe.mono q (g:=fun _ => b)
      fun x => bound (s x)).trans_eq (avg_const _ _))
  have right : |avg z realRead - avg z deckRead| ≤ b :=
    (abs_avg_sub z _ _).trans ((Probe.mono z (g:=fun _ => b)
      bound).trans_eq (avg_const _ _))
  rw [pair_avg,show 2 * bad (iid p (Fin m)) good * ((Fintype.card S:ℝ)^2*c) = 2*b by
    unfold b; ring]
  change avg q (realRead ∘ s) ≤ avg z realRead + _
  linarith only [cmp,(abs_le.mp left).2,(abs_le.mp right).1]

#print axioms finite
end Response.ERLower.Noise
