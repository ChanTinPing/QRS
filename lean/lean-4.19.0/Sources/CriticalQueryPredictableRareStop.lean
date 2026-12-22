module

public import CriticalQueryAdaptiveChernoff
@[expose] public section

/-!
# Predictable rare-error union bound without uniform integrability
A small cumulative conditional hazard in probability suffices. A final
cost check can fail on arbitrarily rare paths with arbitrarily large
cost; no expectation estimate on these paths is needed.
-/
namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]

def probability (p : FiniteLaw X) (ev : X → Prop) : ℝ := by
  classical
  exact ∑ x, if ev x then p.mass x else 0

theorem probability_mono (p : FiniteLaw X) (e f : X → Prop)
    (h : ∀ x, e x → f x) : probability p e ≤ probability p f := by
  classical
  unfold probability
  exact sum_le_sum (fun x _ => by
    by_cases he : e x
    · simp [he,h x he]
    · by_cases hf : f x <;> simp [he,hf,p.nonneg x])

theorem probability_union_le (p : FiniteLaw X) (e f : X → Prop) :
    probability p (fun x => e x ∨ f x) ≤ probability p e+probability p f := by
  classical
  unfold probability
  rw [← sum_add_distrib]
  exact sum_le_sum (fun x _ => by
    by_cases he : e x <;> by_cases hf : f x <;> simp [he,hf,p.nonneg x])

theorem probability_const (p : FiniteLaw X) (e : Prop) [Decidable e] :
    probability p (fun _ => e) = if e then 1 else 0 := by
  classical
  by_cases he : e <;> simp [probability,he,p.total]

theorem probability_join (p : FiniteLaw X) (K : X → FiniteLaw Y) (e : X×Y → Prop) :
    probability (join p K) e = ∑ x, p.mass x * probability (K x) (fun y => e (x,y)) := by
  classical
  unfold probability
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  exact sum_congr rfl fun y _ => by by_cases he : e (x,y) <;> simp [join,he]

def anyError (bad : List X → X → Prop) : (n : ℕ) → List X → Path X n → Prop
  | 0,_,_ => False
  | n+1,h,p => bad h p.1 ∨ anyError bad n (p.1::h) p.2

def cumulativeCost (cost : List X → ℝ) : (n : ℕ) → List X → Path X n → ℝ
  | 0,_,_ => 0
  | n+1,h,p => cost h+cumulativeCost cost n (p.1::h) p.2

omit [Fintype X] in
theorem cumulativeCost_nonneg (cost : List X → ℝ) (h0 : ∀ h, 0 ≤ cost h)
    (n : ℕ) (h : List X) (p : Path X n) :
    0 ≤ cumulativeCost cost n h p := by
  induction n generalizing h with
  | zero => exact le_rfl
  | succ n ih => exact add_nonneg (h0 h) (ih (p.1::h) p.2)

/-- A hit on a path whose total predictable hazard is at most b has
probability at most b. The proof pays each conditional hazard before
the next outcome is looked at, including the prospective crossing step. -/
theorem rare_hit_under_budget (K : List X → FiniteLaw X)
    (bad : List X → X → Prop) (cost : List X → ℝ)
    (h0 : ∀ h, 0 ≤ cost h) (hHaz : ∀ h, probability (K h) (bad h) ≤ cost h)
    (n : ℕ) (h : List X) (b : ℝ) (hb : 0 ≤ b) :
    probability (pathLaw K h n)
      (fun w => anyError bad n h w ∧ cumulativeCost cost n h w≤b) ≤ b := by
  classical
  induction n generalizing h b with
  | zero =>
    simpa only [anyError,false_and,probability_const,ite_false] using hb
  | succ n ih =>
    let p := K h
    by_cases hh : cost h ≤ b
    · change probability (join p (fun x => pathLaw K (x::h) n))
        (fun w : X×Path X n => (bad h w.1 ∨ anyError bad n (w.1::h) w.2) ∧
          cost h + cumulativeCost cost n (w.1::h) w.2 ≤ b) ≤ b
      let R := fun x : X => pathLaw K (x::h) n
      have hu := probability_mono (join p R)
        (fun w : X×Path X n => (bad h w.1 ∨ anyError bad n (w.1::h) w.2) ∧
          cost h + cumulativeCost cost n (w.1::h) w.2 ≤ b)
        (fun w : X×Path X n => bad h w.1 ∨
          (anyError bad n (w.1::h) w.2 ∧ cumulativeCost cost n (w.1::h) w.2 ≤ b-cost h))
        (fun w hw => hw.1.elim Or.inl (fun hl => Or.inr ⟨hl,by linarith [hw.2]⟩))
      apply hu.trans
      apply (probability_union_le (join p R) _ _).trans
      rw [probability_join,probability_join]
      have h1 : (∑ x, p.mass x*probability (R x) (fun _ => bad h x)) ≤ cost h := by
        have he : (∑ x, p.mass x*probability (R x) (fun _ => bad h x)) =
            probability p (bad h) := by
          unfold probability
          apply sum_congr rfl
          intro x _
          by_cases hx : bad h x <;> simp [hx,(R x).total]
        exact he.trans_le (hHaz h)
      have h2 : (∑ x, p.mass x*probability (R x)
          (fun z => anyError bad n (x::h) z ∧ cumulativeCost cost n (x::h) z ≤ b-cost h))
          ≤ b-cost h := by
        have hs := sum_le_sum (s := (univ : Finset X)) (fun x _ =>
          mul_le_mul_of_nonneg_left (ih (x::h) (b-cost h) (sub_nonneg.mpr hh)) (p.nonneg x))
        simpa only [← sum_mul, p.total,one_mul] using hs
      linarith
    · have hFalse (w : Path X (n+1)) : ¬
          (anyError bad (n+1) h w ∧ cumulativeCost cost (n+1) h w≤b) := by
        intro hw
        have hz := cumulativeCost_nonneg cost h0 n (w.1::h) w.2
        have hc := hw.2
        change cost h + cumulativeCost cost n (w.1::h) w.2 ≤ b at hc
        exact hh (by linarith)
      unfold probability
      simp only [hFalse,ite_false,sum_const_zero]
      exact hb

theorem rare_hit_le_budget_plus_tail (K : List X → FiniteLaw X)
    (bad : List X → X → Prop) (cost : List X → ℝ)
    (h0 : ∀ h, 0 ≤ cost h) (hHaz : ∀ h, probability (K h) (bad h) ≤ cost h)
    (n : ℕ) (h : List X) (b : ℝ) (hb : 0 ≤ b) :
    probability (pathLaw K h n) (anyError bad n h) ≤
      b+probability (pathLaw K h n) (fun w => b<cumulativeCost cost n h w) := by
  apply (probability_mono _ _
    (fun w => (anyError bad n h w ∧ cumulativeCost cost n h w≤b) ∨
      b<cumulativeCost cost n h w) _).trans
  · apply (probability_union_le _ _ _).trans
    exact add_le_add_left (rare_hit_under_budget K bad cost h0 hHaz n h b hb) _
  · intro w hw
    by_cases hx : cumulativeCost cost n h w≤b
    · exact Or.inl ⟨hw,hx⟩
    · exact Or.inr (lt_of_not_ge hx)

#print axioms rare_hit_under_budget
#print axioms rare_hit_le_budget_plus_tail
end
end JSP960.CriticalQuery.Predictable

