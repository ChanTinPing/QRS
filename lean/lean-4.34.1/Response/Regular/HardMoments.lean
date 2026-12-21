module

public import Response.Regular.SiteMoments
public import Mathlib.Data.Fintype.Option
@[expose] public section

noncomputable section
namespace Response.Regular

variable {C I : Type*} [Fintype I] [Fintype C] [DecidableEq C] [DecidableEq I]

private theorem sum_hard (h : (I → Option C) → Option C)
    (g : (I → Option C) → ℝ) (soft : ∀ f, h f = none → g f = 0) :
    (∑ f, g f) = ∑ c : C, ∑ f, if h f = some c then g f else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  cases e : h f with
  | none => simp [soft f e]
  | some c => simp

/-- An iid law restricted to valid stars, with Z the validity probability.
Only hard-centre slices can contribute to the singleton counts. -/
theorem hard_moments (p : Option C → ℝ) (π : (I → Option C) → ℝ)
    (h : (I → Option C) → Option C) (J : (I → Option C) → I → Bool)
    {t Z : ℝ} (hp : ∀ a, 0 ≤ p a) (np : ∑ a, p a = 1)
    (uniform : ∀ a, p (some a) = t) (ht : 3*t ≤ 1) (hz : 0 < Z)
    (dom : ∀ f, Z*π f ≤ ∏ i, p (f i))
    (miss : ∀ f c, h f = some c → ∀ i, f i ≠ some c)
    (soft : ∀ f, h f = none → ∀ i, J f i = false)
    (hard : ∀ f i, J f i = true → f i ≠ none)
    (unique : ∀ f i, J f i = true → ∀ j, f j = f i → j = i) :
    let d := Fintype.card I
    let u := t/(1-t)
    let V := Z/(1-t)^d
    (∑ f, π f * marks (J f)) ≤ Fintype.card C * (d*(1-u)^(d-1)/V) ∧
    (∑ f, π f * (marks (J f)*(marks (J f)-1))) ≤
      Fintype.card C * ((d:ℝ)^2*(1-2*u)^(d-2)/V) := by
  intro d u V
  have l : 0 < 1-t := by linarith
  have pv : 0 < V := by unfold V; positivity
  have tu : 2*u ≤ 1 := by
    unfold u
    rw [← mul_div_assoc,div_le_iff₀ l]
    linarith
  have row (c : C) :
      (∑ f, if h f = some c then π f * marks (J f) else 0) ≤ d*(1-u)^(d-1)/V ∧
      (∑ f, if h f = some c then π f * (marks (J f)*(marks (J f)-1)) else 0) ≤
        (d:ℝ)^2*(1-2*u)^(d-2)/V := by
    let q := fun a => (if a = some c then 0 else p a)/(1-t)
    let w := fun f => if h f = some c then π f else 0
    let K := fun f i => if h f = some c then J f i else false
    have qn (a) : 0 ≤ q a := div_nonneg (by split; exact le_rfl; exact hp _) l.le
    have qo : ∑ a, q a = 1 := by
      have e (a) : (if a = some c then 0 else p a) =
          p a - if a = some c then p a else 0 := by split <;> simp
      simp only [q,div_eq_mul_inv,← Finset.sum_mul,e,Finset.sum_sub_distrib,np,Finset.sum_ite_eq',
        Finset.mem_univ,↓reduceIte,uniform,mul_inv_cancel₀ l.ne']
    have pw (f) : V*w f ≤ ∏ i, q (f i) := by
      by_cases g : h f = some c
      · simp only [w,g,↓reduceIte,q,miss f c g,Finset.prod_div_distrib,Finset.prod_const,
          Finset.card_univ,V,d,div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (dom _) (by positivity)
      · simp only [w,g,↓reduceIte,mul_zero]
        exact Finset.prod_nonneg fun i _ => qn _
    have mass (f i) (e : K f i = true) : u ≤ q (f i) := by
      obtain ⟨g,b⟩ := (show h f = some c ∧ J f i = true by simpa [K] using e)
      have m : p (f i) = t := by
        cases k : f i with
        | none => exact (hard f i b k).elim
        | some a => exact uniform _
      simp [q,miss f c g i,m,u]
    have un (f i) (e : K f i = true) : ∀ j, f j = f i → j = i := by
      exact unique f i ((show h f = some c ∧ J f i = true by simpa [K] using e).2)
    have k := site_moments q w K qn qo tu pv pw mass un
    have a (f) (T : ℝ → ℝ) : w f*T (marks (K f)) =
        if h f = some c then π f*T (marks (J f)) else 0 := by
      by_cases e : h f = some c <;> simp [e,K,w]
    simp only [a _ (fun x => x),a _ (fun x => x*(x-1))] at k
    exact k
  constructor
  · rw [sum_hard h _ (by intro f e; simp [marks,soft f e])]
    simpa using Finset.sum_le_sum (s:=Finset.univ) fun c _ => (row c).1
  · rw [sum_hard h _ (by intro f e; simp [marks,soft f e])]
    simpa using Finset.sum_le_sum (s:=Finset.univ) fun c _ => (row c).2

end Response.Regular
