module

public import Response.Regular.SoftLines
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C]

theorem jump_identity (v : Labels C → ℝ) (zero : ∑ b, v b = 0)
    (c : Labels C → Option C) (a : Option C) :
    let L := fun i => ∑ b ∈ coordLine c i, v b
    (∑ b, v b * jumpOrder a (c b)) =
      match a with
      | none => ((Fintype.card C:ℝ)-1) * L none
      | some i => -L none - L (some i) := by
  intro L
  have g (i) : L i = ∑ b, if c b = i then v b else 0 := Finset.sum_filter _ _
  cases a with
  | none =>
    have e (b) : v b * jumpOrder none (c b) =
        ((if c b = none then v b else 0)-v b)*((Fintype.card C:ℝ)-1) := by
      cases c b <;> simp [jumpOrder]
      ring
    simp_rw [e]
    rw [← Finset.sum_mul,Finset.sum_sub_distrib,zero,← g]
    ring
  | some i =>
    have e (b) : v b * jumpOrder (some i) (c b) =
        v b - (if c b = none then v b else 0) - (if c b = some i then v b else 0) := by
      cases c b with
      | none => simp [jumpOrder]
      | some j => by_cases h : i = j <;> simp [jumpOrder,h,eq_comm (a:=j)]
    simp_rw [e]
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,zero,← g,← g]
    ring

theorem single_jump {v : Labels C → Labels C → ℝ} {V E : Labels C → ℝ} {ε : ℝ}
    (hk : 1 ≤ (Fintype.card C:ℝ)) (he : 0 ≤ ε) (ep : ε ≤ 1)
    (nn : ∀ a, 0 ≤ V a) (en : ∀ a, 0 ≤ E a) (ev : ∀ a, E a ≤ 2*V a)
    (zero : ∀ a, ∑ b, v a b = 0) (h : SoftLines v V E ε)
    (c : Labels C → Option C) (hc : c = Prod.fst ∨ c = Prod.snd)
    (a u : Labels C) (soft : hardPair u = false) (same : c a = none → u = a) :
    let k := (Fintype.card C:ℝ)
    let z := reciprocalRoot k
    |∑ b, v u b * jumpOrder (c a) (c b)| ≤
      2240*V u + k*(1056*z*V a + 32*ε*E a) := by
  intro k z
  have w := (h u soft).2 c hc
  have l : 0 ≤ k := by positivity
  obtain ⟨g,t,_⟩ := root_scale hk
  have p : 0 ≤ k*(1056*z*V a + 32*ε*E a) := by
    have := nn a
    have := en a
    positivity
  rw [jump_identity _ (zero u)]
  cases e : c a with
  | none =>
    have b := w none
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hk)]
    rw [same e] at b ⊢
    refine le_add_of_nonneg_of_le (mul_nonneg (by norm_num) (nn a)) ?_
    exact mul_le_mul (sub_le_self _ (by norm_num)) b (abs_nonneg _) l
  | some i =>
    refine le_add_of_le_of_nonneg ?_ p
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    linarith only [w none,w (some i),mul_le_mul_of_nonneg_right ep (en u),
      ev u,mul_le_mul_of_nonneg_right t (nn u)]

end Response.Regular
