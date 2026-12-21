module

public import ERReverseSocket
@[expose] public section

/-! Local recursion for the report discrepancy at a supported symbol.
No inverse probability remains in the bound. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe Macro ReportFixed
open scoped Classical

variable {l k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)
    (Γ : Channel (Letters hd hk H)) (fallback : Posterior (Letters hd hk H))
    (hs : Stationary hk H.ν H.U hd H.build)
    (cal : Calibrated Γ (priorTag hd hk H))
    (fix : Γ.toMeasure = macroUpdate hd (actual hd hk H) (reflectTag hd hk H) fallback Γ)

include hs cal fix in
theorem paid_test (a b : Letters hd hk H) (c : ℝ) :
    ∃ f g : Price H.J k l, (∀ t w, |g t w| ≤ 2) ∧
      (∀ t u v, f t u - g t v ≤ ∑ j : OtherPorts t.2,
        charge hd hk H Γ (u j.val).swap (v j.val).swap) ∧
      supply hd (baseStars hk H) a.val * charge hd hk H Γ a.val b.val ≤
        incident hd hk H a.val f - c * incident hd hk H b.val g := by
  let p := priorTag hd hk H
  let R := reflectTag hd hk H
  have pos : ∀ a, 0 < p.w a := Stock.positive hd _
  have sym : ∀ a, p.w (R a) = p.w a :=
    Stock.symmetric hd _ _ (symmetric hk H.ν H.U hd H.build hs)
  choose q bd step eq using fun t : FactoryPort l =>
    finite_test Γ p R (tagWord (actual hd hk H) t.1) t.2 cal sym pos a b c
  obtain ⟨s,h₁,h₂⟩ : ∃ s : ℝ, |s| = 1 ∧ |p.w a - c*p.w b| = s*(p.w a - c*p.w b) := by
    rcases le_total 0 (p.w a - c*p.w b) with h|h
    · exact ⟨1,by norm_num,by rw [abs_of_nonneg h,one_mul]⟩
    exact ⟨-1,by norm_num,by rw [abs_of_nonpos h,neg_one_mul]⟩
  let F : Price H.J k l := fun t => look hd hk H t (q t) (-1)
  let G : Price H.J k l := fun t => look hd hk H t (q t) 1
  refine ⟨fun t w => F t w + s,fun t w => G t w + s,?_,?_,?_⟩
  · intro t w
    have le : |G t w| ≤ 1 := probeLive_bound hd hk H (q t) (bd t) 1 (by norm_num) _
    linarith only [abs_add_le (G t w) s,le,h₁]
  · intro t u v
    rw [add_sub_add_right_eq_sub]
    exact probeLive_step hd hk H Γ (q t) (bd t) (step t)
      (fun j => (u j.val).swap) (fun j => (v j.val).swap)
  have pay := paid_variation cal (pos a) (pos b) c
  rw [fixed_bill hd _ _ Γ fallback fix,h₂] at pay
  have read (t : FactoryPort l) :
      (∫ y, |macroRaw hd (actual hd hk H) R t y a - c * macroRaw hd (actual hd hk H) R t y b|
        ∂(ProbabilityMeasure.pi (fun _ : OtherPorts t.2 => Γ)).toMeasure) =
        starRead hk H.ν H.U (H.build t.1) t.2 a.val (F t) -
        c * starRead hk H.ν H.U (H.build t.1) t.2 b.val (G t) :=
    by
      refine (eq t).trans ?_
      unfold F G
      rw [← live_read hd hk H hs,← live_read hd hk H hs]
      refine congrArg₂ (· - ·) ?_ (congrArg (c * ·) ?_)
      · apply congrArg (avg _)
        funext u
        by_cases e : u t.2 = a <;> simp [e,R]
      · apply congrArg (avg _)
        funext u
        by_cases e : u t.2 = b <;> simp [e,R]
  have mass (z : Letters hd hk H) : p.w z = supply hd (baseStars hk H) z.val :=
    Stock.supply_eq hd _ _
  have rhs : p.w a * variation Γ p a b ≤
      incident hd hk H a.val F - c * incident hd hk H b.val G + s * (p.w a - c * p.w b) := by
    rw [incident,incident,← Probe.scale,← SATGraph.avg_sub]
    exact pay.trans_eq (congrArg (· + s*(p.w a-c*p.w b))
      (sum_congr rfl fun t _ => congrArg (socketWeight hd t * ·) (read t)))
  rw [incident_shift,incident_shift,charge,dite_eq_left a.property,dite_eq_left b.property]
  rw [mass,mass] at rhs
  change supply hd (baseStars hk H) a.val * variation Γ p a b ≤ _
  linarith only [rhs]

include hs cal fix in
theorem charge_step (a b : Letters hd hk H) {c δ : ℝ}
    (cost : Anchored hk H.ν H.U a.val b.val c δ)
    (W : Price H.J k l) (step : ∀ t h w,
      (∑ j : OtherPorts t.2, charge hd hk H Γ
        (replaceParent (H.build t.1) t.2 a.val.2 h w j.val).swap
        (replaceParent (H.build t.1) t.2 b.val.2 h w j.val).swap) ≤
      W t (replaceParent (H.build t.1) t.2 a.val.2 h w)) :
    supply hd (baseStars hk H) a.val * charge hd hk H Γ a.val b.val ≤
      incident hd hk H a.val W + 2 * δ * (H.ν.w a.val.1.1 * deviation (H.U a.val.1.1)) := by
  obtain ⟨f,g,bd,cmp,pay⟩ := paid_test hd hk H Γ fallback hs cal fix a b c
  exact pay.trans (incident_compare hd hk H hs cost f g W bd
    fun t h w => (cmp t _ _).trans (step t h w))

#print axioms charge_step
end Response.ERLower.WordKernel
