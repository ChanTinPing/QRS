module

public import ERPathBound
@[expose] public section

/-! A one-sided cost test for residual paths. Its hypotheses involve
one star, one terminal payment, and a positive transfer on functions
of a single half-edge label. No radius-dependent tolerance is needed. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe PortPool
open scoped Classical Topology

variable {d : ℝ} {k l : ℕ} {A J : Type} [Fintype A]
    (hd : 0 < d) (π : Stars l A k)
    (rev : A → A) (send : A → Option (Fin k)) (side : A → J)

def terminalRead (a : A) :=
  palm hd π (fun j w => ∑ b, if (w b).tag = rev a then (j.val:ℝ) else 0)

def spending (f : J → ℝ) :=
  palm hd π (fun _ w => ∑ b, liftMass rev send side f (w b).tag)

def OneSide (C ρ : ℝ) :=
  (∃ f : J → ℝ, (∀ i, 0 ≤ f i) ∧ spending hd π rev send side f ≤ C ∧
    ∀ a, emptyPort rev send a → terminalRead hd π rev a ≤ supply hd π a * f (side a)) ∧
  ∀ f : J → ℝ, (∀ i, 0 ≤ f i) → ∃ g : J → ℝ, (∀ i, 0 ≤ g i) ∧
    spending hd π rev send side g ≤ ρ * spending hd π rev send side f ∧
    Pays hd π rev send side f g

theorem control_start (ok : starRules rev send π) {f : J → ℝ} (nf : ∀ i, 0 ≤ f i)
    (endPay : ∀ a, emptyPort rev send a → terminalRead hd π rev a ≤ supply hd π a * f (side a)) :
    Controls π rev send side (iterate hd π rev 1) f := by
  intro j w hw b
  let s := state w b
  have ns := supply_nonneg hd π s.1
  have nn : 0 ≤ liftBound rev send side f s :=
    mul_nonneg (by positivity) (lift_nn rev send side nf _)
  simp only [iterate]
  by_cases active : emptyPort rev send s.1
  swap
  · exact (div_nonpos_of_nonpos_of_nonneg
      (advance_inactive hd π rev send ok _ hw b active) ns).trans nn
  rcases ns.eq_or_lt with hz|pos
  · rw [show supply hd π (state w b).1 = 0 from hz.symm,div_zero]
    exact nn
  change _ / supply hd π s.1 ≤ liftBound _ _ _ _ s
  rw [div_le_iff₀ pos,liftBound,liftMass,ite_eq_left active]
  have first : advance hd π rev (iterate hd π rev 0) s ≤ terminalRead hd π rev s.1 := by
    refine palm_mono _ _ fun t u _ => sum_le_sum fun c _ => ?_
    unfold continueAt
    split
    next a => simp [a.1,iterate]
    split <;> positivity
  refine first.trans ((endPay _ active).trans ?_)
  linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) s.2.card)
    (mul_nonneg ns (nf (side s.1)))]

theorem root_spending {f : J → ℝ} (nf : ∀ i, 0 ≤ f i) {v : Mark A k → ℝ}
    (ctrl : Controls π rev send side v f) :
    pathMass hd π v ≤ ((k:ℝ)+1) * spending hd π rev send side f := by
  rw [spending,← palm_scale]
  apply palm_mono
  intro j w hw
  rw [mul_sum]
  refine sum_le_sum fun b _ => (ctrl j w hw b).trans ?_
  have h : (state w b).2.card ≤ k := (card_le_univ _).trans_eq (Fintype.card_fin _)
  exact mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr h) le_rfl)
    (lift_nn rev send side nf _)

theorem path_bound {C ρ : ℝ} (hn : 0 ≤ ρ) (ok : starRules rev send π)
    (one : OneSide hd π rev send side C ρ) (r : ℕ) :
    pathMass hd π (iterate hd π rev (r+1)) ≤ ((k:ℝ)+1) * (ρ^r * C) := by
  have bound (n : ℕ) : ∃ f : J → ℝ, (∀ i, 0 ≤ f i) ∧
      spending hd π rev send side f ≤ ρ^n * C ∧
      Controls π rev send side (iterate hd π rev (n+1)) f := by
    induction n with
    | zero =>
      obtain ⟨f,nf,cost,stop⟩ := one.1
      exact ⟨f,nf,by simpa using cost,control_start hd π rev send side ok nf stop⟩
    | succ n ih =>
      obtain ⟨f,nf,cost,ctrl⟩ := ih
      obtain ⟨g,ng,low,pay⟩ := one.2 f nf
      refine ⟨g,ng,low.trans ?_,control_step hd π rev send side ok nf ng ctrl pay⟩
      rw [pow_succ',mul_assoc]
      exact mul_le_mul_of_nonneg_left cost hn
  obtain ⟨f,nf,low,ctrl⟩ := bound r
  exact (root_spending hd π rev send side nf ctrl).trans
    (mul_le_mul_of_nonneg_left low (by positivity))

theorem path_of_sides {X Y : ℕ → Type} [∀ l, Fintype (X l)]
    (τ : ∀ l, X l → X l) (P : ∀ l, Stars l (X l) k)
    (out : ∀ l, X l → Option (Fin k)) (key : ∀ l, X l → Y l)
    {C ρ : ℝ} (hn : 0 ≤ ρ) (lt : ρ < 1)
    (legal : ∀ᶠ l in atTop, starRules (τ l) (out l) (P l))
    (ok : ∀ᶠ l in atTop, OneSide hd (P l) (τ l) (out l) (key l) C ρ) :
    PathDecay hd τ P := by
  intro ε he
  have lim := ((tendsto_pow_atTop_nhds_zero_of_lt_one hn lt).mul_const C).const_mul ((k:ℝ)+1)
  rw [zero_mul,mul_zero] at lim
  obtain ⟨n,h⟩ := (lim.eventually (gt_mem_nhds he)).exists
  refine ⟨n+1,?_⟩
  filter_upwards [legal,ok] with l good paid
  exact (path_bound hd (P l) (τ l) (out l) (key l) hn good paid n).trans h.le

#print axioms path_of_sides
end Response.ERLower.Macro
