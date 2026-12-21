module

public import ERPathEvents
@[expose] public section

/-! A one-sided test function pays for a further residual edge by a
sum of ordered, two-colour, two-port experiments. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe PortPool
open scoped Classical Topology

variable {d : ℝ} {k l : ℕ} {A J : Type} [Fintype A]
    (hd : 0 < d) (π : Stars l A k)
    (rev : A → A) (send : A → Option (Fin k)) (side : A → J)
    (ok : starRules rev send π)

include ok in
theorem advance_inactive (v : Mark A k → ℝ)
    {j w} (hw : (π j).w w ≠ 0) (b)
    (bad : ¬ emptyPort rev send (w b).tag) :
    advance hd π rev v (state w b) ≤ 0 := by
  refine le_trans ?_ (palm_zero hd π).le
  apply palm_mono
  intro t u hu
  refine sum_nonpos fun c _ => ?_
  unfold continueAt
  split
  next h =>
    obtain ⟨hit,L,M,_⟩ := h
    change (u c).tag = rev (w b).tag at hit
    exact (bad ⟨soft_blank π rev send ok _ _ hw b L,hit ▸ soft_blank π rev send ok _ _ hu c M⟩).elim
  exact le_rfl

include ok in
theorem pay_ports {f : J → ℝ} (nf : ∀ i, 0 ≤ f i) {v : Mark A k → ℝ}
    (ctrl : Controls π rev send side v f) (s : Mark A k)
    (j w) (hw : (π j).w w ≠ 0) (b) :
    continueAt rev v s w b ≤
      3 * ∑ x ∈ s.2, ∑ y, pairAt rev side s.1 x y f w b := by
  unfold continueAt
  split
  next hit =>
    refine le_trans ?_ (pay_list rev side nf w b s hit.1 hit.2)
    rw [through,mul_sum]
    refine sum_le_sum fun c _ => (ctrl j w hw c).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h := (ok j w hw).1 c
    by_cases active : emptyPort rev send (w c).tag
    · exact le_of_eq (by simp [liftMass,state,active,h.1.trans active.2])
    by_cases hr : (w c).incoming = none <;> simp [state,liftMass,active,hr,nf]
  exact mul_nonneg (by norm_num)
    (sum_nonneg fun x _ => sum_nonneg fun y _ => pair_nn rev side nf w b s.1 x y)

include ok in
theorem advance_pay {f : J → ℝ} (nf : ∀ i, 0 ≤ f i) {v : Mark A k → ℝ}
    (ctrl : Controls π rev send side v f) (s : Mark A k) :
    advance hd π rev v s ≤
      3 * ∑ x ∈ s.2, ∑ y, pairRead hd π rev side s.1 x y f := by
  have bound (j w) (hw : (π j).w w ≠ 0) :
      (∑ b, continueAt rev v s w b) ≤
        3 * ∑ x ∈ s.2, ∑ y, ∑ b, pairAt rev side s.1 x y f w b := by
    refine (sum_le_sum (s:=univ) (fun b _ => pay_ports π rev send side ok nf ctrl s j w hw b)).trans_eq ?_
    rw [← mul_sum,sum_comm]
    exact congrArg (fun z : ℝ => 3*z) (sum_congr rfl fun _ _ => sum_comm)
  refine (palm_mono hd π (f:=fun _ w => ∑ b, continueAt rev v s w b)
    (g:=fun _ w => 3 * ∑ x ∈ s.2, ∑ y, ∑ b, pairAt rev side s.1 x y f w b) bound).trans_eq ?_
  rw [palm_scale,palm_sum]
  exact congrArg (fun z : ℝ => 3*z) (sum_congr rfl fun x _ =>
    palm_sum hd π univ (fun _ w y => ∑ b, pairAt rev side s.1 x y f w b))

def Pays (f g : J → ℝ) :=
  ∀ a, emptyPort rev send a → ∀ x y, x ≠ y →
    3*k*pairRead hd π rev side a x y f ≤ supply hd π a * g (side a)

include ok in
theorem control_step {n : ℕ} {f g : J → ℝ} (nf : ∀ i, 0 ≤ f i) (ng : ∀ i, 0 ≤ g i)
    (ctrl : Controls π rev send side (iterate hd π rev n) f) (pay : Pays hd π rev send side f g) :
    Controls π rev send side (iterate hd π rev (n+1)) g := by
  intro j w hw b
  let s := state w b
  have ns := supply_nonneg hd π s.1
  have nn : 0 ≤ liftBound rev send side g s :=
    mul_nonneg (by positivity) (lift_nn rev send side ng _)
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
  refine (advance_pay hd π rev send side ok nf ctrl s).trans ?_
  have step (x : Fin k) :
      3 * (∑ y, pairRead hd π rev side s.1 x y f) ≤ supply hd π s.1 * g (side s.1) := by
    have le (y) : 3*k*pairRead hd π rev side s.1 x y f ≤ supply hd π s.1 * g (side s.1) := by
      by_cases h : x = y
      · subst y
        simpa [pairRead,pairAt,palm] using mul_nonneg ns (ng (side s.1))
      exact pay s.1 active x y h
    have sum := sum_le_sum (s:=univ) (fun y _ => le y)
    rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < k by exact_mod_cast Nat.zero_lt_of_lt x.isLt)
    linarith only [sum]
  rw [mul_sum]
  refine (sum_le_sum (s:=s.2) (fun x _ => step x)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  linarith only [mul_nonneg ns (ng (side s.1))]

#print axioms control_step
end Response.ERLower.Macro
