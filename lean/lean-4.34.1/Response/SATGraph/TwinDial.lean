module

public import Response.SATGraph.WholeTray
@[expose] public section

/-!
# Two queries of the identical film

The first carries the measured letter times a multiplier. The second
carries the same value as part of a *larger multiplier*, reading only a
constant on the selected port. Hence both visits may be compared at
the old gallery, even though the two galleries need not themselves
have the same distribution. The blank visit retains mass one: it is
never replaced with a synthetic likelihood.
-/
open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph
namespace Slate.Garden
open Bipartite
open scoped Slate.SlotEquality

variable {A D X Γ : Type} [Fintype A] [Fintype X] [Fintype D]
    {n b m H t : ℕ} [NeZero b] [NeZero H] {d : ℝ}
    {M : Garden A X D b} (B : M.Safe n m H d)
    [Fintype Γ] [Nonempty Γ] [Nonempty A] (loc : Fin n ↪ Γ)


variable [NeZero n] (next : Fin (n+1) ↪ Γ) (c : Bool) (f : UnitTest A)
    (F : Panel.Sensor A) {T : ℕ} {ρ ε C : ℝ}
    (near : (stage B).Near ρ) (hC : 0 ≤ C)
    (norm : ∀ z : Fin (b+b-1) → Bool × A, normalizer (fun x => M.p.w x.2) z ≤ C)
    (he : 0 ≤ ε)

variable {m' H' : ℕ} [NeZero H'] {d' q η δ : ℝ}
    (U : M.Safe (n+1) m' H' d') (hd : m' = m + (b+b-1))
    (coh : ∀ j, loc j = next j.succ)
    (h₀ : 0 < q) (hp : ∀ a, q ≤ M.p.w a)
    (tariff : HoleTariff M.p ((n+1)*b) m' H' (b+b-1) d' η δ)

def tax (Γ : Type) [Fintype Γ] (T : ℕ) (q η δ ε C ρ : ℝ) :=
  5*(4*ε^3)*T*(T*(2/(Fintype.card Γ:ℝ)) + (stage B).stipend (stage U) (b+b-1) q η δ) +
    (4*ε^3*T*(6*b/H)+quoteFee A Γ H b T ε C ρ)

include hd coh h₀ hp tariff in
omit [NeZero n] in
theorem dial_series :
    |tally U next T (fun Y => (Panel.stat c f).val Y * F.val Y) - batchDial B loc next c f F T| ≤
      T*(5*F.cap*(T*(2/(Fintype.card Γ:ℝ)) + (stage B).stipend (stage U) (b+b-1) q η δ)) := by
  rw [tally,batchDial,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g:=fun _ =>
    5*F.cap*(T*(2/(Fintype.card Γ:ℝ)) + (stage B).stipend (stage U) (b+b-1) q η δ)) ?_).trans ?_
  · intro t ht
    have hs : (t:ℝ) ≤ T := by exact_mod_cast (mem_range.mp ht).le
    refine (dial_switch B loc c f F U hd next coh h₀ hp tariff).trans ?_
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right hs (by positivity)) le_rfl)
      (mul_nonneg (by norm_num) F.nn)
  · rw [sum_const,card_range,nsmul_eq_mul]

theorem two_stage {x y z a r t A B : ℝ}
    (ha : 0 ≤ a) (h₁ : |x-y| ≤ t*(5*r*A)) (h₂ : a*|y-z| ≤ r*B) :
    a*|x-z| ≤ r*(5*a*t*A+B) := by
  refine (mul_le_mul_of_nonneg_left (abs_sub_le _ y _) ha).trans ?_
  rw [mul_add]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁ ha) h₂).trans_eq (by ring)

include near hC norm he hd coh h₀ hp tariff in
theorem retain :
    4*ε^3 * |tally U next T (fun Y => (Panel.stat c f).val Y * F.val Y) -
      tally B loc T (fun Y => M.forecast c f Y * F.val Y)| ≤
      F.cap * tax B U Γ T q η δ ε C ρ :=
  two_stage (by positivity) (dial_series B loc next c f F U hd coh h₀ hp tariff)
    (tray_pay B loc next c f F near hC norm he)

include near hC norm he hd coh h₀ hp tariff in
theorem retain_blank :
    4*ε^3 * |tally U next T F.val - tally B loc T F.val| ≤
      F.cap * tax B U Γ T q η δ ε C ρ := by
  have h := dial_series (T:=T) B loc next false (UnitTest.constant A) F U hd coh h₀ hp tariff
  have hc : (fun Y : Panel A => (Panel.stat false (UnitTest.constant A)).val Y * F.val Y) = F.val := by
    funext Y
    simp only [Panel.stat,Panel.read,UnitTest.constant,avg_const,one_mul]
  rw [hc] at h
  exact two_stage (by positivity) h (blank_pay B loc next false F near hC norm he)


end Slate.Garden
end Response.SATGraph
