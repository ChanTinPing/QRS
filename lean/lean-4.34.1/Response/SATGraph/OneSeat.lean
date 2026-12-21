module

public import Response.SATGraph.Forecast
@[expose] public section

/-!
# Integrated response of a single missing role
-/
open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

theorem budget_stream {I : ℕ → Type} [∀ t, Fintype (I t)]
    (q : ∀ t, Probe.Law (I t)) (g h j : ∀ t, I t → ℝ) (T : ℕ)
    {a c d K : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (cost : ∀ t i, |g t i-h t i| ≤ c * (d+j t i))
    (total : a * (∑ t ∈ range T, avg (q t) (j t)) ≤ K) :
    a * |(∑ t ∈ range T, avg (q t) (g t)) - ∑ t ∈ range T, avg (q t) (h t)| ≤ c*(a*T*d+K) := by
  rw [← sum_sub_distrib]
  have hu : |∑ t ∈ range T, (avg (q t) (g t)-avg (q t) (h t))| ≤
      ∑ t ∈ range T, c*(d+avg (q t) (j t)) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro t _
    refine (abs_avg_sub _ _ _).trans ((Probe.mono _ (cost t)).trans_eq ?_)
    rw [Probe.scale,Probe.add,avg_const]
  rw [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at hu
  refine (mul_le_mul_of_nonneg_left hu ha).trans ?_
  rw [mul_left_comm,mul_add a,← mul_assoc a]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl total) hc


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

variable (p : Slot (n+1) b) (a : Color M)

def aim (s : Film B Γ t) :=
  predictAt (p.2,c) a f (basePanel B loc s) * F.val (basePanel B loc s)

theorem aim_point (s : Film B Γ t) :
    |branch B loc a f next c p s F - aim B loc c f F p a s| ≤
      F.cap * (6*b/H + premium B (p.2,c) a f s.1 (castLaw B loc s)) := by
  let z := inspect B (p.2,c) a f s.1 (castLaw B loc s)
  let v := proposal B (p.2,c) a f s.1 (castLaw B loc s)
  let R := basePanel B loc s
  have hh : aim B loc c f F p a s = v * F.val R := by
    unfold aim basePanel
    rw [on_base]
    rfl
  rw [hh,premium,← add_assoc,mul_add F.cap]
  refine (abs_sub_le _ (z * F.val R) _).trans
    (add_le_add (branch_pay B loc a f next c p s F) ?_)
  rw [← sub_mul,abs_mul,mul_comm F.cap]
  exact mul_le_mul_of_nonneg_left (F.bound _) (abs_nonneg _)

include near hC norm he in
theorem aim_price :
    4*ε^3 * |(∑ t ∈ range T, avg (gallery B loc t)
      (fun s => branch B loc a f next c p s F)) -
      ∑ t ∈ range T, avg (gallery B loc t) (aim B loc c f F p a)| ≤
      F.cap*(4*ε^3*T*(6*b/H)+quoteFee A Γ H b T ε C ρ) :=
  budget_stream (gallery B loc) _ _ (fun _ s =>
    premium B (p.2,c) a f s.1 (castLaw B loc s)) T (by positivity) F.nn
    (fun _ => aim_point B loc next c f F p a)
    (premium_trace B loc (p.2,c) a f near hC norm he)

end Slate.Garden
end Response.SATGraph
