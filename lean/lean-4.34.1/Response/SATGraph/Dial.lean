module

public import Response.SATGraph.FrontPanel
@[expose] public section

/-!
# Testing a uniformly selected physical vacancy with a common multiplier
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

variable [NeZero n] {J : Type} (c : Bool) (f : UnitTest A) (F : Panel.Sensor A)

def dial (M : Garden A X D b) (s : Sheet D J n b t) (q : Probe.Law (Fin n → X)) :=
  f.val (push q (M.colorAt c s.1)).w * F.val (M.front s.2.1.2 q)

omit [Fintype D] [Nonempty A] in
theorem dial_bound (M : Garden A X D b) (s : Sheet D J n b t) (q : Probe.Law (Fin n → X)) :
    |dial c f F M s q| ≤ F.cap := by
  rw [dial,abs_mul]
  exact (mul_le_mul (f.bounded _) (F.bound _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

omit [Fintype D] [Nonempty A] in
theorem dial_lip (M : Garden A X D b) (s : Sheet D J n b t) (p q : Probe.Law (Fin n → X)) :
    |dial c f F M s p - dial c f F M s q| ≤ (2*F.cap) * ∑ x, |p.w x-q.w x| := by
  let g := fun u => f.val (push u (M.colorAt c s.1)).w
  let h := fun u => F.val (M.front s.2.1.2 u)
  have h1 : |g p - g q| ≤ ∑ x, |p.w x - q.w x| :=
    (f.lip _ _).trans (push_cost _ _ _)
  have h2 : |h p - h q| ≤ F.cap * ∑ x, |p.w x-q.w x| :=
    F.shift _ _ _ (front_near M _ _ _)
  change |g p * h p - g q * h q| ≤ _
  rw [show g p * h p - g q * h q = (g p - g q)*h p + g q * (h p - h q) from by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul h1 (F.bound _) (abs_nonneg _) ((abs_nonneg _).trans h1))
    (mul_le_mul (f.bounded _) h2 (abs_nonneg _) zero_le_one)).trans_eq (by ring)

def basePanel (s : Film B Γ t) := back B s.1 (castLaw B loc s)

theorem live_dial :
    (live B loc c t).read (dial c f F M) =
      avg (gallery B loc t) (fun s =>
        (Panel.stat c f).val (basePanel B loc s) * F.val (basePanel B loc s)) := by
  simp only [Display.read,live,cross,avg_joint]
  apply congrArg (avg _)
  funext s
  have hF := F.shift _ _ _ (live_panel B s.1 (castLaw B loc s))
  rw [mul_zero,abs_nonpos_iff,sub_eq_zero] at hF
  change avg (uniform (Fin H)) (fun i =>
    f.val (push (push (castLaw B loc s) (fun w => (stage B).raw w.val))
      (M.colorAt c (role B c s.1 i))).w *
      F.val (M.front s.1.val.2 (push (castLaw B loc s) (fun w => (stage B).raw w.val)))) = _
  simp only [color_row,hF]
  change _ = avg (uniform (Fin H)) (fun i =>
    f.val ((stage B).empirical s.1 (castLaw B loc s) c i).w) * _
  simp only [avg,sum_mul,mul_assoc,basePanel]

variable {m' H' : ℕ} [NeZero H'] {d' q η δ : ℝ}
    (C : M.Safe (n+1) m' H' d') (hd : m' = m + (b+b-1))
    (next : Fin (n+1) ↪ Γ)

include hd in
omit [NeZero n] in
theorem dial_switch (coh : ∀ j, loc j = next j.succ)
    (h₀ : 0 < q) (hp : ∀ a, q ≤ M.p.w a)
    (tariff : HoleTariff M.p ((n+1)*b) m' H' (b+b-1) d' η δ) :
    |avg (gallery C next t) (fun s =>
        (Panel.stat c f).val (basePanel C next s) * F.val (basePanel C next s)) -
      (visit B loc next c t).read (dial c f F M)| ≤
      5*F.cap * (t*(2/(Fintype.card Γ:ℝ)) + (stage B).stipend (stage C) (b+b-1) q η δ) := by
  rw [← live_dial,show 5*F.cap=F.cap+2*(2*F.cap) from by ring]
  exact Display.transport _ _ (screen_switch B loc next c C hd coh h₀ hp tariff)
    (dial_bound c f F M) (dial_lip c f F M) F.nn (mul_nonneg (by norm_num) F.nn)


end Slate.Garden
end Response.SATGraph
