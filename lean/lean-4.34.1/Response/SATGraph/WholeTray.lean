module

public import Response.SATGraph.OneSeat
@[expose] public section

/-!
# Average over every possible location and public word
-/
open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

theorem weighted_error {U : Type} [Fintype U] (p : Probe.Law U)
    (f g : U → ℝ) {a K : ℝ} (ha : 0 ≤ a)
    (h : ∀ i, a*|f i - g i| ≤ K) :
    a*|avg p f - avg p g| ≤ K := by
  refine (mul_le_mul_of_nonneg_left (abs_avg_sub _ _ _) ha).trans ?_
  rw [← Probe.scale]
  exact (Probe.mono _ h).trans_eq (avg_const _ _)

theorem uniform_right {U V : Type} [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
    (f : V → ℝ) :
    avg (uniform (U × V)) (fun x => f x.2) = avg (uniform V) f := by
  simp only [avg,uniform,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,
    sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  have hu : (Fintype.card U:ℝ) ≠ 0 := by positivity
  field_simp

theorem avg_times {U : Type} [Fintype U] (p : Probe.Law U) (f : U → ℝ) (a : ℝ) :
    avg p f * a = avg p (fun i => f i * a) := by simp only [avg,sum_mul,mul_assoc]

theorem regroup {P A : Type} [Fintype P] [Fintype A] {I : ℕ → Type} [∀ t, Fintype (I t)]
    (p : Probe.Law P) (q : ∀ t, Probe.Law (I t)) (a : Probe.Law A)
    (g : ∀ t, P → I t → A → ℝ) (T : ℕ) :
    (∑ t ∈ range T, avg p (fun x => avg (q t) (fun y => avg a (g t x y)))) =
      avg p (fun x => avg a (fun z => ∑ t ∈ range T, avg (q t) (fun y => g t x y z))) := by
  simp only [Probe.avg_sum]
  apply sum_congr rfl
  intro t _
  apply congrArg (avg p)
  funext x
  rw [Probe.swap]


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

def batchDial (T : ℕ) :=
  ∑ t ∈ range T, (visit B loc next c t).read (dial c f F M)

def tally (T : ℕ) (g : Panel A → ℝ) :=
  ∑ t ∈ range T, avg (gallery B loc t) (fun s => g (basePanel B loc s))

omit [NeZero n] in
theorem dial_total (T : ℕ) :
    batchDial B loc next c f F T =
      avg (uniform (Slot (n+1) b)) (fun p =>
        avg (active (push M.q M.tag)) (fun a =>
          ∑ t ∈ range T, avg (gallery B loc t) (fun s => branch B loc a f next c p s F))) := by
  simp only [batchDial,Display.read,visit,visitLaw,avg_joint]
  exact regroup (uniform (Slot (n+1) b)) (gallery B loc) (active (push M.q M.tag))
    (fun _ p s a => branch B loc a f next c p s F) T

omit [NeZero n] [NeZero H] [Nonempty A] in
theorem position (Y : Panel A) :
    M.forecast c f Y * F.val Y =
    avg (uniform (Slot (n+1) b)) (fun p =>
      avg (active (push M.q M.tag)) (fun a => predictAt (p.2,c) a f Y * F.val Y)) := by
  rw [forecast,avg_times]
  simp only [avg_times]
  symm
  exact uniform_right (fun j : Fin b =>
    avg (active (push M.q M.tag)) (fun a => predictAt (j,c) a f Y * F.val Y))

omit [NeZero n] in
theorem aim_total (T : ℕ) :
    tally B loc T (fun Y => M.forecast c f Y * F.val Y) =
      avg (uniform (Slot (n+1) b)) (fun p =>
        avg (active (push M.q M.tag)) (fun a =>
          ∑ t ∈ range T, avg (gallery B loc t) (aim B loc c f F p a))) := by
  refine Eq.trans ?_ (regroup (uniform (Slot (n+1) b)) (gallery B loc) (active (push M.q M.tag))
    (fun _ p s a => aim B loc c f F p a s) T)
  apply sum_congr rfl
  intro t _
  rw [Probe.swap (uniform (Slot (n+1) b))]
  apply congrArg (avg _)
  funext s
  exact position (n:=n) c f F _

include near hC norm he in
theorem tray_pay :
    4*ε^3 * |batchDial B loc next c f F T -
      tally B loc T (fun Y => M.forecast c f Y * F.val Y)| ≤
      F.cap*(4*ε^3*T*(6*b/H)+quoteFee A Γ H b T ε C ρ) := by
  rw [dial_total,aim_total]
  apply weighted_error _ _ _ (by positivity)
  intro p
  apply weighted_error _ _ _ (by positivity)
  exact fun a => aim_price B loc next c f F near hC norm he p a


theorem blank_point (p : Slot (n+1) b) (a : Color M) (s : Film B Γ t) :
    |branch B loc a (UnitTest.constant A) next c p s F - F.val (basePanel B loc s)| ≤
      F.cap * (6*b/H + premium B (p.2,c) a (UnitTest.constant A) s.1 (castLaw B loc s)) := by
  have h := branch_pay B loc a (UnitTest.constant A) next c p s F
  have he : inspect B (p.2,c) a (UnitTest.constant A) s.1 (castLaw B loc s) = 1 := by
    simp only [inspect,Packet.actual,informed,UnitTest.constant,avg_const]
  rw [he,one_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (le_add_of_nonneg_right (abs_nonneg _))) F.nn)

include near hC norm he in
theorem blank_pay :
    4*ε^3 * |batchDial B loc next c (UnitTest.constant A) F T -
      tally B loc T F.val| ≤
      F.cap*(4*ε^3*T*(6*b/H)+quoteFee A Γ H b T ε C ρ) := by
  rw [dial_total,← avg_const (uniform (Slot (n+1) b)) (tally B loc T F.val)]
  apply weighted_error _ _ _ (by positivity)
  intro p
  rw [← avg_const (active (push M.q M.tag)) (tally B loc T F.val)]
  apply weighted_error _ _ _ (by positivity)
  intro a
  exact budget_stream (gallery B loc) _ (fun _ s => F.val (basePanel B loc s))
    (fun _ s => premium B (p.2,c) a (UnitTest.constant A) s.1 (castLaw B loc s))
    T (by positivity) F.nn (fun _ => blank_point B loc next c F p a)
    (premium_trace B loc (p.2,c) a (UnitTest.constant A) near hC norm he)

end Slate.Garden
end Response.SATGraph
