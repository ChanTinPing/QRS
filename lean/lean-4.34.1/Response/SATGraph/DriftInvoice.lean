module

public import Response.SATGraph.OpenReport
public import Response.SATGraph.Tariff
@[expose] public section

/-!
# An explicit price for the free letter and the common multiplier

All accepted tuples use the same address alphabet.  Even the
posterior of a random old vacancy is compared with just one extra
probe, rather than separately pinning the whole attachment.
-/
open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

variable {A I W J U S X : Type} {k T : ℕ}
    [Fintype W] [Fintype U] [Fintype I] [Nonempty I] [Fintype J]
    [Fintype A] [Fintype X]

theorem scan_sum (μ : Probe.Law J) (x : J → Query W) (T : ℕ) (q : Probe.Law W)
    (g : Probe.Law W → A → ℝ) :
    scan μ x (fun v => ∑ a, g v a) T q = ∑ a, scan μ x (fun v => g v a) T q := by
  simp only [← scan_transcripts,informed,Probe.avg_sum]
  rw [sum_comm]

def margin (H k T : ℕ) (ε D C ρ : ℝ) (l : ℕ) :=
  C * (4*ε^3*T * (k*ρ + 2*((k:ℝ)^2/H)) + l*(D+3*T*ε^4))

def responseBill (N H k T : ℕ) (ε D C ρ : ℝ) :=
  N * margin H k T ε D C ρ (k+1+k) + 3 * margin H k T ε D C ρ k

namespace Packet
variable (P : Packet A U k) (L : Tables A I S) (f : W → S → A)
    (q : Probe.Law W) (p : A → ℝ) {ρ ε D C : ℝ} {μ : Probe.Law J} {y : J → Query W}

omit [Fintype A] in
theorem margin_le
    (near : ∀ w a, |available (L.tests f) a w - p a| ≤ ρ)
    (hC : 0 ≤ C) (norm : ∀ a : Fin k → A, normalizer p a ≤ C)
    (he : 0 ≤ ε) (hd : 0 ≤ D) (l : ℕ) :
    avg P.law (fun u => offerBill (L.tests f) p T q ε D (P.request u) l) ≤
      margin (Fintype.card I) k T ε D C ρ l := by
  apply le_trans _ (avg_const P.law _).le
  apply Probe.mono
  intro u
  have hv : avg q (shortfall (L.tests f) p (P.request u)) ≤ k * ρ := by
    refine (Probe.mono q (g:=fun _ => k*ρ) ?_).trans_eq (avg_const q _)
    intro w
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,shortfall] using
      sum_le_sum (s:=univ) (fun j _ => near w (P.request u j))
  have hv' : 0 ≤ avg q (shortfall (L.tests f) p (P.request u)) :=
    Probe.nonneg _ (fun _ => sum_nonneg (fun _ _ => abs_nonneg _))
  unfold offerBill margin
  apply mul_le_mul (norm _) _ (by positivity) hC
  apply add_le_add _ le_rfl
  exact mul_le_mul_of_nonneg_left (add_le_add hv le_rfl) (by positivity)

def shiftMass (v : Probe.Law W) := ∑ a : A, avg (uniform I) fun i =>
  drift v (fun w => mix P.law (fun u => L.kernel f (P.request u) w))
    (L.tests f (i,a))

def seen (L : Tables A I S) (f : W → S → A) (v : Probe.Law W) (i : I) (a : A) :=
  prob v (L.tests f (i,a))

theorem response_le (g : U → X) (F : UnitTest X)
    (cover : ∀ a, Covers μ y (uniform I) (fun i => L.tests f (i,a)) D)
    (near : ∀ w a, |available (L.tests f) a w - p a| ≤ ρ)
    (hp : ∀ a, p a ∈ Set.Ioc (0:ℝ) 1)
    (hC : 0 ≤ C) (norm : ∀ a : Fin k → A, normalizer p a ≤ C)
    (he : 0 ≤ ε) (hd : 0 ≤ D) :
    4*ε^3 * scan μ y (fun v =>
      P.shiftMass L f v + |P.actual g F L f v - P.predict g F p (seen L f v)|) T q ≤
      responseBill (Fintype.card A) (Fintype.card I) k T ε D C ρ := by
  rw [scan_add,mul_add,responseBill]
  apply add_le_add
  · unfold shiftMass
    rw [scan_sum,mul_sum]
    refine (sum_le_sum (g:=fun _ => margin (Fintype.card I) k T ε D C ρ (k+1+k)) ?_).trans ?_
    · intro a _
      exact (global_block_drift (x:=L.tests f) cover p hp T q ε he P.law P.request
        (fun u => L.legal (P.request u)) (fun _ => L.includes _) (fun u => L.kernel f (P.request u))
        (fun _ => L.weighted f _) a).trans (P.margin_le L f q p near hC norm he hd _)
    · simp
  · refine (P.predicted_scan g F L f cover q p hp (seen L f)
      (fun _ _ _ => Pins.mem _ _) (θ:=0) (fun _ _ _ => by simp [seen])
      (fun _ => norm _) he).trans ?_
    simp only [mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_left (P.margin_le L f q p near hC norm he hd _) (by norm_num)

end Packet

end Response.SATGraph
