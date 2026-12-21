module

public import Response.SATGraph.PanelTray
public import Response.SATGraph.OpenReport
@[expose] public section

/-!
# The perspective of a punctured batch is an admissible multiplier

The estimate uses products of conditional intensities, *not* the
normalised child posterior. Null tuples therefore cost zero and
there is no lower bound on a posterior denominator.
-/
open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

variable {A I U : Type} [Fintype A] [Fintype I] [Fintype U] {k : ℕ}

namespace Panel
theorem Near.nn {P Q : Panel A} {ε : ℝ} (h : P.Near Q ε) : 0 ≤ ε := by
  have hh := h false (fun _ => 0) 1 zero_le_one (fun _ => by norm_num)
    (fun _ _ => by rw [sub_self,abs_zero,one_mul]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _)
  simpa [read,avg_const] using hh
end Panel

namespace Packet

variable (P : Packet (Bool × A) U k) (g : U → A) (f : UnitTest A)
    (p : Bool × A → ℝ) (s : Fin k → Bool) {C : ℝ}

def intensity (z : Fin k → Bool × A) (v : Panel.Tray A k) :=
  normalizer p z * ∏ i, (v i).w (z i).2

def payout (v : Panel.Tray A k) :=
  f.project P.law g (fun u => intensity p (P.request u) v)

def forecast (Y : Panel A) := Y.draw k s (payout P g f p)

variable (hp : ∀ a, p a ∈ Set.Ioc (0:ℝ) 1)
    (hc : ∀ z : Fin k → Bool × A, normalizer p z ≤ C)

include hp hc in
theorem intensity_bounds (z : Fin k → Bool × A) (v : Panel.Tray A k) :
    intensity p z v ∈ Set.Icc (0:ℝ) C :=
  monoBound (P:=fun (i : Fin k) (a : Bool × A) => (v i).w a.2) z hp (hc _) (fun i a =>
    ⟨(v i).nonneg a.2,max_one _ _⟩) id

include hp hc in
theorem intensity_lip (z : Fin k → Bool × A) (v w : Panel.Tray A k) :
    |intensity p z v - intensity p z w| ≤ C * Panel.dist v w := by
  rw [intensity,intensity,← mul_sub,abs_mul,abs_of_nonneg (normalizer_pos _ _ hp).le]
  refine mul_le_mul (hc z) ?_ (abs_nonneg _) ((normalizer_pos _ _ hp).le.trans (hc z))
  refine (prod_variation (fun i => show (v i).w (z i).2 ∈ Set.Icc (0:ℝ) 1 from
    ⟨(v i).nonneg _,max_one _ _⟩) (fun i => show (w i).w (z i).2 ∈ Set.Icc (0:ℝ) 1 from
    ⟨(w i).nonneg _,max_one _ _⟩)).trans ?_
  apply sum_le_sum
  intro i _
  apply single_le_sum (f:=fun a => |(v i).w a - (w i).w a|) _ (mem_univ (z i).2)
  exact fun _ _ => abs_nonneg _

include hp hc in
theorem payout_size (v : Panel.Tray A k) : |P.payout g f p v| ≤ C :=
  (f.project_size _ _ _).trans (abs_avg_bound _ fun u =>
    (abs_of_nonneg (intensity_bounds p hp hc (P.request u) v).1).trans_le
      (intensity_bounds p hp hc (P.request u) v).2)

include hp hc in
theorem payout_lip (v w : Panel.Tray A k) :
    |P.payout g f p v - P.payout g f p w| ≤ 3*C*Panel.dist v w := by
  refine (f.project_lip _ _ (fun u => (intensity_bounds p hp hc (P.request u) v).1)
    (fun u => (intensity_bounds p hp hc (P.request u) w).1)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((Probe.mono _ (fun u => intensity_lip p hp hc (P.request u) v w)).trans_eq (avg_const _ _))
    (by norm_num)

def predictCap (k : ℕ) (C : ℝ) := C + k*(3*C)

include hp hc in
theorem forecast_size (hC : 0 ≤ C) (Y : Panel A) :
    |P.forecast g f p s Y| ≤ predictCap k C :=
  (Panel.draw_bound _ _ _ (P.payout_size g f p hp hc)).trans
    (le_add_of_nonneg_right (by positivity))

include hp hc in
theorem forecast_lip (hC : 0 ≤ C) (Y Z : Panel A) (ε : ℝ) (h : Y.Near Z ε) :
    |P.forecast g f p s Y - P.forecast g f p s Z| ≤ predictCap k C * ε :=
  (Panel.draw_near Y Z h s _ (by positivity : 0 ≤ 3*C)
    (fun v => (P.payout_size g f p hp hc v).trans (by linarith))
    (P.payout_lip g f p hp hc)).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hC) h.nn)

theorem forecast_common [Nonempty I] (hs : ∀ u i, (P.request u i).1 = s i)
    (w : Bool → I → Probe.Law A) :
    P.forecast g f p s (Panel.common (uniform I) w) =
      P.predict g f p (fun i a => (w a.1 i).w a.2) := by
  rw [forecast,Panel.draw_common,predict,uniform_iid]
  apply congrArg (avg _)
  funext j
  unfold payout
  apply congrArg (f.project P.law g)
  funext u
  simp only [monoTest,intensity,hs]

end Packet

end Response.SATGraph
