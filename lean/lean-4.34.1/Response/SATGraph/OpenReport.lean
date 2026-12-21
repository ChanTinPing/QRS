module

public import Response.SATGraph.Perspective
public import Response.SATGraph.Tariff
@[expose] public section

/-!
# The posterior test of one free port of a partially attached packet

The free letter is a function of the fresh word, not of the old world.
Only the other ports of the packet are sent. We compare two public
experiments: actual compatible attachment and a product offer to
independent uniform hole indices. The unit test is on the posterior
of the free letter, so controlling just the public marginal would
not suffice.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

variable {A I U W S X J : Type} {k : ℕ} [Fintype U] [Fintype X] [Fintype W]
    [Fintype I] [Nonempty I] [Fintype J]

namespace Packet

variable (B : Packet A U k) (g : U → X) (f : UnitTest X)

def predict (p : A → ℝ) (P : I → A → ℝ) :=
  avg (uniform (Fin k → I)) fun j => f.project B.law g (fun u => monoTest p P (B.request u) j)

def actual (L : Tables A I S) (word : W → S → A) (q : Probe.Law W) :=
  informed B.law (fun u => mix q (L.kernel word (B.request u)))
    (fun v => f.val (push v g).w)

theorem actual_le (L : Tables A I S) (word : W → S → A) (q : Probe.Law W)
    (p : A → ℝ) (hp : ∀ a, p a ∈ Set.Ioc (0:ℝ) 1) (P : I → A → ℝ) (hP : rowBound P) :
    |B.actual g f L word q - B.predict g f p P| ≤
      3 * avg B.law (fun u => avg (uniform (Fin k → I)) (fun j =>
        |likelihood (mix q (L.kernel word (B.request u))) (uniform _) j -
          monoTest p P (B.request u) j|)) := by
  let K := fun u => mix q (L.kernel word (B.request u))
  have h : Dominated (mix B.law K) (uniform _) := by
    intro j _
    simp [uniform]; positivity
  rw [actual,informed,f.projected B.law g K _ h,predict]
  refine (abs_avg_sub _ _ _).trans ?_
  rw [Probe.swap B.law (uniform (Fin k → I)),← Probe.scale]
  exact Probe.mono _ fun j => f.project_lip B.law g (fun _ => likelihood_nonneg _ _ _)
    (fun u => (monoBound _ hp le_rfl hP _).1)

variable {T : ℕ} {D C ε θ : ℝ} (L : Tables A I S) (word : W → S → A)
    {μ : Probe.Law J} {y : J → Query W}

theorem predicted_scan
    (cover : ∀ a, Covers μ y (uniform I) (fun i => L.tests word (i,a)) D)
    (q : Probe.Law W) (p : A → ℝ) (hp : ∀ a, p a ∈ Set.Ioc (0:ℝ) 1)
    (P : Probe.Law W → I → A → ℝ) (hP : ∀ v, rowBound (P v))
    (hθ : ∀ v i a, |prob v (L.tests word (i,a)) - P v i a| ≤ θ)
    (hC : ∀ u, normalizer p (B.request u) ≤ C) (hε : 0 ≤ ε) :
    4*ε^3 * scan μ y (fun v =>
      |B.actual g f L word v - B.predict g f p (P v)|) T q ≤
      3 * (avg B.law (fun u => offerBill (L.tests word) p T q ε D (B.request u) k) +
        4*ε^3*(T*(C*(k*θ)))) := by
  let Q : Probe.Law W → I → A → ℝ := fun v i a => prob v (L.tests word (i,a))
  let E := fun (v : Probe.Law W) u => avg (uniform (Fin k → I)) fun j =>
      |likelihood (mix v (L.kernel word (B.request u))) (uniform _) j -
        surrogate (L.tests word) p (B.request u) v j|
  have step (v : Probe.Law W) :
      |B.actual g f L word v - B.predict g f p (P v)| ≤
        3 * (avg B.law (E v) + C*(k*θ)) := by
    refine (B.actual_le g f L word v p hp (P v) (hP v)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    conv_rhs => rhs; rw [← avg_const B.law (C*_)]
    rw [← Probe.add]
    refine Probe.mono B.law fun u => ?_
    conv_rhs => rhs; rw [← avg_const (uniform (Fin k → I)) (C*_)]
    rw [← Probe.add]
    refine Probe.mono _ fun j => ?_
    refine (abs_sub_le _ (surrogate (L.tests word) p (B.request u) v j) _).trans ?_
    exact add_le_add le_rfl (monoDist (P:=Q v) _ hp (hC u) (fun _ _ => Pins.mem _ _)
      (hP v) (hθ v) _)
  have he := scan_mono μ y _ _ T q step
  rw [scan_scale,scan_add,scan_const,scan_avg] at he
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4*ε^3)).trans ?_
  rw [mul_left_comm (4*ε^3) 3,mul_add (4*ε^3),← Probe.scale]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact add_le_add (Probe.mono _ fun u =>
    covered_offer cover p hp T q ε hε (B.request u) (L.legal _) (L.includes _)
      (L.kernel word _) (L.weighted word _)) le_rfl

end Packet

end Response.SATGraph
