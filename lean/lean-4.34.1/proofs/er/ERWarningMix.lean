module

public import ERWarningInput
@[expose] public section

/-! The finite star sampler: iid history draws, conditionally independent
scalar inputs, then the conditioned colour word. The history builder can
forget any part of each incoming history. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe
open scoped Classical

variable {k n l : ℕ} {J : Type} (hk : 2 ≤ k)

theorem theta_cont (a : Option (Fin k)) : Continuous (fun t => (theta hk t).w a) := by
  cases a with
  | none => simp only [theta_blank]; fun_prop
  | some a =>
    change Continuous (fun t : UnitInterval => (1-t.val)/(k:ℝ))
    fun_prop

theorem word_cont (w : Word k n) : Continuous (fun u => (conditional hk u).w w) := by
  refine Continuous.div ?_ (continuous_Z hk n) fun u => (z_pos hk u).ne'
  apply Continuous.mul _ continuous_const
  change Continuous (fun u : Inputs n => ∏ i, (theta hk (u i)).w (w i))
  exact continuous_finsetProd _ fun i _ => (theta_cont hk (w i)).comp (continuous_apply i)

variable [Fintype J] (ν : Probe.Law J) (U : J → ER.Law)

theorem marked_cont (inc out : Fin n → J) (w) :
    Continuous (fun u => (marked hk u inc out).w w) := by
  change Continuous (fun u => ∑ x, (conditional hk u).w x * (SATGraph.atom (record inc out x)).w w)
  exact continuous_finsetSum _ fun x _ => (word_cont hk x).mul continuous_const

theorem marked_avg_cont (inc out : Fin n → J) (f : (Fin n → PortPool.Letter (Tag J k) k) → ℝ) :
    Continuous (fun u => avg (marked hk u inc out) f) :=
  continuous_finsetSum _ fun w _ => (marked_cont hk inc out w).mul continuous_const

def buildOut (B : (Fin n → J) → J) (h : Fin (n+1) → J) (b : Fin (n+1)) :=
  B (tail b h)

def sample (B : (Fin n → J) → J) :
    Probe.Law (Fin (n+1) → PortPool.Letter (Tag J k) k) where
  w w := raw ν U (fun h u => (marked hk u h (buildOut B h)).w w)
  nonneg w := raw_nonneg _ _ fun _ _ => Probe.Law.nonneg _ _
  total := by
    rw [← raw_sum ν U univ _ (fun w h => marked_cont hk h (buildOut B h) w)]
    simp only [Probe.Law.total,raw_const]

theorem sample_avg (B : (Fin n → J) → J) (f) :
    avg (sample hk ν U B) f =
      raw ν U (fun h u => avg (marked hk u h (buildOut B h)) f) := by
  simp only [avg,sample]
  rw [raw_sum ν U univ (fun w h u => (marked hk u h (buildOut B h)).w w * f w)
    (fun w h => (marked_cont hk h (buildOut B h) w).mul continuous_const)]
  simp only [raw,integral_mul_const,scale_right]

abbrev Builder (J : Type) (l : ℕ) := ∀ j : Macro.Z l, (Fin j.val → J) → J

def stars (B : Builder J l) : Macro.Stars l (Tag J k) k :=
  fun j => sample hk ν U (B j)

theorem valid (B : Builder J l) : Macro.starRules Prod.swap send (stars hk ν U B) := by
  intro j w hw
  by_contra fail
  have zero (h : Fin (j.val+1) → J) (u : Inputs (j.val+1)) :
      (marked hk u h (buildOut (B j) h)).w w = 0 := by
    by_contra h'
    exact fail (marked_legal hk _ _ _ _ h')
  apply hw
  simp only [stars,sample,zero,raw_const]

#print axioms valid
end Response.ERLower.WordKernel
