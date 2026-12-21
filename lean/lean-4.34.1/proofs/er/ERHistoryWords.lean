module

public import ERHistoryApprox
@[expose] public section

/-! A finite-table substitute for the full marked star. The test can
depend on the complete record, or any report computed from it, and
its domain can grow with the history alphabet. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Real Filter Finset Response.ER Response.ER.Profile Response.ER.Probe Macro
open scoped Classical Topology

variable {l n k : ℕ} (hk : 2 ≤ k) (H : History l)

def approxSample (B : (Fin n → H.J) → H.J) :=
  SATGraph.mix (tensor (fun _ : Fin (n+1) => H.ν))
    (fun h => marked hk (lookup H h) h (buildOut B h))

theorem raw_sub {J : Type} [Fintype J] (ν : Probe.Law J) (U : J → ER.Law)
    {F G : (Fin n → J) → Inputs n → ℝ} (cf : ∀ h, Continuous (F h))
    (cg : ∀ h, Continuous (G h)) :
    raw ν U F - raw ν U G = raw ν U (fun h u => F h u - G h u) := by
  rw [raw,raw,raw,← SATGraph.avg_sub]
  apply congrArg (avg _)
  funext h
  exact (integral_sub ((cf h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((cg h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm

theorem raw_abs {J : Type} [Fintype J] (ν : Probe.Law J) (U : J → ER.Law)
    (F : (Fin n → J) → Inputs n → ℝ) :
    |raw ν U F| ≤ raw ν U (fun h u => |F h u|) := by
  unfold raw avg
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun h _ => ?_)
  rw [abs_mul,abs_of_nonneg (Probe.Law.nonneg _ _)]
  exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (Probe.Law.nonneg _ _)

theorem sample_test (B : (Fin n → H.J) → H.J)
    (f : (Fin (n+1) → PortPool.Letter (Tag H.J k) k) → ℝ) (bd : ∀ w, |f w| ≤ 1) :
    |avg (sample hk H.ν H.U B) f - avg (approxSample hk H B) f| ≤ wordErr hk (n+1) H := by
  let F (h : Fin (n+1) → H.J) (u : Inputs (n+1)) :=
    avg (marked hk u h (buildOut B h)) f
  let G (h : Fin (n+1) → H.J) (_ : Inputs (n+1)) := F h (lookup H h)
  let A (w : Word k (n+1)) (h : Fin (n+1) → H.J) (u : Inputs (n+1)) :=
    |(conditional hk u).w w - (conditional hk (lookup H h)).w w|
  have cf (h) : Continuous (F h) := marked_avg_cont hk h (buildOut B h) f
  have cg (h) : Continuous (G h) := continuous_const
  have ca (w h) : Continuous (A w h) := ((word_cont hk w).sub continuous_const).abs
  have proxy : avg (approxSample hk H B) f = raw H.ν H.U G := by
    rw [approxSample,SATGraph.avg_mix,raw]
    simp [G,F]
  rw [sample_avg,proxy,raw_sub H.ν H.U cf cg]
  refine (raw_abs _ _ _).trans ?_
  refine le_trans (b:=raw H.ν H.U (fun h u => ∑ w, A w h u)) ?_
    (le_of_eq (raw_sum _ _ univ A ca))
  refine raw_mono _ _ (fun h => ((cf h).sub (cg h)).abs)
    (fun h => continuous_finsetSum _ fun w _ => ca w h) ?_
  intro h u
  simp only [G,F,marked,SATGraph.avg_push]
  simp only [avg,← sum_sub_distrib,← sub_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (bd _)

variable {d : ℝ} (hd : 0 < d)

def proxyStock (j : Macro.Z l) :=
  SATGraph.push (approxSample hk H (H.build j))
    (Stock.mapWord hd (stars hk H.ν H.U H.build))

theorem compressed_test (j : Macro.Z l) (f) (bd : ∀ w, |f w| ≤ (1:ℝ)) :
    |avg (Stock.compress hd (stars hk H.ν H.U H.build) j) f - avg (proxyStock hk H hd j) f|
      ≤ wordErr hk (j.val+1) H := by
  rw [Stock.compress,proxyStock,SATGraph.avg_push,SATGraph.avg_push]
  exact sample_test hk H (H.build j) _ (fun _ => bd _)

#print axioms compressed_test
end Response.ERLower.WordKernel
