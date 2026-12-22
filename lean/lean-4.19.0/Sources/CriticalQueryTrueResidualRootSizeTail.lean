module

public import CriticalQueryTrueResidualRootGraph
@[expose] public section

namespace JSP960.CriticalQuery.Predictable
noncomputable section
variable {A : Type*}

theorem aliveCount_le_length (alive : A→Prop) [DecidablePred alive] (n : ℕ) (w : Path A n) :
    aliveCount alive n w≤n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [aliveCount]
    split <;> have H := ih w.2 <;> omega

theorem allAlive_iff_count_length (alive : A→Prop) [DecidablePred alive] (n : ℕ) (w : Path A n) :
    allAlive alive n w ↔ n≤aliveCount alive n w := by
  induction n with
  | zero => simp [allAlive,aliveCount]
  | succ n ih =>
    rw [allAlive,aliveCount]
    by_cases H : alive w.1
    · simp only [H,ite_true,true_and,ih]
      omega
    · have hB := aliveCount_le_length alive n w.2
      simp only [H,ite_false,false_and,zero_add]
      exact ⟨False.elim,fun hn=>Nat.not_succ_le_self n (hn.trans hB)⟩
end
end JSP960.CriticalQuery.Predictable

namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable Reference
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Actual rooted connected-component size, not a surrogate marked
tape or a distribution on members of the hidden host. -/
theorem true_rooted_component_size_tail
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) (v : V) (hv : v∈R)
    (k n Δ : ℕ) (hk : k≤(R.erase v).card)
    (hOne : 1≤Δ) (hΔ : ∀ x,(neighbors G x).card≤Δ)
    (δ : ℝ) (hδ : 0≤δ) (hδ1 : δ≤1) (hN : 0<(R.erase v).card)
    (hLoss : ((n*Δ:ℕ):ℝ)≤δ*((R.erase v).card:ℝ)/4)
    (φ : V→ℝ) (hφ : ∀ x,1/2≤φ x∧φ x≤2)
    (hRow : ∀ x,((k:ℝ)/(R.erase v).card)*(∑ y∈neighbors G x,φ y)≤(1-δ)*φ x) :
    sliceMean (R.erase v) k (fun S=>if n≤(rootedSampleComponent G (insert v S) v).card then (1:ℝ) else 0)≤
      (1+δ/8)*Real.exp (-(δ^2/256*(n:ℝ))) := by
  classical
  let T := residualRootCursor R v k hk
  have hQ : active T.state.queue=[v] := by simp [T,residualRootCursor,actualRestart,fifo_exact_restart]
  have H := true_late_component_tail_of_perron_gap G T v hQ δ hδ hδ1 φ hφ hN n Δ hOne hΔ hLoss hRow
  let K := trueComponentKernel G T
  let P := pathLaw K [] n
  let alive := fun o : Arrival (V:=V)=>o≠none
  let f := fun j : ℕ=>if n≤j then (1:ℝ) else 0
  have hEv : eventProb P (allAlive alive n)=pathMean P (fun w=>f (aliveCount alive n w)) := by
    unfold eventProb pathMean
    exact sum_congr rfl (fun w _=>by
      by_cases hw : allAlive alive n w
      · have h := (allAlive_iff_count_length alive n w).mp hw
        simp [hw,f,h]
      · have h : ¬n≤aliveCount alive n w := fun h=>(hw ((allAlive_iff_count_length alive n w).mpr h))
        simp [hw,f,h])
  change eventProb P (allAlive alive n)≤_ at H
  rw [hEv,true_rooted_component_count_mean G R v hv k n hk f] at H
  simpa only [f,le_min_iff,le_refl,true_and] using H

end
end JSP960.CriticalQuery.FixedSample
