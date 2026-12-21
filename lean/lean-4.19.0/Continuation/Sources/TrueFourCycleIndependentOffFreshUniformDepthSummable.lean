module

public import TrueFourCycleIndependentOffFreshEnrolledEndpointsAncestry
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset
open scoped Topology BigOperators
noncomputable section

/-- A summable common successor envelope makes the convergence-to-
limit error uniform over all dials and types, even with no topology
required on the index set. This lets the full dial integral use a
single finite chart depth. -/
theorem off_fresh_uniform_depth_from_summable
    {J X : Type*} [PseudoMetricSpace X] (f : J→ℕ→X) (L : J→X) (b : ℕ→ℝ)
    (hb : ∀ n,0≤b n) (hSum : Summable b)
    (hStep : ∀ j n,dist (f j n) (f j (n+1))≤b n)
    (hLim : ∀ j,Tendsto (f j) atTop (𝓝 (L j)))
    (ε : ℝ) (hε : 0<ε) :
    ∃ N,∀ n≥N,∀ j,dist (f j n) (L j)≤ε := by
  let B (n : ℕ) := ∑ i∈range n,b i
  have hConv : Tendsto B atTop (𝓝 (∑' i,b i)) := hSum.hasSum.tendsto_sum_nat
  have hE := (tendsto_const_nhds.sub hConv).eventually
    (eventually_lt_nhds (show (∑' i,b i)-(∑' i,b i)<ε by simpa using hε))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hE
  refine ⟨N,fun n hn j=>?_⟩
  have hFinite (k : ℕ) : dist (f j n) (f j (n+k))≤B (n+k)-B n := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := dist_triangle (f j n) (f j (n+k)) (f j (n+k+1))
      have h1 := add_le_add ih (hStep j (n+k))
      have hR : B (n+k+1)=B (n+k)+b (n+k) := Finset.sum_range_succ _ _
      rw [Nat.add_succ,hR]
      exact h.trans (h1.trans_eq (by ring))
  have hBound : ∀ᶠ k : ℕ in atTop,dist (f j n) (f j k)≤(∑' i,b i)-B n := by
    filter_upwards [eventually_ge_atTop n] with k hk
    have he : n+(k-n)=k := by omega
    have h := hFinite (k-n)
    rw [he] at h
    exact h.trans (sub_le_sub_right (hSum.sum_le_tsum (range k) (fun i _=>hb i)) _)
  exact (le_of_tendsto (tendsto_const_nhds.dist (hLim j)) hBound).trans (hN n hn).le

#print axioms off_fresh_uniform_depth_from_summable
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
