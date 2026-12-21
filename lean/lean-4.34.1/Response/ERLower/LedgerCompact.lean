module

public import Response.ERLower.WeightedContinuity
public import Response.ERLower.SingleVolume
public import Mathlib.Topology.Compactness.Compact
@[expose] public section

/-! Compactness for all active windows, not a guessed extremal row;
and the exact analytic end of a consecutive-size entropy ledger. -/
open scoped Topology
open Filter Finset
noncomputable section
namespace Response.ERLower

theorem upper_of_cluster {X I : Type} [TopologicalSpace X] [CompactSpace X]
    {l : Filter I} (x : I→X) (cost : X→ℝ) (hc : Continuous cost)
    (h : ∀ y, MapClusterPt y l x → cost y≤0) :
    ∀ (ε : ℝ),0<ε → ∀ᶠ i in l, cost (x i)<ε := by
  intro ε hε
  by_contra hno
  have hbad : ∃ᶠ i in l,x i ∈ {y | ε≤cost y} := by
    simpa only [Set.mem_ofPred_eq,not_le,Filter.Frequently] using hno
  have hk : IsCompact {y | ε≤cost y} :=
    (isClosed_le continuous_const hc).isCompact
  obtain ⟨y,hy,hl⟩ := hk.exists_mapClusterPt_of_frequently hbad
  exact (not_le_of_gt (hε.trans_le hy)) (h y hl)

theorem telescope_consecutive (D f : ℕ→ℝ) {z N : ℕ} (hz : z≤N)
    (row : ∀ i∈Ico z N,D (i+1)-D i≤f i) :
    D N≤D z+∑ i∈Ico z N,f i := by
  have h := sum_le_sum (s:=Ico z N) row
  rw [sum_Ico_sub D hz] at h
  linarith

theorem normalized_ledger (D : ℕ→ℕ→ℝ) (z : ℕ→ℕ) (hz : ∀ N,z N≤N)
    (nn : ∀ N,0≤D N N)
    (startup : Tendsto (fun N => D N (z N)/(N:ℝ)) atTop (𝓝 0))
    (row : ∀ (ε : ℝ),0<ε → ∀ᶠ N in atTop,∀ i∈Ico (z N) N,D N (i+1)-D N i≤ε) :
    Tendsto (fun N => D N N/(N:ℝ)) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall (fun n => ha.trans_le (div_nonneg (nn n) (by positivity)))
  · intro a ha
    have hslot := row (a/2) (by positivity)
    have hstart := (tendsto_order.1 startup).2 (a/2) (by positivity)
    filter_upwards [hslot,hstart,eventually_ge_atTop 1] with N hs ht hN
    have hN' : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    have h := telescope_consecutive (D N) (fun _ => a/2) (hz N) hs
    have hs' : (∑ _i∈Ico (z N) N,a/2)≤(N:ℝ)*(a/2) := by
      rw [sum_const,Nat.card_Ico,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N (z N)) (by positivity)
    apply (div_lt_iff₀ hN').mpr
    have ht' := (div_lt_iff₀ hN').mp ht
    linarith only [h,hs',ht']

theorem row_with_boundary {X I : Type} [TopologicalSpace X] [CompactSpace X]
    {l : Filter I} (x : I→X) (cost : X→ℝ) (hc : Continuous cost)
    (h : ∀ y,MapClusterPt y l x → cost y≤0)
    (g : I→ℝ) (hg : Tendsto g l (𝓝 0))
    (increment : I→ℝ) (hb : ∀ᶠ i in l,increment i≤cost (x i)+g i) :
    ∀ (ε : ℝ),0<ε → ∀ᶠ i in l,increment i<ε := by
  intro ε hε
  filter_upwards [upper_of_cluster x cost hc h (ε/2) (by positivity),
    (tendsto_order.1 hg).2 (ε/2) (by positivity),hb] with i hc hg hi
  linarith

end Response.ERLower

#print axioms Response.ERLower.upper_of_cluster
#print axioms Response.ERLower.normalized_ledger
#print axioms Response.ERLower.row_with_boundary
