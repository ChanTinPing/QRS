module

public import BookPrivateCavitySameMStaticTrueDegreeGateSyncRates
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open MeasureTheory Set Filter
open scoped Topology Classical
noncomputable section

theorem degree_gate_uniform_of_eventual_geometric {X : Type*} (F : ℕ→X→ℝ) (S : Set X)
    (C : ℝ) (hC : 0≤C)
    (h : ∀ᶠ d : ℕ in atTop,∀ x∈S,|F (d+2) x-F (d+1) x|≤C*(1/2:ℝ)^d) :
    ∃ L,TendstoUniformlyOn F L atTop S := by
  obtain ⟨D,hD⟩ := eventually_atTop.mp h
  let F₀ (n : ℕ) (x : X) := F (D+n+1) x
  have hStep (x : X) (hx : x∈S) (n : ℕ) : dist (F₀ n x) (F₀ (n+1) x)≤C*(1/2:ℝ)^n := by
    rw [Real.dist_eq,abs_sub_comm]
    have hh := hD (D+n) (by omega) x hx
    have hA : D+(n+1)+1=D+n+2 := by omega
    unfold F₀
    rw [hA]
    exact hh.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hC)
  have hExists (x : X) (hx : x∈S) : ∃ l : ℝ,Tendsto (fun n=>F₀ n x) atTop (𝓝 l) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1/2) C (by norm_num : (1/2:ℝ)<1) (hStep x hx))
  let L := fun x=>if hx : x∈S then Classical.choose (hExists x hx) else 0
  have hL (x : X) (hx : x∈S) : Tendsto (fun n=>F₀ n x) atTop (𝓝 (L x)) := by
    simpa [L,hx] using Classical.choose_spec (hExists x hx)
  refine ⟨L,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  have hT := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (1/2:ℝ)<1)).const_mul (2*C)
  rw [mul_zero] at hT
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hT.eventually (Iio_mem_nhds hε))
  refine (eventually_ge_atTop (D+M+1)).mono ?_
  intro d hd x hx
  let n := d-(D+1)
  have hn : D+n+1=d := by dsimp [n]; omega
  have hnM : M≤n := by dsimp [n]; omega
  have hb := dist_le_of_le_geometric_of_tendsto (1/2) C (by norm_num : (1/2:ℝ)<1) (hStep x hx) (hL x hx) n
  have hc : dist (F d x) (L x)≤(2*C)*(1/2:ℝ)^n := by
    convert hb using 1
    · simp only [F₀,hn]
    · ring
  rw [dist_comm]
  exact hc.trans_lt (hM n hnM)

theorem degree_gate_sync_uniform_derivative_limits (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (s : DegreeGateCoverChart) (T : Finset Offer) (hs : degreeGateTyped s T)
    (hsize : s.roster.card≤s.graph.length)
    (e : Edge) (he : e∈s.graph) (m : Offer→Bool) (t : Offer) :
    ∃ P D K : ℝ→ℝ,
      TendstoUniformlyOn (degreeGateSyncPay s T e m t) P atTop (Icc (0:ℝ) 1) ∧
      TendstoUniformlyOn (degreeGateSyncSlope s T e m t) D atTop (Icc (0:ℝ) 1) ∧
      TendstoUniformlyOn (degreeGateSyncCurv s T e m t) K atTop (Icc (0:ℝ) 1) ∧
      ∀ a∈Ioo (0:ℝ) 1,HasDerivAt P (D a) a ∧ HasDerivAt D (K a) a := by
  obtain ⟨C,hC,hBound⟩ := degree_gate_sync_derivative_steps_geometric μ s T hs hsize e he m t
  obtain ⟨D,hD⟩ := degree_gate_uniform_of_eventual_geometric (degreeGateSyncSlope s T e m t) (Icc (0:ℝ) 1)
    C hC (hBound.mono (fun d hd a ha=>(hd a ha).1))
  obtain ⟨K,hK⟩ := degree_gate_uniform_of_eventual_geometric (degreeGateSyncCurv s T e m t) (Icc (0:ℝ) 1)
    C hC (hBound.mono (fun d hd a ha=>(hd a ha).2))
  have hExists (a : ℝ) (ha : a∈Icc (0:ℝ) 1) := degree_gate_sync_limit_exists μ s T hs e he m t a ha.1 ha.2
  let P := fun a=>if ha : a∈Icc (0:ℝ) 1 then Classical.choose (hExists a ha) else 0
  have hP : TendstoUniformlyOn (degreeGateSyncPay s T e m t) P atTop (Icc (0:ℝ) 1) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have ht := degree_gate_tail_tendsto_zero (T.card:ℝ) (3*(T.card:ℝ)) (by positivity) (by positivity)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (Iio_mem_nhds hε))
    refine (eventually_ge_atTop (N+1)).mono ?_
    intro j hj a ha
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
    have h := (Classical.choose_spec (hExists a ha)).2 d
    rw [Real.dist_eq,abs_sub_comm]
    exact (by simpa only [P,dite_eq_left ha] using h : _≤degreeGateTail (T.card:ℝ) (3*(T.card:ℝ)) d)
      |>.trans_lt (hN d (by omega))
  refine ⟨P,D,K,hP,hD,hK,fun a ha=>⟨?_,?_⟩⟩
  · apply hasDerivAt_of_tendstoUniformlyOn (f:=degreeGateSyncPay s T e m t) isOpen_Ioo (hD.mono Ioo_subset_Icc_self) ?_ ?_ ha
    · exact Filter.Eventually.of_forall (fun j b _=>degree_gate_mean_hasDerivAt (fun S=>degreeGateFiniteRootPruned s T e m S j)
      (degreeGateSameType (degreeGateLayers T s j) t).toList ∅ b)
    · exact fun a ha=>hP.tendsto_at (Ioo_subset_Icc_self ha)
  · apply hasDerivAt_of_tendstoUniformlyOn (f:=degreeGateSyncSlope s T e m t) isOpen_Ioo (hK.mono Ioo_subset_Icc_self) ?_ ?_ ha
    · exact Filter.Eventually.of_forall (fun j b _=>degree_gate_slope_hasDerivAt (fun S=>degreeGateFiniteRootPruned s T e m S j)
      (degreeGateSameType (degreeGateLayers T s j) t).toList ∅ b)
    · exact fun a ha=>hD.tendsto_at (Ioo_subset_Icc_self ha)
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
