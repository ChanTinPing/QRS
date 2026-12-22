module

public import CriticalQueryTrueResidualForestChordProjectionTraces
public import CriticalQueryTrueResidualForestChordRelativeTransfer
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V X : Type*} [DecidableEq V]

def ForestMarkedChart.cut (C : ForestMarkedChart V X) (J : Finset V) (μ : V→X→ℝ) :
    ForestMarkedChart V X :=
  ⟨fun i=>if i∈J then none else C.parent i,
   fun i p y=>if i∈J then μ i y else C.row i p y⟩

theorem forest_chart_cut_factor_in (C : ForestMarkedChart V X) (J : Finset V) (μ : V→X→ℝ)
    (p : Option X) (f : V→X) (i : V) (hi : i∈J) :
    (C.cut J μ).factor p f i=μ i (f i) := by
  simp [ForestMarkedChart.cut,ForestMarkedChart.factor,hi]

theorem forest_chart_cut_factor_out (C : ForestMarkedChart V X) (J : Finset V) (μ : V→X→ℝ)
    (p : Option X) (f : V→X) (i : V) (hi : i∉J) :
    (C.cut J μ).factor p f i=C.factor p f i := by
  simp [ForestMarkedChart.cut,ForestMarkedChart.factor,hi]

theorem forest_chart_cut_valid (C : ForestMarkedChart V X) (H : Finset X) (T J : Finset V)
    (μ : V→X→ℝ) (r : V→ℕ) (h : C.Valid H T r)
    (hμ : ∀ i∈T, i∈J → ∑ x∈H,μ i x=1) :
    (C.cut J μ).Valid H T r := by
  constructor
  · intro i hi j hPar
    change (if i∈J then none else C.parent i)=some j at hPar
    by_cases hJ : i∈J
    · simp [hJ] at hPar
    · exact h.1 i hi j (by simpa [hJ] using hPar)
  · intro i hi p hp
    change (∑ x∈H,if i∈J then μ i x else C.row i p x)=1
    by_cases hJ : i∈J
    · simpa only [ite_eq_left hJ] using hμ i hi hJ
    · simpa only [ite_eq_right hJ] using h.2 i hi p hp

/-- Simultaneous relative replacement of any family of chart connectors.
The entire finite joint test remains in the same multiplicative estimate,
without paying the reciprocal of its probability. -/
theorem forest_chart_cut_relative (C : ForestMarkedChart V X) (T J : Finset V) (μ : V→X→ℝ)
    (p : Option X) (Q : (V→X)→ℝ) (U : Finset (V→X)) (ε : ℝ)
    (hε0 : 0≤ε) (hε : ε≤1)
    (hQ : ∀ f∈U,0≤Q f)
    (hC : ∀ f∈U,∀ i∈T,0≤C.factor p f i)
    (hμ : ∀ f∈U,∀ i∈T,i∈J → 0<μ i (f i))
    (hRel : ∀ f∈U,∀ i∈T,i∈J → |C.factor p f i/μ i (f i)-1|≤ε) :
    (1-ε)^T.card*(∑ f∈U,forestChartWeighted (C.cut J μ) T p Q f) ≤
      (∑ f∈U,forestChartWeighted C T p Q f) ∧
    (∑ f∈U,forestChartWeighted C T p Q f) ≤
      (1+ε)^T.card*(∑ f∈U,forestChartWeighted (C.cut J μ) T p Q f) := by
  classical
  let D := C.cut J μ
  let W := forestChartWeighted D T p Q
  let R := fun i f=>if i∈J then C.factor p f i/μ i (f i) else 1
  have hW : ∀ f∈U,0≤W f := by
    intro f hf
    apply mul_nonneg (hQ f hf)
    apply prod_nonneg
    intro i hi
    change 0≤(C.cut J μ).factor p f i
    by_cases h : i∈J
    · rw [forest_chart_cut_factor_in C J μ p f i h]
      exact (hμ f hf i hi h).le
    · rw [forest_chart_cut_factor_out C J μ p f i h]
      exact hC f hf i hi
  have hR : ∀ i∈T,∀ f∈U,|R i f-1|≤ε := by
    intro i hi f hf
    by_cases h : i∈J
    · simpa only [R,ite_eq_left h] using hRel f hf i hi h
    · simpa [R,h] using hε0
  have he : (∑ f∈U,forestChartWeighted C T p Q f)=
      ∑ f∈U,W f*(∏ j∈T,R j f) := by
    apply sum_congr rfl
    intro f hf
    unfold W forestChartWeighted
    rw [mul_assoc,←prod_mul_distrib]
    congr 1
    apply prod_congr rfl
    intro i hi
    by_cases h : i∈J
    · rw [forest_chart_cut_factor_in C J μ p f i h]
      dsimp only [R]
      rw [ite_eq_left h,mul_div_cancel₀ _ (hμ f hf i hi h).ne']
    · rw [forest_chart_cut_factor_out C J μ p f i h]
      simp [R,h]
  rw [he]
  exact forest_chord_relative_kernel_transfer U T W R ε hW hε hR

omit [DecidableEq V] in
theorem forest_chart_path_row_nonneg (A : ForestMarkedChart V X) (H : Finset X)
    (l : List V) (h : ∀ i p y,0≤A.row i p y) (p : Option X) (y : X) :
    0≤forestChartPathRow A H l p y := by
  induction l generalizing p y with
  | nil => rw [forestChartPathRow]
  | cons v l ih =>
    cases l with
    | nil => rw [forestChartPathRow]; exact h v p y
    | cons u l =>
      rw [forestChartPathRow]
      exact sum_nonneg (fun z hz=>mul_nonneg (h v p z) (ih (some z) y))

section Physical
variable [DecidableEq X] [Fintype X]

theorem forest_actual_all_long_cut_relative (H : Finset X) (G : SimpleGraph X) (D : ℝ)
    (c : ForestShape) (b L : ℕ) (hc : c.maxWidth≤b)
    (T J : Finset (ForestPosition (ForestTop c))) (C : ForestMarkedChart (ForestPosition (ForestTop c)) X)
    (w : ForestPosition (ForestTop c)→List (ForestPosition (ForestTop c)))
    (hC : C.Valid H T (forestPosDepth (ForestTop c)))
    (hTrace : (forestPhysicalMarkedChart H G (ForestTop c)).Traces C H T w)
    (hJ : ∀ i∈J, i∈T ∧ (∃ a,C.parent i=some a) ∧ L≤(w i).length)
    (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hd : ∀ x∈H,0<forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hdeg : ∀ x∈H, |forestHostDegree H (forestAdjMatrix G) x / D-1|≤1/32)
    (hbranch : ∀ t,t.maxWidth≤b+1 → ∀ x∈H,
      |forestBranchPsi H (forestHostStationary H (forestAdjMatrix G))
        (forestHostTransition H (forestAdjMatrix G)) (forestHostField H (forestAdjMatrix G) D) t x-1|≤1/32)
    (ω : ℝ) (hω : 0≤ω) (hω1 : ω≤1) (hω' : 4352*ω≤1)
    (hsmall : 2*(H.card:ℝ)*(4352*ω)^L≤1)
    (Q : (ForestPosition (ForestTop c)→X)→ℝ) (U : Finset (ForestPosition (ForestTop c)→X))
    (hU : ∀ f∈U,∀ i,f i∈H) (hQ : ∀ f∈U,0≤Q f) :
    let A := forestAdjMatrix G
    let π := forestHostStationary H A
    let P := forestHostTransition H A
    let μ := fun i=>forestMarkProb H G (ForestTop c) none i
    let B := C.cut J μ
    let ε := 2*(H.card:ℝ)*(4352*ω)^L
    (∀ g : X→ℝ,forestL2 H π (forestKernelApply H (fun x y=>P x y-π y) g)≤ω*forestL2 H π g) →
    B.Valid H T (forestPosDepth (ForestTop c)) ∧
    (1-ε)^T.card*(∑ f∈U,forestChartWeighted B T none Q f) ≤
      (∑ f∈U,forestChartWeighted C T none Q f) ∧
    (∑ f∈U,forestChartWeighted C T none Q f) ≤
      (1+ε)^T.card*(∑ f∈U,forestChartWeighted B T none Q f) := by
  classical
  dsimp only
  intro hOp
  let μ := fun i=>forestMarkProb H G (ForestTop c) none i
  have hH := forest_allowed_nonempty_from_degree H G hd
  have hp : (forestAllowed H G none).Nonempty := by
    classical
    unfold forestAllowed
    obtain ⟨x,hx⟩ := card_pos.mp (by exact_mod_cast hN : 0<H.card)
    exact ⟨x,mem_filter.mpr ⟨hx,True.intro⟩⟩
  have hS := forest_labelings_pos_of_allowed H G hH (ForestTop c) none hp
  have hZ : 0<∑ x∈H,forestHostDegree H (forestAdjMatrix G) x := by rw [hav]; positivity
  have hμ : ∀ i x,x∈H → 0<μ i x := by
    intro i x hx
    have hm := (forest_mark_actual_marginal_ratio H G D c b i hc hD hN hd hav hS hdeg hbranch x hx).1
    exact (mul_pos (by norm_num : (0:ℝ)<3/4) (div_pos (hd x hx) hZ)).trans_le hm
  have hC0 : ∀ i∈T,∀ p y,0≤C.row i p y := by
    intro i hi p y
    rw [(hTrace.1 i hi).2.2.2]
    apply forest_chart_path_row_nonneg
    intro i q z
    change 0≤forestRawMarkRow H G (forestPosChildShape (ForestTop c) i) q z
    unfold forestRawMarkRow
    by_cases h : z∈forestAllowed H G q
    · rw [ite_eq_left h]
      exact div_nonneg (Nat.cast_nonneg _) (sum_nonneg (fun _ _=>Nat.cast_nonneg _))
    · rw [ite_eq_right h]
  refine ⟨forest_chart_cut_valid C H T J μ (forestPosDepth (ForestTop c)) hC
    (fun i _ _=>forest_mark_sum_one H G _ none i hS),?_⟩
  refine forest_chart_cut_relative C T J μ none Q U (2*(H.card:ℝ)*(4352*ω)^L) (by positivity) hsmall hQ
    (fun f hf i hi=>hC0 i hi _ _) (fun f hf i hi hJ=>hμ i (f i) (hU f hf i)) ?_
  intro f hf i hi hiJ
  obtain ⟨_,⟨a,ha⟩,hL⟩ := hJ i hiJ
  unfold ForestMarkedChart.factor
  rw [ha]
  exact forest_actual_traced_row_relative H G D c b L hc T C w hTrace i a hi ha hL hD hN hd hav
    hdeg hbranch ω hω hω1 hω' (f a) (f i) (hU f hf a) (hU f hf i) hOp

end Physical
end
end JSP960.CriticalQuery.FixedSample

