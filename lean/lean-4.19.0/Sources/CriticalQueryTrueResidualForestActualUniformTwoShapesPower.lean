module

public import CriticalQueryTrueResidualForestActualMixingNumeric
public import CriticalQueryTrueResidualForestActualSparseEditScalars
public import CriticalQueryTrueResidualForestActualUniformChordSmallShapes
public import CriticalQueryTrueResidualForestActualEditDegree
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Filter Finset SimpleGraph FixedSample
open scoped Topology Classical
noncomputable section
universe u v q

/-- Combined two-shape budget on the *same literal edit hole*: once the
observable common-hole corridors hold, there is no further hypothesis on
test shapes or conditioned graph probabilities. -/
theorem forest_actual_edit_two_shapes_uniform_types (α : ℝ) (hα : 0<α) :
    ∃ C > (0:ℝ), ∃ pow > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      let r := √(n:ℝ)
      let d := ⌈(n:ℝ)^pow⌉₊
      let b := 2*d+2
      let w := b+3
      let v := r^(-93/100:ℝ)
      let eH := 40*(w:ℝ)^2*v
      let eC := C*r^(-17/20:ℝ)
      (w:ℝ)≤r^(1/100:ℝ) ∧ ∀ (V : Type u) (X : Type v) (E : Type q)
      [Fintype V] [Fintype X] [DecidableEq X], ∀ (a b' : E→V) (S T : Finset E)
      (H : Finset X) (G : SimpleGraph X) (D σ ω : ℝ) (B₁ B₂ K : ℕ),
      let A := forestAdjMatrix G
      let P := forestHostTransition H A
      let π := forestHostStationary H A
      r^2/8≤(H.card:ℝ) → (H.card:ℝ)≤r^2 → r/32≤D → D≤2*r →
      (B₁:ℝ)≤2*r → (B₂:ℝ)≤r^(1/200:ℝ) → (K:ℝ)≤r^(21/50:ℝ) →
      0≤σ → σ≤1/32 → σ≤r^(-α) → 0≤ω → ω≤r^(-α) →
      (∀ x∈H,(H.filter (G.Adj x)).card≤B₁) →
      (∀ x∈H,∀ y∈H,x≠y → (H.filter (fun z=>G.Adj x z∧G.Adj y z)).card≤B₂) →
      (∑ x∈H,forestHostDegree H A x)=(H.card:ℝ)*D →
      (∀ x∈H,|forestHostDegree H A x/D-1|≤σ) →
      (∑ x∈H,(forestHostDegree H A x/D-1)^2)/(H.card:ℝ)≤v →
      (∀ g : X→ℝ,forestL2 H π (forestKernelApply H (fun x y=>P x y-π y) g)≤ω*forestL2 H π g) →
      (edgeBirthNeighbor S T ∨ edgeBirthNeighbor T S) →
      (∀ i,a i≠b' i) → (∀ x,(forestGraphicGraph a b' S).degree x≤d) →
      (forestEditRegion a b' S T).card≤K →
      ∀ W : Finset E, (W=S ∨ W=T) →
        forestLocalShapeBudget H G (forestGraphicGraph a b' W) (forestEditRegion a b' S T)
          D (D/(H.card:ℝ)) eH eC := by
  obtain ⟨L,hL⟩ := exists_nat_gt (6/α)
  have hL' : 6<α*(L:ℝ) := by
    simpa only [mul_comm (L:ℝ) α] using (div_lt_iff₀ hα).mp hL
  obtain ⟨C,hC,W,hChord⟩ := forest_chord_small_shape_budget_uniform.{v} L
  obtain ⟨pow,hpow,hMix⟩ := forest_common_hole_mixing_numeric α hα L W hL'
  have hSc := forest_actual_sparse_edit_scalars C hC.le
  refine ⟨C,hC,pow,hpow,?_⟩
  filter_upwards [hMix,hSc,eventually_ge_atTop (1:ℕ)] with n hMix hSc hn
  dsimp only
  let r := √(n:ℝ)
  let d := ⌈(n:ℝ)^pow⌉₊
  let b := 2*d+2
  let w := b+3
  let v := r^(-93/100:ℝ)
  have hr : 1≤r := by
    unfold r
    simpa using Real.sqrt_le_sqrt (show (1:ℝ)≤n by exact_mod_cast hn)
  have hr0 : 0<r := zero_lt_one.trans_le hr
  have hv : 0≤v := by unfold v; positivity
  have hv1 : v≤1 := by unfold v; simpa only [Real.rpow_zero] using
    Real.rpow_le_rpow_of_exponent_le hr (by norm_num : (-93/100:ℝ)≤0)
  have hw_eq : w=2*⌈(n:ℝ)^pow⌉₊+5 := by unfold w b d; omega
  have hw := (hMix (r^2) r 0 0 (by positivity) le_rfl (by linarith only [hr0])
    le_rfl (by positivity) le_rfl (by positivity)).2.1
  rw [←hw_eq] at hw
  refine ⟨hw,?_⟩
  intro V X E _ _ _ a b' S T H G D σ ω B₁ B₂ K
  intro hN hNU hD hDU hB₁ hB₂ hK hσ hσ1 hσU hω hωU hDeg hCode hMean hSup hRMS
    hSpec hNear hNoLoop hSrc hReg W' hW'
  let A := forestAdjMatrix G
  have hN0 : 0<(H.card:ℝ) := (by positivity : 0<r^2/8).trans_le hN
  have hD0 : 0<D := (by positivity : 0<r/32).trans_le hD
  obtain ⟨mp,mw,mω,mε,mZ,mT,mTiny,mW,mTail⟩ :=
    hMix H.card D ω σ (Nat.cast_nonneg _) hNU hD hω hωU hσ hσU
  rw [←hw_eq] at mp mw mZ mT mTiny mW mTail
  obtain ⟨hp,hp1,hkr,hps,hps1,hu,hku,hδ,hKe⟩ := hSc H.card D B₁ B₂ K v w hN hD hDU
    (Nat.cast_nonneg _) hB₁ (Nat.cast_nonneg _) hB₂ (Nat.cast_nonneg _) hK hv le_rfl (Nat.cast_nonneg _) mw
  have hMin (x : X) (hx : x∈H) : D/2≤forestHostDegree H A x := by
    obtain ⟨h,_⟩ := abs_le.mp (hSup x hx)
    have hh := (le_div_iff₀ hD0).mp (show 1-σ≤forestHostDegree H A x/D from by linarith only [h])
    have hσD := mul_le_mul_of_nonneg_right hσ1 hD0.le
    nlinarith only [hh,hσD,hD0]
  have hCap (x : X) (hx : x∈H) : forestHostDegree H A x≤2*D := by
    obtain ⟨_,h⟩ := abs_le.mp (hSup x hx)
    have hh := (div_le_iff₀ hD0).mp (show forestHostDegree H A x/D≤1+σ from by linarith only [h])
    have hσD := mul_le_mul_of_nonneg_right hσ1 hD0.le
    nlinarith only [hh,hσD,hD0]
  have hs : 1/r≤1 := (div_le_iff₀ hr0).mpr (by simpa only [one_mul] using hr)
  have hω1 : ω≤1 := by nlinarith only [mω,hω]
  refine forest_local_shape_budget_from_scalar H G (forestGraphicGraph a b' W') (forestEditRegion a b' S T)
    D _ v σ ω (2*d+2) L 7 B₁ B₂ L hD0 hN0 hv hv1 hσ hσ1 hMin hCap hMean hSup hRMS
    hDeg hCode hω hω1 mω (mε.trans hs) hp1 mZ mT mTiny mW mTail hSpec ?_
  intro t f hf
  have hDW := forest_edit_width_from_source a b' S T hNear d hSrc W' hW'
  obtain ⟨ht,ht0,htK⟩ := forest_actual_edit_both_shape_geometry a b' S T W' hNear hNoLoop hW' (d+1) K hDW hReg t f hf
  have ht' : t.maxWidth≤2*d+2 := ht.trans (max_le (by omega) (by omega))
  refine ⟨ht',ht0,?_⟩
  exact hChord X r D (744*(w:ℝ)^2*v) ω H b B₁ B₂ K hr hN hD hp hω mε (by positivity)
    hδ hu hkr hps hps1 hku mp hKe t ht0 htK

#print axioms forest_actual_edit_two_shapes_uniform_types
end
end JSP960.CriticalQuery.Predictable

