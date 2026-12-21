module

public import BookPrivateCavitySameMReservoirActualParity
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.Reservoir
open Classical Filter
open scoped Topology BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V] [Fintype (Sym2 V)]

omit [Fintype V] in
theorem actual_exposure_disjoint_offdiag (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (b : Sym2 V→Bool) (hTri : triangleFreeBool A) :
    Disjoint (fullExposedEdges A sym b) (fullMaskedEdges b) ∧
    ∀ e∈fullExposedEdges A sym b∪fullMaskedEdges b,¬e.IsDiag := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro e hF hR
    have h1 := (Finset.mem_filter.mp hF).2.2
    have h2 := (Finset.mem_filter.mp hR).2.2
    rw [h1] at h2
    contradiction
  · intro e he
    rcases Finset.mem_union.mp he with hF|hR
    · refine Sym2.inductionOn e (fun x y hF => ?_) hF
      have hxy : A x y=true := (Finset.mem_filter.mp hF).2.1
      rw [Sym2.mk_isDiag_iff]
      intro hh
      rw [hh] at hxy
      exact hTri _ _ _ hxy hxy hxy
    · exact (Finset.mem_filter.mp hR).2.1

theorem actual_weight_from_parity_windows (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (b : Sym2 V→Bool) (Base J X Y : RowState V) (p : Finset V) (d parity : ℕ) (uv : Bool)
    (hData : StaticExteriorInput A sym b Base p d)
    (hParity : ∀ S T : RowState V,rowPairEligible d S T→actualCropParityBounds A sym b Base S T p)
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hX : X∈cappedPinnedRows (fullExposedEdges A sym b) uv d parity J)
    (hY : Y∈cappedRowStates (fullExposedEdges A sym b) uv d parity)
    (hSw : actualRowSwitchRel (fullExposedEdges A sym b) uv J X Y=true) :
    let F := fullExposedEdges A sym b
    let R := fullMaskedEdges b
    let z := pinActivityCap (Fintype.card V)
    let M := exactOutsideFullBudget A sym b Base
    rowWeight F R p uv M X≤(2*Real.exp (4*d*z))*z^(J.1.card+J.2.card-rowSwitchAdded J)*rowWeight F R p uv M Y := by
  dsimp only
  let F := fullExposedEdges A sym b
  let R := fullMaskedEdges b
  let z := pinActivityCap (Fintype.card V)
  let M := exactOutsideFullBudget A sym b Base
  let n := (Fintype.card V:ℝ)
  let c := (3/2:ℝ)/(Fintype.card (V→Bool):ℝ)
  let s := J.1.card+J.2.card-rowSwitchAdded J
  let t₀ := outsideBudget M X-F.card
  let t₁ := outsideBudget M Y-F.card
  let Δ := 3*fixedMaskK n
  have hn : 0<n := by linarith [hData.small.1]
  have hV : Nonempty V := Fintype.card_pos_iff.mp (by dsimp [n] at hn; exact_mod_cast hn)
  have hz : 0<z := div_pos (by norm_num) (Real.sqrt_pos.2 hn)
  have hc : 0<c := by
    have hc' : 0<Fintype.card (V→Bool) := Fintype.card_pos_iff.mpr ⟨fun _=>false⟩
    exact div_pos (by norm_num) (by exact_mod_cast hc')
  obtain ⟨hX',hJ₁,hJ₂⟩ := Finset.mem_filter.mp hX
  obtain ⟨hXF,hX₁,hX₂,hXp₁,hXp₂⟩ := (Finset.mem_filter.mp hX').2
  obtain ⟨hYF,hY₁,hY₂,hYp₁,hYp₂⟩ := (Finset.mem_filter.mp hY).2
  have hXX : rowPairEligible d X X := ⟨hX₁,hX₂,hX₁,hX₂,hXp₁.trans hXp₂.symm⟩
  have hXY : rowPairEligible d X Y := ⟨hX₁,hX₂,hY₁,hY₂,hYp₁.trans hYp₂.symm⟩
  have hP₀ := (hParity X X hXX).2
  have hP₁ := (hParity X Y hXY).1
  have hOld := (actual_cropped_kernel_ready A sym b Base X X p d hData.mask hData.small hData.cap
    hData.base₁ hData.base₂ hX₁ hX₂ hX₁ hX₂ hData.totalLow hData.totalHigh hData.zero hData.pEven
    hXX.2.2.2.2 hData.triangle).1
  have hNew := (actual_cropped_kernel_ready A sym b Base X Y p d hData.mask hData.small hData.cap
    hData.base₁ hData.base₂ hX₁ hX₂ hY₁ hY₂ hData.totalLow hData.totalHigh hData.zero hData.pEven
    hXY.2.2.2.2 hData.triangle).2
  have hMX : F.card+X.1.card+X.2.card<M := by
    have hT := hOld.tLow
    have hT0 : (0:ℝ)<t₀ := (show 0<(33/100:ℝ)*fixedMaskQ n*n^(3/2:ℝ) by
      exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hn _)) (Real.rpow_pos_of_pos hn _)).trans_le hT
    have hh : 0<t₀ := by exact_mod_cast hT0
    dsimp [t₀,outsideBudget] at hh
    omega
  have he : t₁=t₀+s := (rowSwitchOutsideBudget_shift F uv J X Y M hMX hJ₁ hJ₂ hSw).2.2.2
  obtain ⟨hD,hNoLoop⟩ := actual_exposure_disjoint_offdiag A sym b hData.triangle
  refine actual_row_weight_ratio F R p uv M J X Y Δ d z c hV hz.le hZ hc
    hXF hYF hNoLoop hD hX₁ hX₂ hMX hJ₁ hJ₂ hSw ?_
  dsimp only
  refine ⟨hData.mask.ordinary.adm,?_,?_,?_,?_,?_⟩
  · intro T hT
    exact (reservoir_constraint_width physicalTriangleSites F R physicalTriangle_card
      (physical_host_triangle_free A sym b hData.triangle) T hT).2.1
  · rw [←he]
    exact hNew.1
  · rw [←he]
    exact hNew.2
  · simpa only [actualCropParityBounds,actualCrop,Finset.inter_self,actualCropRules,actualCropT] using hP₀
  · rw [←he]
    exact hP₁

theorem frozenNeighborhood_degree_le (A : V→V→Bool) (sym : ∀x y,A x y=A y x) (b : Sym2 V→Bool)
    (d : ℕ) (hD : ∀x,degreeReal A x≤d) (v : V) :
    (frozenNeighborhood (fullExposedEdges A sym b) v).card≤d := by
  have hh : frozenNeighborhood (fullExposedEdges A sym b) v⊆fullNeighbors A v := by
    intro x hx
    have he := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2.1⟩
  have hc := Finset.card_le_card hh
  exact hc.trans (by have hh := hD v; unfold degreeReal at hh; exact_mod_cast hh)

theorem actual_static_positive_pins_final (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (b : Sym2 V→Bool) (Base J : RowState V) (p : Finset V) (d parity r : ℕ) (uv : Bool)
    (hData : StaticExteriorInput A sym b Base p d)
    (hParity : ∀ S T : RowState V,rowPairEligible d S T→actualCropParityBounds A sym b Base S T p)
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hdLo : Real.sqrt (Fintype.card V)/2≤d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V))
    (hD : ∀x,degreeReal A x≤d)
    (hRoom : r+1+d*d+3*d≤Fintype.card V) (hRoom' : (1/5:ℝ)*(d:ℝ)^2≤r) :
    let F := fullExposedEdges A sym b
    let R := fullMaskedEdges b
    let z := pinActivityCap (Fintype.card V)
    let M := exactOutsideFullBudget A sym b Base
    (∑ X∈cappedPinnedRows F uv d parity J,rowWeight F R p uv M X) ≤
      (200*Real.exp 4)*z^(J.1.card+J.2.card)*(∑ X∈cappedRowStates F uv d parity,rowWeight F R p uv M X) ∧
       (d:ℝ)*z≤(117/125:ℝ) := by
  dsimp only
  let n := (Fintype.card V:ℝ)
  let F := fullExposedEdges A sym b
  let R := fullMaskedEdges b
  let z := pinActivityCap n
  let M := exactOutsideFullBudget A sym b Base
  have hn : 0<n := by linarith [hData.small.1]
  have hSq : 0<Real.sqrt n := Real.sqrt_pos.2 hn
  have hz : 0<z := div_pos (by norm_num) hSq
  have hd : 0<d := by exact_mod_cast ((show 0<Real.sqrt n/2 by positivity).trans_le hdLo)
  have hβ := (physical_pin_branching_margin n d hn hdHi).1
  have hc : (1/2:ℝ)≤(d:ℝ)*z := by
    have h := mul_le_mul_of_nonneg_right hdLo hz.le
    have he : Real.sqrt n/2*z=13/20 := by
      unfold z pinActivityCap
      field_simp [hSq.ne']
      ring
    rw [he] at h
    linarith
  refine ⟨?_,hβ⟩
  have hh := actual_capped_positive_pins F R p uv M d parity r J z (1/5) (1/2)
    hd hz (hβ.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc hRoom'
    (frozenNeighborhood_degree_le A sym b d hD) hRoom
    (fun X hX Y hY hSw => actual_weight_from_parity_windows A sym b Base J X Y p d parity uv hData hParity hZ hX hY hSw)
  convert hh using 1
  ring

end JSP960.BookPrivateCavity.SameM.Reservoir

