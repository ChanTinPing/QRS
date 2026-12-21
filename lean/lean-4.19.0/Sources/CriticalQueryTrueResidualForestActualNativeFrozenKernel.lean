module

public import CriticalQueryTrueResidualForestActualNativeEditBudget
public import CriticalQueryTrueResidualForestActualCanonicalRemainder
public import CriticalQueryTrueResidualForestActualEditRegionComponents
public import CriticalQueryTrueResidualForestActualOriginalBadSource
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Filter Finset SimpleGraph FixedSample FIFO Poissonization JSP960.BookJointSurvival.Timeline
open scoped Topology Classical
noncomputable section
universe u

/-- Frozen exterior finite graph kernel comparison on the actual rank
terminal host. Bad source and large source component terms appear as
expectations, suitable for exact averaging over the original live sample. -/
theorem native_actual_forest_frozen_kernel (β : ℝ) (hβ : 0<β) (hβ' : β≤1/100) :
    ∃ C > (0:ℝ), ∃ pow > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      let r := √(n:ℝ)
      let d := ⌈(n:ℝ)^pow⌉₊
      let w := 2*d+5
      let eH := 40*(w:ℝ)^2*r^(-93/100:ℝ)
      let eC := C*r^(-17/20:ℝ)
      (w:ℝ)≤r^(1/100:ℝ) ∧
      ∀ (V : Type u) [LinearOrder V] [Fintype V], ∀ (z : OriginalRank n)
      (frozen : Finset (Fin n)) (Δ B K m : ℕ) (M E₀ : ℝ),
      let R := (univ : Finset (Fin n))
      let G := terminalSampleHost n z
      let H₀ := residualClosedHole G R frozen
      let P₀ := ForestPhysicalRetained H₀ G (fun A : SimpleGraph V=>A.IsAcyclic)
      let p := M/((n:ℝ)-1)
      let Q := fun f : P₀=>forestOriginalSliceDensityError G R (frozen∪(univ : Finset V).image f.val)
        Δ K (M/(n:ℝ)) E₀ ((n:ℝ)/8)+1/(n:ℝ)
      let a := @forestCanonicalLeft V _
      let b := @forestCanonicalRight V _
      let F := forestCanonicalRetainedDecode (V:=V) H₀ G
      let bad := fun f : P₀=>
        forestOriginalBadSource G R (frozen∪(univ : Finset V).image f.val) r M E₀ (r^(1-β)) K ∨
        (∃ x,(forestGraphicGraph a b (F f).val).degree x>d) ∨
        (∃ x,m<(forestComponentVertices ((forestGraphicGraph a b (F f).val).connectedComponentMk x)).card)
      nativeFIFOSpectralBad n z=false → (Fintype.card V:ℝ)≤2*r →
      (K:ℝ)≤r^(21/50:ℝ) → 2*m≤K → (Δ:ℝ)≤2*r → (B:ℝ)≤r^(1/200:ℝ) →
      (∀ x,(R.filter (G.Adj x)).card≤Δ) →
      (∀ x y,y≠x → (R.filter (fun q=>G.Adj x q∧G.Adj y q)).card≤B) →
      r/2≤M → M≤3*r/4 → 0≤E₀ →
      ∀ (P : FiniteLaw P₀) (c : ℝ), 0<c → (∀ f,P.mass f=c) →
      ∃ hp : 0<p, ∃ hp1 : p<1,
      EventTVBound (mapLaw P F).mass
        (edgeProductConditionedLaw (forestGraphicFeasible a b) (forest_graphic_empty a b) p hp hp1).mass (√(
          1296*r*mean P (fun f=>(Q f)^2)+
          72*(2*eH+4*eC)^2*mean P (fun f=>forestActualCubicMass a b (F f).val)+
          36*r*mean P (fun f=>if bad f then 1 else 0))) := by
  classical
  obtain ⟨C,hC,pow,hpow,hLocal⟩ := native_forest_edit_budget_from_one_source.{u,u} β hβ hβ'
  refine ⟨C,hC,pow,hpow,?_⟩
  filter_upwards [hLocal,eventually_ge_atTop (100:ℕ)] with n hLocal hn
  dsimp only
  refine ⟨hLocal.1,?_⟩
  intro V _ _ z frozen Δ B K m M E₀
  intro hSpec hV hK hKM hΔ hB hDeg hCode hM hMU hE P c hc hUniform
  let r := √(n:ℝ)
  let d := ⌈(n:ℝ)^pow⌉₊
  let w := 2*d+5
  let eH := 40*(w:ℝ)^2*r^(-93/100:ℝ)
  let eC := C*r^(-17/20:ℝ)
  let R := (univ : Finset (Fin n))
  let G := terminalSampleHost n z
  let H₀ := residualClosedHole G R frozen
  let P₀ := ForestPhysicalRetained H₀ G (fun A : SimpleGraph V=>A.IsAcyclic)
  let p := M/((n:ℝ)-1)
  let Q := fun f : P₀=>forestOriginalSliceDensityError G R (frozen∪(univ : Finset V).image f.val)
    Δ K (M/(n:ℝ)) E₀ ((n:ℝ)/8)+1/(n:ℝ)
  let a := @forestCanonicalLeft V _
  let b := @forestCanonicalRight V _
  let F := forestCanonicalRetainedDecode (V:=V) H₀ G
  let bad := fun f : P₀=>
    forestOriginalBadSource G R (frozen∪(univ : Finset V).image f.val) r M E₀ (r^(1-β)) K ∨
    (∃ x,(forestGraphicGraph a b (F f).val).degree x>d) ∨
    (∃ x,m<(forestComponentVertices ((forestGraphicGraph a b (F f).val).connectedComponentMk x)).card)
  have hn0 : 0<(n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hn' : (100:ℝ)≤n := by exact_mod_cast hn
  have hr0 : 0<r := Real.sqrt_pos.mpr hn0
  have hR2 : r^2=n := Real.sq_sqrt hn0.le
  have hr10 : 10≤r := by
    have h := Real.sqrt_le_sqrt hn'
    simpa only [r,show √(100:ℝ)=10 by rw [show (100:ℝ)=10^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤10)]] using h
  have hDen : 0<(n:ℝ)-1 := by linarith only [hn']
  change M≤3*r/4 at hMU
  have hM0 : 0<M := (by positivity : 0<r/2).trans_le hM
  have hp : 0<p := div_pos hM0 hDen
  have hp4 : p≤1/4 := by
    apply (div_le_iff₀ hDen).mpr
    rw [←hR2]
    change M≤1/4*(r^2-1)
    nlinarith only [hMU,hr10,mul_le_mul_of_nonneg_right hr10 hr0.le]
  have hs : p*(Fintype.card V:ℝ)≤2 := by
    change (Fintype.card V:ℝ)≤2*r at hV
    have h := mul_le_mul_of_nonneg_left hV hp.le
    refine h.trans ?_
    unfold p
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hDen).mpr
    have hh := mul_le_mul_of_nonneg_right hMU (show 0≤2*r by positivity)
    rw [←hR2]
    nlinarith only [hh,hr10,mul_le_mul_of_nonneg_right hr10 hr0.le]
  have hQ (f : P₀) : 0≤Q f := by
    unfold Q forestOriginalSliceDensityError forestPhysicalSwapBudget
    positivity
  let D := fun (f : P₀) (y : CanonicalForestState V)=>
    forestActualMeanDegree (forestPhysicalEditHole a b H₀ G (F f).val y.val f.val) G
  have h := forest_canonical_remainder_sparse_eventTV p (2*r) hp hp4 hV hs H₀ G P c hc hUniform bad D Q eH eC
    (by unfold eH; positivity) (by unfold eC; positivity) hQ (by
      intro f y hRate hBad hQ'
      have hNear : edgeBirthNeighbor (F f).val y.val ∨ edgeBirthNeighbor y.val (F f).val := by
        unfold edgeHeatBathRate at hRate
        split_ifs at hRate with h₁ h₂
        · exact Or.inl h₁
        · exact Or.inr h₂
        · norm_num at hRate
      let dc : DecidableEq (ForestCanonicalEdge V) := Classical.decEq _
      have hNear' : @edgeBirthNeighbor _ dc (F f).val y.val ∨ @edgeBirthNeighbor _ dc y.val (F f).val := by
        rcases hNear with ⟨e,he,hEq⟩|⟨e,he,hEq⟩
        · refine Or.inl ⟨e,he,?_⟩
          rw [hEq]
          ext i
          simp
        · refine Or.inr ⟨e,he,?_⟩
          rw [hEq]
          ext i
          simp
      have hWidth (x : V) : (forestGraphicGraph a b (F f).val).degree x≤d :=
        le_of_not_gt (fun hx=>hBad (Or.inr (Or.inl ⟨x,hx⟩)))
      have hComp (x : V) : (forestComponentVertices ((forestGraphicGraph a b (F f).val).connectedComponentMk x)).card≤m :=
        le_of_not_gt (fun hx=>hBad (Or.inr (Or.inr ⟨x,hx⟩)))
      have hReg := (forest_edit_region_from_source_components a b (F f).val y.val hNear'
        (fun i=>i.property.ne) m hComp).trans hKM
      obtain ⟨hRows,hSize,hOm⟩ := forest_original_bad_source_decode G R _ r M E₀ (r^(1-β)) K
        (fun hh=>hBad (Or.inl hh))
      refine hLocal.2 V (ForestCanonicalEdge V) z a b (F f).val y.val frozen f.val Δ B K M E₀ hSpec
        f.property.2.1 f.property.1 hNear' (fun i=>i.property.ne) hWidth hReg hK hΔ hB hDeg hCode
        (physical_terminal_sampleHost_isTriangleFree n z) hM hE hQ' ?_ ?_ hOm
      · simpa only [R,card_univ,Fintype.card_fin] using hRows
      · simpa only [R,card_univ,Fintype.card_fin] using hSize)
  refine ⟨hp,lt_of_le_of_lt hp4 (by norm_num),?_⟩
  intro event
  refine (h event).trans ?_
  apply Real.sqrt_le_sqrt
  have hInd : (fun f=>@ite ℝ (bad f) (Classical.propDecidable (bad f)) 1 0)=
      (fun f=>if bad f then (1:ℝ) else 0) := by
    funext f
    by_cases hh : bad f <;> simp only [if_pos,if_neg,hh]
  rw [hInd]
  change 648*(2*r)*mean P (fun f=>(Q f)^2)+
    72*(2*eH+4*eC)^2*mean P (fun f=>forestActualCubicMass a b (F f).val)+18*(2*r)*mean P (fun f=>if bad f then 1 else 0)≤
    1296*r*mean P (fun f=>(Q f)^2)+
    72*(2*eH+4*eC)^2*mean P (fun f=>forestActualCubicMass a b (F f).val)+36*r*mean P (fun f=>if bad f then 1 else 0)
  exact le_of_eq (by ring)

#print axioms native_actual_forest_frozen_kernel
end
end JSP960.CriticalQuery.Predictable



