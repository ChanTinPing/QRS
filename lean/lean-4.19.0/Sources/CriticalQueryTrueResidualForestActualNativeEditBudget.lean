module

public import CriticalQueryTrueResidualForestActualUniformTwoShapesPower
public import CriticalQueryTrueResidualForestActualNativeHoleModePower
public import CriticalQueryTrueResidualForestActualEditOriginalDensity
public import CriticalQueryTrueResidualForestActualCanonicalLabel
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Filter Finset SimpleGraph FixedSample FIFO JSP960.BookJointSurvival.Timeline
open scoped Topology Classical
noncomputable section
universe u v

/-- The true original-source events imply both local forest comparisons
after freezing any actual exterior and doing either orientation of a
single edit. The degree, geometry, spectra and density here refer to
one and the same physical graph and common hole. -/
theorem native_forest_edit_budget_from_one_source (β : ℝ) (hβ : 0<β) (hβ' : β≤1/100) :
    ∃ C > (0:ℝ), ∃ pow > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      let r := √(n:ℝ)
      let d := ⌈(n:ℝ)^pow⌉₊
      let w := 2*d+5
      let eH := 40*(w:ℝ)^2*r^(-93/100:ℝ)
      let eC := C*r^(-17/20:ℝ)
      (w:ℝ)≤r^(1/100:ℝ) ∧
      ∀ (V : Type u) (E : Type v) [Fintype V] [DecidableEq V], ∀ (z : OriginalRank n) (a b : E→V) (S T : Finset E) (frozen : Finset (Fin n)) (f : V→Fin n)
      (Δ B K : ℕ) (M E₀ : ℝ),
      let R := (univ : Finset (Fin n))
      let G := terminalSampleHost n z
      let Z := frozen∪(univ : Finset V).image f
      let p₁ := M/(n:ℝ)
      let p := M/((n:ℝ)-1)
      let Q := forestOriginalSliceDensityError G R Z Δ K p₁ E₀ ((n:ℝ)/8)+1/(n:ℝ)
      nativeFIFOSpectralBad n z=false → Function.Injective f →
      (∀ v,f v∈residualClosedHole G R frozen) →
      (edgeBirthNeighbor S T ∨ edgeBirthNeighbor T S) →
      (∀ i,a i≠b i) → (∀ x,(forestGraphicGraph a b S).degree x≤d) →
      (forestEditRegion a b S T).card≤K → (K:ℝ)≤r^(21/50:ℝ) →
      (Δ:ℝ)≤2*r → (B:ℝ)≤r^(1/200:ℝ) →
      (∀ x,(R.filter (G.Adj x)).card≤Δ) →
      (∀ x y,y≠x → (R.filter (fun q=>G.Adj x q∧G.Adj y q)).card≤B) →
      (∀ z x y,G.Adj z x → G.Adj z y → ¬G.Adj x y) →
      r/2≤M → 0≤E₀ → Q≤1/2 →
      ¬forestHoleRowsBad G R Z K p₁ E₀ →
      (n:ℝ)/8≤(residualClosedHole G R Z).card →
      (∀ J⊆Z,J.card≤K → ∀ H : Finset (Fin n), H=residualClosedHole G R (Z\J) →
        let D := forestActualMeanDegree H G
        r/32≤D → r^2/8≤(H.card:ℝ) →
        (∀ x∈H, |((H.filter (G.Adj x)).card:ℝ)/D-1|≤64*(2*r^(53/100:ℝ)+9*r^(1-β))/r) ∧
        (∑ x∈H,1/(H.card:ℝ)*(((H.filter (G.Adj x)).card:ℝ)/D-1)^2)≤r^(-93/100:ℝ)) →
      let H := forestPhysicalEditHole a b (residualClosedHole G R frozen) G S T f
      let D := forestActualMeanDegree H G
      let q := D/(H.card:ℝ)
      0<H.card ∧ 0<D ∧ |q-p|≤p*Q ∧
      forestLocalShapeBudget H G (forestGraphicGraph a b S) (forestEditRegion a b S T) D q eH eC ∧
      forestLocalShapeBudget H G (forestGraphicGraph a b T) (forestEditRegion a b S T) D q eH eC := by
  obtain ⟨α,hα,hMix⟩ := native_original_hole_mode_from_source_pow β hβ hβ'
  obtain ⟨C,hC,pow,hpow,hLocal⟩ := forest_actual_edit_two_shapes_uniform_types.{u,0,v} α hα
  refine ⟨C,hC,pow,hpow,?_⟩
  filter_upwards [hMix,hLocal,eventually_ge_atTop (4:ℕ)] with n hMix hLocal hn
  dsimp only
  refine ⟨hLocal.1,?_⟩
  intro V E _ _ z a b S T frozen f Δ B K M E₀
  intro hSpec hInj hRoster hNear hNoLoop hWidth hRegion hK hΔ hB hDeg hCode hStar hM hE hQ hRows hSize hOm
  let r := √(n:ℝ)
  let R := (univ : Finset (Fin n))
  let G := terminalSampleHost n z
  let H := forestPhysicalEditHole a b (residualClosedHole G R frozen) G S T f
  let D := forestActualMeanDegree H G
  let Z := frozen∪(univ : Finset V).image f
  let J := (forestEditRegion a b S T).image f
  let A := forestAdjMatrix G
  have hn0 : 0<(n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hr0 : 0<r := Real.sqrt_pos.mpr hn0
  have hr : 1<r := by
    unfold r
    have h := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ)≤1)
      (show (1:ℝ)<n by exact_mod_cast (show 1<n by omega))
    simpa only [Real.sqrt_one] using h
  have hR : (R.card:ℝ)=r^2 := by
    unfold R r
    rw [Real.sq_sqrt hn0.le]
    simp only [card_univ,Fintype.card_fin]
  obtain ⟨hSizeH,hD,hDensity⟩ :=
    forest_edit_original_density_geometry a b S T G R frozen f hInj hRoster K Δ hRegion
      (subset_univ _) r M E₀ hr hR hM hE (fun x _=>hDeg x) hStar
      (by simpa only [R,card_univ,Fintype.card_fin] using hQ)
      (by simpa only [R,card_univ,Fintype.card_fin] using hRows)
      (by simpa only [R,card_univ,Fintype.card_fin] using hSize)
  obtain ⟨hJ,hJc,hHole⟩ := forest_actual_edit_original_whole_sample a b R frozen G S T f hInj hRoster
  change J⊆Z at hJ
  change J.card=(forestEditRegion a b S T).card at hJc
  change H=residualClosedHole G R (Z\J) at hHole
  have hJK : J.card≤K := hJc ▸ hRegion
  have hHR : H⊆R := by rw [hHole,residualClosedHole]; exact sdiff_subset
  have hNc : 0<(H.card:ℝ) := (by positivity : 0<r^2/8).trans_le hSizeH
  have hN : 0<H.card := by exact_mod_cast hNc
  have hD0 : 0<D := (by positivity : 0<r/32).trans_le hD
  obtain ⟨hCorr,hV⟩ := hOm J hJ hJK H hHole hD hSizeH
  obtain ⟨hSup,hσ,hOp⟩ := hMix z hSpec H hD hNc hCorr
  have hΔH (x : Fin n) (_hx : x∈H) : (H.filter (G.Adj x)).card≤Δ :=
    (card_le_card (filter_subset_filter _ hHR)).trans (hDeg x)
  have hBH (x : Fin n) (_hx : x∈H) (y : Fin n) (_hy : y∈H) (hne : y≠x) :
      (H.filter (fun v=>G.Adj x v∧G.Adj y v)).card≤B :=
    (card_le_card (filter_subset_filter _ hHR)).trans (hCode x y hne)
  have hm := forest_hole_meanDegree_card G H hNc
  have hm' : (∑ x∈H,forestHostDegree H A x)=(H.card:ℝ)*D := by
    unfold forestHostDegree A
    simp_rw [forest_adj_degree_card H G]
    exact hm
  have hDU : D≤2*r := by
    have h := sum_le_sum (s:=H) (fun x hx=>show ((H.filter (G.Adj x)).card:ℝ)≤(Δ:ℝ) by exact_mod_cast hΔH x hx)
    rw [hm,sum_const,nsmul_eq_mul] at h
    exact (le_of_mul_le_mul_left h hNc).trans hΔ
  have hVU : (∑ x∈H,(forestHostDegree H A x/D-1)^2)/(H.card:ℝ)≤r^(-93/100:ℝ) := by
    unfold forestHostDegree A
    simp_rw [forest_adj_degree_card H G,div_eq_mul_inv] at hV ⊢
    rw [Finset.sum_mul]
    simpa only [one_mul,mul_comm ((H.card:ℝ)⁻¹)] using hV
  have hNU : (H.card:ℝ)≤r^2 := by rw [←hR]; exact_mod_cast card_le_card hHR
  have h := hLocal.2 V (Fin n) E a b S T H G D (r^(-α)) (r^(-α)) Δ B K hSizeH hNU hD hDU hΔ hB hK
    (by positivity) hσ le_rfl (by positivity) le_rfl (fun x hx=>by
      convert hΔH x hx using 1
      congr 1
      ext q
      simp) (fun x hx y hy hne=>by
      convert hBH x hx y hy hne.symm using 1
      congr 1
      ext q
      simp) hm' hSup hVU hOp hNear hNoLoop hWidth hRegion
  refine ⟨hN,hD0,?_,h S (Or.inl rfl),h T (Or.inr rfl)⟩
  simpa only [R,card_univ,Fintype.card_fin] using hDensity

#print axioms native_forest_edit_budget_from_one_source
end
end JSP960.CriticalQuery.Predictable

