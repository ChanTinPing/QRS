module

public import BookPrivateCavitySameMStaticObservedSusceptibility
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir Filter
open scoped Topology BigOperators

/-- Uniform over all current actual exteriors and masks, with no requirement
that a legal good choice exists for every n. The bad subsequence supplies its
own choices, avoiding a hidden diagonal or an inhabited-fibre hypothesis. -/
theorem actual_cropped_parity_all_exteriors_eventually
    {V : ℕ→Type*} [∀n,Fintype (V n)] [∀n,DecidableEq (V n)]
    (hInf : Tendsto (fun n => (Fintype.card (V n):ℝ)) atTop atTop) :
    ∀ᶠ n in atTop, ∀ (A : V n→V n→Bool) (sym : ∀ x y,A x y=A y x)
      (b : Sym2 (V n)→Bool) (Base : RowState (V n)) (p : Finset (V n)) (d : ℕ),
      StaticExteriorInput A sym b Base p d →
      ∀ X Y : RowState (V n),rowPairEligible d X Y → actualCropParityBounds A sym b Base X Y p := by
  classical
  by_contra! h
  obtain ⟨f,hf,hbad⟩ := extraction_of_frequently_atTop (Filter.not_eventually.mp h)
  push Not at hbad
  choose A sym b Base p d hD X Y hxy hNot using hbad
  have ht : Tendsto (fun i => (Fintype.card (V (f i)):ℝ)) atTop atTop :=
    hInf.comp hf.tendsto_atTop
  have hAll := actual_cropped_parity_uniform (V:=fun i=>V (f i)) A sym b Base p d ht
    (Eventually.of_forall hD)
  obtain ⟨i,hi⟩ := hAll.exists
  exact hNot i (hi (X i) (Y i) (hxy i))


variable {V : Type*} [Fintype V] [DecidableEq V]

structure StaticActualHostRegime {k : ℕ} (d r : ℕ) (G : StaticParityGraphType V k) : Prop where
  staticSmall : fixedCropSmall (Fintype.card V)
  capScale : (d:ℝ)≤Real.sqrt (Fintype.card V)
  capRows : staticDegreeCap d G
  totalLow : (35/100:ℝ)*(Fintype.card V:ℝ)^(3/2:ℝ)≤
    (allFullHost (parityGraphOutside G) (parityGraphOutside_sym G)).card
  totalHigh : ((allFullHost (parityGraphOutside G) (parityGraphOutside_sym G)).card:ℝ)≤
    (36/100:ℝ)*(Fintype.card V:ℝ)^(3/2:ℝ)
  zero : (3/10:ℝ)*(Fintype.card V:ℝ)^2≤(freeFullSites (parityGraphOutside G)).card
  pEven : (actualGraphOutsideParity V k).card%2=0
  degree : ∀ t,degreeReal (parityGraphOutside G) t≤d
  room : r+1+d*d+3*d≤Fintype.card V
  roomLower : (1/5:ℝ)*(d:ℝ)^2≤r
  budgetLower : 2*d≤parityGraphObsInteriorCount G

theorem parityGraphOutside_triangle {k : ℕ} (G : StaticParityGraphType V k) :
    ∀ x y z,parityGraphOutside G x y=true → parityGraphOutside G x z=true →
      parityGraphOutside G y z=true → False := by
  intro x y z hxy hxz hyz
  have hG := pinnedRows_decode_full_graph G.1 G.2.1 G.2.2.1
  have ht : triangleFreeBool
      (pinnedTwoRowGraph (decodedExterior G.1 G.2.1) (decodedRootRows G.1).1
          (decodedRootRows G.1).2 (decodedRootBridge G.1)) := hG.symm ▸ G.2.2.2.1
  exact ht (.inl x) (.inl y) (.inl z) hxy hxz hyz

theorem staticActualHostRegime_certificate {k : ℕ} (d r : ℕ) (G : StaticParityGraphType V k)
    (b : Sym2 V→Bool) (H : StaticActualHostRegime d r G)
    (hSharp : PhysicalSharpInput (parityGraphOutside G) (parityGraphOutside_sym G) b)
    (hCrops : ∀ (A : V→V→Bool) (sym : ∀ x y,A x y=A y x) (b : Sym2 V→Bool)
      (Base : RowState V) (p : Finset V) (d : ℕ),StaticExteriorInput A sym b Base p d →
      ∀ X Y : RowState V,rowPairEligible d X Y → actualCropParityBounds A sym b Base X Y p) :
    Nonempty (StaticObservationCertificate k d (staticCappedKey d (G,b))) := by
  classical
  let R := decodedRootRows G.1
  let A := parityGraphOutside G
  let uv := decodedRootBridge G.1
  have hG := pinnedRows_decode_full_graph G.1 G.2.1 G.2.2.1
  have hRows (c : Bool) : (rowChoice R.1 R.2 c).card≤d := by
    have hc := H.capRows c
    change graphVertexDeg G.1 (Sum.inr c)≤d+(if uv then 1 else 0) at hc
    rw [←hG,pinnedRows_degree_root] at hc
    change (rowChoice R.1 R.2 c).card+(if uv then 1 else 0)≤d+(if uv then 1 else 0) at hc
    omega
  have hData : StaticExteriorInput A (parityGraphOutside_sym G) b R (actualGraphOutsideParity V k) d :=
    ⟨hSharp,H.staticSmall,H.capScale,hRows true,hRows false,H.totalLow,H.totalHigh,H.zero,H.pEven,
      parityGraphOutside_triangle G⟩
  have htot := parityGraphObsTotal G
  change (allFullHost G.1 G.2.1).card=parityGraphObsInteriorCount G+(if uv then 1 else 0) at htot
  have hFit : (if uv then 1 else 0)≤(staticGraphEdgeCount G).val := by
    change (if uv then 1 else 0)≤(allFullHost G.1 G.2.1).card
    omega
  have hBudget : exactOutsideFullBudget A (parityGraphOutside_sym G) b R=parityGraphObsInteriorCount G :=
    actual_exterior_budget_eq _ _ _ (decodedExterior_loopless G.1 G.2.1)
  refine ⟨⟨A,parityGraphOutside_sym G,R,r,?_,hFit,rfl,?_,hData,?_,H.degree,H.room,H.roomLower,?_⟩⟩
  · exact decide_eq_true H.capRows
  · change exactOutsideFullBudget A (parityGraphOutside_sym G) b R=
      (allFullHost G.1 G.2.1).card-(if uv then 1 else 0)
    rw [hBudget]
    omega
  · exact hCrops A (parityGraphOutside_sym G) b R (actualGraphOutsideParity V k) d hData
  · change 2*d≤exactOutsideFullBudget A (parityGraphOutside_sym G) b R
    rw [hBudget]
    exact H.budgetLower


noncomputable def staticSharpMaskEnvelope (n : ℝ) : ℝ :=
  physicalMaskEnvelope n + 2*Real.exp (-n^(3/2:ℝ)/32) +
        Real.exp (16*n^(9/8:ℝ)-Real.log 2 * n^(19/16:ℝ))

noncomputable def actualStaticGoodMask {k : ℕ} (G : StaticParityGraphType V k)
    (b : Sym2 V→Bool) : Bool := by
  classical
  exact decide (PhysicalSharpInput (parityGraphOutside G) (parityGraphOutside_sym G) b)

theorem actualStaticGoodMask_bad {k : ℕ} (d r : ℕ) (G : StaticParityGraphType V k)
    (H : StaticActualHostRegime d r G) (hd : 0<d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V))
    (hN : 10≤Fintype.card V)
    (hSmall : (Fintype.card V:ℝ)*Real.exp (-(Fintype.card V:ℝ)^(9/16:ℝ)/80)≤1/2) :
    weightedTest (maskWeight (fixedMaskQ (Fintype.card V))) (fun b=> !(actualStaticGoodMask G b))≤
      staticSharpMaskEnvelope (Fintype.card V) := by
  classical
  let n := (Fintype.card V:ℝ)
  have hn : 0≤n := Nat.cast_nonneg _
  have hscale : (d:ℝ)^2≤(3/5:ℝ)*n := by
    have hsq := mul_self_le_mul_self (Nat.cast_nonneg d : (0:ℝ)≤d) hdHi
    have hh := Real.sq_sqrt hn
    nlinarith only [hsq,hh,hn]
  have hPow : 0≤n^(3/2:ℝ) := Real.rpow_nonneg hn _
  have hMlo : n^(3/2:ℝ)/8≤(allFullHost (parityGraphOutside G) (parityGraphOutside_sym G)).card := by
    have h := H.totalLow
    change (35/100:ℝ)*n^(3/2:ℝ)≤_ at h
    linarith
  have hMhi : ((allFullHost (parityGraphOutside G) (parityGraphOutside_sym G)).card:ℝ)≤n^(3/2:ℝ) := by
    have h := H.totalHigh
    change _≤(36/100:ℝ)*n^(3/2:ℝ) at h
    linarith
  have hZ : n^2/8≤(freeFullSites (parityGraphOutside G)).card := by
    have h := H.zero
    change (3/10:ℝ)*n^2≤_ at h
    linarith only [h,sq_nonneg n]
  have h := physical_sharp_mask_bad (parityGraphOutside G) (parityGraphOutside_sym G)
    (d:ℝ) (by exact_mod_cast hd) H.degree hN hscale hMlo hMhi hZ
    (parityGraphOutside_triangle G) hSmall
  unfold weightedTest maskBadMass at *
  convert h using 1
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : PhysicalSharpInput (parityGraphOutside G) (parityGraphOutside_sym G) b <;>
    simp [actualStaticGoodMask,hb]
  rfl

theorem actualStaticHost_common_susceptibility {k : ℕ} (hk : k<2) (d r s K : ℕ) (uv : Bool)
    (P : StaticParityGraphType V k→ℝ) (hP : ∀ G,0≤P G) (hMass : ∑ G,P G≤1)
    (keptGraph : StaticParityGraphType V k→Bool)
    (hUV : ∀ G,keptGraph G=true → decodedRootBridge G.1=uv)
    (hNo : ∀ G,keptGraph G=true → ∀ x w,
      IsHostWalkFrom (rowXorNeighbors (parityGraphOutside G) (decodedRootRows G.1)) (K+1) x w → ¬w.Nodup)
    (hHost : ∀ G,keptGraph G=true → StaticActualHostRegime d r G)
    (hCrops : ∀ (A : V→V→Bool) (sym : ∀ x y,A x y=A y x) (b : Sym2 V→Bool)
      (Base : RowState V) (p : Finset V) (d : ℕ),StaticExteriorInput A sym b Base p d →
      ∀ X Y : RowState V,rowPairEligible d X Y → actualCropParityBounds A sym b Base X Y p)
    (hd : 0<d)
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hdLo : Real.sqrt (Fintype.card V)/2≤d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V))
    (hN : 10≤Fintype.card V)
    (hSharp : (Fintype.card V:ℝ)*Real.exp (-(Fintype.card V:ℝ)^(9/16:ℝ)/80)≤1/2)
    (hSmall : ((2*s*K:ℕ):ℝ)*fixedMaskQ (Fintype.card V) +
      staticSharpMaskEnvelope (Fintype.card V)≤1/2) :
    (∑ G, if keptGraph G then
      min (P G) (uniformMatchingSection staticGraphEdgeCount P (staticGraphEdgeCount G)) *
      (trueRowSusceptibility G)^s else 0)≤2*observedForestMomentBound V s := by
  classical
  have hn : 1≤(Fintype.card V:ℝ) := by exact_mod_cast (show 1≤Fintype.card V by omega)
  have hq : 0≤fixedMaskQ (Fintype.card V) := Real.rpow_nonneg (by linarith) _
  have hq' : fixedMaskQ (Fintype.card V)≤1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
  refine staticActualCommonSusceptibilityMoment hk d s K uv P hP hMass _ _ hq hq' hSmall
    keptGraph actualStaticGoodMask hUV hNo ?_ ?_ hZ hdLo hdHi (by omega)
  · intro G hG
    exact actualStaticGoodMask_bad d r G (hHost G hG) hd hdHi hN hSharp
  · intro G b hG hb
    exact staticActualHostRegime_certificate d r G b (hHost G hG) (of_decide_eq_true hb) hCrops

end JSP960.BookPrivateCavity.SameM
