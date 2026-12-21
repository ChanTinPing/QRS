module

public import BookPrivateCavitySameMStaticObservedCrossEndpoint
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators Topology
open Reservoir Filter

theorem staticCrossMean_numerics (n D d r : ℝ) (hn : 1≤n)
    (hD0 : 0≤D) (hD : D≤n^(1/128:ℝ)) (hd0 : 0≤d) (hd : d≤Real.sqrt n)
    (hr0 : 0<r) (hr : r≤n^(1/16:ℝ)) (hr' : n^(1/16:ℝ)/2≤r) :
    let B := D+1
    let χ := n^(65/128:ℝ)
    let M := n^(1/64:ℝ)
    Real.sqrt ((8*B^2*χ^2)/r+(2*B*M^2)^2)+8*r*D^2 +
      Real.sqrt ((r*2)^2*(d/(n+1)))*Real.sqrt (8*B^2*χ^2)≤29*n^(31/64:ℝ) := by
  dsimp only
  have hN : 0≤n := by linarith
  have hn' : 0<n := by linarith
  have hB : D+1≤2*n^(1/128:ℝ) := by
    linarith only [hD,Real.one_le_rpow hn (by norm_num : (0:ℝ)≤1/128)]
  have hA : 8*(D+1)^2*(n^(65/128:ℝ))^2≤32*n^(33/32:ℝ) := by
    calc
      _ ≤ 8*(2*n^(1/128:ℝ))^2*(n^(65/128:ℝ))^2 := by gcongr
      _ = _ := by
        rw [mul_pow,←Real.rpow_natCast (n^(1/128:ℝ)) 2,←Real.rpow_natCast (n^(65/128:ℝ)) 2,
          ←Real.rpow_mul hN,←Real.rpow_mul hN]
        ring_nf
        rw [←Real.rpow_add hn']
        norm_num
  have hA' : (8*(D+1)^2*(n^(65/128:ℝ))^2)/r≤64*n^(31/32:ℝ) := by
    refine (div_le_div_of_nonneg_right hA hr0.le).trans ?_
    have hP : 0<n^(1/16:ℝ)/2 := by positivity
    refine (div_le_div_of_nonneg_left (by positivity) hP hr').trans_eq ?_
    have he : 32*n^(33/32:ℝ)/(n^(1/16:ℝ)/2)=64*(n^(33/32:ℝ)/n^(1/16:ℝ)) := by
      field_simp [(Real.rpow_pos_of_pos hn' (1/16:ℝ)).ne']; ring
    rw [he,←Real.rpow_sub hn']
    norm_num
  have hMean : (2*(D+1)*(n^(1/64:ℝ))^2)^2≤16*n^(31/32:ℝ) := by
    refine (pow_le_pow_left₀ (by positivity : 0≤2*(D+1)*(n^(1/64:ℝ))^2)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by norm_num)) (sq_nonneg _)) 2).trans ?_
    calc
      _ = 16*n^(5/64:ℝ) := by
        rw [←Real.rpow_natCast (n^(1/64:ℝ)) 2,←Real.rpow_mul hN]
        rw [show 2*(2*n^(1/128:ℝ))*n^((1/64:ℝ)*((2:ℕ):ℝ))=4*(n^(1/128:ℝ)*n^((1/64:ℝ)*((2:ℕ):ℝ))) by ring]
        rw [←Real.rpow_add hn',mul_pow,←Real.rpow_natCast (n^_) 2,←Real.rpow_mul hN]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by norm_num)) (by norm_num)
  have hsqrt1 : Real.sqrt ((8*(D+1)^2*(n^(65/128:ℝ))^2)/r+(2*(D+1)*(n^(1/64:ℝ))^2)^2)≤
      9*n^(31/64:ℝ) := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    rw [mul_pow (9:ℝ),←Real.rpow_natCast (n^(31/64:ℝ)) 2,←Real.rpow_mul hN]
    norm_num
    have hP : (0:ℝ)≤n^(31/32:ℝ) := by positivity
    linarith only [hA',hMean,hP]
  have hDrop : 8*r*D^2≤8*n^(31/64:ℝ) := by
    calc
      _ ≤ 8*n^(1/16:ℝ)*(n^(1/128:ℝ))^2 := by gcongr
      _ = 8*n^(5/64:ℝ) := by
        rw [mul_assoc,←Real.rpow_natCast (n^(1/128:ℝ)) 2,←Real.rpow_mul hN,←Real.rpow_add hn']
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by norm_num)) (by norm_num)
  have hBad : (r*2)^2*(d/(n+1))≤4*n^(-3/8:ℝ) := by
    calc
      _ ≤ (n^(1/16:ℝ)*2)^2*(Real.sqrt n/n) := by
        apply mul_le_mul (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hr (by norm_num)) 2)
        · exact (div_le_div_of_nonneg_right hd (by positivity)).trans
            (div_le_div_of_nonneg_left (by positivity) hn' (by linarith))
        · positivity
        · positivity
      _ = _ := by
        have he : Real.sqrt n/n=n^(-1/2:ℝ) := by
          rw [Real.sqrt_eq_rpow,show n^(1/2:ℝ)/n=n^(1/2:ℝ)/n^(1:ℝ) by rw [Real.rpow_one],
            ←Real.rpow_sub hn']; norm_num
        rw [he,mul_pow,←Real.rpow_natCast (n^(1/16:ℝ)) 2,←Real.rpow_mul hN]
        ring_nf
        rw [←Real.rpow_add hn']; norm_num
  have hsqrt₂ : Real.sqrt ((r*2)^2*(d/(n+1)))*Real.sqrt (8*(D+1)^2*(n^(65/128:ℝ))^2)≤
      12*n^(31/64:ℝ) := by
    refine (mul_le_mul (Real.sqrt_le_sqrt hBad) (Real.sqrt_le_sqrt hA) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans ?_
    rw [←Real.sqrt_mul (by positivity : 0≤4*n^(-3/8:ℝ))]
    apply (Real.sqrt_le_left (by positivity)).mpr
    rw [mul_pow (12:ℝ),←Real.rpow_natCast (n^(31/64:ℝ)) 2,←Real.rpow_mul hN]
    norm_num
    have hE : 4*n^(-3/8:ℝ)*(32*n^(33/32:ℝ))=128*n^(21/32:ℝ) := by
      rw [show ∀ a b : ℝ,4*a*(32*b)=128*(a*b) by intros; ring,←Real.rpow_add hn']; norm_num
    norm_num at hE
    rw [hE]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by norm_num)) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hN _))
  linarith only [hsqrt1,hDrop,hsqrt₂]

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem original_codegree_relabel {k : ℕ} (G : StaticParityGraphType V k)
    (e : Equiv.Perm (V⊕Bool)) (u v : V⊕Bool) :
    (∑ z,(if (relabelStaticGraph e G).1 u z then (1:ℝ) else 0)*
      (if (relabelStaticGraph e G).1 v z then 1 else 0))=
    ∑ z,(if G.1 (e.symm u) z then (1:ℝ) else 0)*(if G.1 (e.symm v) z then 1 else 0) :=
  e.symm.sum_comp (fun z=>(if G.1 (e.symm u) z then (1:ℝ) else 0)*(if G.1 (e.symm v) z then 1 else 0))

theorem physicalRootGeometry_from_visible {k : ℕ} (G : StaticParityGraphType V k)
    (M χ : ℝ) (hM : 0≤M) (hBig : staticAnyLargeComponent M G=false)
    (hχ : ∀ u v,u≠v→trueRowSusceptibility (rootPairRelabel G v u)≤χ)
    (u v : V⊕Bool) (hUV : u≠v) :
    (∀ j,restrictedComponentSize (physicalTipSupport G.1 u v) (physicalXorComp G.1 u v G.2.1 G.2.2.1) j≤M) ∧
      restrictedComponentSquareMass (physicalTipSupport G.1 u v) (physicalXorComp G.1 u v G.2.1 G.2.2.1)≤χ := by
  classical
  apply virtualPair_canonical_geometry G hUV M χ hM
  · intro j
    have he : staticCanonicalComponentTooLarge M (rootPairRelabel G v u)=false := by
      cases he : staticCanonicalComponentTooLarge M (rootPairRelabel G v u)
      · rfl
      · have hmem : (v,u)∈allOrderedRootPairs V := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hUV.symm⟩
        exact False.elim (Bool.noConfusion (hBig.symm.trans (decide_eq_true ⟨(v,u),hmem,he⟩)))
    rw [canonicalColour_exclusive_support,canonicalColour_component_literal]
    apply le_of_lt
    by_contra hn
    exact of_decide_eq_false he ⟨j,le_of_not_gt hn⟩
  · rw [canonicalColour_exclusive_support,canonicalColour_component_literal]
    exact hχ u v hUV

omit [DecidableEq V] in
theorem selectedSmallRootBlock_exists (n : ℝ) (hN : n=(Fintype.card V:ℝ)) (hn : 1≤n) :
    Nonempty ((Fin ⌊n^(1/16:ℝ)⌋₊×Bool)↪(V⊕Bool)) := by
  apply Function.Embedding.nonempty_of_card_le
  have h : 2*n^(1/16:ℝ)≤n+2 := by
    have hPow : n^(1/16:ℝ)≤Real.sqrt n := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
    nlinarith [Real.sq_sqrt (show 0≤n by linarith),sq_nonneg (Real.sqrt n-1)]
  have hUpper := Nat.floor_le (Real.rpow_nonneg (show 0≤n by linarith) (1/16:ℝ))
  have hN' : ((Fintype.card (Fin ⌊n^(1/16:ℝ)⌋₊×Bool)):ℝ)≤(Fintype.card (V⊕Bool):ℝ) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_sum,Fintype.card_bool,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,←hN]
    linarith
  exact_mod_cast hN'

set_option maxHeartbeats 600000 in
theorem staticCrossTotal_geometry_rate {k : ℕ} (hk : k<2) (n : ℝ)
    (hn : 2≤n) (hn₂ : 2≤n^(1/16:ℝ)) (hCard : n=(Fintype.card V:ℝ))
    (P : StaticParityGraphType V k → ℝ) (hP : ∀ G,0≤P G) (hTot : ∑ G,P G≤1)
    (kept : StaticParityGraphType V k → Bool)
    (hMain : ∀ G,kept G=true→StaticGlobalMainGate G)
    (hCode : ∀ G,kept G=true→∀ u v,u≠v→
      (∑ z,(if G.1 u z then (1:ℝ) else 0)*(if G.1 v z then 1 else 0))≤n^(1/128:ℝ))
    (hBig : ∀ G,kept G=true→staticAnyLargeComponent (n^(1/64:ℝ)) G=false)
    (hχ : ∀ G,kept G=true→∀ u v,u≠v→trueRowSusceptibility (rootPairRelabel G v u)≤n^(65/128:ℝ)) :
    staticCommonGatedMoment P kept (fun G=>
      |physicalCrossTotal G.1 (physicalColorCenter G.1) (staticActualComp G)|)/(n^2*Real.sqrt n)≤
        116*n^(-1/64:ℝ) := by
  classical
  let r := ⌊n^(1/16:ℝ)⌋₊
  let I := Fin r
  let w : (I×Bool)↪(V⊕Bool) := Classical.choice (selectedSmallRootBlock_exists n hCard (by linarith))
  let D := n^(1/128:ℝ)
  let M := n^(1/64:ℝ)
  let χ := n^(65/128:ℝ)
  let d := Real.sqrt n
  let R := (Fintype.card I:ℝ)
  let N := (Fintype.card (V⊕Bool):ℝ)
  have hN : N=n+2 := by simp [N,Fintype.card_sum,hCard]
  have hr : R≤n^(1/16:ℝ) := by
    simp only [R,I,Fintype.card_fin,r]
    exact Nat.floor_le (by positivity)
  have hr' : n^(1/16:ℝ)/2≤R := by
    have hlt := Nat.lt_floor_add_one (n^(1/16:ℝ))
    change n^(1/16:ℝ)<(r:ℝ)+1 at hlt
    simp only [R,I,Fintype.card_fin]
    linarith
  have hr0 : 0<R :=
    (div_pos (Real.rpow_pos_of_pos (by linarith) _) (by norm_num : (0:ℝ)<2)).trans_le hr'
  have hD0 : 0≤D := by dsimp [D]; positivity
  have hM0 : 0≤M := by dsimp [M]; positivity
  have hB0 : 0≤D+1 := by linarith
  have hnV : 2≤Fintype.card V := by
    have h : (2:ℝ)≤(Fintype.card V:ℝ) := hCard ▸ hn
    exact_mod_cast h
  have hGeom G (hg : kept G=true) (u v : V⊕Bool) (huv : u≠v) :=
    physicalRootGeometry_from_visible G M χ hM0 (hBig G hg) (hχ G hg) u v huv
  have hRoot (G : StaticParityGraphType V k) (hg : kept G=true) (u v : V⊕Bool) (huv : u≠v) :
      CanonicalColourVarianceGate (D+1) χ (rootPairRelabel G v u) := by
    let e := staticRootPerm v u
    let H := rootPairRelabel G v u
    apply canonicalColourVarianceGate_of_bounds H D χ
    · rw [staticColorCenter_same_M H G (staticGraphEdgeCount_relabel e G)]
      exact physicalColorCenter_le_one_of_global G (hMain G hg) hnV
    · intro u v h
      change (∑ z,(if (relabelStaticGraph e G).1 u z then (1:ℝ) else 0)*
        (if (relabelStaticGraph e G).1 v z then 1 else 0))≤D
      rw [original_codegree_relabel]
      exact hCode G hg _ _ (fun he=>h (e.symm.injective he))
    · exact hχ G hg u v huv
  have h := actualCommon_crossMean_budget hk w hr0 P hP hTot kept D (D+1) M χ d hB0 hM0 (Real.sqrt_nonneg _)
    (fun G hg u=>by rw [degreeReal_eq_graphVertexDeg]; exact (hMain G hg).deg u |>.trans (by
      change (143/200:ℝ)*Real.sqrt (Fintype.card V)≤Real.sqrt n
      rw [hCard]; linarith [Real.sqrt_nonneg (Fintype.card V : ℝ)]))
    hCode hRoot
    (fun G hg e hEmpty=>physicalBlockVarianceGate_of_geometry G (permImageEmbedding e w) hEmpty D M χ hM0
      (physicalColorCenter_le_one_of_global G (hMain G hg) hnV) (hCode G hg)
      (fun u v h j=>(hGeom G hg u v h).1 j) (fun u v h=>(hGeom G hg u v h).2))
  have h' : staticCommonGatedMoment P kept (fun G=>|physicalRootCrossMean G|)≤29*n^(31/64:ℝ) := by
    refine h.trans ?_
    rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,
      show (Fintype.card (V⊕Bool):ℝ)-1=n+1 by linarith]
    exact staticCrossMean_numerics n D d R (by linarith) hD0 le_rfl (Real.sqrt_nonneg _) le_rfl hr0 hr hr'
  simp_rw [physicalCrossTotal_eq_mean_times,abs_mul,abs_of_nonneg (show (0:ℝ)≤(Fintype.card (Bool↪(V⊕Bool)):ℝ) by positivity),
    staticCommonGatedMoment_mul]
  have hCount : (Fintype.card (Bool↪(V⊕Bool)):ℝ)≤4*n^2 := by
    have hC := Fintype.card_le_of_embedding (show (Bool↪(V⊕Bool))↪((V⊕Bool)×(V⊕Bool)) from
      ⟨fun p=>(p false,p true),by intro a b h; ext x; cases x; exact congrArg Prod.fst h; exact congrArg Prod.snd h⟩)
    rw [Fintype.card_prod] at hC
    have hc' : (Fintype.card (Bool↪(V⊕Bool)):ℝ)≤N^2 := by
      rw [pow_two]
      change _≤(Fintype.card (V⊕Bool):ℝ)*(Fintype.card (V⊕Bool):ℝ)
      exact_mod_cast hC
    exact hc'.trans (by rw [hN]; nlinarith)
  have hn' : 0<n := by linarith
  refine (div_le_div_of_nonneg_right (mul_le_mul hCount h' (staticCommonGatedMoment_nonnegative P hP kept _ (fun _ _=>abs_nonneg _))
    (by positivity)) (by positivity)).trans_eq ?_
  have hN0 : n^2≠0 := pow_ne_zero _ hn'.ne'
  calc
    _ = 116*(n^(31/64:ℝ)/Real.sqrt n) := by
      field_simp [hN0,Real.sqrt_ne_zero'.mpr hn']; ring
    _ = _ := by rw [Real.sqrt_eq_rpow,←Real.rpow_sub hn']; norm_num

end JSP960.BookPrivateCavity.SameM
