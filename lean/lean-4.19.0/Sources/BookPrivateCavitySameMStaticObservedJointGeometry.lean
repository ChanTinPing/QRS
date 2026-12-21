module

public import BookPrivateCavitySameMStaticObservedLongPath
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir Filter
open scoped Topology BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def allOrderedRootPairs (V : Type*) [Fintype V] [DecidableEq V] :
    Finset ((V⊕Bool)×(V⊕Bool)) := Finset.univ.filter (fun p=>p.1≠p.2)

theorem allOrderedRootPairs_card_le (h : 2≤Fintype.card V) :
    ((allOrderedRootPairs V).card:ℝ)≤4*(Fintype.card V:ℝ)^2 := by
  have h0 := Finset.card_filter_le (s:=(Finset.univ : Finset ((V⊕Bool)×(V⊕Bool)))) (fun p=>p.1≠p.2)
  have hc : ((allOrderedRootPairs V).card:ℝ)≤((Fintype.card V:ℝ)+2)*((Fintype.card V:ℝ)+2) := by
    rw [show ((Fintype.card V:ℝ)+2)*((Fintype.card V:ℝ)+2) =
      (Fintype.card ((V⊕Bool)×(V⊕Bool)):ℝ) by rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_bool]; push_cast; rfl]
    exact_mod_cast (show (allOrderedRootPairs V).card≤Fintype.card ((V⊕Bool)×(V⊕Bool)) from by
      simpa only [Finset.card_univ] using h0)
  have hN : (2:ℝ)≤(Fintype.card V:ℝ) := by exact_mod_cast h
  have ha := mul_self_le_mul_self (show 0≤(Fintype.card V:ℝ)+2 by positivity)
    (show (Fintype.card V:ℝ)+2≤2*(Fintype.card V:ℝ) by linarith)
  nlinarith only [hc,ha]

theorem common_root_union_rpow {G E : Type*} [Fintype G] (common : G→ℝ)
    (hM : ∀ G,0≤common G) (roots : Finset E) (bad : E→G→Bool)
    (n C J a : ℝ) (hn : 0<n) (hC : 0≤C) (hRoot : (roots.card:ℝ)≤J*n^2)
    (hEach : ∀ e∈roots,weightedTest common (bad e)≤C*n^(-a)) :
    weightedTest common (fun G=>decide (∃ e∈roots,bad e G=true))≤J*C*n^(2-a) := by
  refine (weightedTest_union_bound common hM roots bad).trans ((Finset.sum_le_sum hEach).trans ?_)
  simp only [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hRoot (mul_nonneg hC (Real.rpow_nonneg hn.le _))).trans_eq ?_
  rw [Real.rpow_sub hn,Real.rpow_neg hn.le,Real.rpow_two]
  ring

omit [DecidableEq V] in
theorem observedLongPath_logBound (hN : 1≤Fintype.card V) :
    2*observedLongPathBound V (logForestCut (Fintype.card V)+1)≤
      (4*(200*Real.exp 4)*(13/10))*(Fintype.card V:ℝ)^(-63:ℝ) := by
  let n := (Fintype.card V:ℝ)
  have hn : 1≤n := by change (1:ℝ)≤(Fintype.card V:ℝ); exact_mod_cast hN
  have hpos : 0<n := by linarith
  have hs : 1≤Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hn
  have hz : pinActivityCap n≤(13/10:ℝ) := by
    unfold pinActivityCap
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hpos)).mpr
    nlinarith only [hs]
  have hp : (117/125:ℝ)^(logForestCut n+1)≤n^(-64:ℝ) := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (pow_nonneg (by norm_num) _) (by norm_num)).trans
      (logForestCut_branching n hn)
  have h := mul_le_mul hz hp (pow_nonneg (by norm_num) _) (by norm_num : (0:ℝ)≤13/10)
  have h' := mul_le_mul_of_nonneg_left h
    (show 0≤4*(200*Real.exp 4)*n by positivity)
  have hr : n*n^(-64:ℝ)=n^(-63:ℝ) := by
    calc
      _ = n^(1:ℝ)*n^(-64:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add hpos]; norm_num
  refine le_trans (le_of_eq ?_) (h'.trans_eq ?_)
  · unfold observedLongPathBound
    change 2*(2*(200*Real.exp 4)*n*pinActivityCap n*(117/125:ℝ)^(logForestCut n+1))=_
    ring
  · change _=(4*(200*Real.exp 4)*(13/10))*n^(-63:ℝ)
    rw [←hr]
    ring


noncomputable def actualAnyRootLongPath {k : ℕ} (L : ℕ) (G : StaticParityGraphType V k) : Bool := by
  classical
  exact decide (∃ p∈allOrderedRootPairs V,actualRootLongPath L (rootPairRelabel G p.1 p.2)=true)

theorem actualStaticHost_allRoot_bad_long_path {k : ℕ} (hk : k<2) (d r : ℕ)
    (P : StaticParityGraphType V k→ℝ) (hP : ∀ G,0≤P G) (hMass : ∑ G,P G≤1)
    (keptGraph : StaticParityGraphType V k→Bool)
    (hHost : ∀ (G : StaticParityGraphType V k) (u v : V⊕Bool),keptGraph G=true → u≠v →
      StaticActualHostRegime d r (rootPairRelabel G u v))
    (hCrops : ∀ (A : V→V→Bool) (sym : ∀ x y,A x y=A y x) (b : Sym2 V→Bool)
      (Base : RowState V) (p : Finset V) (d : ℕ),StaticExteriorInput A sym b Base p d →
      ∀ X Y : RowState V,rowPairEligible d X Y → actualCropParityBounds A sym b Base X Y p)
    (hd : 0<d)
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hdLo : Real.sqrt (Fintype.card V)/2≤d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V))
    (hN : 10≤Fintype.card V)
    (hSharp : (Fintype.card V:ℝ)*Real.exp (-(Fintype.card V:ℝ)^(9/16:ℝ)/80)≤1/2)
    (hSmall : ((logForestCut (Fintype.card V)+1:ℕ):ℝ)*fixedMaskQ (Fintype.card V) +
      staticSharpMaskEnvelope (Fintype.card V)≤1/2) :
    weightedTest (staticCommonMass P)
      (fun G=>keptGraph G && actualAnyRootLongPath (logForestCut (Fintype.card V)+1) G)≤
      (4*(4*(200*Real.exp 4)*(13/10)))*(Fintype.card V:ℝ)^(-61:ℝ) := by
  classical
  let n := (Fintype.card V:ℝ)
  let L := logForestCut n+1
  let C := 4*(200*Real.exp 4)*(13/10:ℝ)
  let bad (p : (V⊕Bool)×(V⊕Bool)) (G : StaticParityGraphType V k) :=
    keptGraph G && actualRootLongPath L (rootPairRelabel G p.1 p.2)
  have hW (G : StaticParityGraphType V k) : 0≤staticCommonMass P G :=
    le_min (hP G) (uniformMatchingSection_nonneg staticGraphEdgeCount P hP _)
  have hn : 0<n := by change (0:ℝ)<(Fintype.card V:ℝ); exact_mod_cast (show 0<Fintype.card V by omega)
  have hEach (p : (V⊕Bool)×(V⊕Bool)) (hp : p∈allOrderedRootPairs V) :
      weightedTest (staticCommonMass P) (bad p)≤C*n^(-63:ℝ) := by
    have huv := (Finset.mem_filter.mp hp).2
    let e := staticRootPerm p.1 p.2
    let E := relabelStaticGraphEquiv (k:=k) e
    let P' := P ∘ E.symm
    let kept (G : StaticParityGraphType V k) := keptGraph (E.symm G)
    let score (G : StaticParityGraphType V k) := kept G && actualRootLongPath L G
    have ht : (∑ G,P' G)≤1 := (E.symm.sum_comp P).trans_le hMass
    have hHost' (G : StaticParityGraphType V k) (hg : kept G=true) : StaticActualHostRegime d r G := by
      have h := hHost (E.symm G) p.1 p.2 hg huv
      change StaticActualHostRegime d r (E (E.symm G)) at h
      rwa [E.apply_symm_apply] at h
    have h := actualStaticHost_bad_long_path hk d r L (by dsimp [L]; omega) P'
      (fun G=>hP (E.symm G)) ht kept hHost' hCrops hd hZ hdLo hdHi hN hSharp hSmall
    change weightedTest (staticCommonMass P') score≤_ at h
    have hEq := weightedTest_staticCommon_relabel e P score
    rw [show P'=P ∘ (relabelStaticGraphEquiv e).symm by rfl] at h
    rw [hEq] at h
    refine le_trans (le_of_eq ?_) (h.trans (observedLongPath_logBound (V:=V) (by omega)))
    apply congrArg (weightedTest (staticCommonMass P))
    funext G
    have hh : E.symm (relabelStaticGraph e G)=G := E.symm_apply_apply G
    simp only [bad,score,kept,hh]
    rfl
  have hC : 0≤C := by unfold C; positivity
  have h := common_root_union_rpow _ hW (allOrderedRootPairs V) bad n C 4 63 hn hC
    (allOrderedRootPairs_card_le (V:=V) (by omega)) hEach
  refine le_trans (weightedTest_mono _ hW _ _ ?_) (h.trans_eq ?_)
  · intro G hg
    have h' := Bool.and_eq_true_iff.mp hg
    obtain ⟨p,hp,hPath⟩ := of_decide_eq_true h'.2
    exact decide_eq_true ⟨p,hp,Bool.and_eq_true_iff.mpr ⟨h'.1,hPath⟩⟩
  · change 4*C*n^((2:ℝ)-63)=4*C*n^(-61:ℝ)
    congr 2
    norm_num


noncomputable def actualAnyRootLargeSus {k : ℕ} (G : StaticParityGraphType V k) : Bool := by
  classical
  exact decide (∃ e∈(allOffDiagonal : Finset (Sym2 (V⊕Bool))),
    staticSusceptibilityThreshold (Fintype.card V)≤trueRowSusceptibility (rootPairRelabel G
      (physicalU e) (physicalV e)))

theorem actualStaticHost_combined_bad_geometry {k : ℕ} (hk : k<2) (d r : ℕ)
    (P : StaticParityGraphType V k→ℝ) (hP : ∀ G,0≤P G) (hMass : ∑ G,P G≤1)
    (keptGraph : StaticParityGraphType V k→Bool)
    (hHost : ∀ (G : StaticParityGraphType V k) (u v : V⊕Bool),keptGraph G=true → u≠v →
      StaticActualHostRegime d r (rootPairRelabel G u v))
    (hCrops : ∀ (A : V→V→Bool) (sym : ∀ x y,A x y=A y x) (b : Sym2 V→Bool)
      (Base : RowState V) (p : Finset V) (d : ℕ),StaticExteriorInput A sym b Base p d →
      ∀ X Y : RowState V,rowPairEligible d X Y → actualCropParityBounds A sym b Base X Y p)
    (hd : 0<d)
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hdLo : Real.sqrt (Fintype.card V)/2≤d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V))
    (hN : 10≤Fintype.card V)
    (hSharp : (Fintype.card V:ℝ)*Real.exp (-(Fintype.card V:ℝ)^(9/16:ℝ)/80)≤1/2)
    (hSmallPath : ((logForestCut (Fintype.card V)+1:ℕ):ℝ)*fixedMaskQ (Fintype.card V) +
      staticSharpMaskEnvelope (Fintype.card V)≤1/2)
    (hSmallMoment : ((2*384*logForestCut (Fintype.card V):ℕ):ℝ)*fixedMaskQ (Fintype.card V) +
      staticSharpMaskEnvelope (Fintype.card V)≤1/2) :
    weightedTest (staticCommonMass P)
      (fun G=>keptGraph G &&
        (actualAnyRootLongPath (logForestCut (Fintype.card V)+1) G || actualAnyRootLargeSus G))≤
      (4*(4*(200*Real.exp 4)*(13/10)))*(Fintype.card V:ℝ)^(-61:ℝ)+
        (4*(200*Real.exp 4)*forestMomentConst 384)/(Fintype.card V:ℝ) := by
  classical
  let L := logForestCut (Fintype.card V)+1
  let safe (G : StaticParityGraphType V k) := keptGraph G && !actualAnyRootLongPath L G
  have hSafe (G : StaticParityGraphType V k) (hs : safe G=true) :
      keptGraph G=true ∧ actualAnyRootLongPath L G=false := by
    have hh := Bool.and_eq_true_iff.mp hs
    exact ⟨hh.1,by simpa using hh.2⟩
  have hNo (G : StaticParityGraphType V k) (u v : V⊕Bool) (hs : safe G=true) (huv : u≠v) :
      ∀ x w,IsHostWalkFrom (rowXorNeighbors (parityGraphOutside (rootPairRelabel G u v))
        (decodedRootRows (rootPairRelabel G u v).1)) L x w → ¬w.Nodup := by
    intro x w hw hD
    have hL : actualRootLongPath L (rootPairRelabel G u v)=true := decide_eq_true ⟨x,w,hw,hD⟩
    have hmem : (u,v)∈allOrderedRootPairs V := Finset.mem_filter.mpr ⟨Finset.mem_univ _,huv⟩
    have hAny : actualAnyRootLongPath L G=true := decide_eq_true ⟨(u,v),hmem,hL⟩
    exact Bool.noConfusion ((hSafe G hs).2.symm.trans hAny)
  have hPaths := actualStaticHost_allRoot_bad_long_path hk d r P hP hMass keptGraph hHost hCrops
    hd hZ hdLo hdHi hN hSharp hSmallPath
  have hSus := actualStaticHost_allRoot_bad_susceptibility hk d r P hP hMass safe hNo
    (fun G u v hs huv=>hHost G u v (hSafe G hs).1 huv) hCrops hd hZ hdLo hdHi hN hSharp hSmallMoment
  have hW (G : StaticParityGraphType V k) : 0≤staticCommonMass P G :=
    le_min (hP G) (uniformMatchingSection_nonneg staticGraphEdgeCount P hP _)
  refine le_trans ?_ (add_le_add hPaths hSus)
  unfold weightedTest
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun G _=>?_ )
  change (if keptGraph G && (actualAnyRootLongPath L G || actualAnyRootLargeSus G) then
      staticCommonMass P G else 0)≤
    (if keptGraph G && actualAnyRootLongPath L G then staticCommonMass P G else 0)+
    (if decide (∃ e∈(allOffDiagonal : Finset (Sym2 (V⊕Bool))),
          (safe G && decide (staticSusceptibilityThreshold (Fintype.card V)≤
            trueRowSusceptibility (rootPairRelabel G (physicalU e) (physicalV e))))=true)
      then staticCommonMass P G else 0)
  cases hg : keptGraph G
  · simp [hg,safe]
  · cases hp : actualAnyRootLongPath L G
    · have hs : safe G=true := by simp [safe,hg,hp]
      have hEq : decide (∃ e∈(allOffDiagonal : Finset (Sym2 (V⊕Bool))),
          (safe G && decide (staticSusceptibilityThreshold (Fintype.card V)≤
            trueRowSusceptibility (rootPairRelabel G (physicalU e) (physicalV e))))=true) =
          actualAnyRootLargeSus G := by
        simp [hs,actualAnyRootLargeSus]
      simp only [hg,hp,hEq,Bool.false_or,Bool.and_false,Bool.false_eq_true,if_false,Bool.true_and,zero_add]
      exact le_rfl
    · simp only [hg,hp,Bool.true_or,Bool.true_and,if_true]
      rw [le_add_iff_nonneg_right]
      split
      · exact hW G
      · exact le_rfl

end JSP960.BookPrivateCavity.SameM
