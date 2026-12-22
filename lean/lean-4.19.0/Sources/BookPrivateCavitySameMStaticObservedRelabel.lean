module

public import BookPrivateCavitySameMStaticObservedBadSus
public import BookPrivateCavitySameMStaticObservedFreeSites
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators

theorem uniformMatchingSection_equiv {G H S : Type*} [Fintype G] [Fintype H] [DecidableEq S]
    (e : G≃H) (gsize : G→S) (hsize : H→S) (P : G→ℝ) (h : ∀ x,hsize (e x)=gsize x) (m : S) :
    uniformMatchingSection hsize (P ∘ e.symm) m=uniformMatchingSection gsize P m := by
  classical
  unfold uniformMatchingSection
  congr 1
  · simp only [Finset.sum_filter]
    exact (Fintype.sum_equiv e
      (fun x=>if gsize x=m then P x else 0)
      (fun y=>if hsize y=m then P (e.symm y) else 0)
      (fun x=>by simp [h x])).symm
  · congr 1
    exact (Finset.card_bij (fun x _=>e x)
      (fun x hx=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,(h x).trans (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ _ _ he=>e.injective he)
      (fun y hy=>⟨e.symm y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        rw [←h,e.apply_symm_apply]
        exact (Finset.mem_filter.mp hy).2⟩,e.apply_symm_apply y⟩)).symm

noncomputable def relabelStaticAdjacency {U : Type*} (e : Equiv.Perm U) (G : U→U→Bool) :
    U→U→Bool := fun x y=>G (e.symm x) (e.symm y)

theorem graphVertexDeg_relabel {U : Type*} [Fintype U] (e : Equiv.Perm U) (G : U→U→Bool) (x : U) :
    graphVertexDeg (relabelStaticAdjacency e G) x=graphVertexDeg G (e.symm x) := by
  unfold graphVertexDeg relabelStaticAdjacency
  exact e.symm.sum_comp (fun y=>(if G (e.symm x) y then 1 else 0 : ℕ))

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def relabelStaticGraph {k : ℕ} (e : Equiv.Perm (V⊕Bool)) (G : StaticParityGraphType V k) :
    StaticParityGraphType V k :=
  ⟨relabelStaticAdjacency e G.1,
    (fun _ _=>G.2.1 _ _),(fun _=>G.2.2.1 _),
    (fun _ _ _=>G.2.2.2.1 _ _ _),
    fun x=>by rw [graphVertexDeg_relabel]; exact G.2.2.2.2 _⟩

noncomputable def relabelStaticGraphEquiv {k : ℕ} (e : Equiv.Perm (V⊕Bool)) :
    Equiv.Perm (StaticParityGraphType V k) where
  toFun := relabelStaticGraph e
  invFun := relabelStaticGraph e.symm
  left_inv G := by
    apply Subtype.ext
    funext x y
    simp [relabelStaticGraph,relabelStaticAdjacency]
  right_inv G := by
    apply Subtype.ext
    funext x y
    simp [relabelStaticGraph,relabelStaticAdjacency]


noncomputable def sym2Reindex {U : Type*} (e : Equiv.Perm U) : Equiv.Perm (Sym2 U) where
  toFun := Sym2.map e
  invFun := Sym2.map e.symm
  left_inv z := Sym2.inductionOn z (fun x y=>by
    change Sym2.mk.uncurry (e.symm (e x),e.symm (e y))=Sym2.mk.uncurry (x,y)
    simp)
  right_inv z := Sym2.inductionOn z (fun x y=>by
    change Sym2.mk.uncurry (e (e.symm x),e (e.symm y))=Sym2.mk.uncurry (x,y)
    simp)

theorem staticGraphEdgeCount_relabel {k : ℕ} (e : Equiv.Perm (V⊕Bool)) (G : StaticParityGraphType V k) :
    staticGraphEdgeCount (relabelStaticGraph e G)=staticGraphEdgeCount G := by
  classical
  apply Fin.ext
  change (allFullHost (relabelStaticGraph e G).1 (relabelStaticGraph e G).2.1).card=
    (allFullHost G.1 G.2.1).card
  have he (z : Sym2 (V⊕Bool)) :
      z∈allFullHost G.1 G.2.1 ↔
        sym2Reindex e z∈allFullHost (relabelStaticGraph e G).1 (relabelStaticGraph e G).2.1 := by
    refine Sym2.inductionOn z (fun x y=>?_ )
    unfold allFullHost allOffDiagonal
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    change (¬(Sym2.mk.uncurry (x,y)).IsDiag ∧ G.1 x y=true) ↔
      (¬(Sym2.mk.uncurry (e x,e y)).IsDiag ∧ G.1 (e.symm (e x)) (e.symm (e y))=true)
    simp [Sym2.mk_isDiag_iff]
  symm
  refine Finset.card_bij (fun z _=>sym2Reindex e z) (fun z hz=>(he z).mp hz) ?_ ?_
  · intro _ _ _ _ hz
    exact (sym2Reindex e).injective hz
  · intro z hz
    refine ⟨(sym2Reindex e).symm z,(he _).mpr ?_,(sym2Reindex e).apply_symm_apply z⟩
    simpa

theorem staticCommonMass_relabel {k : ℕ} (e : Equiv.Perm (V⊕Bool))
    (P : StaticParityGraphType V k→ℝ) (G : StaticParityGraphType V k) :
    staticCommonMass (P ∘ (relabelStaticGraphEquiv e).symm) (relabelStaticGraph e G)=
      staticCommonMass P G := by
  unfold staticCommonMass
  have hP : ((P ∘ (relabelStaticGraphEquiv e).symm) (relabelStaticGraph e G))=P G :=
    congrArg P ((relabelStaticGraphEquiv e).symm_apply_apply G)
  rw [hP,staticGraphEdgeCount_relabel]
  rw [uniformMatchingSection_equiv (relabelStaticGraphEquiv e) staticGraphEdgeCount
    staticGraphEdgeCount P (staticGraphEdgeCount_relabel e)]


/-- Send any two distinct physical vertices to the two reserved row labels. -/
def staticRootPerm (u v : V⊕Bool) : Equiv.Perm (V⊕Bool) :=
  let e := Equiv.swap u (Sum.inr true)
  e.trans (Equiv.swap (e v) (Sum.inr false))

omit [Fintype V] in
theorem staticRootPerm_first {u v : V⊕Bool} (h : u≠v) :
    staticRootPerm u v u=Sum.inr true := by
  let e := Equiv.swap u (Sum.inr true : V⊕Bool)
  have he : e u=Sum.inr true := Equiv.swap_apply_left _ _
  have hv : e v≠Sum.inr true := fun hh=>h (e.injective (he.trans hh.symm))
  change Equiv.swap (e v) (Sum.inr false) (e u)=Sum.inr true
  rw [he]
  exact Equiv.swap_apply_of_ne_of_ne hv.symm (by simp)

omit [Fintype V] in
@[simp] theorem staticRootPerm_second (u v : V⊕Bool) :
    staticRootPerm u v v=Sum.inr false := by
  exact Equiv.swap_apply_left _ _

noncomputable def rootPairRelabel {k : ℕ} (G : StaticParityGraphType V k) (u v : V⊕Bool) :
    StaticParityGraphType V k := relabelStaticGraph (staticRootPerm u v) G

theorem rootPairRelabel_adj {k : ℕ} (G : StaticParityGraphType V k) {u v : V⊕Bool} (h : u≠v) :
    (rootPairRelabel G u v).1 (Sum.inr true) (Sum.inr false)=G.1 u v := by
  change G.1 ((staticRootPerm u v).symm (Sum.inr true)) ((staticRootPerm u v).symm (Sum.inr false))=_
  have h1 := congrArg (staticRootPerm u v).symm (staticRootPerm_first h)
  have h2 := congrArg (staticRootPerm u v).symm (staticRootPerm_second u v)
  simp only [Equiv.symm_apply_apply] at h1 h2
  rw [←h1,←h2]

theorem weightedTest_staticCommon_relabel {k : ℕ} (e : Equiv.Perm (V⊕Bool))
    (P : StaticParityGraphType V k→ℝ) (f : StaticParityGraphType V k→Bool) :
    weightedTest (staticCommonMass (P ∘ (relabelStaticGraphEquiv e).symm)) f =
      weightedTest (staticCommonMass P) (fun G=>f (relabelStaticGraph e G)) := by
  unfold weightedTest
  symm
  apply Fintype.sum_equiv (relabelStaticGraphEquiv e)
  intro G
  rw [show relabelStaticGraphEquiv e G=relabelStaticGraph e G by rfl,staticCommonMass_relabel]


theorem fullStaticRootRoster_card (hN : 4≤Fintype.card V) :
    ((allOffDiagonal : Finset (Sym2 (V⊕Bool))).card:ℝ)≤(Fintype.card V:ℝ)^2 := by
  rw [static_allOffDiagonal_card_choose,Fintype.card_sum,Fintype.card_bool,Nat.choose_two_right]
  have h := Nat.cast_div_le (α:=ℝ) (m:=(Fintype.card V+2)*(Fintype.card V+2-1)) (n:=2)
  refine h.trans ?_
  have hh : Fintype.card V+2-1=Fintype.card V+1 := by omega
  rw [hh]
  push_cast
  have hp : (4:ℝ)≤(Fintype.card V:ℝ) := by exact_mod_cast hN
  have hx : 0≤(Fintype.card V:ℝ) := by linarith
  nlinarith only [mul_nonneg hx (show 0≤(Fintype.card V:ℝ)-4 by linarith),hp]

theorem actualStaticHost_allRoot_bad_susceptibility {k : ℕ} (hk : k<2) (d r : ℕ)
    (P : StaticParityGraphType V k→ℝ) (hP : ∀ G,0≤P G) (hMass : ∑ G,P G≤1)
    (keptGraph : StaticParityGraphType V k→Bool)
    (hNo : ∀ (G : StaticParityGraphType V k) (u v : V⊕Bool),keptGraph G=true → u≠v → ∀ x w,
      IsHostWalkFrom
        (rowXorNeighbors (parityGraphOutside (rootPairRelabel G u v))
          (decodedRootRows (rootPairRelabel G u v).1))
        (logForestCut (Fintype.card V)+1) x w → ¬w.Nodup)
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
    (hSmall : ((2*384*logForestCut (Fintype.card V):ℕ):ℝ)*fixedMaskQ (Fintype.card V) +
      staticSharpMaskEnvelope (Fintype.card V)≤1/2) :
    weightedTest (staticCommonMass P) (fun G=>decide (∃ e∈(allOffDiagonal : Finset (Sym2 (V⊕Bool))),
      (keptGraph G && decide (staticSusceptibilityThreshold (Fintype.card V)≤
          trueRowSusceptibility (rootPairRelabel G (physicalU e) (physicalV e))))=true))≤
      (4*(200*Real.exp 4)*forestMomentConst 384)/(Fintype.card V:ℝ) := by
  classical
  have hn : (0:ℝ)<(Fintype.card V:ℝ) := by exact_mod_cast (show 0<Fintype.card V by omega)
  have hF : 0≤forestMomentConst 384 := by
    unfold forestMomentConst
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _=>forest_profile_tsum_nonneg i _ _)
  apply common_susceptibility_union_budget _ (fun G=>le_min (hP _) (uniformMatchingSection_nonneg
    staticGraphEdgeCount P hP _)) _ _ _ _ hn
    (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (Real.exp_pos _).le)) hF)
    (fullStaticRootRoster_card (V:=V) (by omega))
  intro j hj
  let u := physicalU j
  let v := physicalV j
  have huv : u≠v := by
    intro hh
    exact (Finset.mem_filter.mp hj).2 ((physicalEndpoints_spec j) ▸ Sym2.mk_isDiag_iff.mpr hh)
  let e := staticRootPerm u v
  let E := relabelStaticGraphEquiv (k:=k) e
  let P' := P ∘ E.symm
  let kept (G : StaticParityGraphType V k) := keptGraph (E.symm G)
  let score (G : StaticParityGraphType V k) := kept G &&
    decide (staticSusceptibilityThreshold (Fintype.card V)≤trueRowSusceptibility G)
  have ht : (∑ G,P' G)≤1 := (E.symm.sum_comp P).trans_le hMass
  have hNo' (G : StaticParityGraphType V k) (hg : kept G=true) :
      ∀ x w,IsHostWalkFrom (rowXorNeighbors (parityGraphOutside G) (decodedRootRows G.1))
        (logForestCut (Fintype.card V)+1) x w → ¬w.Nodup := by
    have h := hNo (E.symm G) u v hg huv
    change ∀ x w,IsHostWalkFrom (rowXorNeighbors (parityGraphOutside (E (E.symm G)))
      (decodedRootRows (E (E.symm G)).1)) (logForestCut (Fintype.card V)+1) x w → ¬w.Nodup at h
    rwa [E.apply_symm_apply] at h
  have hHost' (G : StaticParityGraphType V k) (hg : kept G=true) : StaticActualHostRegime d r G := by
    have h := hHost (E.symm G) u v hg huv
    change StaticActualHostRegime d r (E (E.symm G)) at h
    rwa [E.apply_symm_apply] at h
  have h := actualStaticHost_bad_susceptibility hk d r P' (fun G=>hP (E.symm G)) ht kept
    hNo' hHost' hCrops hd hZ hdLo hdHi hN hSharp hSmall
  change weightedTest (staticCommonMass P') score≤_ at h
  have hEq := weightedTest_staticCommon_relabel e P score
  rw [show P'=P ∘ (relabelStaticGraphEquiv e).symm by rfl] at h
  rw [hEq] at h
  refine le_trans (le_of_eq ?_) h
  unfold weightedTest
  apply Finset.sum_congr rfl
  intro G _
  simp only [score,kept,rootPairRelabel]
  have hh : E.symm (relabelStaticGraph e G)=G := E.symm_apply_apply G
  simp only [hh,staticCommonMass]
  rfl

end JSP960.BookPrivateCavity.SameM
