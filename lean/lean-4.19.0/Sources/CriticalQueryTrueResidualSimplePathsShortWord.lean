module

public import CriticalQueryTrueResidualSimplePathsShortSeedChart
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset TerminalInvariants RemovalProcess RemovalTerminalLaw BookJointSurvival BookPrivateCavity.SameM
open scoped Classical
noncomputable section

def p3ShortFaceDecode {s n : ℕ} (C : PathShortRoleCode s) (f : Fin (s+4)→Fin n) :
    List (Finset ℕ) :=
  degreeRoleDecode (fun i=>(pathRoleChild s i,C.1 i,C.2.1 i)) f

def P3ShortWordChart (g : Graph) {n : ℕ} (s : ℕ) (σ D : ℝ) (z x : Fin n) (u v : ℕ)
    (xs : List Offer) : Prop :=
  ∃ (C : PathShortRoleCode s) (f : Fin (s+4)→Fin n),
    (f ⟨2,by omega⟩).val=u ∧ (f ⟨3,by omega⟩).val=v ∧
    f∈degreePositiveChartEmbeddings (pathRoleRootSet s) (pathRootPins z x) (pathShortCodeEdges C) g ∧
    xs.map faceVerts=p3ShortFaceDecode C f ∧
    t4RootedTemplateCount (pathRoleRootSet s) (pathRootPins z x) (pathShortCodeEdges C) g <
      (n:ℝ)^σ*((n:ℝ)^2*(t4CutP n)^3)*D^s*t4CutP n

theorem p3_short_physical_word_chart
    {K n : ℕ} {σ D : ℝ} {g : Graph} (hCut : ¬t4RootedBoundedSizeBad K σ n g)
    (hn : 0<(n:ℝ)) (hp : 0<t4CutP n) (hp1 : t4CutP n≤1)
    (hD : D=(n:ℝ)*(t4CutP n)^2) (hD1 : 1≤D)
    (z x : Fin n) (u v : ℕ) (hN : ([z.val,x.val,u,v] : List ℕ).Nodup)
    (hSeed : edge z.val u∈g.toFinset ∧ edge u v∈g.toFinset ∧ edge x.val v∈g.toFinset)
    (ts : List (ℕ×ℕ×ℕ)) (hK : ts.length+4≤K)
    (hDag : degreeDagTriples ({z.val,x.val,u,v}:Finset ℕ) ts)
    (hPos : ∀ t∈ts,edge t.1 t.2.1∈g.toFinset ∧ edge t.1 t.2.2∈g.toFinset)
    (hAnch : ∀ t∈ts,¬(t.2.1∈({z.val,x.val}:Finset ℕ) ∧ t.2.2∈({z.val,x.val}:Finset ℕ)))
    (hBound : ∀ w∈[z.val,x.val,u,v]++ts.map Prod.fst,w<n)
    (vNew vOld : ℕ) (hDistinct : vNew≠vOld)
    (hNew : vNew∈ts.map Prod.fst) (hOld : vOld∈[z.val,x.val,u,v]++ts.map Prod.fst)
    (hOut : vNew∉({z.val,x.val,u,v}:Finset ℕ))
    (hExtra : edge vNew vOld∈g.toFinset)
    (hNo : ∀ t∈ts,¬(vNew∈({t.1,t.2.1,t.2.2}:Finset ℕ)∧vOld∈({t.1,t.2.1,t.2.2}:Finset ℕ)))
    (xs : List Offer) (hXs : xs.map faceVerts=ts.map (fun w=>{w.1,w.2.1,w.2.2})) :
    P3ShortWordChart g ts.length σ D z x u v xs := by
  obtain ⟨A,B,f,a,hF,hT,hu,hv,_,hCount⟩:=
    p3_short_physical_seed_chart hCut hn hp hp1 hD hD1 z x u v hN hSeed ts hK hDag hPos hAnch
      hBound vNew vOld hDistinct hNew hOld hOut hExtra hNo
  refine ⟨⟨A,B,a⟩,f,hu,hv,hF,?_,hCount⟩
  unfold p3ShortFaceDecode degreeRoleDecode
  rw [hXs]
  apply List.ext_get
  · simp
  · intro j hj hj'
    let i : Fin ts.length := ⟨j,by simpa using hj⟩
    have hh := hT i
    simp only [List.get_eq_getElem,List.getElem_map,List.getElem_ofFn]
    change {_,_,_}={_,_,_}
    rw [hh.1,hh.2.1,hh.2.2]
    rfl


/-- Count the actual initial pair of free labels jointly with the
entire rooted short face word. This is what cancels the path-pool
mass, not a pointwise short-witness bound for each seed. -/
theorem p3_short_labelled_word_count
    {n s : ℕ} {σ D : ℝ} {g : Graph} (z x : Fin n)
    (hD : 0≤D) (hp : 0≤t4CutP n)
    (W : Finset (ℕ×ℕ×List Offer))
    (hW : ∀ w∈W,P3ShortWordChart g s σ D z x w.1 w.2.1 w.2.2) :
    (W.card:ℝ)≤((s+4:ℕ):ℝ)^(2*s+2)*(n:ℝ)^σ*((n:ℝ)^2*(t4CutP n)^3)*D^s*t4CutP n := by
  classical
  let R := pathRoleRootSet s
  let ρ := pathRootPins (ell:=s) z x
  let E (c : PathShortRoleCode s) := pathShortCodeEdges c
  let Y := (n:ℝ)^σ*((n:ℝ)^2*(t4CutP n)^3)*D^s*t4CutP n
  let G := (univ : Finset (PathShortRoleCode s)).filter
    (fun c=>t4RootedTemplateCount R ρ (E c) g < Y)
  let J := G.sigma (fun c=>degreePositiveChartEmbeddings R ρ (E c) g)
  let decode (c : PathShortRoleCode s) (f : Fin (s+4)→Fin n) :=
    ((f ⟨2,by omega⟩).val,(f ⟨3,by omega⟩).val,p3ShortFaceDecode c f)
  have hc (w : W) : ∃ j∈J,(w.val.1,w.val.2.1,w.val.2.2.map faceVerts)=decode j.1 j.2 := by
    obtain ⟨C,f,hu,hv,hf,hEq,hY⟩:=hW _ w.2
    refine ⟨⟨C,f⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,hY⟩,hf⟩,?_⟩
    exact Prod.ext hu.symm (Prod.ext hv.symm hEq)
  let F (w : W) : J := ⟨Classical.choose (hc w),(Classical.choose_spec (hc w)).1⟩
  have hI : Function.Injective F := by
    intro a b e
    have ea := (Classical.choose_spec (hc a)).2
    have eb := (Classical.choose_spec (hc b)).2
    change _=decode (F a).val.1 (F a).val.2 at ea
    change _=decode (F b).val.1 (F b).val.2 at eb
    have h := ea.trans (e.symm ▸ eb.symm)
    apply Subtype.ext
    exact Prod.ext (congrArg (fun t : ℕ×ℕ×List (Finset ℕ)=>t.1) h) (Prod.ext (congrArg (fun t : ℕ×ℕ×List (Finset ℕ)=>t.2.1) h)
      (degree_offer_face_tape_injective (congrArg (fun t : ℕ×ℕ×List (Finset ℕ)=>t.2.2) h)))
  have hWJ := Fintype.card_le_of_injective F hI
  simp only [Fintype.card_coe] at hWJ
  have hG := card_le_univ G
  have hN : Fintype.card (PathShortRoleCode s)=(s+4)^(2*s+2) := by
    simp only [PathShortRoleCode,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    rw [show 2*s+2=s+s+2 by omega,pow_add,pow_add,pow_two]
    ac_rfl
  rw [hN] at hG
  have hPos : 0≤Y := by unfold Y; positivity
  calc
    _≤(J.card:ℝ) := by exact_mod_cast hWJ
    _=∑ C∈G,t4RootedTemplateCount R ρ (E C) g := by
      change ((G.sigma _).card:ℝ)=_
      rw [card_sigma,Nat.cast_sum]
      simp_rw [degree_positive_chart_card]
    _≤(G.card:ℝ)*Y := by
      simpa only [sum_const,nsmul_eq_mul] using
        (sum_le_sum (s:=G) fun k hk=>(mem_filter.mp hk).2.le)
    _≤((s+4:ℕ):ℝ)^(2*s+2)*Y := mul_le_mul_of_nonneg_right (by exact_mod_cast hG) hPos
    _=_ := by unfold Y; ring

end
end JSP960.TerminalDegreeAdaptive.ManySpines

