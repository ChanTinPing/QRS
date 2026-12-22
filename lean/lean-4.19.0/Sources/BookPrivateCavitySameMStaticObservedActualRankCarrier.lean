module


public import BookPrivateCavitySameMStaticObservedCodegreeFromMaximum
public import BookPrivateCavityBFLActualDegree
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.CodegreeMomentAssembly
open Reservoir Filter
open scoped BigOperators Topology
variable {U : Type*} [Fintype U] [DecidableEq U]

def finiteTerminalGraphBool {N : ℕ} (e : U≃Fin N) (g : Graph) (u v : U) : Bool :=
  decide (edge (e u).val (e v).val∈g)

omit [Fintype U] [DecidableEq U] in
theorem finiteTerminalGraphBool_symm {N : ℕ} (e : U≃Fin N) (g : Graph) :
    ∀ u v,finiteTerminalGraphBool e g u v=finiteTerminalGraphBool e g v u := by
  intro u v
  simp only [finiteTerminalGraphBool,decide_eq_decide]
  rw [edge_comm]

omit [Fintype U] [DecidableEq U] in
theorem finiteTerminalGraphBool_loopless {N : ℕ} (e : U≃Fin N) (g : Graph)
    (hg : ∀ k∈g,k.1<k.2) :
    ∀ u,finiteTerminalGraphBool e g u u=false := by
  intro u
  simp only [finiteTerminalGraphBool,decide_eq_false_iff_not]
  intro h
  have h' := hg _ h
  exact (lt_irrefl _) h'

omit [Fintype U] [DecidableEq U] in
theorem finiteTerminalGraphBool_triangleFree {N : ℕ} (e : U≃Fin N) (g : Graph)
    (hLab : ∀ k∈g,k.1<k.2) (hT : triangleFree g) :
    triangleFreeBool (finiteTerminalGraphBool e g) := by
  intro u v z huv huz hvz
  have hUV : u≠v := fun h=>by subst v; rw [finiteTerminalGraphBool_loopless e g hLab] at huv; contradiction
  have hUZ : u≠z := fun h=>by subst z; rw [finiteTerminalGraphBool_loopless e g hLab] at huz; contradiction
  have hVZ : v≠z := fun h=>by subst z; rw [finiteTerminalGraphBool_loopless e g hLab] at hvz; contradiction
  have hTrue (x y : U) (h : finiteTerminalGraphBool e g x y=true) : adjacent g (e x).val (e y).val := by
    have he := of_decide_eq_true h
    unfold adjacent
    by_cases hh : (e x).val≤(e y).val
    · exact Or.inl (by simpa [edge,min_eq_left hh,max_eq_right hh] using he)
    · have hh' : (e y).val≤(e x).val := by omega
      exact Or.inr (by simpa [edge,min_eq_right hh',max_eq_left hh'] using he)
  have hNe (x y : U) (h : x≠y) : (e x).val≠(e y).val := fun he=>h (e.injective (Fin.ext he))
  exact hT _ _ _ ⟨hNe u v hUV,hNe v z hVZ,hNe z u hUZ.symm,hTrue u v huv,hTrue v z hvz,
    hTrue z u ((finiteTerminalGraphBool_symm e g u z).symm.trans huz)⟩

omit [DecidableEq U] in
theorem finiteTerminalGraphBool_degree {N : ℕ} (e : U≃Fin N) (g : Graph)
    (hg : g.Nodup) (hLab : ∀ k∈g,k.1<k.2 ∧ k.2<N) (u : U) :
    graphVertexDeg (finiteTerminalGraphBool e g) u=degree g (e u).val := by
  classical
  let v := (e u).val
  let S := g.toFinset.filter (fun k=>incident v k)
  have hS : degree g v=S.card := by
    rw [degree,List.countP_eq_length_filter,←List.toFinset_card_of_nodup (List.Nodup.filter _ hg)]
    congr 1
    ext k
    simp [S]
  rw [hS]
  let O := (Finset.univ : Finset U).filter (fun x=>finiteTerminalGraphBool e g u x)
  have hO : graphVertexDeg (finiteTerminalGraphBool e g) u=O.card := by
    simp only [graphVertexDeg,O,Finset.card_filter]
  rw [hO]
  let hE (x : U) := edge v (e x).val
  refine Finset.card_bij (fun x _=>hE x) ?_ ?_ ?_
  · intro x hx
    have h := (Finset.mem_filter.mp hx).2
    apply Finset.mem_filter.mpr
    refine ⟨List.mem_toFinset.mpr (of_decide_eq_true h),?_⟩
    unfold hE incident edge
    by_cases he : v≤(e x).val
    · simp [min_eq_left he,max_eq_right he]
    · have he' : (e x).val≤v := by omega
      simp [min_eq_right he',max_eq_left he']
  · intro x hx y hy h
    have h' : (e x).val=(e y).val := by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp [hE,edge] at h1 h2
      omega
    exact e.injective (Fin.ext h')
  · intro y hy
    obtain ⟨hm,hi⟩ := Finset.mem_filter.mp hy
    have hmem := List.mem_toFinset.mp hm
    obtain ⟨hy',hyN⟩ := hLab y hmem
    have hV : v=y.1 ∨ v=y.2 := by simpa [incident] using hi
    rcases hV with hV|hV
    · let z : Fin N := ⟨y.2,hyN⟩
      let x := e.symm z
      have hEq : hE x=y := by
        unfold hE x
        rw [e.apply_symm_apply,hV]
        exact Prod.ext (min_eq_left hy'.le) (max_eq_right hy'.le)
      exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,decide_eq_true (by change hE x∈g; rwa [hEq])⟩,hEq⟩
    · let z : Fin N := ⟨y.1,hy'.trans hyN⟩
      let x := e.symm z
      have hEq : hE x=y := by
        unfold hE x
        rw [e.apply_symm_apply,hV]
        exact Prod.ext (min_eq_right hy'.le) (max_eq_left hy'.le)
      exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,decide_eq_true (by change hE x∈g; rwa [hEq])⟩,hEq⟩

theorem physicalRankTerminal_labels (N : ℕ) (r : ActualRank (physicalCompleteOffers N))
    {k : Edge} (hk : k∈actualRankTerminal (physicalCompleteOffers N) (physicalCompleteGraph N) r) :
    k.1<k.2 ∧ k.2<N :=
  physicalCompleteGraph_labels N (mem_of_mem_scan _ _ hk)

theorem physicalRankTerminal_nodup (N : ℕ) (r : ActualRank (physicalCompleteOffers N)) :
    (actualRankTerminal (physicalCompleteOffers N) (physicalCompleteGraph N) r).Nodup :=
  scan_nodup _ _ (completeInitial_nodup N)

theorem physicalRankTerminal_isTerminal (N : ℕ) (r : ActualRank (physicalCompleteOffers N)) :
    IsTerminal (actualRankTerminal (physicalCompleteOffers N) (physicalCompleteGraph N) r) := by
  classical
  apply terminalGraph_isTerminal _ (completeInitial_nodup N)
    (fun e he=>(physicalCompleteGraph_labels N he).1)
  intro t ht
  have h := completeTriangleRoster_covers N (physicalCompleteGraph N)
    (fun e he=>(physicalCompleteGraph_labels N (List.mem_toFinset.mp he)).2) t ht
  exact ⟨⟨t,List.mem_toFinset.mpr (Finset.mem_toList.mpr h)⟩,rfl⟩

noncomputable def staticCarrierRelabel (V : Type*) [Fintype V] : (V⊕Bool)≃Fin (Fintype.card V+2) :=
  (Fintype.equivFin _).trans (finCongr (by simp [Fintype.card_sum]))

noncomputable def physicalStaticRankCarrier (V : Type*) [Fintype V] [DecidableEq V]
    (r : ActualRank (physicalCompleteOffers (Fintype.card V+2))) :
    StaticParityGraphType V ((Fintype.card V+1)%2) := by
  let N := Fintype.card V+2
  let g := actualRankTerminal (physicalCompleteOffers N) (physicalCompleteGraph N) r
  let e := staticCarrierRelabel V
  let A := finiteTerminalGraphBool e g
  have hLab : ∀ k∈g,k.1<k.2 ∧ k.2<N := fun _=>physicalRankTerminal_labels N r
  have hRuns : Runs (physicalCompleteGraph N) g := terminalGraph_runs _ _ r
  refine ⟨A,finiteTerminalGraphBool_symm e g,finiteTerminalGraphBool_loopless e g (fun _ h=>(hLab _ h).1),
    finiteTerminalGraphBool_triangleFree e g (fun _ h=>(hLab _ h).1) (terminal_triangleFree (physicalRankTerminal_isTerminal N r)),?_⟩
  intro u
  rw [finiteTerminalGraphBool_degree e g (physicalRankTerminal_nodup N r) hLab u,
    run_degree_mod_two hRuns,physicalCompleteGraph_degree N _ (e u).isLt]
  rfl

noncomputable def actualPhysicalStaticMass (V : Type*) [Fintype V] [DecidableEq V] :
    StaticParityGraphType V ((Fintype.card V+1)%2)→ℝ :=
  actualStaticRankPush (physicalStaticRankCarrier V)

theorem actualPhysicalStaticMass_nonneg (V : Type*) [Fintype V] [DecidableEq V]
    (G : StaticParityGraphType V ((Fintype.card V+1)%2)) : 0≤actualPhysicalStaticMass V G := by
  classical
  unfold actualPhysicalStaticMass actualStaticRankPush finitePushMass
  apply Finset.sum_nonneg
  intro r _
  split
  · exact fullWeight_nonneg _ _
  · exact le_rfl

theorem actualPhysicalStaticMass_total (V : Type*) [Fintype V] [DecidableEq V] :
    ∑ G,actualPhysicalStaticMass V G=1 := by
  classical
  change weightedTest (actualPhysicalStaticMass V) (fun _=>true)=1
  unfold actualPhysicalStaticMass actualStaticRankPush
  rw [weightedTest_pushforward_finite]
  simp only [weightedTest,ite_true]
  exact fullWeight_total _

theorem actualPhysicalStaticMass_codegree_gate
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop) (L : ℕ) :
    Tendsto (fun i=>weightedTest (actualPhysicalStaticMass (W i))
      (fun G=> !actualStaticFormalCodegreeCap L G)) atTop (𝓝 0) := by
  apply actualFormalCodegreeCap_from_uniform_maximum hInf _ (fun i=>actualPhysicalStaticMass_nonneg (W i)) L
  have hs := hInf.eventually (codegreeScale_add_two_le_rpow_eventually 1 (by norm_num))
  filter_upwards [hs] with i hi
  apply staticMaximumCodegree_pushforward_prob (staticCarrierRelabel (W i)).toEmbedding (physicalStaticRankCarrier (W i))
    (fun r u v H=>of_decide_eq_true H) hi.1 _ rfl

end JSP960.BookPrivateCavity.SameM

