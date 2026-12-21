module

public import BookPrivateCavitySameMStaticObservedCycleBall
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem hostWalk_map_of_neighbors {W : Type*} (f : V→W) (N : V→Finset V) (M : W→Finset W)
    (h : ∀ x y,y∈N x→f y∈M (f x))
    {k : ℕ} {x : V} {w : List V} (hw : IsHostWalkFrom N k x w) :
    IsHostWalkFrom M k (f x) (w.map f) := by
  induction hw with
  | zero => exact .zero _
  | next hxy _ ih => exact .next (h _ _ hxy) ih

theorem parityCanonical_xorTip_iff {k : ℕ} (G : StaticParityGraphType V k) (x : V) :
    xorTip G.1 (Sum.inr true) (Sum.inr false) (Sum.inl x) ↔
      rowExclusive (decodedRootRows G.1) x := by
  unfold xorTip rowExclusive decodedRootRows
  rw [G.2.1 (Sum.inr true) (Sum.inl x),G.2.1 (Sum.inr false) (Sum.inl x)]
  cases hx : G.1 (Sum.inl x) (Sum.inr true) <;>
    cases hy : G.1 (Sum.inl x) (Sum.inr false) <;> simp [hx,hy]

theorem parityCanonical_xorNeighbors_iff {k : ℕ} (G : StaticParityGraphType V k) (x y : V) :
    Sum.inl y∈xorNeighborhood G.1 (Sum.inr true) (Sum.inr false) (Sum.inl x) ↔
      y∈rowXorNeighbors (parityGraphOutside G) (decodedRootRows G.1) x := by
  rw [xor_neighborhood_mem,mem_rowXorNeighbors,parityCanonical_xorTip_iff,
    parityCanonical_xorTip_iff,parityGraphOutside_apply]

theorem parityCanonical_noXorRoot {k : ℕ} (G : StaticParityGraphType V k) (x : V⊕Bool) (b : Bool) :
    Sum.inr b∉xorNeighborhood G.1 (Sum.inr true) (Sum.inr false) x := by
  intro hx
  have h := (xor_neighborhood_mem _ _ _ _ _).mp hx |>.2.1
  cases b
  · exact h.2.1 rfl
  · exact h.1 rfl

theorem parityCanonical_xorWalk_project {k : ℕ} (G : StaticParityGraphType V k)
    {L : ℕ} {x : V} {w : List (V⊕Bool)}
    (hw : IsHostWalkFrom (xorNeighborhood G.1 (Sum.inr true) (Sum.inr false)) L (Sum.inl x) w) :
    ∃ t : List V,t.map Sum.inl=w ∧
      IsHostWalkFrom (rowXorNeighbors (parityGraphOutside G) (decodedRootRows G.1)) L x t := by
  induction L generalizing x w with
  | zero =>
    cases hw
    exact ⟨[x],rfl,.zero _⟩
  | succ L ih =>
    cases hw with
    | @next _ _ y t hxy ht =>
      cases y with
      | inr b => exact False.elim (parityCanonical_noXorRoot G _ b hxy)
      | inl y =>
        obtain ⟨p,hP,hW⟩ := ih ht
        exact ⟨x::p,by simp [hP],.next ((parityCanonical_xorNeighbors_iff G x y).mp hxy) hW⟩

def dropCanonicalRoots : V⊕Bool→Option V
  | .inl x=>some x
  | .inr _=>none

omit [Fintype V] [DecidableEq V] in
theorem dropCanonicalRoots_map (w : List V) :
    (w.map (Sum.inl : V→V⊕Bool)).filterMap dropCanonicalRoots=w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [dropCanonicalRoots,ih]

theorem canonicalXorCycle_projects {k : ℕ} (G : StaticParityGraphType V k) (L : ℕ)
    (w : List (V⊕Bool))
    (hw : w∈simpleCycleTailRoster (xorNeighborhood G.1 (Sum.inr true) (Sum.inr false)) L) :
    let t := w.filterMap dropCanonicalRoots
    t.map Sum.inl=w ∧ t∈actualRootXorCycleRoster L G := by
  obtain ⟨x,hW,hD,hClose⟩ := (simpleCycleTailRoster_mem _ _ _).mp hw
  cases x with
  | inr b => exact False.elim (parityCanonical_noXorRoot G _ b hClose)
  | inl x =>
    obtain ⟨t,ht,hT⟩ := parityCanonical_xorWalk_project G hW
    have hD' : t.Nodup := List.Nodup.of_map Sum.inl (ht.symm ▸ hD)
    have hLast : w.getLastD (Sum.inl x)=Sum.inl (t.getLastD x) := by
      rw [←ht,List.getLastD_map]
    have hClose' : x∈rowXorNeighbors (parityGraphOutside G) (decodedRootRows G.1) (t.getLastD x) := by
      rw [hLast] at hClose
      exact (parityCanonical_xorNeighbors_iff G _ _).mp hClose
    have ht' : t=w.filterMap dropCanonicalRoots := by rw [←ht,dropCanonicalRoots_map]
    change (w.filterMap dropCanonicalRoots).map Sum.inl=w ∧
      w.filterMap dropCanonicalRoots∈actualRootXorCycleRoster L G
    rw [←ht']
    exact ⟨ht,(simpleCycleTailRoster_mem _ _ _).mpr ⟨x,hT,hD',hClose'⟩⟩


theorem cycleTailRoster_map {W : Type*} [Fintype W] [DecidableEq W]
    (f : V→W) (hF : Function.Injective f) (N : V→Finset V) (M : W→Finset W)
    (h : ∀ x y,y∈N x→f y∈M (f x)) (L : ℕ) (w : List V)
    (hw : w∈simpleCycleTailRoster N L) :
    w.map f∈simpleCycleTailRoster M L := by
  obtain ⟨x,hW,hD,hClose⟩ := (simpleCycleTailRoster_mem _ _ _).mp hw
  refine (simpleCycleTailRoster_mem _ _ _).mpr
    ⟨f x,hostWalk_map_of_neighbors f N M h hW,hD.map hF,?_⟩
  rw [List.getLastD_map]
  exact h _ _ hClose

theorem rootPairRelabel_xorNeighbor_map {k : ℕ} (G : StaticParityGraphType V k)
    {u v : V⊕Bool} (hUV : u≠v) (x y : V⊕Bool) :
    y∈xorNeighborhood G.1 u v x →
      (staticRootPerm u v) y∈xorNeighborhood (rootPairRelabel G u v).1
        (Sum.inr true) (Sum.inr false) ((staticRootPerm u v) x) := by
  let e := staticRootPerm u v
  have hU : e u=Sum.inr true := staticRootPerm_first hUV
  have hV : e v=Sum.inr false := staticRootPerm_second u v
  have ht (z : V⊕Bool) :
      xorTip (rootPairRelabel G u v).1 (Sum.inr true) (Sum.inr false) (e z) ↔ xorTip G.1 u v z := by
    rw [←hU,←hV]
    unfold xorTip rootPairRelabel relabelStaticGraph relabelStaticAdjacency
    change (e z≠e u ∧ e z≠e v ∧ G.1 (e.symm (e u)) (e.symm (e z))≠G.1 (e.symm (e v)) (e.symm (e z))) ↔ _
    simp only [ne_eq,Equiv.apply_eq_iff_eq,Equiv.symm_apply_apply]
  intro h
  obtain ⟨hx,hy,he⟩ := (xor_neighborhood_mem _ _ _ _ _).mp h
  refine (xor_neighborhood_mem _ _ _ _ _).mpr ⟨(ht x).mpr hx,(ht y).mpr hy,?_⟩
  change G.1 (e.symm (e x)) (e.symm (e y))=true
  simpa using he

theorem fullActualXorCycles_le_relabelled_rows {k : ℕ} (G : StaticParityGraphType V k)
    {u v : V⊕Bool} (hUV : u≠v) (L : ℕ) :
    (simpleCycleTailRoster (xorNeighborhood G.1 u v) L).card≤
      (actualRootXorCycleRoster L (rootPairRelabel G u v)).card := by
  classical
  let e := staticRootPerm u v
  let f (w : List (V⊕Bool)) := (w.map e).filterMap dropCanonicalRoots
  have hF (w : List (V⊕Bool)) (hw : w∈simpleCycleTailRoster (xorNeighborhood G.1 u v) L) :
      (f w).map Sum.inl=w.map e ∧ f w∈actualRootXorCycleRoster L (rootPairRelabel G u v) := by
    exact canonicalXorCycle_projects (rootPairRelabel G u v) L (w.map e)
      (cycleTailRoster_map e e.injective _ _ (rootPairRelabel_xorNeighbor_map G hUV) L w hw)
  refine Finset.card_le_card_of_injOn f (fun w hw=>(hF w hw).2) ?_
  intro w hw w' hw' he
  have h := (hF w hw).1.symm.trans ((congrArg (List.map Sum.inl) he).trans (hF w' hw').1)
  have hh := congrArg (List.map e.symm) h
  simpa [List.map_map,Function.comp_def] using hh

theorem fullActualXorCycles_zero_at_equal_roots {k : ℕ} (G : StaticParityGraphType V k)
    (u : V⊕Bool) (L : ℕ) :
    (simpleCycleTailRoster (xorNeighborhood G.1 u u) L).card=0 := by
  apply Finset.card_eq_zero.mpr
  ext w
  simp only [Finset.not_mem_empty,iff_false]
  intro hw
  obtain ⟨x,_,_,hx⟩ := (simpleCycleTailRoster_mem _ _ _).mp hw
  exact (xor_neighborhood_mem _ _ _ _ _).mp hx |>.2.1.2.2 rfl


theorem ordinaryCycles_outside_le_full {k : ℕ} (G : StaticParityGraphType V k)
    (e : Equiv.Perm (V⊕Bool)) (L : ℕ) :
    (simpleCycleTailRoster (fullNeighbors (parityGraphOutside (relabelStaticGraph e G))) L).card≤
      (simpleCycleTailRoster (fullNeighbors G.1) L).card := by
  let f (x : V) := e.symm (Sum.inl x)
  have hf : Function.Injective f := e.symm.injective.comp Sum.inl_injective
  have hEdge (x y : V) (hy : y∈fullNeighbors (parityGraphOutside (relabelStaticGraph e G)) x) :
      f y∈fullNeighbors G.1 (f x) := by
    have h := (Finset.mem_filter.mp hy).2
    rw [parityGraphOutside_apply] at h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  refine Finset.card_le_card_of_injOn (List.map f)
    (fun w hw=>cycleTailRoster_map f hf _ _ hEdge L w hw) ?_
  intro w _ y _ ht
  exact List.map_injective_iff.mpr hf ht

theorem staticCommon_weighted_relabel {k : ℕ} (e : Equiv.Perm (V⊕Bool))
    (P : StaticParityGraphType V k→ℝ) (f : StaticParityGraphType V k→ℝ) :
    (∑ G, staticCommonMass (P ∘ (relabelStaticGraphEquiv e).symm) G*f G) =
      ∑ G,staticCommonMass P G*f (relabelStaticGraph e G) := by
  symm
  apply Fintype.sum_equiv (relabelStaticGraphEquiv e)
  intro G
  rw [show relabelStaticGraphEquiv e G=relabelStaticGraph e G by rfl,staticCommonMass_relabel]

theorem actualCommon_full_root_cycle_count {k : ℕ} (hk : k<2) (d r L : ℕ)
    (hL : 2≤L) (B : ℝ) (hB : 0≤B) (u v : V⊕Bool)
    (P : StaticParityGraphType V k→ℝ) (hP : ∀ G,0≤P G) (hMass : ∑ G,P G≤1)
    (keptGraph : StaticParityGraphType V k→Bool)
    (hHost : ∀ G,keptGraph G=true → u≠v → StaticActualHostRegime d r (rootPairRelabel G u v))
    (hShort : ∀ G,keptGraph G=true → ((simpleCycleTailRoster (fullNeighbors G.1) L).card:ℝ)≤B)
    (hCrops : ∀ (A : V→V→Bool) (sym : ∀ x y,A x y=A y x) (b : Sym2 V→Bool)
      (Base : RowState V) (p : Finset V) (d : ℕ),StaticExteriorInput A sym b Base p d →
      ∀ X Y : RowState V,rowPairEligible d X Y → actualCropParityBounds A sym b Base X Y p)
    (hd : 0<d)
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hdLo : Real.sqrt (Fintype.card V)/2≤d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V))
    (hN : 10≤Fintype.card V)
    (hSharp : (Fintype.card V:ℝ)*Real.exp (-(Fintype.card V:ℝ)^(9/16:ℝ)/80)≤1/2)
    (hSmall : (L:ℝ)*fixedMaskQ (Fintype.card V) +
      staticSharpMaskEnvelope (Fintype.card V)≤1/2) :
    (∑ G, if keptGraph G then staticCommonMass P G*
      ((simpleCycleTailRoster (xorNeighborhood G.1 u v) L).card:ℝ) else 0)≤
      4*(200*Real.exp 4)*(pinActivityCap (Fintype.card V))^L*B := by
  classical
  have hz : 0≤pinActivityCap (Fintype.card V) := by unfold pinActivityCap; positivity
  by_cases hUV : u=v
  · subst v
    simp only [fullActualXorCycles_zero_at_equal_roots,Nat.cast_zero,mul_zero,ite_self,Finset.sum_const_zero]
    positivity
  have hn : 1≤(Fintype.card V:ℝ) := by exact_mod_cast (show 1≤Fintype.card V by omega)
  let q := fixedMaskQ (Fintype.card V)
  have hq : 0≤q := Real.rpow_nonneg (by linarith) _
  have hq' : q≤1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
  let e := staticRootPerm u v
  let E := relabelStaticGraphEquiv (k:=k) e
  let P' := P ∘ E.symm
  let kept (G : StaticParityGraphType V k) := keptGraph (E.symm G)
  have ht : (∑ G,P' G)≤1 := (E.symm.sum_comp P).trans_le hMass
  have hHost' (G : StaticParityGraphType V k) (hg : kept G=true) : StaticActualHostRegime d r G := by
    have h := hHost (E.symm G) hg hUV
    change StaticActualHostRegime d r (E (E.symm G)) at h
    rwa [E.apply_symm_apply] at h
  have hShort' (G : StaticParityGraphType V k) (hg : kept G=true) :
      ((simpleCycleTailRoster (fullNeighbors (parityGraphOutside G)) L).card:ℝ)≤B := by
    have h := ordinaryCycles_outside_le_full (E.symm G) e L
    change (simpleCycleTailRoster (fullNeighbors (parityGraphOutside (E (E.symm G)))) L).card≤_ at h
    rw [E.apply_symm_apply] at h
    exact (show ((simpleCycleTailRoster (fullNeighbors (parityGraphOutside G)) L).card:ℝ)≤
      ((simpleCycleTailRoster (fullNeighbors (E.symm G).1) L).card:ℝ) by exact_mod_cast h).trans
      (hShort (E.symm G) hg)
  have h := actualCommon_root_cycle_count hk d L hL B hB P' (fun G=>hP (E.symm G)) ht q
    (staticSharpMaskEnvelope (Fintype.card V)) hq hq' kept actualStaticGoodMask
    (fun G b hG hb=>staticActualHostRegime_certificate d r G b (hHost' G hG)
      (of_decide_eq_true hb) hCrops) hShort' hSmall
    (fun G hG=>actualStaticGoodMask_bad d r G (hHost' G hG) hd hdHi hN hSharp) hZ hdLo hdHi
  let f (G : StaticParityGraphType V k) := if kept G then ((actualRootXorCycleRoster L G).card:ℝ) else 0
  have h' : (∑ G,staticCommonMass P' G*f G)≤
      4*(200*Real.exp 4)*(pinActivityCap (Fintype.card V))^L*B := by
    refine le_trans (le_of_eq ?_) h
    apply Finset.sum_congr rfl
    intro G _
    cases hh : kept G <;> simp [f,hh]
  rw [show P'=P ∘ (relabelStaticGraphEquiv e).symm by rfl,staticCommon_weighted_relabel] at h'
  refine le_trans (Finset.sum_le_sum (fun G _=>?_ )) h'
  have hE : E.symm (relabelStaticGraph e G)=G := E.symm_apply_apply G
  have hW : 0≤staticCommonMass P G :=
    le_min (hP G) (uniformMatchingSection_nonneg staticGraphEdgeCount P hP _)
  cases hG : keptGraph G
  · simp [f,kept,hE,hG]
  · simp only [f,kept,hE,hG,if_true]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast fullActualXorCycles_le_relabelled_rows G hUV L) hW

end JSP960.BookPrivateCavity.SameM
