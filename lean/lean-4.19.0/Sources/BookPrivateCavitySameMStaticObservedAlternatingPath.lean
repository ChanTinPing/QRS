module

public import BookPrivateCavitySameMStaticObservedBookVariance
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

def alternatingPathSide {L : ℕ} (i : Fin (L+1)) : Bool := decide (i.val%2=0)

theorem alternatingPathSide_adjacent {L : ℕ} (i : Fin L) :
    alternatingPathSide i.castSucc≠alternatingPathSide i.succ := by
  intro h
  unfold alternatingPathSide at h
  have h' := decide_eq_decide.mp h
  change i.val%2=0 ↔ (i.val+1)%2=0 at h'
  omega

def staticLabelledAlternatingPath (A : V→V→Bool) (L : ℕ) :=
  {e : (Bool⊕Fin (L+1))↪V //
    (∀ i : Fin L,A (e (.inr i.castSucc)) (e (.inr i.succ))=true) ∧
    ∀ i : Fin (L+1), A (e (.inl (alternatingPathSide i))) (e (.inr i))=true}

noncomputable instance (A : V→V→Bool) (L : ℕ) :
    Fintype (staticLabelledAlternatingPath A L) := by
  classical
  exact Subtype.fintype _

omit [Fintype V] [DecidableEq V] in
theorem labelledAlternatingPath_xor {L : ℕ} (hL : 0<L) (A : V→V→Bool)
    (hTri : triangleFreeBool A)
    (e : staticLabelledAlternatingPath A L) (i : Fin (L+1)) :
    xorTip A (e.1 (.inl true)) (e.1 (.inl false)) (e.1 (.inr i)) := by
  refine ⟨fun h=>Sum.noConfusion (e.1.injective h),fun h=>Sum.noConfusion (e.1.injective h),?_⟩
  intro h
  have hAll (b : Bool) : A (e.1 (.inl b)) (e.1 (.inr i))=true := by
    have ht := e.2.2 i
    cases hc : alternatingPathSide i <;> cases b <;> simp_all
  by_cases hI : i.val<L
  · let j : Fin L := ⟨i.val,hI⟩
    have he : j.castSucc=i := Fin.ext rfl
    exact hTri _ _ _ (hAll (alternatingPathSide j.succ)) (e.2.2 j.succ)
      (show A (e.1 (.inr i)) (e.1 (.inr j.succ))=true by rw [←he]; exact e.2.1 j)
  · let j : Fin L := ⟨L-1,by omega⟩
    have he : j.succ=i := by
      apply Fin.ext
      have hi := i.isLt
      change L-1+1=i.val
      omega
    exact hTri _ _ _ (e.2.2 j.castSucc) (hAll (alternatingPathSide j.castSucc))
      (show A (e.1 (.inr j.castSucc)) (e.1 (.inr i))=true by rw [←he]; exact e.2.1 j)

omit [Fintype V] [DecidableEq V] in
theorem hostWalk_of_numbered_steps (N : V→Finset V) {L : ℕ} (f : Fin (L+1)→V)
    (h : ∀ i : Fin L,f i.succ∈N (f i.castSucc)) :
    IsHostWalkFrom N L (f 0) (List.ofFn f) := by
  induction L with
  | zero =>
    rw [List.ofFn_succ]
    exact IsHostWalkFrom.zero _
  | succ L ih =>
    rw [List.ofFn_succ]
    have h' : ∀ i : Fin L,f i.succ.succ∈N (f i.castSucc.succ) := by
      intro i
      exact h i.succ
    exact IsHostWalkFrom.next (h 0) (ih (fun i=>f i.succ) h')

theorem labelledAlternatingPath_path {L : ℕ} (hL : 0<L) (A : V→V→Bool)
    (hTri : triangleFreeBool A)
    (e : staticLabelledAlternatingPath A L) :
    (List.ofFn (fun i=>e.1 (.inr i)))∈allSimpleXorPaths A (e.1 (.inl true)) (e.1 (.inl false)) L := by
  refine (physicalXorPath_mem _ _ _ _ _).mpr ⟨⟨e.1 (.inr 0),?_⟩,?_⟩
  · refine hostWalk_of_numbered_steps _ (fun i=>e.1 (.inr i)) ?_
    intro i
    exact (xor_neighborhood_mem _ _ _ _ _).mpr
      ⟨labelledAlternatingPath_xor hL A hTri e i.castSucc,
       labelledAlternatingPath_xor hL A hTri e i.succ,e.2.1 i⟩
  · exact List.nodup_ofFn.mpr (fun i j h=>by
      have he := e.1.injective h
      cases he
      rfl)


noncomputable def startTrueXorPaths (A : V→V→Bool) (u v : V) (L : ℕ) : Finset (List V) :=
  (allSimpleXorPaths A u v L).filter (fun w=>A u (w.headD u)=true)

omit [DecidableEq V] in
theorem numberedXor_exclusive {L : ℕ} (hL : 0<L) (A : V→V→Bool) (u v x : V) (w : List V)
    (hW : IsHostWalkFrom (xorNeighborhood A u v) L x w) (hLen : w.length=L+1) (hD : w.Nodup)
    (i : Fin (L+1)) :
    xorTip A u v ((numberedFromList w hLen hD).tip i) := by
  let P := numberedFromList w hLen hD
  by_cases h : i.val<L
  · let j : Fin L := ⟨i.val,h⟩
    have hi : j.castSucc=i := Fin.ext rfl
    have hW' := numberedFromList_adjacent (xorNeighborhood A u v) hW hLen hD j
    have h' := (xor_neighborhood_mem A u v (P.tip j.castSucc) (P.tip j.succ)).mp hW'
    rw [←hi]
    exact h'.1
  · let j : Fin L := ⟨L-1,by omega⟩
    have hi : j.succ=i := by
      apply Fin.ext
      have hi := i.isLt
      change L-1+1=i.val
      omega
    have hW' := numberedFromList_adjacent (xorNeighborhood A u v) hW hLen hD j
    have h' := (xor_neighborhood_mem A u v (P.tip j.castSucc) (P.tip j.succ)).mp hW'
    rw [←hi]
    exact h'.2.1

noncomputable def startTrueXorPath_labelled {L : ℕ} (hL : 0<L) (A : V→V→Bool)
    (hTri : triangleFreeBool A) (u v : V) (w : List V) (hw : w∈startTrueXorPaths A u v L) :
    staticLabelledAlternatingPath A L := by
  classical
  have h := Finset.mem_filter.mp hw
  have hN : w.Nodup := ((physicalXorPath_mem _ _ _ _ _).mp h.1).2
  have hx := ((physicalXorPath_mem _ _ _ _ _).mp h.1).1
  let x := Classical.choose hx
  have hW := Classical.choose_spec hx
  have hLen := hostWalk_length _ hW
  let P : NumberedTipPath V L := numberedFromList w hLen hN
  have hEx (i : Fin (L+1)) := numberedXor_exclusive hL A u v x w hW hLen hN i
  have hUV : u≠v := by
    intro he; subst v
    exact (hEx 0).2.2 rfl
  have hEdge (i : Fin L) : A (P.tip i.castSucc) (P.tip i.succ)=true :=
    (xor_neighborhood_mem _ _ _ _ _).mp (numberedFromList_adjacent _ hW hLen hN i) |>.2.2
  have hAlt (i : Fin L) : A u (P.tip i.castSucc)≠A u (P.tip i.succ) := by
    intro hc
    cases hs : A u (P.tip i.castSucc)
    · have h1 : A v (P.tip i.castSucc)=true := by
        cases hv : A v (P.tip i.castSucc)
        · exact False.elim ((hEx i.castSucc).2.2 (hs.trans hv.symm))
        · rfl
      have h2 : A v (P.tip i.succ)=true := by
        cases hv : A v (P.tip i.succ)
        · exact False.elim ((hEx i.succ).2.2 (hc.symm.trans (hs.trans hv.symm)))
        · rfl
      exact hTri _ _ _ h1 h2 (hEdge i)
    · exact hTri _ _ _ hs (hc.symm.trans hs) (hEdge i)
  have hHead : P.tip 0=w.headD u := by
    cases w with
    | nil => simp at hLen
    | cons w ws => rfl
  have hFirst : A u (P.tip 0)=true := hHead ▸ h.2
  have hColour (i : Fin (L+1)) : A u (P.tip i)=alternatingPathSide i := by
    have hp := fin_alternating_colour (fun j=>A u (P.tip j)) hAlt i
    rw [hFirst] at hp
    by_cases hi : i.val%2=0 <;> simpa [alternatingPathSide,hi] using hp
  let e (z : Bool⊕Fin (L+1)) := match z with
    | .inl b => if b then u else v
    | .inr t => P.tip t
  have hE : Function.Injective e := by
    intro s t ht
    cases s with
    | inl a =>
      cases t with
      | inl b =>
        cases a <;> cases b <;> simp_all [e,hUV,hUV.symm]
      | inr j =>
        cases a
        · exact False.elim ((hEx j).2.1 ht.symm)
        · exact False.elim ((hEx j).1 ht.symm)
    | inr i =>
      cases t with
      | inl b =>
        cases b
        · exact False.elim ((hEx i).2.1 ht)
        · exact False.elim ((hEx i).1 ht)
      | inr j => exact congrArg Sum.inr (P.tip.injective ht)
  refine ⟨⟨e,hE⟩,hEdge,?_⟩
  intro i
  have hc := hColour i
  cases hs : alternatingPathSide i
  · change A v (P.tip i)=true
    cases hv : A v (P.tip i)
    · exact False.elim ((hEx i).2.2 (hc.trans (hs.trans hv.symm)))
    · rfl
  · exact hc.trans hs


theorem labelledAlternatingPath_startTrue {L : ℕ} (hL : 0<L) (A : V→V→Bool)
    (hTri : triangleFreeBool A) (e : staticLabelledAlternatingPath A L) :
    (List.ofFn (fun i=>e.1 (.inr i)))∈startTrueXorPaths A (e.1 (.inl true)) (e.1 (.inl false)) L := by
  refine Finset.mem_filter.mpr ⟨labelledAlternatingPath_path hL A hTri e,?_⟩
  have h := e.2.2 (0:Fin (L+1))
  change A (e.1 (.inl true)) (e.1 (.inr 0))=true at h
  simpa [List.ofFn_succ] using h

theorem startTrueXorPath_labelled_root {L : ℕ} (hL : 0<L) (A : V→V→Bool)
    (hTri : triangleFreeBool A) (u v : V) (w : List V) (hw : w∈startTrueXorPaths A u v L) (r : Bool) :
    (startTrueXorPath_labelled hL A hTri u v w hw).1 (.inl r)=if r then u else v := by
  rfl

theorem startTrueXorPath_labelled_tip {L : ℕ} (hL : 0<L) (A : V→V→Bool)
    (hTri : triangleFreeBool A) (u v : V) (w : List V) (hw : w∈startTrueXorPaths A u v L)
    (i : Fin (L+1)) (hi : i.val<w.length) :
    (startTrueXorPath_labelled hL A hTri u v w hw).1 (.inr i)=w[i.val]'hi := by
  rfl

noncomputable def staticLabelledAlternatingPath_equiv {L : ℕ} (hL : 0<L) (A : V→V→Bool)
    (hTri : triangleFreeBool A) :
    staticLabelledAlternatingPath A L ≃ Σ u : V, Σ v : V,{w // w∈startTrueXorPaths A u v L} where
  toFun e :=
    ⟨e.1 (.inl true),e.1 (.inl false),List.ofFn (fun i=>e.1 (.inr i)),
      labelledAlternatingPath_startTrue hL A hTri e⟩
  invFun x := startTrueXorPath_labelled hL A hTri x.1 x.2.1 x.2.2.1 x.2.2.2
  left_inv e := by
    apply Subtype.ext
    ext s
    cases s with
    | inl r =>
      change (startTrueXorPath_labelled hL A hTri _ _ _ _).1 (.inl r)=_
      rw [startTrueXorPath_labelled_root]
      cases r <;> rfl
    | inr i =>
      change (startTrueXorPath_labelled hL A hTri _ _ (List.ofFn (fun a=>e.1 (.inr a))) _).1 (.inr i)=_
      rw [startTrueXorPath_labelled_tip hL A hTri _ _ _ _ i (by simp [i.isLt])]
      simp only [List.getElem_ofFn]
  right_inv x := by
    rcases x with ⟨u,v,w,hw⟩
    let e := startTrueXorPath_labelled hL A hTri u v w hw
    have hu : e.1 (.inl true)=u := rfl
    have hv : e.1 (.inl false)=v := rfl
    have hLen : w.length=L+1 := by
      obtain ⟨⟨x,hx⟩,_⟩ := (physicalXorPath_mem A u v L w).mp (Finset.mem_filter.mp hw).1
      exact hostWalk_length _ hx
    refine Sigma.ext hu (heq_of_eq ?_)
    refine Sigma.ext hv (heq_of_eq ?_)
    apply Subtype.ext
    change List.ofFn (fun i=>e.1 (.inr i))=w
    apply List.ext_getElem (by simpa using hLen.symm)
    intro i hi hj
    simp only [List.getElem_ofFn]
    exact startTrueXorPath_labelled_tip hL A hTri u v w hw ⟨i,by simpa using hi⟩ hj

theorem staticLabelledAlternatingPath_card {L : ℕ} (hL : 0<L) (A : V→V→Bool)
    (hTri : triangleFreeBool A) :
    Fintype.card (staticLabelledAlternatingPath A L)=
      ∑ u,∑ v,(startTrueXorPaths A u v L).card := by
  rw [Fintype.card_congr (staticLabelledAlternatingPath_equiv hL A hTri),Fintype.card_sigma]
  simp_rw [Fintype.card_sigma,Fintype.card_coe]


omit [DecidableEq V] in
theorem xorNeighborhood_swap (A : V→V→Bool) (u v : V) :
    xorNeighborhood A u v=xorNeighborhood A v u := by
  funext x
  ext y
  have he (z : V) : xorTip A u v z↔xorTip A v u z := by
    unfold xorTip
    tauto
  simp only [xor_neighborhood_mem,he x,he y]

theorem allSimpleXorPaths_swap (A : V→V→Bool) (u v : V) (L : ℕ) :
    allSimpleXorPaths A u v L=allSimpleXorPaths A v u L := by
  unfold allSimpleXorPaths
  rw [xorNeighborhood_swap A u v]

theorem allSimpleXorPath_xor_head {L : ℕ} (hL : 0<L) (A : V→V→Bool)
    (u v : V) (w : List V) (hw : w∈allSimpleXorPaths A u v L) :
    xorTip A u v (w.headD u) ∧ w.headD u=w.headD v := by
  obtain ⟨⟨x,hx⟩,hD⟩ := (physicalXorPath_mem _ _ _ _ _).mp hw
  have hLen := hostWalk_length _ hx
  have hEx := numberedXor_exclusive hL A u v x w hx hLen hD 0
  cases w with
  | nil => simp at hLen
  | cons z zs => exact ⟨hEx,rfl⟩

theorem startTrueXorPaths_partition_card {L : ℕ} (hL : 0<L) (A : V→V→Bool) (u v : V) :
    (allSimpleXorPaths A u v L).card=(startTrueXorPaths A u v L).card+(startTrueXorPaths A v u L).card := by
  classical
  have hD : Disjoint (startTrueXorPaths A u v L) (startTrueXorPaths A v u L) := by
    refine Finset.disjoint_left.mpr (fun w hU hV=>?_ )
    obtain ⟨hx,hh⟩ := allSimpleXorPath_xor_head hL A u v w (Finset.mem_filter.mp hU).1
    have hu := (Finset.mem_filter.mp hU).2
    have hv := (Finset.mem_filter.mp hV).2
    exact hx.2.2 (hu.trans ((congrArg (A v) hh).trans hv).symm)
  rw [←Finset.card_union_of_disjoint hD]
  congr 1
  ext w
  simp only [Finset.mem_union,startTrueXorPaths,Finset.mem_filter]
  rw [←allSimpleXorPaths_swap A u v L]
  constructor
  · intro hW
    obtain ⟨hx,hh⟩ := allSimpleXorPath_xor_head hL A u v w hW
    cases h : A u (w.headD u)
    · right
      refine ⟨hW,?_⟩
      cases hv : A v (w.headD v)
      · exact False.elim (hx.2.2 (h.trans ((congrArg (A v) hh).trans hv).symm))
      · rfl
    · exact Or.inl ⟨hW,rfl⟩
  · rintro (⟨hW,_⟩|⟨hW,_⟩) <;> exact hW

/-- On a triangle-free host, no negative spoke test is needed for the alternating
path statistic. The factor 2 only orders the distinguished root pair. -/
theorem forcedPathCount_eq_labelledAlternatingPath {L : ℕ} (hL : 0<L) (A : V→V→Bool)
    (hTri : triangleFreeBool A) :
    forcedPathCount A L=2*(Fintype.card (staticLabelledAlternatingPath A L):ℝ) := by
  classical
  unfold forcedPathCount
  rw [staticLabelledAlternatingPath_card hL A hTri]
  simp_rw [startTrueXorPaths_partition_card hL,Nat.cast_add,Finset.sum_add_distrib,Nat.cast_sum]
  have hSymm : (∑ u,∑ v,((startTrueXorPaths A v u L).card:ℝ)) =
      ∑ u,∑ v,((startTrueXorPaths A u v L).card:ℝ) := Finset.sum_comm
  rw [hSymm]
  ring

end JSP960.BookPrivateCavity.SameM
