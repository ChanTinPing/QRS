module

public import BookPrivateCavitySameMStaticObservedFreshChord
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem actualXor_degree_le_codegree (A : V→V→Bool) (hTri : triangleFreeBool A)
    (u v x : V) (D : ℕ) (hc : ∀ a b,a≠b→
      (Finset.univ.filter (fun z=>A a z=true ∧ A b z=true)).card≤D) :
    (xorNeighborhood A u v x).card≤D := by
  by_cases hx : xorTip A u v x
  · cases hu : A u x
    · have hv : A v x=true := by
        cases hb : A v x
        · exact False.elim (hx.2.2 (hu.trans hb.symm))
        · rfl
      refine (Finset.card_le_card (t:=Finset.univ.filter (fun z=>A u z=true ∧ A x z=true)) ?_).trans
        (hc u x hx.1.symm)
      intro y hy
      obtain ⟨_,hY,hxy⟩ := (xor_neighborhood_mem A u v x y).mp hy
      have hyU : A u y=true := by
        cases ha : A u y
        · cases hb : A v y
          · exact False.elim (hY.2.2 (ha.trans hb.symm))
          · exact False.elim (hTri _ _ _ hv hb hxy)
        · rfl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hyU,hxy⟩
    · refine (Finset.card_le_card (t:=Finset.univ.filter (fun z=>A v z=true ∧ A x z=true)) ?_).trans
        (hc v x hx.2.1.symm)
      intro y hy
      obtain ⟨_,hY,hxy⟩ := (xor_neighborhood_mem A u v x y).mp hy
      have hyV : A v y=true := by
        cases ha : A v y
        · cases hb : A u y
          · exact False.elim (hY.2.2 (hb.trans ha.symm))
          · exact False.elim (hTri _ _ _ hu hb hxy)
        · rfl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hyV,hxy⟩
  · simp [xorNeighborhood,hx]

omit [Fintype V] [DecidableEq V] in
theorem hostWalk_to_induced_walk (G : SimpleGraph V) (N : V→Finset V)
    (hAdj : ∀ x y,y∈N x→G.Adj x y) (S : Set V) {k : ℕ} {x : V} {w : List V}
    (hw : IsHostWalkFrom N k x w) (hS : ∀ v∈w,v∈S) {y : V} (hx : x∈S) (hy : y∈S)
    (hEnd : w.getLastD x=y) :
    ∃ p : (G.induce S).Walk ⟨x,hx⟩ ⟨y,hy⟩,p.support.map Subtype.val=w := by
  induction hw generalizing y with
  | zero x =>
    simp only [List.getLastD_cons,List.getLastD_nil] at hEnd
    subst y
    exact ⟨.nil,rfl⟩
  | @next j z a w e hw ih =>
    have ha : a∈S := by
      apply hS
      apply List.mem_cons_of_mem
      cases hw <;> exact List.mem_cons_self
    have hs : ∀ v∈w,v∈S := fun v hv=>hS v (List.mem_cons_of_mem _ hv)
    have he : w.getLastD a=y := by
      simp only [List.getLastD_cons] at hEnd
      rw [←hEnd,hostWalk_last_default_irrel N j a w hw a z]
    obtain ⟨p,hp⟩ := ih hs ha hy he
    exact ⟨.cons (hAdj _ _ e) p,by simp only [SimpleGraph.Walk.support_cons,List.map_cons,hp]⟩

omit [Fintype V] in
theorem unequal_host_paths_force_local_cycle (G : SimpleGraph V) (N : V→Finset V)
    (hAdj : ∀ x y,y∈N x→G.Adj x y) {r k l : ℕ} (hk : k≤r) (hl : l≤r)
    {x y : V} {w₁ w₂ : List V} (h₁ : IsHostWalkFrom N k x w₁) (h₂ : IsHostWalkFrom N l x w₂)
    (hn₁ : w₁.Nodup) (hn₂ : w₂.Nodup) (hy₁ : w₁.getLastD x=y) (hy₂ : w₂.getLastD x=y)
    (hneq : w₁≠w₂) :
    let S := w₁.toFinset∪w₂.toFinset
    ∃ a : (↑S : Set V), ∃ p : (G.induce (↑S : Set V)).Walk a a,p.IsCycle ∧ p.length≤2*r+2 := by
  classical
  dsimp only
  let S : Finset V := w₁.toFinset∪w₂.toFinset
  have hS₁ (v : V) (hv : v∈w₁) : v∈(↑S : Set V) :=
    Finset.mem_union_left _ (List.mem_toFinset.mpr hv)
  have hS₂ (v : V) (hv : v∈w₂) : v∈(↑S : Set V) :=
    Finset.mem_union_right _ (List.mem_toFinset.mpr hv)
  have hx : x∈(↑S : Set V) := by
    apply hS₁
    cases h₁ <;> exact List.mem_cons_self
  have hy : y∈(↑S : Set V) := hS₁ y (hy₁ ▸ hostWalk_last_mem N _ _ _ h₁ x)
  obtain ⟨p,hp⟩ := hostWalk_to_induced_walk G N hAdj (↑S : Set V) h₁ hS₁ hx hy hy₁
  obtain ⟨q,hq⟩ := hostWalk_to_induced_walk G N hAdj (↑S : Set V) h₂ hS₂ hx hy hy₂
  have hp' : p.IsPath := (SimpleGraph.Walk.isPath_def p).mpr (List.Nodup.of_map Subtype.val (hp.symm ▸ hn₁))
  have hq' : q.IsPath := (SimpleGraph.Walk.isPath_def q).mpr (List.Nodup.of_map Subtype.val (hq.symm ▸ hn₂))
  have hA : ¬(G.induce (↑S : Set V)).IsAcyclic := by
    intro ha
    have hh := congrArg (fun t : (G.induce (↑S : Set V)).Path _ _=>t.1.support.map Subtype.val)
      (ha.path_unique ⟨p,hp'⟩ ⟨q,hq'⟩)
    exact hneq (hp.symm.trans (hh.trans hq))
  have hE : ∃ a : (↑S : Set V), ∃ t : (G.induce (↑S : Set V)).Walk a a,t.IsCycle := by
    by_contra! hz
    exact hA (fun a p hp=>hz a p hp)
  obtain ⟨a,t,ht'⟩ := hE
  have hCard : t.length≤S.card := by
    have h := ht'.support_nodup.length_le_card
    rw [List.length_tail,SimpleGraph.Walk.length_support] at h
    have hC : Fintype.card (↑S : Set V)=S.card := by
      change Fintype.card {v // v∈S}=S.card
      exact Fintype.card_coe S
    rw [hC] at h
    omega
  have hS : S.card≤2*r+2 := by
    have h := Finset.card_union_le w₁.toFinset w₂.toFinset
    have h₁' := List.toFinset_card_le w₁
    have h₂' := List.toFinset_card_le w₂
    have ha := hostWalk_length _ h₁
    have hb := hostWalk_length _ h₂
    dsimp [S]
    omega
  exact ⟨a,t,ht',hCard.trans hS⟩


omit [Fintype V] [DecidableEq V] in
theorem hostWalk_prefix_to_index (N : V→Finset V) {k : ℕ} {x : V} {w : List V}
    (h : IsHostWalkFrom N k x w) (i : ℕ) (hi : i<w.length) :
    IsHostWalkFrom N i x (w.take (i+1)) ∧ (w.take (i+1)).getLastD x=w[i]'hi := by
  have hL := hostWalk_length N h
  obtain ⟨p,hp,hpre⟩ := hostWalk_prefix_length N h i (by omega)
  have hPL := hostWalk_length N hp
  have it := List.prefix_iff_eq_take.mp hpre
  rw [hPL] at it
  refine ⟨it ▸ hp,?_⟩
  rw [List.getLastD_eq_getLast?,List.getLast?_take]
  simp [List.getElem?_eq_getElem hi]

omit [Fintype V] in
theorem hostWalk_chord_at_nonadjacent_forces_cycle (G : SimpleGraph V) (N : V→Finset V)
    (hAdj : ∀ x y,y∈N x→G.Adj x y) {k i : ℕ} {x : V} {w : List V}
    (h : IsHostWalkFrom N k x w) (hD : w.Nodup) (hI : 2 ≤ i) (hi : i<w.length)
    (hChord : (w[i]'hi)∈N x) :
    let S := (w.take (i+1)).toFinset∪[x,(w[i]'hi)].toFinset
    ∃ a : (↑S : Set V), ∃ p : (G.induce (↑S : Set V)).Walk a a,p.IsCycle ∧ p.length≤2*i+2 := by
  classical
  obtain ⟨hPre,hEnd⟩ := hostWalk_prefix_to_index N h i hi
  have hPair : IsHostWalkFrom N 1 x [x,(w[i]'hi)] := .next hChord (.zero _)
  have hNe : x≠w[i]'hi := by
    intro hx
    have hEnd' : x≠(w.take (i+1)).getLastD x := by
      cases i with
      | zero => omega
      | succ t => exact hostWalk_endpoints_ne N t _ _ hPre ((List.take_sublist _ _).nodup hD) x
    exact hEnd' (hx.trans hEnd.symm)
  have hn : (w.take (i+1)).Nodup := (List.take_sublist _ _).nodup hD
  have hp : [x,(w[i]'hi)].Nodup := by simp [hNe]
  have hneq : w.take (i+1)≠[x,(w[i]'hi)] := by
    intro hEq
    have hh := congrArg List.length hEq
    rw [hostWalk_length N hPre,hostWalk_length N hPair] at hh
    omega
  exact unequal_host_paths_force_local_cycle G N hAdj (le_refl i) (by omega) hPre hPair
    hn hp hEnd (by simp [List.getLastD_cons,List.getLastD_nil]) hneq


omit [DecidableEq V] in
theorem xorNeighborhood_symmetric (A : V→V→Bool) (hA : ∀ x y,A x y=A y x)
    (u v x y : V) (h : y∈xorNeighborhood A u v x) : x∈xorNeighborhood A u v y := by
  obtain ⟨hx,hy,hxy⟩ := (xor_neighborhood_mem _ _ _ _ _).mp h
  exact (xor_neighborhood_mem _ _ _ _ _).mpr ⟨hy,hx,(hA y x).trans hxy⟩

theorem stale_actualChord_forces_localXorCycle (A : V→V→Bool) (hA : ∀ x y,A x y=A y x)
    (hLoop : ∀ x,A x x=false) (u v : V) (L : ℕ) (hL : 3≤L) (w : List V) (z : V)
    (hw : w∈allSimpleXorPaths A u v L) (hz : z∈staleChordWitnessRoster A u v w) :
    let N := xorNeighborhood A u v
    let G := neighborSimpleGraph N (xorNeighborhood_symmetric A hA u v)
      (fun x hx => Bool.noConfusion ((hLoop x).symm.trans
        ((xor_neighborhood_mem A u v x x).mp hx).2.2))
    ∃ S : Finset V, S⊆w.toFinset ∧ ∃ a : (↑S : Set V),
      ∃ p : (G.induce (↑S : Set V)).Walk a a,p.IsCycle ∧ p.length≤2*L+2 := by
  classical
  dsimp only
  let N := xorNeighborhood A u v
  let G := neighborSimpleGraph N (xorNeighborhood_symmetric A hA u v)
    (fun x hx => Bool.noConfusion ((hLoop x).symm.trans
      ((xor_neighborhood_mem A u v x x).mp hx).2.2))
  obtain ⟨⟨x,hW⟩,hD⟩ := (physicalXorPath_mem A u v L w).mp hw
  let y := w.getLastD v
  have hLen := hostWalk_length N hW
  obtain ⟨hZ,hZw⟩ := Finset.mem_filter.mp hz
  obtain ⟨_,_,hnX,_,hXZ,hYZ⟩ := (Finset.mem_filter.mp hZ).2
  have hX : w.headD u=x := hostWalk_first N L x w hW u
  obtain ⟨i,hi,hiZ⟩ := List.mem_iff_getElem.mp hZw
  have hIN : i≠0 := by
    intro hh
    subst i
    cases w with
    | nil => simp at hi
    | cons a q => exact hnX hiZ.symm
  let fi : Fin (L+1) := ⟨i,by omega⟩
  have hZi := numberedXor_exclusive (by omega) A u v x w hW hLen hD fi
  change xorTip A u v (w[i]'hi) at hZi
  have hZex : xorTip A u v z := hiZ ▸ hZi
  have hXex : xorTip A u v x := by
    have h := (allSimpleXorPath_xor_head (by omega) A u v w hw).1
    rwa [hX] at h
  have hYex : xorTip A u v y := xorWalk_last_tip A u v L x w hW hXex v
  have hEX : z∈N x := (xor_neighborhood_mem A u v x z).mpr ⟨hXex,hZex,by rw [←hX]; exact hXZ⟩
  have hEY : z∈N y := (xor_neighborhood_mem A u v y z).mpr ⟨hYex,hZex,hYZ⟩
  have make (l : List V) (t : V) (j : ℕ) (hj : j<l.length)
      (hl : IsHostWalkFrom N L t l) (hNd : l.Nodup) (hJ : 2≤j)
      (he : l[j]'hj=z) (ht : z∈N t) (hm : ∀ a∈l,a∈w) :
      ∃ S : Finset V, S⊆w.toFinset ∧ ∃ a : (↑S : Set V),
        ∃ p : (G.induce (↑S : Set V)).Walk a a,p.IsCycle ∧ p.length≤2*L+2 := by
    have hLen' := hostWalk_length N hl
    have hh : (l[j]'hj)∈N t := he.symm ▸ ht
    obtain ⟨a,p,hp,hPL⟩ := hostWalk_chord_at_nonadjacent_forces_cycle G N
      (fun _ _ h=>h) hl hNd hJ hj hh
    let S := (l.take (j+1)).toFinset∪[t,(l[j]'hj)].toFinset
    refine ⟨S,?_,a,p,hp,hPL.trans (by omega)⟩
    intro b hb
    apply List.mem_toFinset.mpr
    rcases Finset.mem_union.mp hb with h|h
    · exact hm b ((List.take_sublist _ _).subset (List.mem_toFinset.mp h))
    · have ht' : t∈l := by cases hl <;> exact List.mem_cons_self
      have hj' : l[j]'hj∈l := List.mem_iff_getElem.mpr ⟨j,hj,rfl⟩
      have hh := List.mem_toFinset.mp h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
      exact hm b (hh.elim (fun hb=>hb.symm ▸ ht') (fun hb=>hb.symm ▸ hj'))
  by_cases hJ : 2 ≤ i
  · exact make w x i hi hW hD hJ hiZ hEX (fun _ h=>h)
  · have hI : i=1 := by omega
    let j := L-1
    have hj : j<w.reverse.length := by rw [List.length_reverse,hLen]; dsimp [j]; omega
    have he : w.reverse[j]'hj=z := by
      rw [List.getElem_reverse]
      have hh : w.length-1-j=i := by dsimp [j]; omega
      simpa only [hh] using hiZ
    exact make w.reverse y j hj (hostWalk_reverse_to_start N (xorNeighborhood_symmetric A hA u v) hW v)
      (List.nodup_reverse.mpr hD) (by dsimp [j]; omega) he hEY (fun _ h=>List.mem_reverse.mp h)

end JSP960.BookPrivateCavity.SameM
