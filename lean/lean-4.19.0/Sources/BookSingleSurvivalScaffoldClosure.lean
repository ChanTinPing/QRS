module

public import BookSingleSurvivalSeedOrigin
@[expose] public section

/-! # No outside label is needed to realize the selected scaffold

The root starts on a marked spoke. Each selected face is determined
by the pivot inherited from the preceding face and one new vertex.
Trimming other branches does not disconnect the selected support.
-/
namespace JSP960.BookSingleSurvival.ScaffoldClosure
open TerminalInvariants RemovalProcess Catalog Visits
open BookJointSurvival Chronological RegisteredSupport SeedOrigin CanonicalDefect
open scoped List
universe u
noncomputable section

variable {Root : Type u} {g : Graph} {os : List Offer} {L : Nat}
local instance : DecidableEq Offer := Classical.decEq _
local instance : DecidableEq (Address Root g os L) := Classical.decEq _

/-- Physical closure of a face after supplying its fresh third vertex. -/
def BornOver (q : Address Root g os L) (z : Nat) : Prop :=
  ∃ a b : Nat, edge a b ∈ (physicalCall q.1).focus ∧
    faceVerts q.2.1 = {a,b,z}

def focusInside (c : Call Root g os L) (S : Finset Nat) : Prop :=
  ∀ e ∈ (physicalCall c).focus, e.1 ∈ S ∧ e.2 ∈ S

theorem bornOver_inside {q : Address Root g os L} {z : Nat} {S : Finset Nat}
    (h : BornOver q z) (hS : focusInside q.1 S) (hz : z ∈ S) :
    faceVerts q.2.1 ⊆ S := by
  obtain ⟨a,b,he,hV⟩ := h
  have hab := hS _ he
  have hs : a ∈ S ∧ b ∈ S := by
    rcases le_total a b with hl | hr
    · simpa only [edge_of_le hl] using hab
    · rw [edge_comm a b,edge_of_le hr] at hab
      exact hab.symm
  rw [hV]
  intro x hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact hs.1
  · exact hs.2
  · exact hz

theorem child_focus_inside {q : Address Root g os L} {S : Finset Nat}
    (h : faceVerts q.2.1 ⊆ S) : focusInside (nextCall q) S := by
  intro e he
  change e ∈ physicalFocus (nextCall q).focus at he
  obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp he
  simp only [nextCall,Finset.mem_filter,Finset.mem_univ,true_and] at hf
  have hF : f.1 ∈ faceEdges q.2.1 := List.mem_toFinset.mpr hf.1
  exact ⟨h (face_edge_endpoints hF).1,h (face_edge_endpoints hF).2⟩

theorem path_support_closed (S : Finset Nat) (c : Call Root g os L)
    (p : List (OfferType os)) (hC : focusInside c S)
    (hNew : ∀ q ∈ ancestryAddresses c p, ∃ z ∈ S, BornOver q z) :
    ∀ q ∈ ancestryAddresses c p, faceVerts q.2.1 ⊆ S := by
  induction p generalizing c with
  | nil => simp [ancestryAddresses]
  | cons a p ih =>
    obtain ⟨z,hz,hZ⟩ := hNew (c,a) List.mem_cons_self
    have hHead := bornOver_inside hZ hC hz
    intro q hq
    rcases List.mem_cons.mp hq with rfl | ht
    · exact hHead
    · exact ih _ (child_focus_inside hHead)
        (fun q hq => hNew q (List.mem_cons_of_mem _ hq)) q ht

theorem chronological_bornOver
    (hinit : ∀ T ∈ os, Eligible g T) (roots : Call Root g os L → Prop)
    {rev : List (Event (Op Root g os L))}
    (S : Snapshot (spec hinit roots) rev) (q : Op Root g os L)
    (he : .enter q ∈ rev) (hr : q ∈ words rev) :
    ∃ (z : Nat) (hz : 0 < S.state.data.rank z),
      (S.owners.birth z hz).occ = q ∧ BornOver q.1 z := by
  obtain ⟨z,hz,hEq,_,_⟩ := register_entered (spec hinit roots) S q he hr
  let B := S.owners.birth z hz
  refine ⟨z,hz,hEq,B.a,B.b,?_ ,?_⟩
  · have hv := (spec hinit roots).pivotIn q
    rw [← hEq,B.pivot] at hv
    change edge B.a B.b ∈ (spec hinit roots).focus ((spec hinit roots).ownerCall q)
    rw [← hEq]
    exact hv
  · have hv := B.vertices
    change faceVerts ((spec hinit roots).kind q) = {B.a,B.b,z}
    rwa [hEq] at hv

theorem defective_bornOver
    (hinit : ∀ T ∈ os, Eligible g T) (roots : Call Root g os L → Prop)
    {rev : List (Event (Op Root g os L))} {q : Op Root g os L}
    (G : ExtraAt (spec hinit roots) rev q) : BornOver q.1 G.z := by
  refine ⟨G.a,G.b,?_,G.vertices⟩
  rw [← G.pivot]
  exact (spec hinit roots).pivotIn q

/-- All entries preceding a unique observed barrier on a selected
sublist lie in the chronological prefix. -/
theorem before_barrier {A : Type*} {x y : A} {us left right : List A}
    (hy : y ∉ left) (hr : y ∉ right)
    (hyp : us ++ [y] <+ left ++ y :: right) (hx : x ∈ us) : x ∈ left := by
  classical
  obtain ⟨l₁,l₂,heq,h₁,h₂⟩ := List.sublist_append_iff.mp hyp
  have hn : l₂ ≠ [] := by
    intro hnil
    apply hy
    apply h₁.subset
    rw [hnil,List.append_nil] at heq
    rw [← heq]
    simp
  have hlast : l₂.getLast? = some y := by
    have hL := congrArg List.getLast? heq
    rw [List.getLast?_append,List.getLast?_append] at hL
    cases h : l₂.getLast? with
    | none => exact (hn (List.getLast?_eq_none_iff.mp h)).elim
    | some z => simpa [h] using hL.symm
  have hinside : y ∈ l₂ := by
    obtain ⟨ys,he⟩ := List.getLast?_eq_some_iff.mp hlast
    simp [he]
  rcases List.sublist_cons_iff.mp h₂ with hh | ⟨rt,hEq,hSub⟩
  · exact (hr (hh.subset hinside)).elim
  · have hnil : rt = [] := by
      by_contra hne
      have hlast' : rt.getLast? = some y := by
        rw [hEq,show y :: rt = [y] ++ rt by rfl,List.getLast?_append] at hlast
        cases h : rt.getLast? with
        | none => exact (hne (List.getLast?_eq_none_iff.mp h)).elim
        | some z => simpa [h] using hlast
      obtain ⟨ys,he⟩ := List.getLast?_eq_some_iff.mp hlast'
      exact hr (hSub.subset (by simp [he]))
    have hl₂ : l₂ = [y] := by simp [hEq,hnil]
    rw [hl₂] at heq
    have hs : us = l₁ := List.append_cancel_right heq
    exact h₁.subset (hs ▸ hx)

/-- Supports from the marked seed and two retained ancestry chains
have no auxiliary physical labels. The ordered-log lemma above can be
used to discharge the predefect membership of every nonterminal slot. -/
theorem scaffold_in_selected_labels
    (hinit : ∀ T ∈ os, Eligible g T) (roots : Call Root g os L → Prop)
    {rev : List (Event (Op Root g os L))} {q : Op Root g os L}
    (G : ExtraAt (spec hinit roots) rev q)
    (seed : Finset Edge) (U : Finset Nat) (hOrigin : Origin seed U G.before.state)
    (hSeed : ∀ e ∈ seed, e.1 ∈ U ∧ e.2 ∈ U)
    (c d : Call Root g os L) (p w : List (OfferType os))
    (hc : focusInside c U) (hd : focusInside d U)
    (m : ℕ) (old : Fin m → Op Root g os L) (hInj : Function.Injective old)
    (hEntry : ∀ i, .enter (old i) ∈ rev) (hRead : ∀ i, old i ∈ words rev)
    (hBoth : ∀ a ∈ (ancestryAddresses c p ++ ancestryAddresses d w),
      a = q.1 ∨ ∃ i, a = (old i).1)
    (hOld : ∀ i, (old i).1 ∈ ancestryAddresses c p ++ ancestryAddresses d w)
    (hLast : q.1 ∈ ancestryAddresses c p ++ ancestryAddresses d w)
    (hOther : G.before.state.data.rank G.y = 0 ∨
      ∃ a ∈ ancestryAddresses c p ++ ancestryAddresses d w, G.y ∈ faceVerts a.2.1) :
    ∃ (V : Finset Nat) (E : Finset Edge),
      V.card ≤ U.card+m+1 ∧ seed ⊆ E ∧ E ⊆ g.toFinset ∧
        E.card = seed.card+2*(m+1)+1 ∧ ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V := by
  classical
  choose z hz hOcc hBorn using fun i : Fin m =>
    chronological_bornOver hinit roots G.before (old i) (hEntry i) (hRead i)
  let V : Finset Nat := insert G.z (U ∪ Finset.univ.image z)
  have hU : U ⊆ V := (Finset.subset_union_left.trans (Finset.subset_insert _ _))
  have hnew : G.z ∈ V := Finset.mem_insert_self _ _
  have hmem (i : Fin m) : z i ∈ V :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  have hV : V.card ≤ U.card+m+1 := by
    exact (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_union_le U (Finset.univ.image z)).trans
        (Nat.add_le_add_left (Finset.card_image_le.trans (by simp)) _)) 1)
  have hSelect (a : Address Root g os L)
      (ha : a ∈ ancestryAddresses c p ++ ancestryAddresses d w) :
      ∃ y ∈ V, BornOver a y := by
    rcases hBoth a ha with rfl | ⟨i,rfl⟩
    · exact ⟨G.z,hnew,defective_bornOver hinit roots G⟩
    · exact ⟨z i,hmem i,hBorn i⟩
  have hFaces (a : Address Root g os L)
      (ha : a ∈ ancestryAddresses c p ++ ancestryAddresses d w) :
      faceVerts a.2.1 ⊆ V := by
    rcases List.mem_append.mp ha with hh | hh
    · exact path_support_closed V c p (fun e he => ⟨hU (hc e he).1,hU (hc e he).2⟩)
        (fun o ho => hSelect o (List.mem_append_left _ ho)) a hh
    · exact path_support_closed V d w (fun e he => ⟨hU (hd e he).1,hU (hd e he).2⟩)
        (fun o ho => hSelect o (List.mem_append_right _ ho)) a hh
  have hy : G.y ∈ V := by
    rcases hOther with hh | ⟨a,ha,hVal⟩
    · exact hU (hOrigin.2 _ G.yOld hh)
    · exact hFaces a ha hVal
  have hPair : G.a ∈ V ∧ G.b ∈ V := by
    have hh := hFaces q.1 hLast
    change faceVerts ((spec hinit roots).kind q) ⊆ V at hh
    rw [G.vertices] at hh
    exact ⟨hh (by simp),hh (by simp)⟩
  obtain ⟨labels,par,_,_,hPhysical,hSub,hCard⟩ :=
    selected_defect_scaffold (spec hinit roots) G m old hInj hEntry hRead
  rw [hOrigin.1] at hSub hCard
  let E := seed ∪ birthResources labels par ∪ {edge G.z G.a,edge G.z G.b,edge G.z G.y}
  have hand (x y : Nat) (hx : x ∈ V) (hy : y ∈ V) :
      (edge x y).1 ∈ V ∧ (edge x y).2 ∈ V := by
    rcases le_total x y with hl | hr
    · simpa only [edge_of_le hl] using ⟨hx,hy⟩
    · rw [edge_comm x y,edge_of_le hr]
      exact ⟨hy,hx⟩
  refine ⟨V,E,hV,Finset.subset_union_left.trans Finset.subset_union_left,hSub,hCard,?_⟩
  intro e he
  rcases Finset.mem_union.mp he with he | he
  · rcases Finset.mem_union.mp he with he | he
    · exact ⟨hU (hSeed _ he).1,hU (hSeed _ he).2⟩
    · obtain ⟨⟨i,b⟩,_,rfl⟩ := Finset.mem_image.mp he
      have hv := hFaces (old i).1 (hOld i)
      change faceVerts ((spec hinit roots).kind (old i)) ⊆ V at hv
      rw [hPhysical i] at hv
      apply hand _ _ (hv (by simp))
      cases b <;> exact hv (by simp)
  · simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact hand _ _ hnew hPair.1
    · exact hand _ _ hnew hPair.2
    · exact hand _ _ hnew hy

theorem selected_ancestors_before_last
    (c : Call Root g os L) (p : List (OfferType os))
    (pre post : List (Event (Address Root g os L))) (q : Address Root g os L)
    (hN : (pre ++ .enter q :: post).Nodup)
    (hSub : ancestryEntries c p <+ pre ++ .enter q :: post)
    (hLast : (ancestryAddresses c p).getLast? = some q) :
    ∀ a ∈ ancestryAddresses c p, a ≠ q → .enter a ∈ pre := by
  obtain ⟨us,hUs⟩ := List.getLast?_eq_some_iff.mp hLast
  rw [DefectPaths.ancestry_append_entry,hUs,List.map_append,List.map_singleton] at hSub
  intro a ha hn
  have hA : a ∈ us := (List.mem_append.mp (hUs ▸ ha)).resolve_right
    (fun h => hn (List.mem_singleton.mp h))
  exact before_barrier
    (fun hh => (List.nodup_append.mp hN).2.2 _ hh _ List.mem_cons_self rfl)
    (List.nodup_cons.mp (List.nodup_append.mp hN).2.1).1 hSub
    (List.mem_map.mpr ⟨a,hA,rfl⟩)

/-- Turn the union of two genuine chains, excluding their jointly
charged final defective birth, into an exact finite roster. -/
theorem retained_roster
    (c d : Call Root g os L) (p w : List (OfferType os))
    (pre : List (Event (Op Root g os L))) (q : Op Root g os L)
    (hPre : ∀ a ∈ ancestryAddresses c p ++ ancestryAddresses d w, a ≠ q.1 →
      .enter a ∈ pre.map erase)
    (hq : q.1 ∈ ancestryAddresses c p ++ ancestryAddresses d w) :
    ∃ (m : ℕ) (old : Fin m → Op Root g os L),
      Function.Injective old ∧ (∀ i, .enter (old i) ∈ pre) ∧
      (∀ a ∈ ancestryAddresses c p ++ ancestryAddresses d w,
        a = q.1 ∨ ∃ i, a = (old i).1) ∧
      (∀ i, (old i).1 ∈ ancestryAddresses c p ++ ancestryAddresses d w) ∧
      m+1 = (ancestryAddresses c p ++ ancestryAddresses d w).toFinset.card := by
  classical
  let S := ((ancestryAddresses c p ++ ancestryAddresses d w).toFinset.erase q.1)
  have hS (a : {a // a ∈ S}) : ∃ o : Op Root g os L, .enter o ∈ pre ∧ o.1 = a.1 := by
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp a.2
    obtain ⟨b,hb,hEq⟩ := List.mem_map.mp (hPre a.1 (List.mem_toFinset.mp hmem) hne)
    cases b with
    | read z => simp [erase] at hEq
    | enter z => exact ⟨z,hb,Event.enter.inj hEq⟩
  choose typed hp he using hS
  have hI : Function.Injective typed := by
    intro a b hEq
    apply Subtype.ext
    rw [← he a,← he b,hEq]
  let m := Fintype.card {a // a ∈ S}
  let e := (Fintype.equivFin {a // a ∈ S}).symm
  refine ⟨m,typed ∘ e,hI.comp e.injective,fun i => hp (e i),?_,?_,?_⟩
  · intro a ha
    by_cases hh : a = q.1
    · exact Or.inl hh
    · have hm : a ∈ S := Finset.mem_erase.mpr ⟨hh,List.mem_toFinset.mpr ha⟩
      obtain ⟨j,hj⟩ := e.surjective ⟨a,hm⟩
      exact Or.inr ⟨j,(congrArg Subtype.val hj).symm.trans (he (e j)).symm⟩
  · intro i
    change (typed (e i)).1 ∈ _
    rw [he]
    exact List.mem_toFinset.mp (Finset.mem_erase.mp (e i).2).2
  · change Fintype.card {a // a ∈ S} + 1 = _
    rw [Fintype.card_coe]
    exact Finset.card_erase_add_one (List.mem_toFinset.mpr hq)

/-- The finite scaffold at the genuine short defect: the amount of
positive host evidence is exact and its label budget charges only the
union of the selected private clocks (shared prefix counted once). -/
theorem closed_actual_scaffold
    (hinit : ∀ T ∈ os, Eligible g T) (roots : Call Root g os L → Prop)
    (tr : List (Event (Address Root g os L))) (hN : tr.Nodup)
    (pre post : List (Event (Op Root g os L))) {q : Op Root g os L}
    (hSplit : tr = pre.map erase ++ .enter q.1 :: post.map erase)
    (G : ExtraAt (spec hinit roots) pre.reverse q)
    (seed : Finset Edge) (U : Finset Nat) (hOrigin : Origin seed U G.before.state)
    (hSeed : ∀ e ∈ seed, e.1 ∈ U ∧ e.2 ∈ U)
    (c d : Call Root g os L) (p w : List (OfferType os))
    (hc : focusInside c U) (hd : focusInside d U)
    (hPre : ∀ a ∈ ancestryAddresses c p ++ ancestryAddresses d w, a ≠ q.1 →
      .enter a ∈ pre.map erase)
    (hLast : q.1 ∈ ancestryAddresses c p ++ ancestryAddresses d w)
    (hReadOrder : ∀ a ∈ ancestryAddresses c p ++ ancestryAddresses d w, 
      [.read a,.enter a] <+ tr)
    (hOther : G.before.state.data.rank G.y = 0 ∨
      ∃ a ∈ ancestryAddresses c p ++ ancestryAddresses d w, G.y ∈ faceVerts a.2.1) :
    let j := (ancestryAddresses c p ++ ancestryAddresses d w).toFinset.card
    ∃ (V : Finset Nat) (E : Finset Edge),
      V.card ≤ U.card+j ∧ seed ⊆ E ∧ E ⊆ g.toFinset ∧
        E.card = seed.card+2*j+1 ∧ ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V := by
  classical
  obtain ⟨m,old,hI,hE,hAll,hOld,hExact⟩ := retained_roster c d p w pre q hPre hLast
  have hPrior (i : Fin m) : old i ∈ words pre.reverse := by
    have pref : pre.map erase <+: tr := ⟨.enter q.1 :: post.map erase,hSplit.symm⟩
    have he : .enter (old i).1 ∈ pre.map erase := List.mem_map.mpr ⟨.enter (old i),hE i,rfl⟩
    obtain ⟨b,hb,hEq⟩ := List.mem_map.mp
      (earlier_read_survives_prefix hN pref he (hReadOrder _ (hOld i)))
    have heq : b = .read (old i) := erase_injective hEq
    exact words_of_read (List.mem_reverse.mpr (heq ▸ hb))
  obtain ⟨V,E,hV,hinc,hSub,hCard,hEnds⟩ := scaffold_in_selected_labels hinit roots G seed U
    hOrigin hSeed c d p w hc hd m old hI (fun i => List.mem_reverse.mpr (hE i))
    hPrior hAll hOld hLast hOther
  rw [Nat.add_assoc,hExact] at hV
  rw [hExact] at hCard
  exact ⟨V,E,hV,hinc,hSub,hCard,hEnds⟩

end
end JSP960.BookSingleSurvival.ScaffoldClosure

