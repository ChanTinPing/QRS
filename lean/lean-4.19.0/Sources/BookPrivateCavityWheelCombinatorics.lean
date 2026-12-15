import BookPrivateCavityWheelHazard
import Mathlib.Algebra.Group.Fin.Basic

namespace JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.BookJointSurvival JSP960.RemovalProcess
open scoped BigOperators

def rimNext {r : ℕ} (i : Fin (r+3)) : Fin (r+3) :=
  if h : i.1+1 < r+3 then ⟨i.1+1,h⟩ else ⟨0,by omega⟩

theorem rimNext_ne {r : ℕ} (i : Fin (r+3)) : rimNext i ≠ i := by
  intro h
  have he := congrArg Fin.val h
  unfold rimNext at he
  split at he
  all_goals simp at he
  omega

theorem rimNext_twice_ne {r : ℕ} (i : Fin (r+3)) : rimNext (rimNext i) ≠ i := by
  intro h
  have he := congrArg Fin.val h
  have hi := i.2
  by_cases hi1 : i.1+1 < r+3
  · have hn : rimNext i = ⟨i.1+1,hi1⟩ := dif_pos hi1
    rw [hn] at he
    unfold rimNext at he
    split at he
    · change i.1+1+1 = i.1 at he
      omega
    · change 0 = i.1 at he
      rename_i hs
      change ¬ i.1+1+1 < r+3 at hs
      omega
  · have hn : rimNext i = ⟨0,by omega⟩ := dif_neg hi1
    rw [hn] at he
    change 1 = i.1 at he
    omega

variable {N r : ℕ}

structure WheelEmbedding (N r u : ℕ) where
  rim : Fin (r+3) ↪ Fin N
  noHub : ∀ i, (rim i).1 ≠ u

def spokeOf {u : ℕ} (p : WheelEmbedding N r u) (i : Fin (r+3)) : Edge := edge u (p.rim i).1

def rimEdgeOf {u : ℕ} (p : WheelEmbedding N r u) (i : Fin (r+3)) : Edge :=
  edge (p.rim i).1 (p.rim (rimNext i)).1

theorem spokeOf_injective {u : ℕ} (p : WheelEmbedding N r u) :
    Function.Injective (spokeOf p) := by
  intro i j h
  have hp := edge_eq_iff.mp h
  rcases hp with h | h
  · exact p.rim.injective (Fin.ext h.2)
  · exact (p.noHub i h.2).elim

theorem rimEdgeOf_injective {u : ℕ} (p : WheelEmbedding N r u) :
    Function.Injective (rimEdgeOf p) := by
  intro i j h
  have hp := edge_eq_iff.mp h
  rcases hp with h | h
  · exact p.rim.injective (Fin.ext h.1)
  · have h1 : i = rimNext j := p.rim.injective (Fin.ext h.1)
    have h2 : rimNext i = j := p.rim.injective (Fin.ext h.2)
    rw [← h2] at h1
    exact (rimNext_twice_ne i h1.symm).elim

theorem spoke_rim_ne {u : ℕ} (p : WheelEmbedding N r u) (i j : Fin (r+3)) :
    spokeOf p i ≠ rimEdgeOf p j := by
  intro h
  rcases edge_eq_iff.mp h with h | h
  · exact p.noHub j h.1.symm
  · exact p.noHub (rimNext j) h.1.symm

noncomputable def wheelSpokes {u : ℕ} (p : WheelEmbedding N r u) : Finset Edge :=
  Finset.univ.map ⟨spokeOf p,spokeOf_injective p⟩

noncomputable def wheelRim {u : ℕ} (p : WheelEmbedding N r u) : Finset Edge :=
  Finset.univ.map ⟨rimEdgeOf p,rimEdgeOf_injective p⟩

noncomputable def wheelRequired {u : ℕ} (p : WheelEmbedding N r u) : Finset Edge :=
  wheelSpokes p ∪ wheelRim p

theorem wheelRequired_card {u : ℕ} (p : WheelEmbedding N r u) :
    (wheelRequired p).card = 2*(r+3) := by
  have hd : Disjoint (wheelSpokes p) (wheelRim p) := by
    apply Finset.disjoint_left.mpr
    intro e he he'
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
    obtain ⟨j,_,hEq⟩ := Finset.mem_map.mp he'
    exact spoke_rim_ne p i j hEq.symm
  rw [wheelRequired,Finset.card_union_of_disjoint hd,wheelSpokes,wheelRim,
    Finset.card_map,Finset.card_map,Finset.card_univ,Fintype.card_fin]
  omega


section Anchored
variable {V : Type*} [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]

abbrev AnchoredPath (n : ℕ) (v : V) := {f : Fin (n+1) → V //
  f 0 = v ∧ ∀ i : Fin n, adj (f i.castSucc) (f i.succ)}

theorem anchoredPath_card {Δ : ℕ}
    (hDegree : ∀ v, Fintype.card {w // adj v w} ≤ Δ) (n : ℕ) :
    ∀ v, Fintype.card (AnchoredPath adj n v) ≤ Δ^n := by
  classical
  induction n with
  | zero =>
    intro v
    rw [pow_zero]
    apply Fintype.card_le_one_iff.mpr
    intro f g
    apply Subtype.ext
    ext i
    have h : i = 0 := Fin.ext (by have hi := i.2; change i.1 = 0; omega)
    rw [h,f.2.1,g.2.1]
  | succ n ih =>
    intro v
    let pathTail : AnchoredPath adj (n+1) v →
        Σ w : {w // adj v w}, AnchoredPath adj n w.1 := fun f => by
      let w : {w // adj v w} := ⟨f.1 (Fin.succ 0), by
        have h := f.2.2 (0 : Fin (n+1))
        simpa [f.2.1] using h⟩
      exact ⟨w,⟨fun i => f.1 i.succ, rfl, fun i => f.2.2 i.succ⟩⟩
    have hInj : Function.Injective pathTail := by
      intro f g h
      apply Subtype.ext
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact f.2.1.trans g.2.1.symm
      · have h' := congrArg (fun p : Σ w : {w // adj v w}, AnchoredPath adj n w.1 => p.2.1 j) h
        exact h'
    calc
      _ ≤ Fintype.card (Σ w : {w // adj v w}, AnchoredPath adj n w.1) :=
        Fintype.card_le_of_injective pathTail hInj
      _ ≤ Fintype.card {w // adj v w} * Δ^n := by
        rw [Fintype.card_sigma]
        calc
          _ ≤ ∑ _w : {w // adj v w}, Δ^n := Finset.sum_le_sum (fun w _ => ih w.1)
          _ = _ := by simp [nsmul_eq_mul]
      _ ≤ Δ^(n+1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ (hDegree v)

end Anchored


theorem rimNext_eq_add_one {r : ℕ} (i : Fin (r+3)) : rimNext i = i+1 := by
  apply Fin.ext
  rw [Fin.val_add]
  have h : (1 : Fin (r+3)).val = 1 := rfl
  rw [h]
  unfold rimNext
  split
  · rename_i hi
    exact (Nat.mod_eq_of_lt hi).symm
  · rename_i hi
    have hh : i.1 + 1 = r+3 := by have := i.2; omega
    rw [hh,Nat.mod_self]

theorem castSucc_add_one_rim {r : ℕ} (i : Fin (r+2)) :
    (i.castSucc : Fin (r+3)) + 1 = i.succ := by
  apply Fin.ext
  rw [Fin.val_add]
  have h : (1 : Fin (r+3)).val = 1 := rfl
  rw [h]
  exact Nat.mod_eq_of_lt i.succ.2

theorem wheel_rim_valid {u : ℕ} (g : Graph) (p : WheelEmbedding N r u)
    (hp : wheelRequired p ⊆ g.toFinset) (i : Fin (r+3)) :
    edge u (p.rim i).1 ∈ g.toFinset ∧
    edge u (p.rim (rimNext i)).1 ∈ g.toFinset ∧
    edge (p.rim i).1 (p.rim (rimNext i)).1 ∈ g.toFinset := by
  have s (j : Fin (r+3)) : spokeOf p j ∈ wheelSpokes p :=
    Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have h : rimEdgeOf p i ∈ wheelRim p :=
    Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  exact ⟨hp (Finset.mem_union_left _ (s i)),hp (Finset.mem_union_left _ (s (rimNext i))),
    hp (Finset.mem_union_right _ h)⟩

def wheelLink (g : Graph) (u : ℕ) (x y : Fin N) : Prop :=
  edge u x.1 ∈ g.toFinset ∧ edge u y.1 ∈ g.toFinset ∧ edge x.1 y.1 ∈ g.toFinset

instance (g : Graph) (u : ℕ) : DecidableRel (@wheelLink N g u) :=
  fun x y => inferInstanceAs (Decidable (edge u x.1 ∈ g.toFinset ∧ edge u y.1 ∈ g.toFinset ∧ edge x.1 y.1 ∈ g.toFinset))

theorem wheel_anchored_card_bound {u : ℕ} (g : Graph)
    (s : Finset (WheelEmbedding N r u)) (k : Fin (r+3)) (v : Fin N) {Δ : ℕ}
    (hDegree : ∀ x : Fin N, Fintype.card {y // wheelLink g u x y} ≤ Δ)
    (hs : ∀ p ∈ s, wheelRequired p ⊆ g.toFinset ∧ p.rim k = v) :
    s.card ≤ Δ^(r+2) := by
  let fn (p : s) : AnchoredPath (wheelLink g u) (r+2) v :=
    ⟨fun j => p.1.rim (j+k), by simpa using (hs p.1 p.2).2,
      fun i => by
        have h := wheel_rim_valid g p.1 (hs p.1 p.2).1 (i.castSucc + k)
        have hNext : rimNext (i.castSucc+k) = i.succ + k := by
          rw [rimNext_eq_add_one,add_right_comm,castSucc_add_one_rim]
        simpa only [hNext,wheelLink] using h⟩
  have hInj : Function.Injective fn := by
    intro p q hpq
    apply Subtype.ext
    have hh (i : Fin (r+3)) : p.1.rim i = q.1.rim i := by
      have h := congrArg (fun f : AnchoredPath (wheelLink g u) (r+2) v => f.1 (i-k)) hpq
      change p.1.rim (i-k+k) = q.1.rim (i-k+k) at h
      simpa only [sub_add_cancel] using h
    cases p with
    | mk p hp =>
      cases q with
      | mk q hq =>
        have hh' : p.rim = q.rim := DFunLike.ext _ _ hh
        cases p
        cases q
        cases hh'
        rfl
  have h := Fintype.card_le_of_injective fn hInj
  rw [Fintype.card_coe] at h
  exact h.trans (anchoredPath_card (wheelLink g u) hDegree (r+2) v)


theorem wheel_edge_chooses_rim {u : ℕ} (p : WheelEmbedding N r u) (e : Edge)
    (he : e ∈ wheelRequired p) :
    ∃ k : Fin (r+3), (p.rim k).1 = if e.1 = u then e.2 else e.1 := by
  rcases Finset.mem_union.mp he with hs | hr
  · obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hs
    refine ⟨k,?_⟩
    change (p.rim k).1 = if (edge u (p.rim k).1).1 = u
      then (edge u (p.rim k).1).2 else (edge u (p.rim k).1).1
    rcases le_total u (p.rim k).1 with h | h
    · simp [edge,min_eq_left h,max_eq_right h]
    · simp [edge,min_eq_right h,max_eq_left h,p.noHub k]
  · obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hr
    change ∃ i : Fin (r+3), (p.rim i).1 =
      if (edge (p.rim k).1 (p.rim (rimNext k)).1).1 = u
        then (edge (p.rim k).1 (p.rim (rimNext k)).1).2
        else (edge (p.rim k).1 (p.rim (rimNext k)).1).1
    rcases le_total (p.rim k).1 (p.rim (rimNext k)).1 with h | h
    · exact ⟨k, by simp [edge,min_eq_left h,p.noHub k]⟩
    · exact ⟨rimNext k, by simp [edge,min_eq_right h,p.noHub (rimNext k)]⟩

theorem wheel_single_edge_load {u : ℕ} (g : Graph)
    (all : Finset (WheelEmbedding N r u)) (e : Edge) {Δ : ℕ}
    (hDegree : ∀ x : Fin N, Fintype.card {y // wheelLink g u x y} ≤ Δ) :
    let S := (motifLive all wheelRequired g).filter (fun p => e ∈ wheelRequired p)
    S.card ≤ (r+3) * Δ^(r+2) := by
  classical
  let S := (motifLive all wheelRequired g).filter (fun p => e ∈ wheelRequired p)
  change S.card ≤ _
  by_cases hNE : S.Nonempty
  · let w := if e.1 = u then e.2 else e.1
    have hw : w < N := by
      obtain ⟨p,hp⟩ := hNE
      obtain ⟨i,hi⟩ := wheel_edge_chooses_rim p e (Finset.mem_filter.mp hp).2
      change (p.rim i).1 = w at hi
      rw [← hi]
      exact (p.rim i).2
    let v : Fin N := ⟨w,hw⟩
    let A (i : Fin (r+3)) := S.filter (fun p => p.rim i = v)
    have hcover : S ⊆ Finset.univ.biUnion A := by
      intro p hp
      obtain ⟨i,hi⟩ := wheel_edge_chooses_rim p e (Finset.mem_filter.mp hp).2
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨hp,Fin.ext hi⟩⟩
    calc
      _ ≤ (Finset.univ.biUnion A).card := Finset.card_le_card hcover
      _ ≤ ∑ i, (A i).card := card_biUnion_upper _ _
      _ ≤ ∑ _i : Fin (r+3), Δ^(r+2) := by
        apply Finset.sum_le_sum
        intro k _
        apply wheel_anchored_card_bound g (A k) k v hDegree
        intro p hp
        obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
        exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2,he⟩
      _ = _ := by simp [nsmul_eq_mul]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hNE,Finset.card_empty]
    exact Nat.zero_le _

theorem wheel_step_max_loss {u : ℕ} (g : Graph)
    (all : Finset (WheelEmbedding N r u)) (offer : Offer) {Δ : ℕ}
    (hDegree : ∀ x : Fin N, Fintype.card {y // wheelLink g u x y} ≤ Δ) :
    motifLoss all wheelRequired g offer ≤ 3*(r+3)*Δ^(r+2) := by
  classical
  let A (e : Edge) := (motifLive all wheelRequired g).filter (fun p => e ∈ wheelRequired p)
  have hh : motifLoss all wheelRequired g offer = ((faceEdges offer).biUnion A).card := by
    unfold motifLoss
    congr 1
    ext p
    simp only [A,Finset.mem_filter,Finset.mem_biUnion,mem_faceEdges]
    tauto
  rw [hh]
  calc
    _ ≤ ∑ e ∈ faceEdges offer, (A e).card := card_biUnion_upper _ _
    _ ≤ ∑ _e ∈ faceEdges offer, ((r+3)*Δ^(r+2)) :=
      Finset.sum_le_sum (fun e _ => wheel_single_edge_load g all e hDegree)
    _ = _ := by simp [faceEdges_card, nsmul_eq_mul, Nat.mul_assoc]


theorem physical_offer_on_three (u x y : ℕ) (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y) :
    ∃ a : Offer, faceVerts a = {u,x,y} ∧ faceEdges a = {edge u x,edge u y,edge x y} := by
  rcases lt_or_gt_of_ne hux with hux | hxu
  · rcases lt_or_gt_of_ne hxy with hxy | hyx
    · have huy := hux.trans hxy
      exact ⟨⟨u,x,y,hux,hxy⟩,rfl,by
        ext z
        simp [faceEdges,Offer.edges, edge_of_le hux.le,edge_of_le huy.le,edge_of_le hxy.le]
        tauto⟩
    · rcases lt_or_gt_of_ne huy with huy | hyu
      · exact ⟨⟨u,y,x,huy,hyx⟩,by ext z; simp [faceVerts]; tauto,by
          rw [edge_comm x y]
          ext z
          simp [faceEdges,Offer.edges,edge_of_le hux.le,edge_of_le huy.le,edge_of_le hyx.le,
            Finset.insert_comm,Finset.pair_comm]
          tauto⟩
      · exact ⟨⟨y,u,x,hyu,hux⟩,by ext z; simp [faceVerts]; tauto,by
          rw [edge_comm u y,edge_comm x y]
          ext z
          simp [faceEdges,Offer.edges,edge_of_le hux.le,edge_of_le hyu.le,edge_of_le hyx.le,
            Finset.insert_comm,Finset.pair_comm]
          tauto⟩
  · rcases lt_or_gt_of_ne huy with huy | hyu
    · have hxy := hxu.trans huy
      exact ⟨⟨x,u,y,hxu,huy⟩,by ext z; simp [faceVerts]; tauto,by
        rw [edge_comm u x]
        ext z
        simp [faceEdges,Offer.edges,edge_of_le hxu.le,edge_of_le huy.le,edge_of_le hxy.le]
        ⟩
    · rcases lt_or_gt_of_ne hxy with hxy | hyx
      · exact ⟨⟨x,y,u,hxy,hyu⟩,by ext z; simp [faceVerts]; tauto,by
          rw [edge_comm u x,edge_comm u y]
          ext z
          simp [faceEdges,Offer.edges,edge_of_le hxu.le,edge_of_le hyu.le,edge_of_le hxy.le,
            Finset.insert_comm,Finset.pair_comm]
          tauto⟩
      · exact ⟨⟨y,x,u,hyx,hxu⟩,by ext z; simp [faceVerts]; tauto,by
          rw [edge_comm u x,edge_comm u y,edge_comm x y]
          ext z
          simp [faceEdges,Offer.edges,edge_of_le hxu.le,edge_of_le hyu.le,edge_of_le hyx.le,
            Finset.insert_comm,Finset.pair_comm]
          tauto⟩

theorem wheelLinkDegree_le_edgeHits {u : ℕ} (g : Graph)
    (os : Finset Offer) (hpool : ∀ t, Eligible g t → t ∈ os)
    (hno : ∀ e ∈ g.toFinset, e.1 ≠ e.2) (x : Fin N) :
    Fintype.card {y // wheelLink g u x y} ≤ (edgeHitChoices os (edge u x.1)).card := by
  classical
  let Y := {y // wheelLink g u x y}
  have hOff (w : Y) : ∃ t : Offer, faceVerts t = {u,x.1,w.1.1} ∧
      faceEdges t = {edge u x.1,edge u w.1.1,edge x.1 w.1.1} := by
    obtain ⟨ha,hb,hc⟩ := w.2
    apply physical_offer_on_three
    · intro h; exact hno _ ha (by simp [h,edge])
    · intro h; exact hno _ hb (by simp [h,edge])
    · intro h; exact hno _ hc (by simp [h,edge])
  let fn (w : Y) : edgeHitChoices os (edge u x.1) := by
    let t := Classical.choose (hOff w)
    have ht := (Classical.choose_spec (hOff w)).2
    refine ⟨t,Finset.mem_filter.mpr ⟨hpool t (eligible_iff_edges.mpr ?_),?_⟩⟩
    · intro e he
      have hm : e ∈ faceEdges t := mem_faceEdges.mpr he
      rw [ht] at hm
      change e ∈ ({edge u x.1,edge u w.1.1,edge x.1 w.1.1} : Finset Edge) at hm
      rcases Finset.mem_insert.mp hm with rfl | h
      · exact List.mem_toFinset.mp w.2.1
      rcases Finset.mem_insert.mp h with rfl | h
      · exact List.mem_toFinset.mp w.2.2.1
      · exact List.mem_toFinset.mp ((Finset.mem_singleton.mp h).symm ▸ w.2.2.2)
    · apply mem_faceEdges.mp
      rw [ht]; simp
  have hInj : Function.Injective fn := by
    intro v w hvw
    have hh := congrArg (fun z : edgeHitChoices os (edge u x.1) => faceVerts z.1) hvw
    change faceVerts (Classical.choose (hOff v)) = faceVerts (Classical.choose (hOff w)) at hh
    rw [(Classical.choose_spec (hOff v)).1, (Classical.choose_spec (hOff w)).1] at hh
    have hv : v.1.1 ∈ ({u,x.1,w.1.1} : Finset ℕ) := hh ▸ (by simp)
    rcases Finset.mem_insert.mp hv with hu | hv
    · exact (hno _ v.2.2.1 (by simp [hu,edge])).elim
    rcases Finset.mem_insert.mp hv with hx | hw
    · exact (hno _ v.2.2.2 (by simp [hx,edge])).elim
    · exact Subtype.ext (Fin.ext (Finset.mem_singleton.mp hw))
  have hh := Fintype.card_le_of_injective fn hInj
  simpa only [Fintype.card_coe] using hh


noncomputable instance {N r u : ℕ} : Fintype (WheelEmbedding N r u) :=
  Fintype.ofInjective (fun p => (p.rim : Fin (r+3) → Fin N)) (by
    intro p q h
    have hh : p.rim = q.rim := DFunLike.ext' h
    cases p
    cases q
    cases hh
    rfl)

theorem wheel_degree_from_actual_codegree {u : ℕ} (g : Graph)
    (os : Finset Offer) (hpool : ∀ t, Eligible g t → t ∈ os)
    (hno : ∀ e ∈ g.toFinset, e.1 ≠ e.2) {Δ : ℕ}
    (hHi : ∀ e ∈ g.toFinset, (edgeHitChoices os e).card ≤ Δ)
    (x : Fin N) : Fintype.card {y // wheelLink g u x y} ≤ Δ := by
  by_cases h : edge u x.1 ∈ g.toFinset
  · exact (wheelLinkDegree_le_edgeHits g os hpool hno x).trans (hHi _ h)
  · letI : IsEmpty {y // wheelLink g u x y} := ⟨fun y => h y.2.1⟩
    simp

theorem wheel_actual_step_max_loss {u : ℕ} (g : Graph)
    (os : Finset Offer) (hpool : ∀ t, Eligible g t → t ∈ os)
    (hno : ∀ e ∈ g.toFinset, e.1 ≠ e.2) {Δ : ℕ}
    (hHi : ∀ e ∈ g.toFinset, (edgeHitChoices os e).card ≤ Δ)
    (all : Finset (WheelEmbedding N r u)) (offer : Offer) :
    motifLoss all wheelRequired g offer ≤ 3*(r+3)*Δ^(r+2) :=
  wheel_step_max_loss g all offer (wheel_degree_from_actual_codegree g os hpool hno hHi)

end JSP960.BookPrivateCavity

