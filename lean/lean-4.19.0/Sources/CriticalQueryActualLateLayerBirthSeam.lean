module

public import CriticalQueryActualLateLayerCleanCut
public import CriticalQueryActualLateLayerDepth
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section

theorem literal_clean_cut_parent_provenance {W : ℕ} (cap : ℕ)
    (old new : List (IntegerAction W))
    (hGood : ordinalCountListGood cap (new++old)) (hNon : ∀ a∈new,a≠none) :
    let A := ordinalFromCounts old
    let B := ordinalFromCounts (new++old)
    A.known≤B.known ∧
      (∀ x∈B.queue,x<A.known→x∈A.queue) ∧
      (∀ x y,A.known≤x→x<B.known→B.parent x=some y→y<A.known→y∈A.queue) := by
  let A := ordinalFromCounts old
  induction new with
  | nil =>
    change A.known≤A.known ∧ (∀ x∈A.queue,x<A.known→x∈A.queue) ∧
      (∀ x y,A.known≤x→x<A.known→A.parent x=some y→y<A.known→y∈A.queue)
    exact ⟨le_rfl,fun x hx _=>hx,fun x _ h1 h2 _ _=>False.elim ((not_lt_of_ge h1) h2)⟩
  | cons c new ih =>
    have hN : c≠none := hNon _ List.mem_cons_self
    have hTail : ∀ a∈new,a≠none := fun a ha=>hNon a (List.mem_cons_of_mem _ ha)
    have hGood' : ordinalCountListGood cap (new++old) := hGood.1
    let F := ordinalFromCounts (new++old)
    obtain ⟨hKnown,hQueue,hPar⟩:=ih hGood' hTail
    change A.known≤F.known at hKnown
    cases c with
    | none => exact (hN rfl).elim
    | some k =>
      let B := ordinalStep F (some k)
      have hEq : ordinalFromCounts ((some k::new)++old)=B := rfl
      change A.known≤B.known ∧
        (∀ x∈B.queue,x<A.known→x∈A.queue) ∧
        (∀ x y,A.known≤x→x<B.known→B.parent x=some y→y<A.known→y∈A.queue)
      refine ⟨hKnown.trans (Nat.le_add_right _ _),?_,?_⟩
      · intro x hx hxA
        change x∈F.queue.tail++List.range' F.known k.val at hx
        rcases List.mem_append.mp hx with h|h
        · exact hQueue x (List.mem_of_mem_tail h) hxA
        · have hh := (List.mem_range'_1.mp h).1
          omega
      · intro x y hxA hxB hP hy
        by_cases hx : x<F.known
        · have he : B.parent x=F.parent x :=
            ordinal_parent_of_old_position_unchanged F (some k) x hx
          exact hPar x y hxA hx (he.symm ▸ hP) hy
        · have nr : F.known ≤ x ∧ x < F.known+k.val := ⟨le_of_not_gt hx,hxB⟩
          change appendOrdinalParent F.parent F.known k.val F.queue.head? x=some y at hP
          rw [appendOrdinalParent,ite_eq_left nr] at hP
          have hyF : y∈F.queue := by
            cases hq : F.queue with
            | nil => simp [hq] at hP
            | cons v vs =>
              simp only [hq,List.head?_cons,Option.some.injEq] at hP
              simp [hP] 
          
          exact hQueue y hyF hy

theorem literal_clean_cut_depth_lower_for_new {W : ℕ} (cap : ℕ)
    (old new : List (IntegerAction W)) (hGood : ordinalCountListGood cap (new++old))
    (hNon : ∀ a∈new,a≠none) :
    let g := (layerOrdinalFromCounts old).queue.generation
    let A := ordinalFromCounts old
    let B := ordinalFromCounts (new++old)
    g≤(layerOrdinalFromCounts (new++old)).queue.generation ∧
    ∀ x,A.known≤x→x<B.known → g+1≤frozenBirthOrdinalDepth (new++old) x := by
  let g := (layerOrdinalFromCounts old).queue.generation
  let A := ordinalFromCounts old
  induction new with
  | nil =>
    exact ⟨le_rfl,fun x hx hX=>False.elim ((not_lt_of_ge hx) hX)⟩
  | cons a new ih =>
    let F := ordinalFromCounts (new++old)
    let C := layerOrdinalFromCounts (new++old)
    have hN : a≠none := hNon _ List.mem_cons_self
    have hTail : ∀ a∈new,a≠none := fun a ha=>hNon a (List.mem_cons_of_mem _ ha)
    have hGood' : ordinalCountListGood cap (new++old) := hGood.1
    obtain ⟨hh,hD⟩:=ih hGood' hTail
    cases a with
    | none => exact (hN rfl).elim
    | some k =>
      let U := layerOrdinalStep C (some k)
      have hF : ordinalCountActionGood F cap (some k) := hGood.2
      obtain ⟨hK,hA,hE⟩:=layer_ordinal_matches_flat_on_good cap (new++old) hGood'
      have hn : C.queue.current≠[] := by
        intro he
        change active C.queue=F.queue at hA
        exact hF.1 ((layer_ordinal_empty_iff C).mpr ⟨he,hE he⟩ ▸ hA.symm)
      have hGen : C.queue.generation≤U.queue.generation := by
        rcases literal_layer_pop_generation_step C k hn with h|h
        · exact h.1.ge
        · exact h.1.ge.trans' (Nat.le_succ _)
      refine ⟨hh.trans hGen,?_⟩
      intro x hx hX
      by_cases hOld : x<F.known
      · simp only [List.cons_append]
        rw [frozen_birth_depth_old _ _ x (by simpa only [hK] using hOld)]
        exact hD x hx hOld
      · have hOld' : ¬x<(ordinalFromCounts (new++old)).known := hOld
        simp only [List.cons_append,frozenBirthOrdinalDepth,hK,ite_eq_right hOld']
        exact Nat.succ_le_succ hh

theorem literal_clean_cut_old_active_depth {W : ℕ} (cap : ℕ)
    (old new : List (IntegerAction W))
    (hGood : ordinalCountListGood cap (new++old)) (hOld : ordinalCountListGood cap old)
    (hNon : ∀ a∈new,a≠none) (hReady : (layerOrdinalFromCounts old).queue.next=[])
    (x : ℕ) (hx : x∈(ordinalFromCounts old).queue) :
    frozenBirthOrdinalDepth (new++old) x=(layerOrdinalFromCounts old).queue.generation := by
  have hL : active (layerOrdinalFromCounts old).queue=(ordinalFromCounts old).queue :=
    (layer_ordinal_matches_flat_on_good cap old hOld).2.1
  have hD := (frozen_birth_depth_correct cap old hOld).2
  have hx' : x∈(layerOrdinalFromCounts old).queue.current := by
    rwa [←hL,active,hReady,List.append_nil] at hx
  have hb : x<(ordinalFromCounts old).known := (ordinal_from_counts_invariant old).1 x hx
  have HE : frozenBirthOrdinalDepth (new++old) x=frozenBirthOrdinalDepth old x := by
    have hLess (new : List (IntegerAction W)) :
        (ordinalFromCounts old).known≤(ordinalFromCounts (new++old)).known := by
      induction new with
      | nil => exact le_rfl
      | cons a new ih =>
        apply ih.trans
        cases a <;> simp [ordinalFromCounts,ordinalStep]
    induction new with
    | nil => rfl
    | cons a new ih =>
      simp only [List.cons_append]
      rw [frozen_birth_depth_old (new++old) a x (by
        rw [(layer_ordinal_matches_flat_on_good cap (new++old) hGood.1).1]
        exact hb.trans_le (hLess new)),ih hGood.1 (fun a ha=>hNon a (List.mem_cons_of_mem _ ha))]
  exact HE.trans (hD.1 x hx')

#print axioms literal_clean_cut_parent_provenance
#print axioms literal_clean_cut_depth_lower_for_new
#print axioms literal_clean_cut_old_active_depth
end
end JSP960.CriticalQuery.FixedSample
