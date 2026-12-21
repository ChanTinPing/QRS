module

public import BookJointSurvivalCertificateProduct
@[expose] public section

/-! Each retained nonroot arc has a unique finite chain component.
Sorting by its deterministic physical birth rank gives the actual
strict time order; no clock-dependent sorting of labels is required. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped List

theorem ResourceForest.root_ancestry_exists {A : Type*} (T : ResourceForest A)
    (x : A) (hx : x ∈ T.nodes) :
    ∃ r ∈ roots T.nodes T.parent, Relation.ReflTransGen T.step r x := by
  classical
  induction x using (measure T.depth).wf.induction with
  | h x ih =>
    cases hParent : T.parent x with
    | none =>
      refine ⟨x,?_,Relation.ReflTransGen.refl⟩
      simp [roots,hx,hParent]
    | some p =>
      have hp := T.closed x hx p hParent
      obtain ⟨r,hr,hPath⟩ := ih p (T.depth_strict x hx p hParent) hp
      exact ⟨r,hr,hPath.tail ⟨hp,hx,hParent⟩⟩

theorem ResourceForest.step_route_reverse {A : Type*} (T : ResourceForest A) {a b : A}
    (h : Relation.ReflTransGen T.step a b) :
    Relation.ReflTransGen (T.upOutside ∅) b a := by
  induction h with
  | refl => exact .refl
  | tail y he ih =>
    exact ih.head ⟨he.2.1,he.1,Finset.notMem_empty _,Finset.notMem_empty _,he.2.2⟩

theorem ResourceForest.is_outsideRoot_of_root {A : Type*} (T : ResourceForest A) {r : A}
    (hr : r ∈ roots T.nodes T.parent) : T.outsideRoot ∅ r := by
  classical
  have h : r ∈ T.nodes ∧ T.parent r = none := by
    simp only [roots,Finset.mem_filter] at hr
    exact hr
  refine ⟨h.1,Finset.notMem_empty _,?_⟩
  intro y hy
  exact (by simp : (none : Option A) ≠ some y) (h.2.symm.trans hy.2.2.2.2)

theorem ResourceForest.root_ancestry_unique {A : Type*} (T : ResourceForest A)
    {r q x : A} (hr : r ∈ roots T.nodes T.parent) (hq : q ∈ roots T.nodes T.parent)
    (hR : Relation.ReflTransGen T.step r x) (hQ : Relation.ReflTransGen T.step q x) :
    r = q :=
  T.outside_root_unique_path ∅ (T.is_outsideRoot_of_root hr) (T.is_outsideRoot_of_root hq)
    (T.step_route_reverse hR) (T.step_route_reverse hQ)

theorem ResourceForest.depth_nondecreasing {A : Type*} (T : ResourceForest A) {x y : A}
    (h : Relation.ReflTransGen T.step x y) : T.depth x ≤ T.depth y := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans (T.depth_strict _ h.2.1 _ h.2.2).le

theorem ResourceForest.depth_strict_on_path {A : Type*} (T : ResourceForest A) {x y : A}
    (h : Relation.ReflTransGen T.step x y) (hne : x ≠ y) : T.depth x < T.depth y := by
  rcases h.cases_head with he | ⟨z,hz,hy⟩
  · exact (hne he).elim
  · exact (T.depth_strict _ hz.2.1 _ hz.2.2).trans_le (T.depth_nondecreasing hy)

theorem ResourceForest.routes_comparable_if_one_child {A : Type*} (T : ResourceForest A)
    (hS : ∀ x ∈ T.nodes, (children T.nodes T.parent x).card ≤ 1)
    {r e f : A} (he : Relation.ReflTransGen T.step r e) (hf : Relation.ReflTransGen T.step r f) :
    Relation.ReflTransGen T.step e f ∨ Relation.ReflTransGen T.step f e := by
  induction he using Relation.ReflTransGen.head_induction_on generalizing f with
  | refl => exact Or.inl hf
  | @head x y hxy hye ih =>
    rcases hf.cases_head with hE | ⟨z,hxz,hzf⟩
    · subst f
      exact Or.inr (hye.head hxy)
    · have hy : y ∈ children T.nodes T.parent x := by
        classical
        simp only [children,Finset.mem_filter]
        exact ⟨hxy.2.1,hxy.2.2⟩
      have hz : z ∈ children T.nodes T.parent x := by
        classical
        simp only [children,Finset.mem_filter]
        exact ⟨hxz.2.1,hxz.2.2⟩
      have heq := (Finset.card_le_one.mp (hS x hxy.1)) y hy z hz
      subst z
      exact ih hzf

noncomputable def ResourceForest.pathComponent {A : Type*} (T : ResourceForest A)
    (keep : Finset A) (r : A) : List A := by
  classical
  exact (keep.filter fun e => Relation.ReflTransGen T.step r e).toList.mergeSort
    (fun a b => decide (T.depth a ≤ T.depth b))

theorem ResourceForest.pathComponent_mem {A : Type*} (T : ResourceForest A)
    (keep : Finset A) (r e : A) :
    e ∈ T.pathComponent keep r ↔ e ∈ keep ∧ Relation.ReflTransGen T.step r e := by
  classical
  unfold ResourceForest.pathComponent
  rw [(List.mergeSort_perm _ _).mem_iff,Finset.mem_toList,Finset.mem_filter]

theorem ResourceForest.pathComponent_pairwise {A : Type*} (T : ResourceForest A)
    (keep : Finset A) (r : A) :
    (T.pathComponent keep r).Pairwise (fun a b => T.depth a ≤ T.depth b) := by
  classical
  unfold ResourceForest.pathComponent
  have hTr : ∀ a b c : A, decide (T.depth a ≤ T.depth b) → decide (T.depth b ≤ T.depth c) →
      decide (T.depth a ≤ T.depth c) := by
    simp only [decide_eq_true_eq]
    exact fun _ _ _ => le_trans
  have hTot : ∀ a b : A, (decide (T.depth a ≤ T.depth b) || decide (T.depth b ≤ T.depth a)) = true := by
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => le_total ..
  simpa only [decide_eq_true_eq] using List.pairwise_mergeSort hTr hTot _

theorem ResourceForest.pathComponent_nodup {A : Type*} (T : ResourceForest A)
    (keep : Finset A) (r : A) : (T.pathComponent keep r).Nodup := by
  classical
  unfold ResourceForest.pathComponent
  exact (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)

theorem ResourceForest.pathComponent_clock_order {A V : Type*} [LinearOrder V] (T : ResourceForest A)
    (hS : ∀ x ∈ T.nodes, (children T.nodes T.parent x).card ≤ 1)
    (keep : Finset A) (r : A) (prio : A → V)
    (hClock : ∀ x y, T.step x y → prio y < prio x) :
    ((T.pathComponent keep r).map prio).Pairwise (· > ·) := by
  have hRel : ∀ x y, Relation.TransGen T.step x y → prio y < prio x := by
    intro x y h
    induction h with
    | single hh => exact hClock _ _ hh
    | tail _ hh ih => exact (hClock _ _ hh).trans ih
  have hPath : ∀ x y, Relation.ReflTransGen T.step x y → x ≠ y → prio y < prio x := by
    intro x y h hN
    rcases (Relation.reflTransGen_iff_eq_or_transGen.mp h) with he | hg
    · exact (hN he.symm).elim
    · exact hRel x y hg
  let ls := T.pathComponent keep r
  have hP := T.pathComponent_pairwise keep r
  have hN := T.pathComponent_nodup keep r
  rw [List.pairwise_iff_getElem] at hP
  rw [List.pairwise_map,List.pairwise_iff_getElem]
  intro i j hi hj hij
  let a := ls[i]
  let b := ls[j]
  have hA := (T.pathComponent_mem keep r a).mp (List.getElem_mem hi)
  have hB := (T.pathComponent_mem keep r b).mp (List.getElem_mem hj)
  have hLe : T.depth a ≤ T.depth b := hP i j hi hj hij
  have hNe : a ≠ b := fun hE => (Nat.ne_of_lt hij) (hN.getElem_inj_iff.mp hE)
  rcases T.routes_comparable_if_one_child hS hA.2 hB.2 with h | h
  · exact hPath a b h hNe
  · exact (not_le_of_gt (T.depth_strict_on_path h hNe.symm) hLe).elim

end JSP960.BookJointSurvival
