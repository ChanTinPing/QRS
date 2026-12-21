module

public import Response.ERLower.PairPortfolio
@[expose] public section

/-! Greedy two-list extension on a residual graph. The leaf predicate is
checked only on the retained list-intersection graph. -/
open Finset Equiv Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.ERLower

theorem listPeel {V C : Type} [DecidableEq V] [DecidableEq C] [Nonempty C]
    (A : V → V → Prop) [DecidableRel A] (hSym : ∀ ⦃x y⦄,A x y → A y x) (hLoop : ∀ x,¬ A x x)
    (L : V → Finset C) (S : Finset V) (hL : ∀ x∈S,2≤(L x).card)
    (hLeaf : ∀ T ⊆ S,T.Nonempty → ∃ x∈T,((T.erase x).filter (A x)).card≤1) :
    ∃ σ : V → C,(∀ x∈S,σ x∈L x) ∧ (∀ x∈S,∀ y∈S,A x y → σ x≠σ y) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S IH =>
    by_cases hS : S.Nonempty
    · obtain ⟨x,hx,hd⟩ := hLeaf S (subset_refl S) hS
      let T := S.erase x
      have hT : T⊆S := erase_subset _ _
      obtain ⟨σ,hσ,hProper⟩ := IH T (erase_ssubset hx) (fun y hy => hL y (hT hy))
        (fun U hU hn => hLeaf U (hU.trans hT) hn)
      let N := (T.filter (A x)).image σ
      have hN : N.card≤1 := card_image_le.trans hd
      have he : ∃ c∈L x,c∉N := by
        by_contra! h
        have hLX := hL x hx
        exact (by omega : ¬ (L x).card≤N.card) (card_le_card h)
      obtain ⟨c,hc,hcn⟩ := he
      refine ⟨Function.update σ x c,?_,?_⟩
      · intro y hy
        by_cases hyx : y=x
        · subst y; simpa using hc
        · simpa [Function.update_of_ne hyx] using hσ y (mem_erase.mpr ⟨hyx,hy⟩)
      · intro y hy z hz haz
        by_cases hyx : y=x
        · subst y
          have hzx : z≠x := fun h => hLoop x (h ▸ haz)
          have hmem : σ z∈N := mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_erase.mpr ⟨hzx,hz⟩,haz⟩,rfl⟩
          simpa [Function.update_of_ne hzx] using (show c≠σ z from fun h => hcn (h ▸ hmem))
        · by_cases hzx : z=x
          · subst z
            have hmem : σ y∈N := mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_erase.mpr ⟨hyx,hy⟩,hSym haz⟩,rfl⟩
            simpa [Function.update_of_ne hyx] using (show σ y≠c from fun h => hcn (h ▸ hmem))
          · simpa [Function.update_of_ne hyx,Function.update_of_ne hzx] using
              hProper y (mem_erase.mpr ⟨hyx,hy⟩) z (mem_erase.mpr ⟨hzx,hz⟩) haz
    · rw [not_nonempty_iff_eq_empty.mp hS]
      exact ⟨fun _ => Classical.choice ‹Nonempty C›,by simp,by simp⟩

section Marks

variable {V : Type} [Fintype V] [DecidableEq V] {m k : ℕ}

def opposite (u : Slots m) : Slots m := (u.1,!u.2)

@[simp] theorem opposite_involutive (u : Slots m) : opposite (opposite u)=u := by
  obtain ⟨i,b⟩ := u
  cases b <;> rfl

def missingList (w : PairWord V m) (g : Slots m → Option (Fin k)) (x : V) : Finset (Fin k) :=
  univ.filter (fun c => ∀ u,w u=x → g u≠some c)

def missingExcept (w : PairWord V m) (g : Slots m → Option (Fin k)) (v : Slots m) : Finset (Fin k) :=
  univ.filter (fun c => ∀ u,w u=w v → u≠v → g u≠some c)

def ValidMessages (w : PairWord V m) (g out : Slots m → Option (Fin k)) :=
  (∀ x,(missingList w g x).Nonempty) ∧
    ∀ u a,out u=some a ↔ missingExcept w g u={a}

omit [Fintype V] in
theorem list_subset_except (w : PairWord V m) (g : Slots m → Option (Fin k)) (u : Slots m) :
    missingList w g (w u)⊆missingExcept w g u := by
  intro a ha
  exact mem_filter.mpr ⟨mem_univ _,fun v hv _ => (mem_filter.mp ha).2 v hv⟩

omit [Fintype V] in
theorem missing_eq_except {w : PairWord V m} {g : Slots m → Option (Fin k)} (u : Slots m)
    (h : g u=none) : missingExcept w g u=missingList w g (w u) := by
  apply Subset.antisymm _ (list_subset_except w g u)
  intro a ha
  refine mem_filter.mpr ⟨mem_univ _,fun v hv => ?_⟩
  by_cases he : v=u
  · subst v; simp [h]
  · exact (mem_filter.mp ha).2 v hv he

omit [Fintype V] in
theorem valid_hard_message {w : PairWord V m} {g out : Slots m → Option (Fin k)} (h : ValidMessages w g out)
    {u : Slots m} {a c : Fin k} (hu : out u=some a) (hc : c∈missingList w g (w u)) : c=a := by
  have K := list_subset_except w g u hc
  rw [(h.2 u a).mp hu,mem_singleton] at K
  exact K

omit [Fintype V] in
theorem soft_message_none {w : PairWord V m} {g out : Slots m → Option (Fin k)} (h : ValidMessages w g out)
    (u : Slots m) (hu : 2≤(missingList w g (w u)).card) : out u=none := by
  cases he : out u with
  | none => rfl
  | some a =>
    have H := card_le_card (list_subset_except w g u)
    rw [(h.2 u a).mp he,card_singleton] at H
    omega

omit [Fintype V] in
theorem incoming_hard_not_missing {w : PairWord V m} {g : Slots m → Option (Fin k)} (u : Slots m)
    {a : Fin k} (hg : g u=some a) : a∉missingList w g (w u) := by
  intro h
  exact (mem_filter.mp h).2 u rfl hg

theorem single_list {s : Finset (Fin k)} {a : Fin k} (ha : a∈s) (hs : ¬ 2≤s.card) :
    s={a} := by
  apply (eq_of_subset_of_card_le (singleton_subset_iff.mpr ha) ?_).symm
  rw [card_singleton]
  omega

def residualPorts (w : PairWord V m) (L : V → Finset (Fin k)) (e : Fin m) : Prop :=
  2≤(L (w (e,false))).card ∧ 2≤(L (w (e,true))).card ∧
    ∃ a∈L (w (e,false)),a∈L (w (e,true))

def retainedResidual (w : PairWord V m) (L : V → Finset (Fin k)) (B : Finset (Fin m)) (x y : V) : Prop :=
  x≠y ∧ ∃ e∉B,residualPorts w L e ∧
    ((w (e,false)=x ∧ w (e,true)=y) ∨ (w (e,false)=y ∧ w (e,true)=x))

theorem marked_repair {w : PairWord V m} {g out : Slots m → Option (Fin k)} [Nonempty (Fin k)]
    (h : ValidMessages w g out) (B : Finset (Fin m))
    (hMate : ∀ e∉B,g (e,false)=out (e,true) ∧ g (e,true)=out (e,false))
    (hl : ∀ e∉B,residualPorts w (missingList w g) e → w (e,false)≠w (e,true))
    (hp : ∀ T ⊆ univ.filter (fun x => 2≤(missingList w g x).card),T.Nonempty →
      ∃ x∈T,((T.erase x).filter (retainedResidual w (missingList w g) B x)).card≤1) :
    ∃ σ : V → Fin k,Delay.conflicts (read w) σ ⊆ B := by
  classical
  let L := missingList w g
  let S := univ.filter (fun x => 2≤(L x).card)
  let A := retainedResidual w L B
  have hS : ∀ x∈S,2≤(L x).card := fun x hx => (mem_filter.mp hx).2
  have hA : ∀ ⦃x y⦄,A x y → A y x := by
    rintro x y ⟨hxy,e,he,hr,hends⟩
    exact ⟨hxy.symm,e,he,hr,hends.symm⟩
  have hLL : ∀ x,¬ A x x := fun _ h => h.1 rfl
  obtain ⟨σ,hσ,hP⟩ := listPeel A hA hLL L S hS hp
  let τ : V → Fin k := fun x => if x∈S then σ x else (h.1 x).choose
  have hτ (x : V) : τ x∈L x := by
    unfold τ
    split
    · rename_i hx; exact hσ x hx
    · exact (h.1 x).choose_spec
  have hOut {u : Slots m} (hu : w u∉S) (hn : g u=none) : out u=some (τ (w u)) := by
    apply (h.2 _ _).mpr
    rw [missing_eq_except u hn]
    apply single_list (hτ _)
    exact fun hh => hu (mem_filter.mpr ⟨mem_univ _,hh⟩)
  refine ⟨τ,?_⟩
  intro e he
  change e∈univ.filter (fun j => τ (w (j,false))=τ (w (j,true))) at he
  have hc := (mem_filter.mp he).2
  by_contra hB
  let u : Slots m := (e,false)
  let v : Slots m := (e,true)
  change τ (w u)=τ (w v) at hc
  have hu : g u=out v := (hMate e hB).1
  have hv : g v=out u := (hMate e hB).2
  by_cases h1 : w u∈S
  · by_cases h2 : w v∈S
    · have hr : residualPorts w L e := ⟨hS _ h1,hS _ h2,τ (w u),hτ _,hc.symm ▸ hτ (w v)⟩
      have ha : A (w u) (w v) := ⟨hl e hB hr,e,hB,hr,Or.inl ⟨rfl,rfl⟩⟩
      exact hP _ h1 _ h2 ha (by simpa [τ,h1,h2] using hc)
    · have hn : g v=none := by rw [hv]; exact soft_message_none h u (hS _ h1)
      apply incoming_hard_not_missing u (a:=τ (w u)) _ (hτ _)
      rw [hu,hc]
      exact hOut h2 hn
  · have hn : g u=none := by
      rw [hu]
      cases hj : out v with
      | none => rfl
      | some a =>
        have hcol : τ (w v)=a := valid_hard_message h hj (hτ _)
        exact False.elim (incoming_hard_not_missing u (by rw [hu,hc,hcol];exact hj) (hτ _))
    have hg := hOut h1 hn
    exact incoming_hard_not_missing v (by rw [hv,← hc];exact hg) (hτ _)

omit [Fintype V] [DecidableEq V] in
/-- Conflicts on physical observed pairs are exactly the conflicts in the
observed prefix of any ordered/oriented representative. -/
theorem observed_conflicts_eq {h : ℕ} [Nonempty V] (w : PairWord V m) (P : ObservedPairs m h)
    (e : PairCompletions P) (σ : V → Fin k) :
    (oldPairConflicts w P σ).card =
      (Delay.conflicts (read (w ∘ e.val)) σ ∩ univ.filter (fun i => i.val<m-h)).card := by
  let C := Delay.conflicts (read (w ∘ e.val)) σ
  let T : Finset (Fin m) := univ.filter (fun i => i.val<m-h)
  let F := fun i : Fin m => ({e.val (i,false),e.val (i,true)} : Finset (Slots m))
  have hp : prefixPairs h e.val=P.val := congrArg Subtype.val e.property
  have he : oldPairConflicts w P σ=(C∩T).image F := by
    ext a
    constructor
    · intro ha
      obtain ⟨hP,c,hc⟩ := mem_filter.mp ha
      rw [← hp] at hP
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hP
      apply mem_image.mpr
      refine ⟨j,mem_inter.mpr ⟨?_,hj⟩,rfl⟩
      apply mem_filter.mpr
      exact ⟨mem_univ _,(hc _ (by simp)).trans (hc _ (by simp)).symm⟩
    · rintro ha
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
      obtain ⟨hCJ,hTJ⟩ := mem_inter.mp hj
      have hP : F j∈P.val := by rw [← hp]; exact mem_image.mpr ⟨j,hTJ,rfl⟩
      have hc := (mem_filter.mp hCJ).2
      apply mem_filter.mpr
      refine ⟨hP,σ (w (e.val (j,false))),?_⟩
      intro u hu
      rcases mem_insert.mp hu with rfl|hu
      · rfl
      · rw [mem_singleton.mp hu]
        exact hc.symm
  rw [he,card_image_of_injective _ (pairImage_injective e.val)]

/-- Near-colouring an observed graph: holes may carry distinct in/out marks.
Only actual retained matches are required to glue the replies. -/
theorem marked_old_possible {h r : ℕ} [Nontrivial V] [Nonempty (Fin k)]
    (w : PairWord V m) (P : ObservedPairs m h) (e : PairCompletions P)
    (g out : Slots m → Option (Fin k)) (hm : ValidMessages (w ∘ e.val) g out) (B : Finset (Fin m))
    (hBudget : (B ∩ univ.filter (fun i => i.val<m-h)).card≤r)
    (hMate : ∀ i∉B,g (i,false)=out (i,true) ∧ g (i,true)=out (i,false))
    (hl : ∀ i∉B,residualPorts (w ∘ e.val) (missingList (w ∘ e.val) g) i →
      w (e.val (i,false))≠w (e.val (i,true)))
    (hp : ∀ T ⊆ univ.filter (fun x => 2≤(missingList (w ∘ e.val) g x).card),T.Nonempty →
      ∃ x∈T,((T.erase x).filter (retainedResidual (w ∘ e.val) (missingList (w ∘ e.val) g) B x)).card≤1) :
    oldPairPossible k r w P=1 := by
  obtain ⟨σ,hσ⟩ := marked_repair hm B hMate hl hp
  have hc : (oldPairConflicts w P σ).card≤r := by
    rw [observed_conflicts_eq w P e σ]
    refine (card_le_card ?_).trans hBudget
    intro i hi
    exact mem_inter.mpr ⟨hσ (mem_inter.mp hi).1,(mem_inter.mp hi).2⟩
  unfold oldPairPossible
  rw [ite_eq_left ⟨σ,hc⟩]

end Marks
end Response.ERLower

#print axioms Response.ERLower.listPeel
#print axioms Response.ERLower.marked_repair
#print axioms Response.ERLower.marked_old_possible
