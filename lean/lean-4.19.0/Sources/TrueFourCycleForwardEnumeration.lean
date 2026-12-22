module

public import TrueFourCycleForwardPivotTransport
public import TrueFourCycleForwardActualSupport
@[expose] public section

/-! There are at most nine codegree rows per position in the sorted
two-ancestry word. The two current path ends are sufficient, including
the common stem. No factor proportional to the path length is used
to choose a previous edge. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

inductive ForwardArm where
  | left | right | both
  deriving DecidableEq, Fintype

def ForwardArm.parent : ForwardArm → Offer×Offer → Offer
  | .left,p => p.1
  | .right,p => p.2
  | .both,p => p.1

def ForwardArm.update : ForwardArm → Offer×Offer → Offer → Offer×Offer
  | .left,p,T => (T,p.2)
  | .right,p,T => (p.1,T)
  | .both,_,T => (T,T)

def forwardContactRow (offers : Finset Offer) (T : Offer) : Finset Offer :=
  (faceEdges T).biUnion (incidence offers)

theorem forwardContactRow_card (offers : Finset Offer) (D : ℕ)
    (h : ∀ e,(incidence offers e).card≤D) (T : Offer) :
    (forwardContactRow offers T).card≤3*D := by
  calc
    _ ≤ ∑ e∈faceEdges T,(incidence offers e).card := Finset.card_biUnion_le
    _ ≤ ∑ _∈faceEdges T,D := Finset.sum_le_sum (fun e _ => h e)
    _ = _ := by simp [faceEdges_card,Nat.mul_comm]

theorem mem_forwardContactRow {offers : Finset Offer} {T U : Offer} :
    U∈forwardContactRow offers T ↔ U∈offers ∧ ¬Disjoint (faceEdges T) (faceEdges U) := by
  constructor
  · intro h
    obtain ⟨e,he,hU⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hO,hF⟩ := Finset.mem_filter.mp hU
    exact ⟨hO,fun hD => Finset.disjoint_left.mp hD he hF⟩
  · rintro ⟨hU,hD⟩
    obtain ⟨e,he⟩ := Finset.not_disjoint_iff_nonempty_inter.mp hD
    obtain ⟨hT,hF⟩ := Finset.mem_inter.mp he
    exact Finset.mem_biUnion.mpr ⟨e,hT,Finset.mem_filter.mpr ⟨hU,hF⟩⟩

def forwardStepChoices (offers : Finset Offer) (heads : Offer×Offer) : Finset (ForwardArm×Offer) :=
  (Finset.univ : Finset ForwardArm).biUnion (fun b =>
    (forwardContactRow offers (b.parent heads)).map
      ⟨Prod.mk b,fun _ _ h => congrArg Prod.snd h⟩)

theorem forwardStepChoices_card (offers : Finset Offer) (D : ℕ)
    (h : ∀ e,(incidence offers e).card≤D) (heads : Offer×Offer) :
    (forwardStepChoices offers heads).card≤9*D := by
  classical
  calc
    _ ≤ ∑ b : ForwardArm,((forwardContactRow offers (b.parent heads)).map
      ⟨Prod.mk b,fun _ _ h => congrArg Prod.snd h⟩).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : ForwardArm,(3*D) := by
      apply Finset.sum_le_sum
      intro b _
      rw [Finset.card_map]
      exact forwardContactRow_card offers D h _
    _ = _ := by
      have hcard : Fintype.card ForwardArm=3 := by decide
      norm_num [hcard,←mul_assoc]

theorem mem_forwardStepChoices (offers : Finset Offer) (heads : Offer×Offer)
    (b : ForwardArm) (T : Offer) :
    (b,T)∈forwardStepChoices offers heads ↔
      T∈offers ∧ ¬Disjoint (faceEdges (b.parent heads)) (faceEdges T) := by
  constructor
  · intro h
    obtain ⟨d,_,hd⟩ := Finset.mem_biUnion.mp h
    obtain ⟨U,hU,he⟩ := Finset.mem_map.mp hd
    cases he
    exact mem_forwardContactRow.mp hU
  · intro h
    exact Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,
      Finset.mem_map.mpr ⟨T,mem_forwardContactRow.mpr h,rfl⟩⟩

def forwardWordChoices (offers : Finset Offer) : ℕ → Offer×Offer → Finset (List (ForwardArm×Offer))
  | 0,_ => {[]}
  | n+1,heads => (forwardStepChoices offers heads).biUnion (fun a =>
      (forwardWordChoices offers n (a.1.update heads a.2)).map
        ⟨List.cons a,fun _ _ h => (List.cons.inj h).2⟩)

theorem forwardWordChoices_card (offers : Finset Offer) (D : ℕ)
    (h : ∀ e,(incidence offers e).card≤D) (n : ℕ) (heads : Offer×Offer) :
    (forwardWordChoices offers n heads).card≤(9*D)^n := by
  induction n generalizing heads with
  | zero => simp [forwardWordChoices]
  | succ n ih =>
    calc
      _ ≤ ∑ a∈forwardStepChoices offers heads,
          ((forwardWordChoices offers n (a.1.update heads a.2)).map
            ⟨List.cons a,fun _ _ h => (List.cons.inj h).2⟩).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _∈forwardStepChoices offers heads, (9*D)^n := by
        apply Finset.sum_le_sum
        intro a _
        rw [Finset.card_map]
        exact ih _
      _ = (forwardStepChoices offers heads).card*(9*D)^n := by simp
      _ ≤ (9*D)^(n+1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ (forwardStepChoices_card offers D h heads)

theorem forwardWordChoices_cons (offers : Finset Offer) (n : ℕ) (heads : Offer×Offer)
    (a : ForwardArm×Offer) (ws : List (ForwardArm×Offer)) :
    a::ws∈forwardWordChoices offers (n+1) heads ↔
      a∈forwardStepChoices offers heads ∧
      ws∈forwardWordChoices offers n (a.1.update heads a.2) := by
  constructor
  · intro h
    obtain ⟨b,hb,he⟩ := Finset.mem_biUnion.mp h
    obtain ⟨vs,hvs,hEq⟩ := Finset.mem_map.mp he
    cases hEq
    exact ⟨hb,hvs⟩
  · rintro ⟨ha,hw⟩
    exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_map.mpr ⟨ws,hw,rfl⟩⟩

def forwardOrdinaryLinks : Offer → List Offer → Prop
  | _,[] => True
  | base,T::ts => ¬Disjoint (faceEdges base) (faceEdges T) ∧ forwardOrdinaryLinks T ts

def forwardLeftProjection : List (ForwardArm×Offer) → List Offer
  | [] => []
  | (.right,_)::xs => forwardLeftProjection xs
  | (_,T)::xs => T::forwardLeftProjection xs

def forwardRightProjection : List (ForwardArm×Offer) → List Offer
  | [] => []
  | (.left,_)::xs => forwardRightProjection xs
  | (_,T)::xs => T::forwardRightProjection xs

theorem forwardWordChoices_of_projection_chains
    (offers : Finset Offer) (word : List (ForwardArm×Offer)) (heads : Offer×Offer)
    (hHost : ∀ a∈word,a.2∈offers)
    (hL : forwardOrdinaryLinks heads.1 (forwardLeftProjection word))
    (hR : forwardOrdinaryLinks heads.2 (forwardRightProjection word)) :
    word∈forwardWordChoices offers word.length heads := by
  induction word generalizing heads with
  | nil => simp [forwardWordChoices]
  | cons a word ih =>
    change a::word∈forwardWordChoices offers (word.length+1) heads
    apply (forwardWordChoices_cons offers word.length heads a word).mpr
    have hH := hHost a List.mem_cons_self
    have host := fun a ha => hHost a (List.mem_cons_of_mem _ ha)
    obtain ⟨b,T⟩ := a
    cases b with
    | left =>
      change ¬Disjoint (faceEdges heads.1) (faceEdges T) ∧ _ at hL
      exact ⟨(mem_forwardStepChoices offers heads _ _).mpr ⟨hH,hL.1⟩,
        ih (T,heads.2) host hL.2 hR⟩
    | right =>
      change ¬Disjoint (faceEdges heads.2) (faceEdges T) ∧ _ at hR
      exact ⟨(mem_forwardStepChoices offers heads _ _).mpr ⟨hH,hR.1⟩,
        ih (heads.1,T) host hL hR.2⟩
    | both =>
      change ¬Disjoint (faceEdges heads.1) (faceEdges T) ∧ _ at hL
      change ¬Disjoint (faceEdges heads.2) (faceEdges T) ∧ _ at hR
      exact ⟨(mem_forwardStepChoices offers heads _ _).mpr ⟨hH,hL.1⟩,
        ih (T,T) host hL.2 hR.2⟩

theorem forwardWordChoices_length
    (offers : Finset Offer) (n : ℕ) (heads : Offer×Offer)
    (word : List (ForwardArm×Offer)) (h : word∈forwardWordChoices offers n heads) :
    word.length=n := by
  induction n generalizing heads word with
  | zero => obtain rfl := Finset.mem_singleton.mp h; rfl
  | succ n ih =>
    obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp h
    obtain ⟨vs,hv,hEq⟩ := Finset.mem_map.mp ha
    subst word
    change vs.length + 1 = n + 1
    exact congrArg (· + 1) (ih _ _ hv)

def forwardMergeArms (prio : Offer→ℝ) :
    List Offer → List Offer → List (ForwardArm×Offer)
  | [],R => R.map (Prod.mk .right)
  | a::A,[] => (a::A).map (Prod.mk .left)
  | a::A,b::B =>
    if prio a < prio b then (.left,a)::forwardMergeArms prio A (b::B)
    else (.right,b)::forwardMergeArms prio (a::A) B
termination_by A B => A.length + B.length
decreasing_by all_goals simp

theorem forwardMergeArms_projections (prio : Offer→ℝ) (A B : List Offer) :
    forwardLeftProjection (forwardMergeArms prio A B)=A ∧
    forwardRightProjection (forwardMergeArms prio A B)=B := by
  have hL (ls : List Offer) :
      forwardLeftProjection (ls.map (Prod.mk .left))=ls ∧
      forwardRightProjection (ls.map (Prod.mk .left))=[] := by
    induction ls with
    | nil => exact ⟨rfl,rfl⟩
    | cons T ls ih => simp [forwardLeftProjection,forwardRightProjection,ih.1,ih.2]
  have hR (ls : List Offer) :
      forwardLeftProjection (ls.map (Prod.mk .right))=[] ∧
      forwardRightProjection (ls.map (Prod.mk .right))=ls := by
    induction ls with
    | nil => exact ⟨rfl,rfl⟩
    | cons T ls ih => simp [forwardLeftProjection,forwardRightProjection,ih.1,ih.2]
  cases A with
  | nil => rw [forwardMergeArms]; exact hR B
  | cons a A =>
    cases B with
    | nil => rw [forwardMergeArms]; exact hL (a::A)
    | cons b B =>
      rw [forwardMergeArms]
      split
      · have hi := forwardMergeArms_projections prio A (b::B)
        simp [forwardLeftProjection,forwardRightProjection,hi.1,hi.2]
      · have hi := forwardMergeArms_projections prio (a::A) B
        simp [forwardLeftProjection,forwardRightProjection,hi.1,hi.2]
termination_by A.length+B.length
decreasing_by all_goals simp

theorem forward_some_projection (word : List (ForwardArm×Offer))
    (w : ForwardArm×Offer) (h : w∈word) :
    w.2∈forwardLeftProjection word ∨ w.2∈forwardRightProjection word := by
  induction word with
  | nil => simp at h
  | cons a word ih =>
    rcases List.mem_cons.mp h with rfl|hTail
    · obtain ⟨arm,T⟩ := w
      cases arm <;> simp [forwardLeftProjection,forwardRightProjection]
    · obtain ⟨arm,T⟩ := a
      rcases ih hTail with hL|hR <;> cases arm <;>
        simp [forwardLeftProjection,forwardRightProjection, *]

theorem forwardMergeArms_label_mem (prio : Offer→ℝ) (A B : List Offer)
    (w : ForwardArm×Offer) (h : w∈forwardMergeArms prio A B) : w.2∈A ∨ w.2∈B := by
  have hh := forward_some_projection _ w h
  have hP := forwardMergeArms_projections prio A B
  rwa [hP.1,hP.2] at hh

theorem forward_prefix_both_projections
    (stem : List Offer) (word : List (ForwardArm×Offer)) :
    forwardLeftProjection (stem.map (Prod.mk .both)++word) =
      stem++forwardLeftProjection word ∧
    forwardRightProjection (stem.map (Prod.mk .both)++word) =
      stem++forwardRightProjection word := by
  induction stem with
  | nil => exact ⟨rfl,rfl⟩
  | cons T stem ih => simp [forwardLeftProjection,forwardRightProjection,ih.1,ih.2]

theorem forward_fork_word_in_catalogue
    (offers : Finset Offer) (prio : Offer→ℝ) (pivot : Offer)
    (stem left right : List Offer)
    (hHostL : ∀ T∈stem++left,T∈offers) (hHostR : ∀ T∈stem++right,T∈offers)
    (hL : forwardOrdinaryLinks pivot (stem++left))
    (hR : forwardOrdinaryLinks pivot (stem++right)) :
    let word := stem.map (Prod.mk .both)++forwardMergeArms prio left right
    word∈forwardWordChoices offers word.length (pivot,pivot) := by
  intro word
  have hProj := forward_prefix_both_projections stem (forwardMergeArms prio left right)
  have hM := forwardMergeArms_projections prio left right
  apply forwardWordChoices_of_projection_chains offers word (pivot,pivot)
  · intro a ha
    rcases List.mem_append.mp ha with hA|hA
    · obtain ⟨T,hT,rfl⟩ := List.mem_map.mp hA
      exact hHostL T (List.mem_append_left _ hT)
    · rcases forwardMergeArms_label_mem prio left right a hA with hT|hT
      · exact hHostL a.2 (List.mem_append_right _ hT)
      · exact hHostR a.2 (List.mem_append_right _ hT)
  · exact (hProj.1.trans (congrArg (stem++·) hM.1)).symm ▸ hL
  · exact (hProj.2.trans (congrArg (stem++·) hM.2)).symm ▸ hR

end
end JSP960.TrueFourCycle
