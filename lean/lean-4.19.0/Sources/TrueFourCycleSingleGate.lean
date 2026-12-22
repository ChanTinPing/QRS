module

public import RemovalTerminalLawEarly
public import Mathlib.Tactic.Ring
@[expose] public section

/-! Exact physical single-gate replacement, used by the natural C4
one-root evolution.  Every scan is the actual simultaneous deletion
process, not the independent-occurrence cover. -/
namespace JSP960.TrueFourCycle
open TerminalInvariants RemovalProcess RemovalTerminalLaw
noncomputable section
local instance : BEq Edge := instBEqOfDecidableEq
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def pind (P : Prop) : ℝ := if P then 1 else 0

theorem scan_append_graph (g : Graph) (a b : List Offer) :
    (scan g (a ++ b)).1 = (scan (scan g a).1 b).1 := by
  induction a generalizing g with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : Eligible g x
    · simpa [scan,h] using ih (removeOffer g x)
    · simpa [scan,h] using ih g

theorem scan_graph_nodup (g : Graph) (hg : g.Nodup) (r : List Offer) :
    (scan g r).1.Nodup := scan_nodup r g hg

/-- An inserted marked triangle can only hurt one of its own resources:
the loss is exactly survival until the later horizon in the off world
and eligibility of that marked triangle at the earlier insertion time.
Notably eligibility alone is not sufficient for this loss. -/
theorem insert_gate_survival_delta (g : Graph) (hg : g.Nodup)
    (past rest : List Offer) (T : Offer) {e : Edge} (he : e ∈ T.edges) :
    pind (e ∈ (scan g (past ++ rest)).1) -
        pind (e ∈ (scan g (past ++ T :: rest)).1) =
      pind (e ∈ (scan g (past ++ rest)).1 ∧ Eligible (scan g past).1 T) := by
  rw [scan_append_graph,scan_append_graph]
  by_cases h : Eligible (scan g past).1 T
  · have hn : e ∉ (scan (removeOffer (scan g past).1 T) rest).1 := fun H =>
      not_mem_remove_of_touched (scan_nodup past g hg) he (mem_of_mem_scan rest _ H)
    simp [scan,h,hn,pind]
  · by_cases hv : e ∈ (scan (scan g past).1 rest).1 <;> simp [scan,h,pind,hv]

private theorem time_unique (clock : Offer → ℝ) {a b : List Offer}
    (hp : a.Perm b) (ha : a.Pairwise (fun u v => clock u < clock v))
    (hb : b.Pairwise (fun u v => clock u < clock v)) : a = b := by
  induction a generalizing b with
  | nil => exact hp.symm.eq_nil.symm
  | cons u us ih =>
    cases b with
    | nil => have hi := hp.length_eq; simp at hi
    | cons v vs =>
      have hu : u = v := by
        by_contra hn
        have huv : u ∈ vs := by
          simpa [hn] using hp.mem_iff.mp (List.mem_cons_self : u ∈ u :: us)
        have hvu : v ∈ us := by
          simpa [Ne.symm hn] using hp.mem_iff.mpr (List.mem_cons_self : v ∈ v :: vs)
        exact (lt_asymm ((List.pairwise_cons.mp ha).1 _ hvu))
          ((List.pairwise_cons.mp hb).1 _ huv)
      subst v
      exact congrArg (List.cons u) (ih hp.cons_inv (List.pairwise_cons.mp ha).2
        (List.pairwise_cons.mp hb).2)

def gateClock (clock : Offer → ℝ) (T : Offer) (s : ℝ) (u : Offer) : ℝ :=
  if u = T then s else clock u

private theorem ordinary_partition (roster : List Offer) (clock : Offer → ℝ)
    (hr : roster.Nodup) (hi : Set.InjOn clock {u | u ∈ roster})
    (s t : ℝ) (hs : ∀ u ∈ roster, clock u ≠ s) :
    let full := openedOrder roster clock t
    full = beforeClock clock full s ++ (full.filter fun u => decide (s < clock u)) := by
  dsimp only
  let full := openedOrder roster clock t
  let a := beforeClock clock full s
  let b := full.filter fun u => decide (s < clock u)
  have ha (u : Offer) : u ∈ a ↔ u ∈ full ∧ clock u < s := by simp [a,beforeClock]
  have hb (u : Offer) : u ∈ b ↔ u ∈ full ∧ s < clock u := by simp [b]
  have H := openedOrder_nodup hr clock t
  have hSort := openedOrder_sorted hr clock hi t
  refine time_unique clock ?_ hSort ?_
  · apply (List.perm_ext_iff_of_nodup H
      (List.nodup_append.mpr ⟨H.filter _,H.filter _,?d⟩)).mpr
    · intro u
      rw [List.mem_append]
      change u ∈ full ↔ u ∈ a ∨ u ∈ b
      rw [ha,hb]
      exact ⟨fun hu =>
        (lt_or_gt_of_ne (hs u ((mem_openedOrder roster clock t u).mp hu).1)).imp
          (fun h => ⟨hu,h⟩) (fun h => ⟨hu,h⟩), fun h => h.elim And.left And.left⟩
    · intro u hu v hv he
      subst v
      exact (lt_asymm ((ha u).mp hu).2) ((hb u).mp hv).2
  · apply List.pairwise_append.mpr
    exact ⟨hSort.filter _,hSort.filter _,fun u hu v hv =>
      ((ha u).mp hu).2.trans ((hb v).mp hv).2⟩

/-- The roster does not include the gate. With pairwise distinct times,
inserting the gate splits the same ordinary list at its raw time. -/
theorem openedOrder_gate (roster : List Offer) (clock : Offer → ℝ) (T : Offer)
    (hr : roster.Nodup) (hT : T ∉ roster)
    (hi : Set.InjOn clock {u | u ∈ roster})
    (s t : ℝ) (hs : ∀ u ∈ roster, clock u ≠ s) :
    let full := openedOrder roster clock t
    openedOrder (T :: roster) (gateClock clock T s) t =
      if s ≤ t then beforeClock clock full s ++ T ::
        (full.filter fun u => decide (s < clock u)) else full := by
  dsimp only
  let full := openedOrder roster clock t
  let a := beforeClock clock full s
  let b := full.filter fun u => decide (s < clock u)
  let C := gateClock clock T s
  have hC (u : Offer) (hu : u ∈ roster) : C u = clock u := by
    have hn : u ≠ T := fun he => hT (he ▸ hu)
    simp [C,gateClock,hn]
  have hCT : C T = s := by simp [C,gateClock]
  have hInj : Set.InjOn C {u | u ∈ T :: roster} := by
    intro x hx y hy h
    change x ∈ T :: roster at hx
    change y ∈ T :: roster at hy
    rcases List.mem_cons.mp hx with hxt | hx
    · subst x
      rcases List.mem_cons.mp hy with hyt | hy
      · exact hyt.symm
      · rw [hCT,hC y hy] at h
        exact (hs y hy h.symm).elim
    · rcases List.mem_cons.mp hy with hyt | hy
      · subst y
        rw [hC x hx,hCT] at h
        exact (hs x hx h).elim
      · exact hi hx hy (by simpa only [hC x hx,hC y hy] using h)
  have H := openedOrder_nodup hr clock t
  have hSort := openedOrder_sorted hr clock hi t
  have ha (u : Offer) : u ∈ a ↔ u ∈ full ∧ clock u < s := by simp [a,beforeClock]
  have hb (u : Offer) : u ∈ b ↔ u ∈ full ∧ s < clock u := by simp [b]
  have hf (u : Offer) : u ∈ full ↔ u ∈ roster ∧ clock u ≤ t :=
    mem_openedOrder roster clock t u
  have hBoth : (T :: roster).Nodup := List.nodup_cons.mpr ⟨hT, hr⟩
  have hBothOrd := openedOrder_sorted hBoth C hInj t
  change openedOrder (T :: roster) C t = if s ≤ t then a ++ T :: b else full
  by_cases hst : s ≤ t
  · rw [ite_eq_left hst]
    have hn : (a ++ T :: b).Nodup := by
      apply List.nodup_append.mpr
      refine ⟨H.filter _, List.nodup_cons.mpr ⟨fun H => hT ((hf T).mp ((hb T).mp H).1).1,
        H.filter _⟩, ?_⟩
      intro u hu v hv he
      subst v
      rcases List.mem_cons.mp hv with hUT | hv
      · subst u
        exact hT ((hf T).mp ((ha T).mp hu).1).1
      · exact (lt_asymm ((ha u).mp hu).2) ((hb u).mp hv).2
    refine time_unique C ?_ hBothOrd ?_
    · apply (List.perm_ext_iff_of_nodup (openedOrder_nodup hBoth C t) hn).mpr
      intro u
      simp only [mem_openedOrder,List.mem_append,List.mem_cons,ha,hb]
      by_cases h : u = T
      · subst u
        simp [hT,hCT,hst,hf]
      · by_cases hm : u ∈ roster
        · simp only [h,hm,hC u hm,hf,false_or,true_and]
          constructor
          · intro hu
            rcases lt_or_gt_of_ne (hs u hm) with hh | hh
            · exact Or.inl ⟨hu,hh⟩
            · exact Or.inr ⟨hu,hh⟩
          · exact fun h => h.elim And.left And.left
        · simp [h,hm,hf]
    · rw [List.pairwise_append,List.pairwise_cons]
      have hSa : a.Pairwise (fun u v => C u < C v) :=
        (hSort.filter _).imp_of_mem fun hu hv h =>
          (hC _ ((hf _).mp ((ha _).mp hu).1).1).symm ▸
            (hC _ ((hf _).mp ((ha _).mp hv).1).1).symm ▸ h
      have hSb : b.Pairwise (fun u v => C u < C v) :=
        (hSort.filter _).imp_of_mem fun hu hv h =>
          (hC _ ((hf _).mp ((hb _).mp hu).1).1).symm ▸
            (hC _ ((hf _).mp ((hb _).mp hv).1).1).symm ▸ h
      refine ⟨hSa,⟨fun u hu => ?_,hSb⟩,fun u hu v hv => ?_⟩
      · rw [hCT,hC _ ((hf _).mp ((hb _).mp hu).1).1]
        exact ((hb _).mp hu).2
      · rw [hC _ ((hf _).mp ((ha _).mp hu).1).1]
        rcases (List.mem_cons.mp hv) with hvt | hv
        · subst v
          rw [hCT]
          exact ((ha _).mp hu).2
        · rw [hC _ ((hf _).mp ((hb _).mp hv).1).1]
          exact ((ha _).mp hu).2.trans ((hb _).mp hv).2
  · rw [ite_eq_right hst]
    refine time_unique C ?_ hBothOrd ?_
    · apply (List.perm_ext_iff_of_nodup (openedOrder_nodup hBoth C t) H).mpr
      intro u
      rw [mem_openedOrder,hf]
      by_cases h : u = T
      · subst u
        simp [hCT,hst,hT]
      · by_cases hm : u ∈ roster
        · simp [h,hm,hC u hm]
        · simp [h,hm]
    · exact hSort.imp_of_mem fun hu hv h => by
        rw [hC _ ((hf _).mp hu).1,hC _ ((hf _).mp hv).1]
        exact h

/-- Mixed-horizon physical one-gate law at every tie-free raw time.
The ordinary clock array and all of its actual evolution are held
fixed. In the joint event the focal edge is tested at the later time
`t`; eligibility is tested in the off world before the mark `s`. -/
theorem raw_gate_survival_delta (roster : List Offer) (clock : Offer → ℝ)
    (T : Offer) (g : Graph) (hg : g.Nodup)
    (hr : roster.Nodup) (hT : T ∉ roster)
    (hi : Set.InjOn clock {u | u ∈ roster})
    (s t : ℝ) (hs : ∀ u ∈ roster, clock u ≠ s)
    {e : Edge} (he : e ∈ T.edges) :
    let full := openedOrder roster clock t
    pind (e ∈ (scan g full).1) -
        pind (e ∈ (scan g (openedOrder (T :: roster) (gateClock clock T s) t)).1) =
      pind (s ≤ t ∧ e ∈ (scan g full).1 ∧
          Eligible (scan g (beforeClock clock full s)).1 T) := by
  dsimp only
  rw [openedOrder_gate roster clock T hr hT hi s t hs]
  by_cases hst : s ≤ t
  · rw [ite_eq_left hst]
    simp only [hst,true_and]
    have h := insert_gate_survival_delta g hg
      (beforeClock clock (openedOrder roster clock t) s)
      ((openedOrder roster clock t).filter fun u => decide (s < clock u)) T he
    have hh := ordinary_partition roster clock hr hi s t hs
    rw [← hh] at h
    exact h
  · by_cases hv : e ∈ (scan g (openedOrder roster clock t)).1 <;> simp [hst,pind,hv]

end
end JSP960.TrueFourCycle
