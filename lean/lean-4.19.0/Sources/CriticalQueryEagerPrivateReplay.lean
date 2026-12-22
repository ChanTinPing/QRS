module

public import CriticalQueryPrivateOccField
public import CriticalQueryTrueFIFOTranscript
public import CriticalQueryPredictableRareStop
@[expose] public section

/-!
# Exact preassigned-clock replay for the entire genuine adaptive trace
Extra choices (including the uniformly selected unseen roots) may depend
on all previously revealed labels and proposal outcomes. The test
coordinate is chosen from the past, before its proposal is seen. For
a fixed full transcript, thinnings/root weights factor from the cylinder
on the actual addressed private proposal bits.
-/
namespace JSP960.CriticalQuery.Reference
open Finset Predictable
noncomputable section
variable {E X : Type*} [Fintype E] [DecidableEq E]

omit [Fintype E] [DecidableEq E] in
def proposalReads (next : List X→Option E) (bit : X→Bool) :
    List X→List X→List (E×Bool)
  | _,[] => []
  | h,x::xs => match next h with
    | none => proposalReads next bit (x::h) xs
    | some e => (e,bit x)::proposalReads next bit (x::h) xs

omit [Fintype E] [DecidableEq E] in
def auxiliaryWeight (A : List X→X→ℝ) : List X→List X→ℝ
  | _,[] => 1
  | h,x::xs => A h x*auxiliaryWeight A (x::h) xs

omit [Fintype E] [DecidableEq E] in
def proposalWeight (q : ℝ) (next : List X→Option E) (bit : X→Bool)
    (A : List X→X→ℝ) : List X→List X→ℝ
  | _,[] => 1
  | h,x::xs =>
    A h x*(if (next h).isSome then bernWeight q (bit x) else 1)*
      proposalWeight q next bit A (x::h) xs

omit [Fintype E] [DecidableEq E] in
theorem proposals_are_factors (q : ℝ) (next : List X→Option E) (bit : X→Bool)
    (A : List X→X→ℝ) (h w : List X) :
    proposalWeight q next bit A h w =
      auxiliaryWeight A h w *
      ((proposalReads next bit h w).map (fun e => bernWeight q e.2)).prod := by
  induction w generalizing h with
  | nil => simp [proposalWeight,auxiliaryWeight,proposalReads]
  | cons x xs ih =>
    simp only [proposalWeight,auxiliaryWeight,proposalReads,ih]
    cases e : next h <;> simp only [Option.isSome_none,Option.isSome_some,Bool.false_eq_true,ite_false,ite_true,
      List.map_cons,List.prod_cons] <;> ring

omit [Fintype E] in
theorem distinct_proposals_assignment (w : List (E×Bool)) (h : (w.map Prod.fst).Nodup) :
    ∃ a : E→Bool, ∀ e∈w, a e.1=e.2 := by
  induction w with
  | nil => exact ⟨fun _ => false,by simp⟩
  | cons e es ih =>
    obtain ⟨h1,h2⟩ := List.nodup_cons.mp h
    obtain ⟨a,ha⟩ := ih h2
    refine ⟨Function.update a e.1 e.2,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · simp
    · have hne : v.1≠e.1 := fun he => h1 (he ▸ List.mem_map.mpr ⟨v,hv,rfl⟩)
      rw [Function.update_of_ne hne,ha _ hv]

theorem bern_cylinder_list (q : ℝ) (hq0 : 0≤q) (hq1 : q≤1) (w : List (E×Bool))
    (hn : (w.map Prod.fst).Nodup) :
    probability (bitField q hq0 hq1) (fun tape => ∀ e∈w,tape e.1=e.2) =
      (w.map (fun e => bernWeight q e.2)).prod := by
  obtain ⟨a,ha⟩ := distinct_proposals_assignment w hn
  let S := (w.map Prod.fst).toFinset
  have he (tape : E→Bool) :
      (∀ e∈w,tape e.1=e.2) ↔ ∀ x∈S,tape x=a x := by
    constructor
    · intro H x hx
      obtain ⟨e,he,hr⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      rw [← hr,H e he,ha e he]
    · intro H e he
      have hm : e.1∈S := List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,he,rfl⟩)
      rw [H e.1 hm,ha e he]
  have hprod : (∏ e∈S,bernWeight q (a e)) = (w.map (fun e => bernWeight q e.2)).prod := by
    rw [List.prod_toFinset _ hn,List.map_map]
    congr 1
    exact List.map_congr_left (fun e he => by simp [ha e he])
  calc
    _ = (∑ tape : E→Bool, if ∀ e∈S,tape e=a e then (bitField q hq0 hq1).mass tape else 0) := by
      unfold probability
      exact sum_congr rfl fun tape _ => by
        by_cases h : ∀ e∈w, tape e.1=e.2
        · rw [ite_eq_left h,ite_eq_left ((he tape).mp h)]
        · rw [ite_eq_right h,ite_eq_right (fun h' => h ((he tape).mpr h'))]
    _ = _ := (cylinder_mass S q hq0 hq1 a).trans hprod

/-- Marginalize a globally preassigned private field. The root kernel,
site choices and successful thinning can all be adaptive. Equal atoms show
that the per-step monotone Bernoulli rule does not silently redraw an
already used proposal as long as the concrete trace addresses are fresh. -/
theorem fixed_trace_eager_replay (q : ℝ) (hq0 : 0≤q) (hq1 : q≤1)
    (next : List X→Option E) (bit : X→Bool) (A : List X→X→ℝ) (h w : List X)
    (hn : ((proposalReads next bit h w).map Prod.fst).Nodup) :
    (∑ tape : E→Bool, if ∀ e∈proposalReads next bit h w,tape e.1=e.2 then
      auxiliaryWeight A h w*(bitField q hq0 hq1).mass tape else 0) =
      proposalWeight q next bit A h w := by
  rw [proposals_are_factors q next bit A h w, ← bern_cylinder_list q hq0 hq1 _ hn]
  unfold probability
  rw [mul_sum]
  exact sum_congr rfl fun tape _ => by
    by_cases he : ∀ e∈proposalReads next bit h w,tape e.1=e.2 <;> simp

#print axioms bern_cylinder_list
#print axioms fixed_trace_eager_replay
end
end JSP960.CriticalQuery.Reference
