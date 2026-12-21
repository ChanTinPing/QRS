module

public import TrueFourCycleNativeBoundedFirstExtra
public import TrueFourCycleNativeScopedInvokeCapacity
@[expose] public section

/-! A stopped real sweep followed by a declared active marker path
has local ancestral blocks in every prefix. The declared branch is
used only to close physical support, not as if it had been timed on
a genuine array. Both parts have their literal finite depth bounds. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation InvocationProgram
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

theorem actual_timed_invoked_history_lt_start_add_fuel
    (get : Address Root g os B→ℝ) (D : ℕ) (r : Call Root g os B) (t : ℝ)
    {c : Call Root g os B} {o : Address Root g os B}
    (ho : Action.invoke c o∈(timed get catalog nextCall D r t).1) :
    c.history.back.length<D+r.history.back.length := by
  induction D generalizing r t with
  | zero => simp [timed] at ho
  | succ d ih =>
    let body := fun a t=>timed get catalog nextCall d (nextCall a) t
    let ord := ordered get (catalog r)
    have hIn : Action.invoke c o∈(timedBatch body r t ord).1 := by
      change Action.invoke c o∈(catalog r).map (Action.read r)++(timedBatch body r t ord).1 at ho
      rcases List.mem_append.mp ho with he|he
      · obtain ⟨_,_,hEq⟩ := List.mem_map.mp he
        cases hEq
      · exact he
    rcases timedBatch_recorded_invoke_is_direct_or_child body r t ord c o hIn with
      ⟨hc,_,_,_,_⟩|⟨a,ha,_,hc,_⟩
    · rw [hc]; omega
    · have hEq : a.1.1=r := (catalog_mem.mp (fst_mem_of_ordered ha)).1
      have hNext : (nextCall a.1).history.back.length≤r.history.back.length+1 := by
        change ((a.1.2::a.1.1.history.back).take B).length≤_
        rw [hEq,List.length_take,List.length_cons]
        exact Nat.min_le_right _ _
      have hDepth := ih (nextCall a.1) a.2 hc
      omega

theorem CatalogReadAncestry.invoked_history_lt_word_depth
    (hinit : ∀ T∈os,Eligible g T)
    {r d : Call Root g os B} {p : Address Root g os B}
    {mark : List (Action (Call Root g os B) (Address Root g os B))}
    (hPath : CatalogReadAncestry (actualPresentation Root g os B hinit) r d p mark) :
    ∀ c o,Action.invoke c o∈mark→c.history.back.length<mark.length/2+r.history.back.length := by
  induction hPath with
  | atRoot _ =>
    intro c o ho
    simp only [List.mem_singleton] at ho
    cases ho
  | @child r a d p ys hCat hTail ih =>
    intro c o ho
    rcases List.mem_cons.mp ho with hh|ho
    · cases hh
    · rcases List.mem_cons.mp ho with hh|ho
      · obtain ⟨rfl,_⟩ := Action.invoke.inj hh
        simp only [List.length_cons]
        omega
      · have hEq := (catalog_mem.mp hCat).1
        have hNext : (nextCall a).history.back.length≤r.history.back.length+1 := by
          change ((a.2::a.1.history.back).take B).length≤_
          rw [hEq,List.length_take,List.length_cons]
          exact Nat.min_le_right _ _
        have hL := ih c o ho
        change c.history.back.length<ys.length/2+(nextCall a).history.back.length at hL
        simp only [List.length_cons]
        omega

def LocalCallBlock (seed : Finset Edge)
    (p : List (Action (Call Root g os B) (Address Root g os B)))
    (c : Call Root g os B) (o : Address Root g os B) : Prop :=
  ∃ r localTrace,localTrace⊆p ∧ (physicalCall r).focus⊆seed ∧ r.history.back=[] ∧
    Causal nextCall ({r},∅) localTrace ∧ Action.invoke c o∈localTrace

theorem LocalCallBlock.mono
    {seed : Finset Edge} {p q : List (Action (Call Root g os B) (Address Root g os B))}
    {c : Call Root g os B} {o : Address Root g os B}
    (h : LocalCallBlock seed p c o) (hs : p⊆q) :
    LocalCallBlock seed q c o := by
  obtain ⟨r,ys,hy,hR,hW,hC,ho⟩ := h
  exact ⟨r,ys,fun x hx=>hs (hy hx),hR,hW,hC,ho⟩

set_option maxHeartbeats 2200000 in
theorem actual_appended_marker_prefix_blocks_and_depth
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (D : ℕ)
    (Js : List (MixedJob (Address Root g os B) (Call Root g os B) ℝ))
    (hSeen : ∀ J∈Js,coversFocus seen (physicalCall J.root).focus)
    (hRoots : ∀ J∈Js,(physicalCall J.root).focus⊆seed ∧ J.root.history.back=[])
    (old : List (Action (Call Root g os B) (Address Root g os B)))
    (hOld : old<+:mixedTrace (actualPresentation Root g os B hinit) D Js)
    (mark : List (Action (Call Root g os B) (Address Root g os B)))
    {r d : Call Root g os B} {u : Address Root g os B}
    (hPath : CatalogReadAncestry (actualPresentation Root g os B hinit) r d u mark)
    (hMark : (physicalCall r).focus⊆seed ∧ r.history.back=[]) :
    ∀ p,p<+:old++mark→∀ c o,Action.invoke c o∈p→
      LocalCallBlock seed p c o ∧ c.history.back.length<max D (mark.length/2) := by
  classical
  let P := actualPresentation Root g os B hinit
  have hFirst (p : List (Action (Call Root g os B) (Address Root g os B)))
      (hp : p<+:old) (c : Call Root g os B) (o : Address Root g os B) (ho : Action.invoke c o∈p) :
      LocalCallBlock seed p c o ∧ c.history.back.length<max D (mark.length/2) := by
    obtain ⟨hMem,hLocal,_,hCa⟩ := actual_mixed_prefix_cut_blocks P D Js (hp.trans hOld) seen
      (fun j=>hSeen _ (List.getElem_mem j.isLt))
    let part := cutMixedJobBlocks P D Js p.length
    obtain ⟨j,hj⟩ := (hMem _).mp ho
    have hIn : ∀ x∈part j,x∈p := fun x hx=>(hMem x).mpr ⟨j,hx⟩
    have hR := hRoots _ (List.getElem_mem j.isLt)
    have hDepth := actual_timed_invoked_history_lt_start_add_fuel Js[j.val].get D Js[j.val].root
      Js[j.val].cutoff ((hLocal j).subset hj)
    simp only [hR.2,List.length_nil,Nat.add_zero] at hDepth
    exact ⟨⟨Js[j.val].root,part j,hIn,hR.1,hR.2,hCa j,hj⟩,hDepth.trans_le (Nat.le_max_left _ _)⟩
  intro p hp c o ho
  rcases List.prefix_or_prefix_of_prefix hp (show old<+:old++mark from ⟨mark,rfl⟩) with hA|hB
  · exact hFirst p hA c o ho
  · obtain ⟨rest,hr⟩ := hB
    obtain ⟨after,ha⟩ := hp
    have hRP : rest<+:mark := by
      refine ⟨after,List.append_cancel_left (as:=old) ?_⟩
      rw [←List.append_assoc,hr,ha]
    rcases List.mem_append.mp (hr.symm ▸ ho : Action.invoke c o∈old++rest) with hIn|hIn
    · have h := hFirst old ⟨[],by simp⟩ c o hIn
      exact ⟨h.1.mono (hr ▸ List.subset_append_left old rest),h.2⟩
    · obtain ⟨suffix,hs⟩ := hRP
      have hCa : Causal nextCall ({r},∅) rest :=
        (hs.symm ▸ hPath.gives_causal ({r},∅) rfl).prefix
      have hd := hPath.invoked_history_lt_word_depth hinit c o
        ((show rest<+:mark from ⟨suffix,hs⟩).subset hIn)
      simp only [hMark.2,List.length_nil,Nat.add_zero] at hd
      exact ⟨⟨r,rest,hr ▸ List.subset_append_right old rest,hMark.1,hMark.2,hCa,hIn⟩,
        hd.trans_le (Nat.le_max_right _ _)⟩

end
end JSP960.TrueFourCycle

