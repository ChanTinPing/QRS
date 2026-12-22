module

public import TrueFourCycleForwardActualWord
public import TrueFourCycleForwardActivatedPair
@[expose] public section

/-! Deterministic decoding of a two-tip word. Its edge choice is fixed
by the named types, not by the hidden clocks or the accepting side.
The paying child is therefore a fixed physical paired call. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def forwardUpdatePair (p : Offer×Offer) (a : ForwardArm×Offer) : Offer×Offer :=
  a.1.update p a.2

def forwardWordHead (p : Offer×Offer) (w : List (ForwardArm×Offer)) (i : Fin w.length) :
    Offer := (w.get i).1.parent ((w.take i.val).foldl forwardUpdatePair p)

theorem forward_pair_head_comes_from_past
    (p : Offer×Offer) (w : List (ForwardArm×Offer)) :
    ((w.foldl forwardUpdatePair p).1=p.1 ∨ ∃ z∈w,z.2=(w.foldl forwardUpdatePair p).1) ∧
    ((w.foldl forwardUpdatePair p).2=p.2 ∨ ∃ z∈w,z.2=(w.foldl forwardUpdatePair p).2) := by
  induction w generalizing p with
  | nil => simp
  | cons z w ih =>
    simp only [List.foldl_cons]
    obtain ⟨hl,hr⟩ := ih (forwardUpdatePair p z)
    constructor
    · rcases hl with hl|⟨j,hj,he⟩
      · obtain ⟨a,T⟩ := z
        cases a
        · exact Or.inr ⟨(.left,T),List.mem_cons_self,hl.symm⟩
        · exact Or.inl hl
        · exact Or.inr ⟨(.both,T),List.mem_cons_self,hl.symm⟩
      · exact Or.inr ⟨j,List.mem_cons_of_mem _ hj,he⟩
    · rcases hr with hr|⟨j,hj,he⟩
      · obtain ⟨a,T⟩ := z
        cases a
        · exact Or.inl hr
        · exact Or.inr ⟨(.right,T),List.mem_cons_self,hr.symm⟩
        · exact Or.inr ⟨(.both,T),List.mem_cons_self,hr.symm⟩
      · exact Or.inr ⟨j,List.mem_cons_of_mem _ hj,he⟩

theorem forward_past_head (pivot : Offer) (w : List (ForwardArm×Offer))
    (i : Fin w.length) :
    forwardWordHead (pivot,pivot) w i=pivot ∨ ∃ j : Fin w.length,j < i ∧
      (w.get j).2=forwardWordHead (pivot,pivot) w i := by
  unfold forwardWordHead
  obtain ⟨hL,hR⟩ := forward_pair_head_comes_from_past (pivot,pivot) (w.take i.val)
  have h (z : Offer) (hz : z=pivot ∨ ∃ a∈w.take i.val,a.2=z) :
      z=pivot ∨ ∃ j : Fin w.length,j < i ∧ (w.get j).2=z := by
    rcases hz with he|⟨a,ha,he⟩
    · exact Or.inl he
    · obtain ⟨j,hj,hJ⟩ := List.mem_iff_getElem.mp ha
      have hj' : j < min i.val w.length := by simpa only [List.length_take] using hj
      have hw : j < w.length := (lt_min_iff.mp hj').2
      have hp : j < i.val := (lt_min_iff.mp hj').1
      rw [List.getElem_take] at hJ
      exact Or.inr ⟨⟨j,hw⟩,hp,(congrArg Prod.snd hJ).trans he⟩
  cases hArm : (w.get i).1
  · exact h _ hL
  · exact h _ hR
  · exact h _ hL

theorem forward_word_at_step
    (offers : Finset Offer) (w : List (ForwardArm×Offer)) (n : ℕ) (p : Offer×Offer)
    (h : w∈forwardWordChoices offers n p) (i : Fin w.length) :
    (w.get i).2∈offers ∧
      ¬Disjoint (faceEdges (forwardWordHead p w i)) (faceEdges (w.get i).2) := by
  induction n generalizing p w with
  | zero =>
    have hLen := forwardWordChoices_length offers 0 p w h
    have hLt := i.isLt
    omega
  | succ n ih =>
    cases w with
    | nil =>
      have hLen := forwardWordChoices_length offers (n+1) p [] h
      simp at hLen
    | cons a w =>
      obtain ⟨ha,hw⟩ := (forwardWordChoices_cons offers n p a w).mp h
      refine Fin.cases ?_ (fun j => ?_) i
      · exact (mem_forwardStepChoices offers p a.1 a.2).mp ha
      · change (w.get j).2 ∈ offers ∧
          ¬Disjoint (faceEdges (forwardWordHead (forwardUpdatePair p a) w j)) (faceEdges (w.get j).2)
        exact ih w (forwardUpdatePair p a) hw j

def forwardDecodedPivot
    {os : Finset Offer} (pivot : Offer) {w : List (ForwardArm×Offer)}
    (h : w∈forwardWordChoices os w.length (pivot,pivot)) (i : Fin w.length) : Edge :=
  (Finset.not_disjoint_iff_nonempty_inter.mp (forward_word_at_step os w w.length (pivot,pivot) h i).2).choose

theorem forwardDecodedPivot_mem
    {os : Finset Offer} (pivot : Offer) {w : List (ForwardArm×Offer)}
    (h : w∈forwardWordChoices os w.length (pivot,pivot)) (i : Fin w.length) :
    forwardDecodedPivot pivot h i∈faceEdges (forwardWordHead (pivot,pivot) w i) ∧
      forwardDecodedPivot pivot h i∈faceEdges (w.get i).2 :=
  Finset.mem_inter.mp ((Finset.not_disjoint_iff_nonempty_inter.mp
    (forward_word_at_step os w w.length (pivot,pivot) h i).2).choose_spec)

def forwardDecodedKey {os : List Offer} (pivot : Offer) {w : List (ForwardArm×Offer)}
    (h : w∈forwardWordChoices os.toFinset w.length (pivot,pivot))
    (hName : (w.map Prod.snd).Nodup) : Fin w.length ↪ OfferType os where
  toFun i := ⟨(w.get i).2,(forward_word_at_step os.toFinset w w.length (pivot,pivot) h i).1⟩
  inj' := fun i j h => by
    let f : Fin w.length ≃ Fin (w.map Prod.snd).length := finCongr (List.length_map Prod.snd).symm
    apply f.injective
    apply (List.nodup_iff_injective_get.mp hName)
    simpa [f,finCongr,List.get_eq_getElem,List.getElem_map] using
      (congrArg (Subtype.val : OfferType os→Offer) h : (w.get i).2=(w.get j).2)

def forwardDecodedCaller {g : Graph} {os : List Offer} (B : ℕ)
    (hinit : ∀ T∈os,Eligible g T)
    (pivot : Offer) {w : List (ForwardArm×Offer)}
    (h : w∈forwardWordChoices os.toFinset w.length (pivot,pivot))
    (i : Fin w.length) : Call Unit g os B :=
  rootCall () {⟨forwardDecodedPivot pivot h i,
    List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit _ (List.mem_toFinset.mp
      (forward_word_at_step os.toFinset w w.length (pivot,pivot) h i).1))) _
      (mem_faceEdges.mp (forwardDecodedPivot_mem pivot h i).2))⟩}

theorem forwardDecodedCaller_focus {g : Graph} {os : List Offer} (B : ℕ)
    (hinit : ∀ T∈os,Eligible g T) (pivot : Offer) {w : List (ForwardArm×Offer)}
    (h : w∈forwardWordChoices os.toFinset w.length (pivot,pivot)) (i : Fin w.length) :
    (physicalCall (forwardDecodedCaller B hinit pivot h i)).focus={forwardDecodedPivot pivot h i} := by
  simp [forwardDecodedCaller,physicalCall,physicalFocus,rootCall]

theorem forwardDecodedCaller_eligible {g : Graph} {os : List Offer} (B : ℕ)
    (hinit : ∀ T∈os,Eligible g T) (pivot : Offer) {w : List (ForwardArm×Offer)}
    (h : w∈forwardWordChoices os.toFinset w.length (pivot,pivot))
    (hName : (w.map Prod.snd).Nodup) (i : Fin w.length) :
    (forwardDecodedCaller B hinit pivot h i,forwardDecodedKey pivot h hName i)∈
      catalog (forwardDecodedCaller B hinit pivot h i) := by
  apply catalog_mem.mpr
  refine ⟨rfl,?_⟩
  rw [forwardDecodedCaller_focus]
  change candidate {forwardDecodedPivot pivot h i} none (w.get i).2
  exact ⟨by simp,⟨forwardDecodedPivot pivot h i,by simp,
    mem_faceEdges.mp (forwardDecodedPivot_mem pivot h i).2⟩⟩

theorem forwardDecodedCaller_earlier {g : Graph} {os : List Offer} (B : ℕ)
    (hinit : ∀ T∈os,Eligible g T) (pivot : Offer) {w : List (ForwardArm×Offer)}
    (h : w∈forwardWordChoices os.toFinset w.length (pivot,pivot))
    (hName : (w.map Prod.snd).Nodup)
    (i : Fin w.length) (e : Edge)
    (he : e∈(physicalCall (forwardDecodedCaller B hinit pivot h i)).focus) :
    e∈faceEdges pivot ∨ ∃ j : Fin w.length,j < i ∧ e∈faceEdges ((forwardDecodedKey pivot h hName) j).val := by
  rw [forwardDecodedCaller_focus] at he
  obtain rfl := Finset.mem_singleton.mp he
  have he := (forwardDecodedPivot_mem pivot h i).1
  rcases forward_past_head pivot w i with h0|⟨j,hj,hq⟩
  · apply Or.inl
    rwa [h0] at he
  · apply Or.inr
    refine ⟨j,hj,?_⟩
    change forwardDecodedPivot pivot h i∈faceEdges (w.get j).2
    rw [hq]
    exact he

end
end JSP960.TrueFourCycle
