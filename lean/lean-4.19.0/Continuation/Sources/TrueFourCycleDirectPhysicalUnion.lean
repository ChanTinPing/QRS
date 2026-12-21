module

public import TrueFourCycleDirectMixedNuisanceUnion
public import TrueFourCycleMarginalGateLaw
public import TrueFourCycleNonincidentSubrosterProjection
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity
open JSP960.BookJointSurvival
open JSP960.BookJointSurvival.FirstRead
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

/-- Erasing an incident face preserves any survival of the incident edge. -/
theorem incident_erase_survives (g : Graph) (ls : List Offer) (hg : g.Nodup)
    (e : Edge) (A : Offer) (hA : e∈A.edges) :
    e∈(scan g ls).1 → e∈(scan g (ls.filter fun T=>decide (T≠A))).1 := by
  classical
  intro h
  have hM := native_incident_added_survival_le g ls hg e
    (fun T=>decide (T=A))
    (fun T ht=>by rwa [of_decide_eq_true ht]) h
  have heq : (fun T : Offer=> !(decide (T=A)))=(fun T=>decide (T≠A)) := by
    funext T
    by_cases ht : T=A <;> simp [ht]
  rwa [heq] at hM

/-- Two faces at one incident edge: no double hit. The one-face prices
are both referred to the background with *both* incident faces off. -/
theorem direct_incident_two_scan_budget (g : Graph) (ls : List Offer)
    (hg : g.Nodup) (A B : Offer) (hne : A≠B) (e : Edge)
    (heA : e∈A.edges) (heB : e∈B.edges) :
    let a := ls.filter fun T=>decide (T≠A)
    let b := ls.filter fun T=>decide (T≠B)
    let o := ls.filter fun T=>decide (T≠A ∧ T≠B)
    pind (e∈(scan g o).1)-pind (e∈(scan g ls).1) ≤
      (pind (e∈(scan g o).1)-pind (e∈(scan g a).1))+
      (pind (e∈(scan g o).1)-pind (e∈(scan g b).1)) := by
  classical
  intro a b o
  have ha : a.filter (fun T=>decide (T≠B))=o := by
    dsimp only [a,o]
    rw [List.filter_filter]
    congr 1
    funext T
    by_cases hA : T=A <;> by_cases hB : T=B <;> simp [hA,hB]
  have hb : b.filter (fun T=>decide (T≠A))=o := by
    dsimp only [b,o]
    rw [List.filter_filter]
    congr 1
    funext T
    by_cases hA : T=A <;> by_cases hB : T=B <;> simp [hA,hB]
  have ha' : e∈(scan g a).1→e∈(scan g o).1 := by
    rw [←ha]
    exact incident_erase_survives g a hg e B heB
  have hb' : e∈(scan g b).1→e∈(scan g o).1 := by
    rw [←hb]
    exact incident_erase_survives g b hg e A heA
  have hA : pind (e∈(scan g a).1)≤pind (e∈(scan g o).1) := by
    by_cases h : e∈(scan g a).1
    · simp [pind,h,ha' h]
    · by_cases H : e∈(scan g o).1 <;> simp [pind,h,H]
  have hB : pind (e∈(scan g b).1)≤pind (e∈(scan g o).1) := by
    by_cases h : e∈(scan g b).1
    · simp [pind,h,hb' h]
    · by_cases H : e∈(scan g o).1 <;> simp [pind,h,H]
  rcases nonincident_double_mask_eq_one_single g ls hg A B hne e heA heB with h|h
  · change scan g ls=scan g a at h
    rw [h]
    linarith
  · change scan g ls=scan g b at h
    rw [h]
    linarith

/-- Order seen by a list of faces depends only on its set, since the
physical clocks are injective on the surrounding finite roster. -/
theorem direct_opened_order_eq_for_set (L K : List Offer) (p : Offer→ℝ) (t : ℝ)
    (hL : L.Nodup) (hK : K.Nodup) (hI : Set.InjOn p {T | T∈L})
    (hMem : ∀ T,T∈L↔T∈K) :
    openedOrder L p t=openedOrder K p t := by
  classical
  have hi' : Set.InjOn p {T | T∈K} := fun u hu v hv h=>
    hI ((hMem u).mpr hu) ((hMem v).mpr hv) h
  have hPerm := (List.perm_ext_iff_of_nodup (openedOrder_nodup hL p t)
    (openedOrder_nodup hK p t)).mpr (by
      intro T
      rw [mem_openedOrder,mem_openedOrder,hMem])
  let R (a b : Offer) := p a<p b ∨ a=b
  letI : IsAntisymm Offer R := ⟨by
    intro A B hAB hBA
    rcases hAB with hAB | hAB
    · rcases hBA with hBA | hBA
      · exact (lt_asymm hAB hBA).elim
      · exact hBA.symm
    · exact hAB⟩
  apply List.eq_of_perm_of_sorted (r:=R) hPerm
  · exact (openedOrder_sorted hL p hI t).imp Or.inl
  · exact (openedOrder_sorted hK p hi' t).imp Or.inl

end
end JSP960.TrueFourCycle
