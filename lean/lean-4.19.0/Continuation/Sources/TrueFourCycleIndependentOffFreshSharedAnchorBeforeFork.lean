module

public import TrueFourCycleIndependentOffFreshFormalAnchorPersistence
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- A label higher than the fork entrance can reach the terminal
focus only by being a literal new top somewhere on this arm. -/
theorem off_fresh_later_formal_endpoint_has_birth
    (a : ℕ) (L : List (Offer×Edge)) :
    ∀ e, e.1≤e.2 → e.2<a → offFreshFormalBirthPath e L →
      offFreshIncidentFormal a (offFreshFormalEnd e L) →
      ∃ q∈L,q.1.c=a := by
  induction L with
  | nil =>
    intro e hOrder hRank _ hEnd
    change a=e.1 ∨ a=e.2 at hEnd
    exact False.elim (by
      rcases hEnd with ha|ha
      · omega
      · omega)
  | cons q L ih =>
    obtain ⟨t,g⟩ := q
    intro e _ he hPath hEnd
    obtain ⟨hP,hG,hTail⟩ := hPath
    by_cases hUp : g.2<a
    · have hgOrd : g.1≤g.2 := by
        rcases hG with rfl|rfl
        · exact (t.ab.trans t.bc).le
        · exact t.bc.le
      obtain ⟨r,hr,hA⟩ := ih g hgOrd hUp hTail hEnd
      exact ⟨r,List.mem_cons_of_mem _ hr,hA⟩
    · have hA := (off_fresh_persist_formal_anchor a L g (le_of_not_gt hUp) hTail hEnd).1
      have hg₁ : g.1≤e.2 := by
        rw [←hP]
        rcases hG with rfl|rfl
        · exact t.ab.le
        · exact le_rfl
      have hTop : a=g.2 := hA.resolve_left (ne_of_gt (hg₁.trans_lt he))
      exact ⟨(t,g),List.mem_cons_self,(degree_gate_child_top t g hG).symm.trans hTop.symm⟩

/-- Same birth height is automatic for the two child spokes of a
shared birth (or the same focus twice). Distinct post-fork lists
cannot introduce a common formal label, because birth-top labels
in the canonical atlas are genuinely unique. -/
theorem off_fresh_shared_terminal_anchor_existed_at_fork
    (S : DegreeGateCoverChart) (hS : OffFreshUniqueBirthTops S)
    (a : ℕ) (L R : List (Offer×Edge)) (e f : Edge)
    (he : e∈S.graph) (hf : f∈S.graph) (hLevel : e.2=f.2)
    (hL : offFreshFormalBirthPath e L) (hR : offFreshFormalBirthPath f R)
    (hLS : ∀ q∈L,q.1∈S.roster) (hRS : ∀ q∈R,q.1∈S.roster)
    (hDis : (L.map Prod.fst).Disjoint (R.map Prod.fst))
    (hV : offFreshIncidentFormal a (offFreshFormalEnd e L))
    (hW : offFreshIncidentFormal a (offFreshFormalEnd f R)) :
    (offFreshIncidentFormal a e ∧ ∀ q∈L,offFreshIncidentFormal a q.2) ∧
    (offFreshIncidentFormal a f ∧ ∀ q∈R,offFreshIncidentFormal a q.2) := by
  have hLe : a≤e.2 := by
    by_contra hn
    have hAbove : e.2<a := lt_of_not_ge hn
    obtain ⟨q,hq,hQ⟩ := off_fresh_later_formal_endpoint_has_birth a L e
      (S.ord e he).1.le hAbove hL hV
    obtain ⟨r,hr,hP⟩ := off_fresh_later_formal_endpoint_has_birth a R f
      (S.ord f hf).1.le (hLevel ▸ hAbove) hR hW
    have hBirthEq : q.1=r.1 := hS (hLS q hq) (hRS r hr) (hQ.trans hP.symm)
    apply List.disjoint_left.mp hDis (List.mem_map.mpr ⟨q,hq,rfl⟩)
    exact List.mem_map.mpr ⟨r,hr,hBirthEq.symm⟩
  exact off_fresh_two_formal_paths_retain_common_anchor a L R e f hLe (hLevel ▸ hLe) hL hR hV hW

#print axioms off_fresh_shared_terminal_anchor_existed_at_fork
#print axioms off_fresh_later_formal_endpoint_has_birth
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
