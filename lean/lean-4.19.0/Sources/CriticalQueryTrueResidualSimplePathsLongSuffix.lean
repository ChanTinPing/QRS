module

public import CriticalQueryTrueResidualSimplePathsShortCountKeys
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive
open Relation
noncomputable section

/-- Freezing all earlier chart labels never breaks a required
ancestral spine inside the retained chronological suffix. Every
parent step strictly decreases the visit index, so if the end is
retained then no intermediate step can have left the suffix. -/
theorem path_retained_suffix_ancestry {V : Type*} (stage : V→ℕ) (parent : V→V→Prop)
    (hDown : ∀ x y,parent x y→stage y<stage x)
    (cut : ℕ) {a b : V} (h : ReflTransGen parent a b) (hb : cut≤stage b) :
    ReflTransGen (fun x y=>parent x y ∧ cut≤stage x ∧ cut≤stage y) a b := by
  induction h with
  | refl => exact .refl
  | @tail y z hxy hyz ih =>
    have hy : cut≤stage y := hb.trans (hDown y z hyz).le
    exact (ih hy).tail ⟨hyz,hy,hb⟩

theorem path_retained_suffix_both_marks {V : Type*} (stage : V→ℕ) (parent : V→V→Prop)
    (hDown : ∀ x y,parent x y→stage y<stage x)
    (cut : ℕ) (a b : V)
    (hReach : ∀ x,cut≤stage x → ReflTransGen parent a x ∨ ReflTransGen parent b x) :
    ∀ x,cut≤stage x →
      (∃ mark, (mark=a ∨ mark=b) ∧
        ReflTransGen (fun v w=>parent v w ∧ cut≤stage v ∧ cut≤stage w) mark x) := by
  intro x hx
  rcases hReach x hx with h|h
  · exact ⟨a,Or.inl rfl,path_retained_suffix_ancestry stage parent hDown cut h hx⟩
  · exact ⟨b,Or.inr rfl,path_retained_suffix_ancestry stage parent hDown cut h hx⟩

end
end JSP960.TerminalDegreeAdaptive

