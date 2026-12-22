module

public import TerminalDegreeTagProgram
@[expose] public section

/-! Only true priority reads influence the checker result. Project
the independent tagged occurrence tape onto precisely those clocks. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset CriticalQuery CriticalQuery.Predictable CriticalQuery.Reference
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookSingleSurvival Catalog Visits
noncomputable section
variable {A E V : Type*} [Fintype A] [Fintype E] [Fintype V] [Nonempty V] [DecidableEq A] [DecidableEq E] [DecidableEq V]

theorem degree_finite_iid_reindex
    (f : A→E) (hf : Function.Injective f) (P : E→FiniteLaw V) :
    mapLaw (piLaw P) (fun z a=>z (f a))=piLaw (P∘f) := by
  classical
  apply eqLaw_of_mass
  funext t
  let S := (univ : Finset A).image f
  let w (e : E) : V := if h : ∃ a,f a=e then t (Classical.choose h) else Classical.arbitrary V
  have hW (a : A) : w (f a)=t a := by
    have h : ∃ b,f b=f a := ⟨a,rfl⟩
    unfold w
    rw [dite_eq_left h,hf (Classical.choose_spec h)]
  have he : (fun z : E→V=>(fun a=>z (f a))=t)=(fun z=>∀ e∈S,z e=w e) := by
    funext z
    apply propext
    constructor
    · intro hh e he
      obtain ⟨a,_,rfl⟩:=mem_image.mp he
      rw [hW]
      exact congrFun hh a
    · intro hh
      funext a
      exact (hh _ (mem_image.mpr ⟨a,mem_univ _,rfl⟩)).trans (hW a)
  rw [←reference_event_atom,reference_event_mapLaw]
  change probability (piLaw P) (fun z : E→V=>(fun a=>z (f a))=t)=_
  rw [he,finite_priority_cylinder_mass]
  change (∏ e∈(univ : Finset A).image f,(P e).mass (w e))=∏ a,(P (f a)).mass (t a)
  rw [Finset.prod_image (fun _ _ _ _ h=>hf h)]
  exact Finset.prod_congr rfl (fun a _=>by rw [hW])

#print axioms degree_finite_iid_reindex
end
end JSP960.TerminalDegreeAdaptive
