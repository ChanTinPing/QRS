module


public import BookSingleSurvivalRealRankBridge
public import BookPrivateCavitySameMStaticPositiveT4Prefix
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open MeasureTheory Set
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival JSP960.BookJointSurvival
open Catalog Eager Replay RealRankBridge
open scoped ENNReal BigOperators
universe u
noncomputable section

def t4RootTerminalTest {Root : Type u} {g : Graph} (tags : List Root)
    (focus : Root → Finset (HostEdge g)) (H : Graph) : Bool := by
  classical exact decide (∀ r∈tags,∀ a∈physicalFocus (focus r), a∈H)

theorem t4RootTerminalTest_spec {Root : Type u} {g : Graph} (tags : List Root)
    (focus : Root → Finset (HostEdge g)) (H : Graph) :
    t4RootTerminalTest tags focus H=true ↔ ∀ r∈tags,∀ a∈physicalFocus (focus r), a∈H := by
  classical simp [t4RootTerminalTest]

theorem t4_actual_positive_mass_eq_rank_graph {Root : Type u}
    {g : Graph} {os : List Offer} {L m : ℕ}
    (hinit : ∀ T∈os,Eligible g T) (hg : g.Nodup)
    (e : Fin m ≃ OfferType os) (fuel : ℕ) (hf : m≤fuel)
    (tags : List Root) (focus : Root → Finset (HostEdge g)) :
    (Measure.pi (fun _ : OfferType os=>clockMeasure))
      {x : OfferType os → ℝ |
        ((book (fun (o : Address Root g os L) => Catalog.catalog (nextCall o)) fuel
          (rootInput tags focus (1:ℝ))).run (fun o=>x o.2)).2=true} =
    PriorityClockLaw.clockMeasure clockMeasure
      (RemovalTerminalLaw.graphRankEvent e g Subtype.val (t4RootTerminalTest tags focus)) := by
  classical
  letI : NoAtoms clockMeasure := by unfold clockMeasure; infer_instance
  have hm : m = Fintype.card (OfferType os) := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  subst m
  apply measure_congr
  filter_upwards [PriorityClockLaw.ae_injective (I:=OfferType os) clockMeasure,
    iid_clocks_below_one (I:=OfferType os)] with x hx hOne
  apply propext
  change _ ↔ x ∈ RemovalTerminalLaw.graphRankEvent e g Subtype.val (t4RootTerminalTest tags focus)
  rw [RemovalTerminalLaw.mem_graphRankEvent]
  obtain ⟨f,hf'⟩ := PriorityClockLaw.exists_chamber hx
  have hEvaluate (q : Fin (Fintype.card (OfferType os)) ≃ OfferType os)
      (hQ : x ∈ PriorityClockLaw.chamber q) :
      ((book (fun (o : Address Root g os L) => Catalog.catalog (nextCall o)) fuel
        (rootInput tags focus (1:ℝ))).run (fun o=>x o.2)).2=true ↔
        t4RootTerminalTest tags focus (RemovalTerminalLaw.terminalGraph g Subtype.val q)=true := by
    rw [actual_clock_book_on_chamber hinit hg q x hQ hOne fuel hf,t4RootTerminalTest_spec]
    rfl
  exact ⟨fun h=>⟨f,hf',(hEvaluate f hf').mp h⟩,fun ⟨q,hq,h⟩=>(hEvaluate q hq).mpr h⟩

end
end JSP960.BookPrivateCavity.SameM

