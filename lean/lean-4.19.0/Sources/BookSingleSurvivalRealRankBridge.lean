module

public import BookSingleSurvivalMarkedLoss
public import RemovalTerminalLawPrefix
@[expose] public section

/-! # The same shared continuous scanner answers the actual terminal graph -/
namespace JSP960.BookSingleSurvival.RealRankBridge
open MeasureTheory Set
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookPrivateCavity
open Catalog Eager Replay Actual MarkedReplay MarkedCover JSP960.BookJointSurvival
open scoped ENNReal BigOperators
universe u v w
noncomputable section

/-- The answer bit only needs relative clock order. This is a cross-
type bridge, not an assumption that occurrence clocks are distinct. -/
theorem scanner_rank_congr {O : Type u} {V : Type v} {W : Type w} [LinearOrder V] [LinearOrder W]
    (children : O → List O) (x : O → V) (y : O → W)
    (hOrd : ∀ o p, x o < x p ↔ y o < y p)
    (fuel : ℕ) (t : V) (s : W) (hCut : ∀ o, x o < t ↔ y o < s) (os : List O) :
    ((scanner children fuel t os).run x).2 = ((scanner children fuel s os).run y).2 := by
  induction fuel generalizing t s os with
  | zero => rfl
  | succ fuel ih =>
    apply Bool.eq_iff_iff.mpr
    rw [scanner_succ_survives_iff,scanner_succ_survives_iff]
    apply forall_congr'
    intro o
    rw [hCut o,ih (x o) (y o) (fun p => hOrd p o) (children o)]

theorem root_books_rank_congr {O : Type u} {C : Type v} {V : Type w}
    {W : Type*} [LinearOrder V] [LinearOrder W] (catalog : C → List O) (children : O → List O)
    (x : O → V) (y : O → W)
    (hOrd : ∀ o p, x o < x p ↔ y o < y p)
    (fuel : ℕ) (t : V) (s : W) (hCut : ∀ o, x o < t ↔ y o < s) (roots : List C) :
    ((book children fuel (roots.map (fun c => (t,catalog c)))).run x).2 =
      ((book children fuel (roots.map (fun c => (s,catalog c)))).run y).2 := by
  apply Bool.eq_iff_iff.mpr
  rw [book_survives_iff,book_survives_iff,List.forall_mem_map,List.forall_mem_map]
  apply forall_congr'
  intro c
  exact imp_congr_right (fun _ => by
    change ((scanner children fuel t (catalog c)).run x).2 = true ↔
      ((scanner children fuel s (catalog c)).run y).2 = true
    rw [scanner_rank_congr children x y hOrd fuel t s hCut])

def reordered {O C : Type*} {g : Graph} {os sorted : List Offer}
    (P : Presentation O C g os) (h : ∀ T, T ∈ os ↔ T ∈ sorted) :
    Presentation O C g sorted where
  data := P.data
  kind := P.kind
  next := P.next
  catalog := P.catalog
  focusInHost := P.focusInHost
  sound := fun c o ho => ⟨(h _).mp (P.sound c o ho).1,(P.sound c o ho).2⟩
  complete := fun c T ht hc => P.complete c T ((h T).mpr ht) hc
  childFocus := P.childFocus
  childParent := P.childParent

variable {Root : Type u} {g : Graph} {os : List Offer} {L : Nat} {m : Nat}
local instance : DecidableEq Offer := Classical.decEq _

def physicalRank (e : Fin m ≃ OfferType os) (T : Offer) : Nat :=
  if h : T ∈ os then (e.symm ⟨T,List.mem_toFinset.mpr h⟩).1 else m

theorem rank_on_offer (e : Fin m ≃ OfferType os) (T : OfferType os) :
    physicalRank e T.1 = (e.symm T).1 := by
  simp [physicalRank,List.mem_toFinset.mp T.2]

theorem actual_clock_book_on_chamber
    (hinit : ∀ T ∈ os, Eligible g T) (hg : g.Nodup)
    (e : Fin m ≃ OfferType os)
    (x : OfferType os → ℝ) (hCh : x ∈ PriorityClockLaw.chamber e) (h1 : ∀ a, x a < 1)
    (fuel : Nat) (hf : m ≤ fuel)
    (tags : List Root) (focus : Root → Finset (HostEdge g)) :
    ((book (fun (o : Address Root g os L) => Catalog.catalog (nextCall o)) fuel
      (rootInput tags focus (1:ℝ))).run (fun o => x o.2)).2 = true ↔
    ∀ r ∈ tags, ∀ a ∈ physicalFocus (focus r),
      a ∈ (scan g (List.ofFn (fun i : Fin m => (e i).1))).1 := by
  let sorted := List.ofFn (fun i : Fin m => (e i).1)
  have hSame (T : Offer) : T ∈ os ↔ T ∈ sorted := by
    constructor
    · intro h
      let a : OfferType os := ⟨T,List.mem_toFinset.mpr h⟩
      exact List.mem_ofFn.mpr ⟨e.symm a,by simp [a]⟩
    · intro h
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
      exact List.mem_toFinset.mp (e i).2
  let prio := physicalRank e
  have hRank (i : Fin m) : prio (e i).1 = i.1 := by simp [prio,rank_on_offer]
  have hOrder : sorted.Pairwise (fun a b => prio a < prio b) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    change prio (List.ofFn (fun k : Fin m => (e k).1))[i] <
      prio (List.ofFn (fun k : Fin m => (e k).1))[j]
    simpa only [List.getElem_ofFn,hRank] using hij
  have hCut (a : Offer) (ha : a ∈ sorted) : prio a < m := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    rw [hRank]
    exact i.2
  let P := reordered (actualPresentation Root g os L hinit) hSame
  have hR (a b : Address Root g os L) :
      x a.2 < x b.2 ↔ prio a.2.1 < prio b.2.1 := by
    have hh : StrictMono fun i : Fin m => x (e i) := hCh
    have h := hh.lt_iff_lt (a:=e.symm a.2) (b:=e.symm b.2)
    simpa only [Equiv.apply_symm_apply,prio,rank_on_offer,Fin.lt_def] using h
  have hC (a : Address Root g os L) : x a.2 < 1 ↔ prio a.2.1 < m :=
    iff_of_true (h1 _) (hCut _ ((hSame _).mp (List.mem_toFinset.mp a.2.2)))
  let R := tags.map (fun r => rootCall (L:=L) (os:=os) r (focus r))
  have hEq := root_books_rank_congr P.catalog (fun a => P.catalog (P.next a))
    (fun o => x o.2) (fun o => prio o.2.1) hR fuel 1 m hC R
  have hRoots : ∀ c ∈ R, (P.data c).parent = none := by
    intro c hc
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hc
    rfl
  have hGraph := eager_book_terminal_iff P hg prio hOrder fuel m hf hCut R hRoots
  rw [show ((book (fun (o : Address Root g os L) => Catalog.catalog (nextCall o)) fuel
      (rootInput tags focus (1:ℝ))).run (fun o => x o.2 )).2 = _ from by simpa only [P,reordered,R,actualPresentation,rootInput,List.map_map,Function.comp_def] using hEq]
  simp [P,reordered,R,actualPresentation,physicalCall,rootCall] at hGraph
  refine hGraph.trans ?_
  constructor
  · rintro h r hr ⟨a,b⟩ hab
    exact h r hr a b hab
  · intro h r hr a b hab
    exact h r hr (a,b) hab

theorem iid_clocks_below_one {I : Type*} [Fintype I] :
    ∀ᵐ x ∂(Measure.pi (fun _ : I => clockMeasure)), ∀ i, x i < (1:ℝ) := by
  let U : Set (I → ℝ) := Set.univ.pi (fun _ : I => Iio (1:ℝ))
  have hU : MeasurableSet U := MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Iio)
  have hI : clockMeasure (Iio (1:ℝ)) = 1 := by
    have he : Iio (1:ℝ) ∩ Ioc (0:ℝ) 1 = Ioo (0:ℝ) 1 := by
      ext x
      simp only [Set.mem_inter_iff,Set.mem_Iio,Set.mem_Ioc,Set.mem_Ioo]
      constructor
      · exact fun h => ⟨h.2.1,h.1⟩
      · exact fun h => ⟨h.2,h.1,h.2.le⟩
    rw [clockMeasure,Measure.restrict_apply measurableSet_Iio,he,Real.volume_Ioo]
    norm_num
  have hm : (Measure.pi (fun _ : I => clockMeasure)) U = 1 := by
    change (Measure.pi (fun _ : I => clockMeasure)) (Set.univ.pi (fun _ : I => Iio (1:ℝ))) = 1
    rw [Measure.pi_pi]
    simp [hI]
  rw [ae_iff]
  have he : {x : I → ℝ | ¬∀ i, x i < (1:ℝ)} = Uᶜ := by
    ext x
    simp only [U,Set.mem_ofPred_eq,Set.mem_compl_iff,Set.mem_univ_pi,Set.mem_Iio]
  rw [he]
  rw [measure_compl hU (measure_ne_top _ _),measure_univ,hm,tsub_self]

section ActualBook

variable {J : Type u} [Fintype J] [DecidableEq J]

def terminalTest (u v : Nat) (tip : J → Nat) (H : Graph) : Bool := by
  classical
  exact decide (∀ r : Tags J, watchedEdge u v tip r ∈ H)

omit [DecidableEq J] in
theorem terminalTest_spec (u v : Nat) (tip : J → Nat) (H : Graph) :
    terminalTest u v tip H = true ↔ ∀ r : Tags J, watchedEdge u v tip r ∈ H := by
  simp [terminalTest]

omit [DecidableEq J] in
theorem actual_positive_mass_eq_rank_graph
    (hinit : ∀ T ∈ os, Eligible g T) (hg : g.Nodup)
    (e : Fin m ≃ OfferType os)
    (fuel : ℕ) (hf : m ≤ fuel)
    (u v : Nat) (tip : J → Nat) (hBook : ∀ r, watchedEdge u v tip r ∈ g.toFinset) :
    (Measure.pi (fun _ : OfferType os => clockMeasure))
      {x : OfferType os → ℝ |
        ((book (fun (o : Address (Tags J) g os L) => Catalog.catalog (nextCall o)) fuel
          (rootInput allTags (realRootFocus u v tip hBook) (1:ℝ))).run (fun o => x o.2)).2 = true}
      = PriorityClockLaw.clockMeasure clockMeasure
          (RemovalTerminalLaw.graphRankEvent e g Subtype.val (terminalTest u v tip)) := by
  classical
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  have hm : m = Fintype.card (OfferType os) := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  subst m
  apply measure_congr
  filter_upwards [PriorityClockLaw.ae_injective (I:=OfferType os) clockMeasure,
    iid_clocks_below_one (I:=OfferType os)] with x hx hOne


  rw [RemovalTerminalLaw.mem_graphRankEvent]
  obtain ⟨f,hf'⟩ := PriorityClockLaw.exists_chamber hx
  have hEvaluate (q : Fin (Fintype.card (OfferType os)) ≃ OfferType os) (hQ : x ∈ PriorityClockLaw.chamber q) :
      ((book (fun (o : Address (Tags J) g os L) => Catalog.catalog (nextCall o)) fuel
        (rootInput allTags (realRootFocus u v tip hBook) (1:ℝ))).run (fun o => x o.2)).2 = true
        ↔ terminalTest u v tip (RemovalTerminalLaw.terminalGraph g Subtype.val q) = true := by
    rw [actual_clock_book_on_chamber hinit hg q x hQ hOne fuel hf,
      terminalTest_spec]
    have hFocus (r : Tags J) : physicalFocus (realRootFocus u v tip hBook r) =
        {watchedEdge u v tip r} := by simp [realRootFocus,physicalFocus]
    simp [RemovalTerminalLaw.terminalGraph,hFocus,allTags]
  constructor
  · intro h
    exact ⟨f,hf',(hEvaluate f hf').mp h⟩
  · rintro ⟨q,hq,ht⟩
    exact (hEvaluate q hq).mpr ht

/-- The normalized measured marked loss transfers to the actual
ranked terminal graph, not just to a private computational model.
The remaining use of the handoff tracking is solely to bound the
explicit finite marked budget averaged over the prefix hosts. -/
theorem ranked_terminal_book_lower
    (hinit : ∀ T ∈ os, Eligible g T) (hg : g.Nodup)
    (e : Fin m ≃ OfferType os)
    (u v : Nat) (huv : u ≠ v) (tip : J → Nat)
    (hInj : Function.Injective tip) (away : ∀ i, tip i ≠ u ∧ tip i ≠ v)
    (hBook : ∀ r, watchedEdge u v tip r ∈ g.toFinset)
    (fuel d n : ℕ) (hf : fuel ≤ L) (hfRank : m ≤ fuel+1)
    (hVert : ∀ T ∈ os, ∀ x ∈ faceVerts T, x < n)
    (hKeep : ∀ i : ConcreteBlocks.Owner (Tags J) os,
      FirstKeep.law (g:=g) (L:=L) i
        (ConcreteBlocks.blockKeep allTags (realRootFocus u v tip hBook) fuel 1 i) ≠ 0)
    (budget : ℝ≥0∞) (hb : budget ≤ 1)
    (hBudget :
      let ν := ContinuousConditioning.afterAll
        (fun i : ConcreteBlocks.Owner (Tags J) os => FirstKeep.law (g:=g) (L:=L) i)
        (ConcreteBlocks.blockKeep allTags (realRootFocus u v tip hBook) fuel 1)
      ∑ r : Tags J, ∑ s : Tags J,
        ν (markedPairEvent u v huv tip hInj away hBook r s (fuel+1) d n
            (Nat.succ_le_succ hf) 1) ≤ budget) :
    ((Measure.pi (fun i : ConcreteBlocks.Owner (Tags J) os =>
        FirstKeep.law (g:=g) (L:=L) i))
      (ContinuousConditioning.allKeep (ConcreteBlocks.blockKeep allTags
        (realRootFocus u v tip hBook) fuel 1))).toReal * (1-budget.toReal) ≤
    CodegreeMomentAssembly.prob (RemovalTerminalLaw.rankOutcomeLaw e)
      (fun rank => terminalTest u v tip (RemovalTerminalLaw.terminalGraph g Subtype.val rank)) := by
  classical
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  have h := MarkedLoss.shared_book_lower_of_marked_budget u v huv tip hInj away hBook hinit
    fuel d n hf 1 hVert hKeep budget hBudget
  rw [actual_positive_mass_eq_rank_graph hinit hg e (fuel+1) hfRank u v tip hBook] at h
  let : IsProbabilityMeasure (PriorityClockLaw.clockMeasure (I:=OfferType os) clockMeasure) := by
    unfold PriorityClockLaw.clockMeasure
    infer_instance
  have ht := ENNReal.toReal_mono (measure_ne_top _ _) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_sub_of_le hb ENNReal.one_ne_top,ENNReal.toReal_one] at ht
  rw [RemovalTerminalLaw.outcome_prob_eq_clock e clockMeasure]
  exact ht

end ActualBook

end
end JSP960.BookSingleSurvival.RealRankBridge

