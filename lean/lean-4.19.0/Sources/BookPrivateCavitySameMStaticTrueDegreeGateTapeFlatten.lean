module

public import BookPrivateCavitySameMStaticTrueDegreeGateProductClock
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
variable {E T : Type} [DecidableEq T]

def Catalog.GatedTapeIndex (C : Catalog (E := E) (T := T)) : ℕ→E→Option T→Type
  | 0,_,_ => PEmpty
  | n+1,e,p => Σ a : C.privateOffers e p,
    Option (C.GatedTapeIndex n (C.left e a.1) (some a.1) ⊕
      C.GatedTapeIndex n (C.right e a.1) (some a.1))

instance Catalog.gatedTapeIndexFinite (C : Catalog (E := E) (T := T)) :
    ∀ n e p,Fintype (C.GatedTapeIndex n e p)
  | 0,_,_ => inferInstanceAs (Fintype PEmpty)
  | n+1,e,p => by
    letI (a : C.privateOffers e p) := C.gatedTapeIndexFinite n (C.left e a.1) (some a.1)
    letI (a : C.privateOffers e p) := C.gatedTapeIndexFinite n (C.right e a.1) (some a.1)
    change Fintype (Σ a : C.privateOffers e p,
      Option (C.GatedTapeIndex n (C.left e a.1) (some a.1) ⊕
        C.GatedTapeIndex n (C.right e a.1) (some a.1)))
    infer_instance

def Catalog.gatedTapeTag (C : Catalog (E := E) (T := T)) :
    ∀ n e p,C.GatedTapeIndex n e p→T
  | 0,_,_,a=>PEmpty.elim a
  | n+1,e,p,a=>by
    change (Σ a : C.privateOffers e p, Option
      (C.GatedTapeIndex n (C.left e a.1) (some a.1) ⊕
       C.GatedTapeIndex n (C.right e a.1) (some a.1))) at a
    exact match a with
    | ⟨q,none⟩=>q.1
    | ⟨q,some (.inl l)⟩=>C.gatedTapeTag n (C.left e q.1) (some q.1) l
    | ⟨q,some (.inr r)⟩=>C.gatedTapeTag n (C.right e q.1) (some q.1) r

def Catalog.flattenGatedTape (C : Catalog (E := E) (T := T)) :
    ∀ n e p,C.PrivateTape n e p→C.GatedTapeIndex n e p→ℝ
  | 0,_,_,_,a=>PEmpty.elim a
  | n+1,e,p,x,a=>by
    change (Σ a : C.privateOffers e p, Option
      (C.GatedTapeIndex n (C.left e a.1) (some a.1) ⊕
       C.GatedTapeIndex n (C.right e a.1) (some a.1))) at a
    exact match a with
    | ⟨q,none⟩=>(x q).1
    | ⟨q,some (.inl l)⟩=>C.flattenGatedTape n (C.left e q.1) (some q.1) (x q).2.1 l
    | ⟨q,some (.inr r)⟩=>C.flattenGatedTape n (C.right e q.1) (some q.1) (x q).2.2 r

theorem measurable_flatten_gated_tape (C : Catalog (E := E) (T := T)) (n : ℕ) :
    ∀ e p,Measurable (C.flattenGatedTape n e p) := by
  induction n with
  | zero =>
    intro e p
    apply measurable_pi_lambda
    intro a
    exact PEmpty.elim a
  | succ n ih =>
    intro e p
    apply measurable_pi_lambda
    rintro ⟨q,_|s⟩
    · exact measurable_fst.comp (measurable_pi_apply q)
    · rcases s with l|r
      · exact (measurable_pi_apply l).comp ((ih _ _).comp
          (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply q))))
      · exact (measurable_pi_apply r).comp ((ih _ _).comp
          (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply q))))

/-- The recursive independent-child tape, flattened onto its exact
finite occurrence indices, has the product clock measure. Each clock's
measure depends only on its physical offer label. -/
theorem gated_tape_flatten_measure (C : Catalog (E := E) (T := T)) (μ : T→Measure ℝ)
    [∀ q,IsProbabilityMeasure (μ q)] (n : ℕ) :
    ∀ e p, MeasurePreserving (C.flattenGatedTape n e p) (C.gatedTapeLaw μ n e p)
      (Measure.pi (fun i=>μ (C.gatedTapeTag n e p i))) := by
  induction n with
  | zero =>
    intro e p
    refine ⟨measurable_flatten_gated_tape C 0 e p,?_⟩
    symm
    apply Measure.pi_eq
    intro S hS
    have hE : (univ.pi S : Set (C.GatedTapeIndex 0 e p→ℝ))=univ := by
      ext x
      simp only [Set.mem_pi,Set.mem_univ,forall_true_left,iff_true]
      intro a
      exact PEmpty.elim a
    rw [hE,Measure.map_apply (measurable_flatten_gated_tape C 0 e p) MeasurableSet.univ]
    letI : IsEmpty (C.GatedTapeIndex 0 e p) := ⟨fun i=>PEmpty.elim i⟩
    simp
  | succ n ih =>
    intro e p
    refine ⟨measurable_flatten_gated_tape C (n+1) e p,?_⟩
    symm
    apply Measure.pi_eq
    intro S hS
    let AL (q : C.privateOffers e p) := univ.pi (fun a=>S ⟨q,some (.inl a)⟩)
    let AR (q : C.privateOffers e p) := univ.pi (fun a=>S ⟨q,some (.inr a)⟩)
    let BL (q : C.privateOffers e p) := C.flattenGatedTape n (C.left e q.1) (some q.1) ⁻¹' AL q
    let BR (q : C.privateOffers e p) := C.flattenGatedTape n (C.right e q.1) (some q.1) ⁻¹' AR q
    let SS (q : C.privateOffers e p) := S ⟨q,none⟩ ×ˢ (BL q ×ˢ BR q)
    have hE : C.flattenGatedTape (n+1) e p ⁻¹' univ.pi S=univ.pi SS := by
      ext x
      constructor
      · intro H
        have H' (i : C.GatedTapeIndex (n+1) e p) : C.flattenGatedTape (n+1) e p x i∈S i :=
          H i (Set.mem_univ _)
        intro q _
        exact ⟨H' ⟨q,none⟩,fun a _=>H' ⟨q,some (.inl a)⟩,fun a _=>H' ⟨q,some (.inr a)⟩⟩
      · intro H i _
        rcases i with ⟨q,_|s⟩
        · exact (H q (Set.mem_univ _)).1
        · rcases s with l|r
          · exact (H q (Set.mem_univ _)).2.1 l (Set.mem_univ _)
          · exact (H q (Set.mem_univ _)).2.2 r (Set.mem_univ _)
    rw [Measure.map_apply (measurable_flatten_gated_tape C (n+1) e p)
      (MeasurableSet.pi (Set.to_countable _) (fun i _=>hS i)),hE]
    let μB (q : C.privateOffers e p) := C.gatedBranchLaw μ n e q.1
    letI : ∀ q,SigmaFinite (μB q) := fun q=>by dsimp only [μB]; infer_instance
    change (Measure.pi μB) (univ.pi SS) =
      ∏ i : Σ q : C.privateOffers e p, Option (C.GatedTapeIndex n (C.left e q.1) (some q.1) ⊕
        C.GatedTapeIndex n (C.right e q.1) (some q.1)), μ (C.gatedTapeTag (n+1) e p i) (S i)
    rw [Measure.pi_pi,Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro q _
    dsimp only [μB,Catalog.gatedBranchLaw]
    rw [show SS q = S ⟨q,none⟩ ×ˢ (BL q ×ˢ BR q) from rfl,Measure.prod_prod,Measure.prod_prod]
    have hL : MeasurableSet (AL q) := MeasurableSet.pi (Set.to_countable _) (fun i _=>hS _)
    have hR : MeasurableSet (AR q) := MeasurableSet.pi (Set.to_countable _) (fun i _=>hS _)
    have HL := (ih (C.left e q.1) (some q.1))
    have HR := (ih (C.right e q.1) (some q.1))
    have hEqL : C.gatedTapeLaw μ n (C.left e q.1) (some q.1) (BL q) =
        ∏ i, μ (C.gatedTapeTag n (C.left e q.1) (some q.1) i) (S ⟨q,some (.inl i)⟩) := by
      change (C.gatedTapeLaw μ n (C.left e q.1) (some q.1)) (C.flattenGatedTape n (C.left e q.1) (some q.1) ⁻¹' AL q) = _
      rw [←Measure.map_apply HL.measurable hL,HL.map_eq]
      exact Measure.pi_pi _ _
    have hEqR : C.gatedTapeLaw μ n (C.right e q.1) (some q.1) (BR q) =
        ∏ i, μ (C.gatedTapeTag n (C.right e q.1) (some q.1) i) (S ⟨q,some (.inr i)⟩) := by
      change (C.gatedTapeLaw μ n (C.right e q.1) (some q.1)) (C.flattenGatedTape n (C.right e q.1) (some q.1) ⁻¹' AR q) = _
      rw [←Measure.map_apply HR.measurable hR,HR.map_eq]
      exact Measure.pi_pi _ _
    rw [hEqL,hEqR,Fintype.prod_option,Fintype.prod_sum_type]
    rfl
end
end JSP960.BookPrivateCavity
