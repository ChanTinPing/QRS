module

public import SATEnergyRoundedWordFactory
public import SATEnergyOrdinaryRoundedRows
public import SATEnergyProfileFloorCore
@[expose] public section

/-! Prove the positive profile inequality on the same
explicit rounded integer factory, before importing any actual marked law
or continuous-measure projection. -/

noncomputable section
open scoped Classical BigOperators Topology
open Finset Filter Response.ER Response.SATGraph
namespace Response.SATModel.CensusReturn

open EnergyBridge
open Response.Regular

/-- Count the literal signed positions of one row. Definitionally the
same filter cardinal as the profile of a marked word. -/
def retainedPortProfile {A : Type} (s : A → Bool) (w : CountedReport A) (b : Bool) : ℕ :=
  (univ.filter (fun i : Fin w.1 => s (w.2 i) = b)).card

private theorem retainedPortProfile_degree {A : Type} (s : A → Bool) (w : CountedReport A) :
    degree (retainedPortProfile s w) = w.1 := by
  have h : (fun i : Fin w.1 => s (w.2 i) = true) =
      (fun i => ¬s (w.2 i) = false) := by
    funext i
    cases s (w.2 i) <;> simp
  rw [degree, Fintype.sum_bool, add_comm]
  simp only [retainedPortProfile, h, Finset.card_filter_add_card_filter_not,
    Finset.card_univ, Fintype.card_fin]

/-- Shape's count and the physical signed owner count use the same
literal port fibre. Keep this tiny conversion local: the complete
repeated-census module is not a dependency of the open-factory path. -/
private theorem inventory_shape_eq_signedOwner {n m : ℕ} (v : Inventory n m) (x : Fin n) :
    shape v x = signedOwnerProfile v x := by
  funext b
  exact Nat.card_eq_fintype_card.symm

section IntegerProfiles

variable {A C V : Type} [Fintype A] [Fintype C] [Fintype V]

/-- The named physical macro inventory uses the same numbering as the
existing fitted integer factory. It is not a new sampler. -/
private def retainedWordInventory
    (clauseCount : C → ℕ) (clauseWord : C → CountedReport A)
    (h3 : ∀ c, (clauseWord c).1 = 3)
    (varCount : V → ℕ) (varWord : V → CountedReport A)
    (S : Finset (VariableRows varCount))
    (hIso : ∀ r ∈ S, varRowDegree varCount varWord r = 0)
    (hBal : ∀ a, (∑ t, clauseCount t * finitePortCount (clauseWord t) a) =
      ∑ t, varCount t * finitePortCount (varWord t) a)
    (s : A → Bool) : Inventory (Fintype.card (RetainedRows S)) (integerMacroCount clauseCount) :=
  inventoryOfBalancedWords (retainedDegree S (varRowDegree varCount varWord))
    (clauseTableColour clauseCount clauseWord h3) (retainedTableColour varCount varWord S) s
    (fittedWordColours_balance clauseCount clauseWord h3 varCount varWord S hIso hBal)

omit [Fintype A] in
private theorem retainedWordInventory_shape
    (clauseCount : C → ℕ) (clauseWord : C → CountedReport A)
    (h3 : ∀ c, (clauseWord c).1 = 3)
    (varCount : V → ℕ) (varWord : V → CountedReport A)
    (S : Finset (VariableRows varCount))
    (hIso : ∀ r ∈ S, varRowDegree varCount varWord r = 0)
    (hBal : ∀ a, (∑ t, clauseCount t * finitePortCount (clauseWord t) a) =
      ∑ t, varCount t * finitePortCount (varWord t) a)
    (s : A → Bool) (r : RetainedRows S) :
    shape (retainedWordInventory clauseCount clauseWord h3 varCount varWord S hIso hBal s)
      (Fintype.equivFin (RetainedRows S) r) = retainedPortProfile s (varWord r.val.1) := by
  funext b
  rw [inventory_shape_eq_signedOwner, retainedWordInventory,
    inventoryOfBalancedWords_signedOwnerProfile]
  let ρ := retainedDegree S (varRowDegree varCount varWord)
  let e : {q : OrderedVariablePorts ρ //
      q.1 = r ∧ s (retainedTableColour varCount varWord S q) = b} ≃
      {i : Fin (varWord r.val.1).1 // s ((varWord r.val.1).2 i) = b} :=
    { toFun := by
        rintro ⟨⟨v,i⟩,hv,hi⟩
        change v = r at hv
        subst v
        exact ⟨i,hi⟩
      invFun := fun i => ⟨⟨r,i.val⟩,rfl,i.property⟩
      left_inv := by
        rintro ⟨⟨v,i⟩,hv,hi⟩
        change v = r at hv
        subst v
        rfl
      right_inv := by
        intro i
        rfl }
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, retainedPortProfile] using Nat.card_congr e
private theorem card_adjust {n : ℕ} {X : Type} {i j : Fintype X}
    (h : n ≤ @Fintype.card X i) : n ≤ @Fintype.card X j :=
  h.trans_eq (@Fintype.card_congr _ _ i j (Equiv.refl _))


set_option maxHeartbeats 1100000 in
/-- Only positive-degree floor rows are injected. The inr singleton
deficit rows need not be compared to the pre-cut variable law. -/
private theorem floor_profile_le_actual_retained
    (N : ℕ) (v : V → CountedReport A) (c : C → CountedReport A)
    (pv : V → ℝ) (pc : C → ℝ) (h3 : ∀ t, (c t).1 = 3)
    (S : Finset (VariableRows (positiveRoundedVariableCount N v c pv pc)))
    (hIso : ∀ r ∈ S, varRowDegree (positiveRoundedVariableCount N v c pv pc)
      (appendedSingletonRows v) r = 0)
    (hBal : ∀ a, (∑ t, typedCeil N pc t * finitePortCount (c t) a) =
      ∑ t, positiveRoundedVariableCount N v c pv pc t * finitePortCount (appendedSingletonRows v t) a)
    (s : A → Bool) (a : Shape) (ha : 0 < degree a) :
    coarseRowCount (fun w => retainedPortProfile s (v w)) (typedFloor N pv) a ≤
      histogram (shape (retainedWordInventory (typedCeil N pc) c h3
        (positiveRoundedVariableCount N v c pv pc) (appendedSingletonRows v) S hIso hBal s)) a := by
  let _ : DecidableEq (V ⊕ A) := Classical.typeDecidableEq _
  let count := positiveRoundedVariableCount N v c pv pc
  let words := appendedSingletonRows v
  let J := retainedWordInventory (typedCeil N pc) c h3 count words S hIso hBal s
  let A₀ := {w : V // retainedPortProfile s (v w) = a}
  let U := Σ w : A₀, Fin (typedFloor N pv w.val)
  let addr : U → VariableRows count := fun w => ⟨Sum.inl w.1.val,w.2⟩
  have live (w : U) : addr w ∉ S := by
    intro hw
    have hz := hIso (addr w) hw
    change (v w.1.val).1 = 0 at hz
    have he := retainedPortProfile_degree s (v w.1.val)
    rw [w.1.property, hz] at he
    exact (Nat.ne_of_gt ha) he
  let addr' : U → RetainedRows S := fun w => ⟨addr w,live w⟩
  let f : U → Fin (Fintype.card (RetainedRows S)) :=
    fun w => Fintype.equivFin (RetainedRows S) (addr' w)
  have profile (w : U) : shape J (f w) = a :=
    (retainedWordInventory_shape (typedCeil N pc) c h3 count words S hIso hBal s (addr' w)).trans
      w.1.property
  have hf : Function.Injective f := by
    intro x y h
    have h' : addr x = addr y := congrArg Subtype.val
      ((Fintype.equivFin (RetainedRows S)).injective h)
    rcases x with ⟨⟨x,hx⟩,i⟩
    rcases y with ⟨⟨y,hy⟩,j⟩
    have hxy : x = y := Sum.inl.inj (congrArg Sigma.fst h')
    subst y
    change (⟨Sum.inl x,i⟩ : VariableRows count) = ⟨Sum.inl x,j⟩ at h'
    have hij : i = j := by cases h'; rfl
    subst j
    rfl
  have hh := profile_floor_count_le_of_embedding (typedFloor N pv)
    (fun w => retainedPortProfile s (v w)) (shape J) a ⟨f,hf⟩ profile
  unfold histogram
  exact (card_adjust hh)

/-- The deterministic lower comparison lives on the same actual
factory constructor as the repair and score interfaces. -/
theorem roundedFactory_short_of_floor
    (N : ℕ) (v : V → CountedReport A) (c : C → CountedReport A)
    (pv : V → ℝ) (pc : C → ℝ) [NeZero (integerMacroCount (typedCeil N pc))]
    (hv : ∀ t, 0 ≤ pv t) (hc : ∀ t, 0 ≤ pc t) (h3 : ∀ t, (c t).1 = 3)
    (hReal : ∀ a, realLeftSlots pv (fun t a => finitePortCount (v t) a) a =
      realRightSlots pc (fun t a => finitePortCount (c t) a) a)
    {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hSlack :
      let p := Fintype.card (VariableRows (positiveRoundedVariableCount N v c pv pc))
      p - fittingPopulation α p (integerMacroCount (typedCeil N pc)) ≤
        (Finset.univ.filter (fun x =>
          varRowDegree (positiveRoundedVariableCount N v c pv pc) (appendedSingletonRows v) x = 0)).card)
    (s : A → Bool) (a : Shape) (ha : 0 < degree a)
    (hclose : shapeLaw α a -
      (coarseRowCount (fun w => retainedPortProfile s (v w)) (typedFloor N pv) a : ℝ) /
        integerMacroCount (typedCeil N pc) * α < ε) :
    ∀ᶠ t : ℕ in atTop,
      (fittedPaperFactoryOfRoundedWords N v c pv pc hv hc h3 hReal hα hSlack s).short t a ≤ ε := by
  let _ : DecidableEq (V ⊕ A) := Classical.typeDecidableEq _
  let count := positiveRoundedVariableCount N v c pv pc
  let words := appendedSingletonRows v
  let D := varRowDegree count words
  let p := Fintype.card (VariableRows count)
  let m := integerMacroCount (typedCeil N pc)
  let hS := exists_fitted_isolate_deletion D m α hSlack
  let S := Classical.choose hS
  have hIso : ∀ r ∈ S, D r = 0 := (Classical.choose_spec hS).1
  have hfit : (Nat.card (RetainedRows S) : ℝ) * α ≤ m := by
    rw [(Classical.choose_spec hS).2]
    exact fittingPopulation_fitted hα p m
  let hBal := roundedWordRates_balance N v c pv pc hv hc hReal
  let J := retainedWordInventory (typedCeil N pc) c h3 count words S hIso hBal s
  let F := fittedPaperFactoryOfIntegerWords (typedCeil N pc) c h3 count words hα S hIso hBal hfit s
  have hcount :
      (coarseRowCount (fun w => retainedPortProfile s (v w)) (typedFloor N pv) a : ℝ) ≤
        histogram (shape J) a := by
    exact_mod_cast floor_profile_le_actual_retained N v c pv pc h3 S hIso hBal s a ha
  have hfit' : (Fintype.card (RetainedRows S) : ℝ) * α ≤ F.u := by
    change (Fintype.card (RetainedRows S) : ℝ) * α ≤ m
    rw [← Nat.card_eq_fintype_card]
    exact hfit
  -- This is the only substantive definitional-identity seam: unfold
  -- fittedPaperFactoryOfIntegerWords to paperFactoryOfBalancedWords,
  -- then repeatedWordFactory, preserving the same chosen retained rows.
  have hAssign (t : ℕ) (x : F.Tag t) :
      F.assign t x = repeatedInventory (repeat_fits_population hα
        (Fintype.card (RetainedRows S)) F.u t hfit') J := by
    rfl
  change ∀ᶠ t : ℕ in atTop, F.short t a ≤ ε
  refine paperFactory_profile_from_macro hα F J hfit' hAssign a hε ?_
  change shapeLaw α a - (histogram (shape J) a : ℝ) / m * α < ε
  exact (sub_le_sub_left
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcount (Nat.cast_nonneg m)) hα.le)
    _).trans_lt hclose

end IntegerProfiles

end Response.SATModel.CensusReturn
