module

public import CriticalQueryTrueResidualSimplePathsNativeRates
public import CriticalQueryTrueResidualSimplePathsBookRates
@[expose] public section

/-! All rates of the literal packed kernel are the rates of the
continuous private scout with its true abort cost, plus a single
private mesh comparison. -/
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset MeasureTheory CriticalQuery CriticalQuery.Predictable CriticalQuery.Reference
open CriticalQuery.FixedSample
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookSingleSurvival Catalog Visits PreparedCalibration Eager Replay
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {os : List Offer} {L : ℕ} {A : Type*}
attribute [local instance] p3NativeRatesAddressEq
local instance (O : Type*) : DecidableEq (Event O) := Classical.decEq _
local instance (r m : ℕ) : DecidableEq (P3DriverRecord g os L r m) := Classical.decEq _

private theorem p3_checked_decidable_congr {I : Type} {V : Type*} [LinearOrder V]
    (d d' : DecidableEq ((OfferType os)⊕(I×Address (Fin 3) g os L)))
    (i : I) (cs : List (Call (Fin 3) g os L)) (f J : ℕ) (t : V)
    (T : Finset ((OfferType os)⊕(I×Address (Fin 3) g os L))) (z : Address (Fin 3) g os L→V) :
    @p3PlanChecked (Fin 3) I g os L V _ d i cs f J t T z =
      @p3PlanChecked (Fin 3) I g os L V _ d' i cs f J t T z := by
  have e : d=d' := Subsingleton.elim _ _
  subst d'
  rfl

set_option maxHeartbeats 950000 in
theorem p3_driver_rates_from_book_and_averaged_abort {R m : ℕ} [Fintype A] [DecidableEq A]
    (live : A→Prop) [DecidablePred live] (focus : A→Fin 3→Finset (HostEdge g)) (fuel J M : ℕ)
    (h : List (A×P3DriverRecord g os L R m)) (S : Finset A) (hS : S.Nonempty)
    (hlive : ∀ a∈S,live a)
    {q δ err debt : ℝ}
    (hmass : ∀ a∈S,
      let μ := Measure.pi (fun _ : Address (Fin 3) g os L=>clockMeasure)
      let P := (μ {x|((book (fun o=>catalog (nextCall o)) fuel
        (rootInput (List.ofFn (id : Fin 3→Fin 3)) (focus a) (1:ℝ))).run x).2=true}).toReal
      (1-4*err)*q^3≤P ∧ P≤(1+4*err)*q^3)
    (hCost : let μ := Measure.pi (fun _ : Address (Fin 3) g os L=>clockMeasure)
      let h' := p3DriverEffectiveHistory ((J+3)*(2*M)) h
      let i := p3DriverIndex R h'.length
      let T := p3DriverHistoryKeys h'
      (∑ a∈S,(μ {z | p3PlanChecked i (p3PlanCalls (focus a)) fuel J (1:ℝ) T z=none}).toReal)/(S.card:ℝ)≤debt)
    (hSlack : 4*err*q^3+debt+(Fintype.card (Address (Fin 3) g os L):ℝ)^2/(m+1:ℝ)≤δ*q^3) :
    (1-δ)*q^3≤probability (join (uniformRootLaw S hS) (p3DriverPrivate live (fun a=>p3PlanCalls (focus a)) fuel J M h))
      (fun z=>degreeLowerCertificate z.2.2=true) ∧
    probability (join (uniformRootLaw S hS) (p3DriverPrivate live (fun a=>p3PlanCalls (focus a)) fuel J M h))
      (fun z=>degreeUpperCertificate z.2.2=true)≤(1+δ)*q^3 := by
  classical
  let μ := Measure.pi (fun _ : Address (Fin 3) g os L=>clockMeasure)
  let h' := p3DriverEffectiveHistory ((J+3)*(2*M)) h
  let i := p3DriverIndex R h'.length
  let T := p3DriverHistoryKeys h'
  let ε := (Fintype.card (Address (Fin 3) g os L):ℝ)^2/(m+1:ℝ)
  let bad (a : A) := (μ {z | p3PlanChecked i (p3PlanCalls (focus a)) fuel J (1:ℝ) T z=none}).toReal
  let K := p3DriverPrivate live (fun a=>p3PlanCalls (focus a)) fuel J M h
  let δS := (S.card:ℝ)
  have hDS : 0<δS := by dsimp only [δS]; exact_mod_cast card_pos.mpr hS
  have hLower (a : A) (ha : a∈S) :
      (1-4*err)*q^3-bad a-ε≤probability (K a) (fun z=>degreeLowerCertificate z.2=true) := by
    have hh := (p3_grid_book_certificate i (focus a) fuel J m T q err (hmass a ha)).1
    have he := p3_driver_private_test_eq live (fun a=>p3PlanCalls (focus a)) fuel J M h a (hlive a ha) (·=some true)
    have hTest : (fun z : P3DriverRecord g os L R m=>degreeLowerCertificate z.2=true)=(fun z=>z.2=some true) := by
      funext z
      simp [degreeLowerCertificate]
    rw [hTest,he]
    dsimp only [bad,ε,i,T,h'] at *
    have hd : (@p3NativeRatesAddressEq g os L) =
        (show DecidableEq (Address (Fin 3) g os L) from fun a b=>instDecidableEqProd a b) :=
      Subsingleton.elim _ _
    let C (d : DecidableEq (Address (Fin 3) g os L)) :=
      @probability _ (@Pi.instFintype _ _ d _ _) (@gridLaw (Address (Fin 3) g os L) _ d m)
        (fun z=>p3PlanChecked (p3DriverIndex R (p3DriverEffectiveHistory ((J+3)*(2*M)) h).length)
          (p3PlanCalls (focus a)) fuel J (Fin.last (m+1))
          (p3DriverHistoryKeys (p3DriverEffectiveHistory ((J+3)*(2*M)) h))
            (fun o=>Fin.castSucc (z o))=some true)
    have hGrid : C p3NativeRatesAddressEq = C (fun a b=>instDecidableEqProd a b) := congrArg C hd
    dsimp only [C] at hGrid
    rw [hGrid]
    convert hh using 4
    try rfl
    all_goals exact p3_checked_decidable_congr _ _ _ _ _ _ _ _ _
  have hUpper (a : A) (ha : a∈S) :
      probability (K a) (fun z=>degreeUpperCertificate z.2=true)≤(1+4*err)*q^3+bad a+ε := by
    have hh := (p3_grid_book_certificate i (focus a) fuel J m T q err (hmass a ha)).2
    have he := p3_driver_private_test_eq live (fun a=>p3PlanCalls (focus a)) fuel J M h a (hlive a ha) (·≠some false)
    have hTest : (fun z : P3DriverRecord g os L R m=>degreeUpperCertificate z.2=true)=(fun z=>z.2≠some false) := by
      funext z
      simp [degreeUpperCertificate]
    rw [hTest,he]
    dsimp only [bad,ε,i,T,h'] at *
    have hd : (@p3NativeRatesAddressEq g os L) =
        (show DecidableEq (Address (Fin 3) g os L) from fun a b=>instDecidableEqProd a b) :=
      Subsingleton.elim _ _
    let C (d : DecidableEq (Address (Fin 3) g os L)) :=
      @probability _ (@Pi.instFintype _ _ d _ _) (@gridLaw (Address (Fin 3) g os L) _ d m)
        (fun z=>p3PlanChecked (p3DriverIndex R (p3DriverEffectiveHistory ((J+3)*(2*M)) h).length)
          (p3PlanCalls (focus a)) fuel J (Fin.last (m+1))
          (p3DriverHistoryKeys (p3DriverEffectiveHistory ((J+3)*(2*M)) h))
            (fun o=>Fin.castSucc (z o))≠some false)
    have hGrid : C p3NativeRatesAddressEq = C (fun a b=>instDecidableEqProd a b) := congrArg C hd
    dsimp only [C] at hGrid
    rw [hGrid]
    convert hh using 4
    try rfl
    all_goals exact p3_checked_decidable_congr _ _ _ _ _ _ _ _ _
  have hF (b : ℝ) : (∑ _∈S,b)/δS=b := by
    simp only [sum_const,nsmul_eq_mul,←show δS=(S.card:ℝ) from rfl]
    field_simp
  constructor
  · rw [degree_seed_law_average S hS K (fun z=>degreeLowerCertificate z.2=true)]
    have hh := div_le_div_of_nonneg_right (sum_le_sum hLower) hDS.le
    change (∑ a∈S,((1-4*err)*q^3-bad a-ε))/δS≤_ at hh
    rw [sum_sub_distrib,sum_sub_distrib,sub_div,sub_div,hF,hF] at hh
    dsimp only at hCost
    change (∑ a∈S,bad a)/δS≤debt at hCost
    change 4*err*q^3+debt+ε≤δ*q^3 at hSlack
    linarith
  · rw [degree_seed_law_average S hS K (fun z=>degreeUpperCertificate z.2=true)]
    have hh := div_le_div_of_nonneg_right (sum_le_sum hUpper) hDS.le
    change _≤(∑ a∈S,((1+4*err)*q^3+bad a+ε))/δS at hh
    rw [sum_add_distrib,sum_add_distrib,add_div,add_div,hF,hF] at hh
    dsimp only at hCost
    change (∑ a∈S,bad a)/δS≤debt at hCost
    change 4*err*q^3+debt+ε≤δ*q^3 at hSlack
    linarith

#print axioms p3_driver_rates_from_book_and_averaged_abort
end
end JSP960.TerminalDegreeAdaptive.ManySpines

