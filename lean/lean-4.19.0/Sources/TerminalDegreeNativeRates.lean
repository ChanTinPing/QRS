module

public import TerminalDegreeNativePathLaw
public import TerminalDegreeCensoredIndicators
@[expose] public section

/-! All rates of the literal packed kernel are the rates of the
continuous private scout with its true abort cost, plus a single
private mesh comparison. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset MeasureTheory CriticalQuery CriticalQuery.Predictable CriticalQuery.Reference
open CriticalQuery.FixedSample
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookSingleSurvival Catalog Visits PreparedCalibration
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {os : List Offer} {L : ℕ} {A : Type*}
local instance : DecidableEq (Address Unit g os L) := Classical.decEq _
local instance (O : Type*) : DecidableEq (Event O) := Classical.decEq _
local instance (r m : ℕ) : DecidableEq (DegreeDriverRecord g os L r m) := Classical.decEq _

set_option maxHeartbeats 950000 in
theorem degree_driver_private_test_eq {R m : ℕ}
    (live : A→Prop) [DecidablePred live] (c : A→Call Unit g os L) (fuel J M : ℕ)
    (h : List (A×DegreeDriverRecord g os L R m)) (a : A) (ha : live a)
    (test : Option Bool→Prop) :
    let h' := degreeDriverEffectiveHistory ((J+1)*(2*M)) h
    let i := degreeDriverIndex R h'.length
    let S := degreeDriverHistoryKeys h'
    probability (degreeDriverPrivate live c fuel J M h a) (fun z=>test z.2)=
      probability (gridLaw m) (fun z : Address Unit g os L→Fin (m+1)=>
        test (degreeScoutChecked i (c a) fuel J (Fin.last (m+1)) S (fun o=>Fin.castSucc (z o)))) := by
  classical
  dsimp only
  let h' := degreeDriverEffectiveHistory ((J+1)*(2*M)) h
  let i := degreeDriverIndex R h'.length
  let S := degreeDriverHistoryKeys h'
  let P := gridLaw (E:=DegreeDriverEvent g os L R) m
  let re (x : Address Unit g os L) : DegreeDriverEvent g os L R := (i,Event.read x)
  let test' (z : Address Unit g os L→Fin (m+1)) :=
    test (degreeScoutChecked i (c a) fuel J (Fin.last (m+1)) S (fun o=>Fin.castSucc (z o)))
  have hi : Function.Injective re := fun a b h=>Event.read.inj (congrArg Prod.snd h)
  have hLaw : mapLaw P (fun z x=>z (re x))=gridLaw m :=
    degree_finite_iid_reindex re hi (fun _=>uniformFinite (Fin (m+1)))
  have hz (z : DegreeDriverEvent g os L R→Fin (m+1)) :
      (degreePackedRecord degreeDriverKey id (degreeTaggedCap J) z (degreeDriverProgram live c fuel h' a) S).2 =
        degreeScoutChecked i (c a) fuel J (Fin.last (m+1)) S (fun o=>Fin.castSucc (z (re o))) := by
    change (degreeLogEval degreeDriverKey id (degreeTaggedCap J) z S []
      (degreeDriverProgram live c fuel h' a)).2=_
    unfold degreeDriverProgram
    rw [if_pos ha]
    have he := degree_adapted_logged_record i Fin.castSucc degreeDriverKey id z (degreeTaggedCap J)
      (degreePhysicalCapReject J) (degree_tagged_cap_natural J _ i) S []
      (degreePriorityScout (c a) fuel (Fin.last (m+1)))
    have hh := congrArg Prod.snd he
    exact hh.trans ((degree_log_result_eq_censored _ _ _ _ _ _ []).trans
      (degree_scout_checked_values_only_reads i (c a) fuel J (Fin.last (m+1)) S
        (fun o=>Fin.castSucc (z (i,o)))))
  have hEQ : (fun z=>test (degreePackedRecord degreeDriverKey id (degreeTaggedCap J) z
      (degreeDriverProgram live c fuel h' a) S).2)=(fun z=>test' fun x=>z (re x)) := by
    funext z
    rw [hz]
  change eventProb (degreeDriverPrivate live c fuel J M h a) _=eventProb (gridLaw m) test'
  unfold degreeDriverPrivate
  rw [reference_event_mapLaw]
  change probability P (fun z=>test (degreePackedRecord degreeDriverKey id (degreeTaggedCap J) z
    (degreeDriverProgram live c fuel h' a) S).2)=_
  rw [hEQ]
  change eventProb P (fun z=>test' (fun x=>z (re x)))=eventProb (gridLaw m) test'
  have hh := reference_event_mapLaw P (fun z x=>z (re x)) test'
  rw [hLaw] at hh
  exact hh.symm

theorem degree_seed_law_average {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    (S : Finset A) (hS : S.Nonempty)
    (P : A→FiniteLaw B) (e : B→Prop) :
    probability (join (uniformRootLaw S hS) P) (fun z=>e z.2)=
      (∑ x∈S,probability (P x) e)/(S.card:ℝ) := by
  classical
  rw [probability_join,Finset.sum_div]
  simp only [uniformRootLaw,ite_mul,zero_mul]
  rw [←sum_filter]
  refine sum_congr (by simp) ?_
  intro x hx
  simp only [mem_filter,mem_univ,true_and] at hx
  simp only [if_pos hx,one_div,div_eq_mul_inv]
  ring

theorem degree_driver_rates_from_averaged_abort {R m : ℕ} [Fintype A] [DecidableEq A]
    (live : A→Prop) [DecidablePred live] (c : A→Call Unit g os L) (fuel J M : ℕ)
    (h : List (A×DegreeDriverRecord g os L R m)) (S : Finset A) (hS : S.Nonempty)
    (hlive : ∀ a∈S,live a)
    {q δ err debt : ℝ}
    (hmass : ∀ a∈S,(1-err)*q≤(callMass (c a) fuel 1).toReal ∧
      (callMass (c a) fuel 1).toReal≤(1+err)*q)
    (hCost : let μ := Measure.pi (fun _ : Address Unit g os L=>clockMeasure)
      let h' := degreeDriverEffectiveHistory ((J+1)*(2*M)) h
      let i := degreeDriverIndex R h'.length
      let T := degreeDriverHistoryKeys h'
      (∑ a∈S,(μ {z | degreeScoutChecked i (c a) fuel J (1:ℝ) T z=none}).toReal)/(S.card:ℝ)≤debt)
    (hSlack : err*q+debt+(Fintype.card (Address Unit g os L):ℝ)^2/(m+1:ℝ)≤δ*q) :
    (1-δ)*q≤probability (join (uniformRootLaw S hS) (degreeDriverPrivate live c fuel J M h))
      (fun z=>degreeLowerCertificate z.2.2=true) ∧
    probability (join (uniformRootLaw S hS) (degreeDriverPrivate live c fuel J M h))
      (fun z=>degreeUpperCertificate z.2.2=true)≤(1+δ)*q := by
  classical
  let μ := Measure.pi (fun _ : Address Unit g os L=>clockMeasure)
  let h' := degreeDriverEffectiveHistory ((J+1)*(2*M)) h
  let i := degreeDriverIndex R h'.length
  let T := degreeDriverHistoryKeys h'
  let ε := (Fintype.card (Address Unit g os L):ℝ)^2/(m+1:ℝ)
  let bad (a : A) := (μ {z | degreeScoutChecked i (c a) fuel J (1:ℝ) T z=none}).toReal
  let K := degreeDriverPrivate live c fuel J M h
  let δS := (S.card:ℝ)
  have hDS : 0<δS := by dsimp only [δS]; exact_mod_cast card_pos.mpr hS
  have hLower (a : A) (ha : a∈S) :
      (1-err)*q-bad a-ε≤probability (K a) (fun z=>degreeLowerCertificate z.2=true) := by
    have hh := (degree_scout_grid_certificate i (c a) fuel J m T).1
    have he := degree_driver_private_test_eq live c fuel J M h a (hlive a ha) (·=some true)
    have hTest : (fun z : DegreeDriverRecord g os L R m=>degreeLowerCertificate z.2=true)=(fun z=>z.2=some true) := by
      funext z
      simp [degreeLowerCertificate]
    rw [hTest,he]
    dsimp only [bad,ε,i,T,h'] at *
    linarith [hmass a ha |>.1]
  have hUpper (a : A) (ha : a∈S) :
      probability (K a) (fun z=>degreeUpperCertificate z.2=true)≤(1+err)*q+bad a+ε := by
    have hh := (degree_scout_grid_certificate i (c a) fuel J m T).2
    have he := degree_driver_private_test_eq live c fuel J M h a (hlive a ha) (·≠some false)
    have hTest : (fun z : DegreeDriverRecord g os L R m=>degreeUpperCertificate z.2=true)=(fun z=>z.2≠some false) := by
      funext z
      simp [degreeUpperCertificate]
    rw [hTest,he]
    dsimp only [bad,ε,i,T,h'] at *
    linarith [hmass a ha |>.2]
  have hF (b : ℝ) : (∑ _∈S,b)/δS=b := by
    simp only [sum_const,nsmul_eq_mul,←show δS=(S.card:ℝ) from rfl]
    field_simp
  constructor
  · rw [degree_seed_law_average S hS K (fun z=>degreeLowerCertificate z.2=true)]
    have hh := div_le_div_of_nonneg_right (sum_le_sum hLower) hDS.le
    change (∑ a∈S,((1-err)*q-bad a-ε))/δS≤_ at hh
    rw [sum_sub_distrib,sum_sub_distrib,sub_div,sub_div,hF,hF] at hh
    dsimp only at hCost
    change (∑ a∈S,bad a)/δS≤debt at hCost
    change err*q+debt+ε≤δ*q at hSlack
    linarith
  · rw [degree_seed_law_average S hS K (fun z=>degreeUpperCertificate z.2=true)]
    have hh := div_le_div_of_nonneg_right (sum_le_sum hUpper) hDS.le
    change _≤(∑ a∈S,((1+err)*q+bad a+ε))/δS at hh
    rw [sum_add_distrib,sum_add_distrib,add_div,add_div,hF,hF] at hh
    dsimp only at hCost
    change (∑ a∈S,bad a)/δS≤debt at hCost
    change err*q+debt+ε≤δ*q at hSlack
    linarith

#print axioms degree_driver_rates_from_averaged_abort
end
end JSP960.TerminalDegreeAdaptive
