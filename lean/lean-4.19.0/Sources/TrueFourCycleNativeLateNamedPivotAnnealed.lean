module

public import TrueFourCycleNativeLateNamedPivotSixCap
public import TrueFourCycleGuardedCappedMixedSeries
public import TrueFourCycleActualSixHighRate
@[expose] public section

/-! A fixed declared tetrahedron with a named physical pivot pays one
true reached extra beyond the induced preplant. The capped code is
averaged against the original accepted prefix, not against a graph
conditional on containing the tetrahedron. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.PrefixExpectation
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity MeasureTheory Filter
open scoped Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

structure TetraNamedPivotHost (Root : Type*) (g : Graph) (os : List Offer)
    (B D n : ℕ) (seed : Finset Edge) (seen : Finset ℕ) (d eta : ℝ) where
  init : ∀ T ∈ os, Eligible g T
  pivot : OfferType os
  r : Fin 3 → Call Root g os B
  t : Fin 3 → ℝ
  focus : ∀ i,(physicalCall (r i)).focus⊆seed
  start : ∀ j,(r j).history.back=[] ∧ (r j).parent=none
  canonical : ∀ e∈g.toFinset,e.1<e.2
  bound : ∀ e∈g.toFinset,e.2<n
  induced : within seen g.toFinset=seed
  kinds : ∀ T∈os,enabled seed T=true∨faceEdges T⊆seed
  localPrice : BannedPrivateUpper g os B D d eta 40

def tetraNamedRawLoss {Root : Type*} {g : Graph} {os : List Offer}
    {B D n : ℕ} {seed : Finset Edge} {seen : Finset ℕ} {d eta : ℝ}
    (S : TetraNamedPivotHost Root g os B D n seed seen d eta)
    (x : OfferType os × Fin 2 → ℝ) : Prop :=
  Function.Injective x ∧
    (∀ pick : Offer → Fin 2, ¬ rawOfferWalkWithin os.toFinset (rawReplicaPriority os x pick) D) ∧
    let P := actualPresentation Root g os B S.init
    let phys : OfferType os ≃ Fin (Fintype.card (OfferType os)) := Fintype.equivFin _
    let Js := sixGroupedPhysicalStages phys S.pivot S.r S.t
    let y : RealKeys os Bool → ℝ := fun i => x (i.1,if i.2 then 1 else 0)
    1 ≤ (extraSnapshot P seed seen (mixedTrace P D (Js.map (fun J=>purePhysicalStageJob J y)))).card

def tetraNamedCapConstant : ℝ :=
  (((2*27^19*8^19*2^22:ℕ):ℝ))*((8:ℝ)^22*((22:ℕ).factorial:ℝ)*Real.exp 1)

private theorem tetra_named_pay_factor (n C E R q : ℕ) (p D eta : ℝ) :
    let α := ((2*C*6 : ℕ):ℝ)*((1+eta)^2*timeBudget D)
    let β := (1+2*D)^(4*C)
    let A₀ : ℝ := ((2*n*27^C*R^C*2^E : ℕ):ℝ)
    let L : ℝ := (R:ℝ)^E*(E.factorial:ℝ)*Real.exp 1
    (β*p^q*A₀)*(L*Real.exp (Real.exp 1*(((27^3*n*6:ℕ):ℝ)*p^2*α))) =
      (((2*27^C*R^C*2^E:ℕ):ℝ)*L)*n*p^q*moderateSixAnalytic n p D eta C := by
  dsimp only [moderateSixAnalytic]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

set_option maxHeartbeats 3000000 in
theorem tetra_named_raw_loss_against_accepted_prefix
    {Root : Type*} (T : Finset Offer) (g : Graph) (good : ℕ → Graph → Prop)
    (steps cap : ℕ) {nn m₀ δ ell : ℝ}
    (hn : 0 < nn) (hm : 0 < m₀-3*(steps:ℝ)) (hδ : 0 ≤ δ) (he : 0 ≤ ell)
    (hTracker : InducedSpreadTracker T good cap steps nn m₀ δ ell)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2)
    (hSmall : inducedSpreadLoss cap nn ((m₀-3*(steps:ℝ))/m₀) δ ell ≤ 1)
    (B D n : ℕ) (hD : D≤B) (seed : Finset Edge) (seen : Finset ℕ)
    (hSix : seed.card=6) (hInitial : seen.card ≤ 2*seed.card)
    (hSparse : ∀ U, (within U seed).card ≤ 2*U.card)
    (os : PrefixTrace steps → List Offer)
    {d eta : ℝ} (hd : 0 < d) (hEta : 0 ≤ eta)
    (cfg : ∀ h, Option (TetraNamedPivotHost Root (host g h) (os h) B D n seed seen d eta))
    (hCap : seed.card+1+2*(2*19*(6*D)+1) ≤ cap) :
    let clock (h : PrefixTrace steps) : Measure (OfferType (os h) × Fin 2 → ℝ) :=
      PriorityClockLaw.clockMeasure clockMeasure
    let A (h : PrefixTrace steps) : Set (OfferType (os h) × Fin 2 → ℝ) :=
      {x | traceGood good 0 g h ∧ ∃ S, cfg h = some S ∧ tetraNamedRawLoss S x}
    let p := paddedPrefixDensity cap steps nn m₀ δ ell
    mixedClockMass (prefixLaw T steps g) clock A ≤
      tetraNamedCapConstant*(n:ℝ)*p^9*moderateSixAnalytic n p d eta 19 := by
  classical
  intro clock A p
  let C := 19
  let α := ((2*C*6:ℕ):ℝ)*((1+eta)^2*timeBudget d)
  let β := (1+2*d)^(4*C)
  let replica (h : PrefixTrace steps) : Fin 6 → Offer → Fin 2 :=
    match cfg h with
    | none => fun _ _ => 0
    | some S => sixBracePick (Fintype.equivFin (OfferType (os h))).symm
        ((Fintype.equivFin (OfferType (os h))) S.pivot)
  have hα : 0 ≤ α := by
    dsimp [α]
    unfold timeBudget
    exact mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (sq_nonneg _) (div_nonneg (Real.log_nonneg (by linarith)) (by positivity)))
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have h := guarded_padded_prefix_capped_mixed_clock_series T g good steps cap hn hm hδ he
    hTracker hCanon hSmall seed seen B D n 1 C 6 2 (2*C*(6*D)+1) hCap os 0
    replica A hα hβ
  have h' := h (by
    intro h _ x hx
    obtain ⟨hg,S,hCfg,hX,hRaw,hCross⟩ := hx
    refine ⟨decide_eq_true hg,?_⟩
    let phys : OfferType (os h) ≃ Fin (Fintype.card (OfferType (os h))) := Fintype.equivFin _
    let y : RealKeys (os h) Bool→ℝ := fun i => x (i.1,if i.2 then 1 else 0)
    have hy : nativeFin2Tape y=x := by
      funext i
      obtain ⟨t,b⟩ := i
      fin_cases b <;> rfl
    have hkey : Function.Injective (fun i : RealKeys (os h) Bool =>
        (i.1,if i.2 then (1:Fin 2) else 0)) := by
      rintro ⟨i,b⟩ ⟨j,c⟩ e
      have e₁ := congrArg Prod.fst e
      have e₂ := congrArg Prod.snd e
      dsimp at e₁ e₂
      subst j
      cases b <;> cases c <;> simp_all
    have hr : replica h = sixBracePick phys.symm (phys S.pivot) := by simp [replica,hCfg,phys]
    rw [hr]
    have hf := actual_raw_six_named_cap_has_decoded_witness S.init phys S.pivot S.r S.t
      y (hX.comp hkey) D hD seed seen S.kinds S.focus S.start S.canonical S.bound
      S.induced (by omega) 2 hSparse hInitial hd hEta S.localPrice
      (by rw [hy]; exact hRaw) hCross
    rwa [hy] at hf)
  refine h'.trans_eq ?_
  simp only [hSix]
  exact tetra_named_pay_factor n 19 22 8 9 p d eta

theorem eventually_tetra_named_cap_scalar :
    ∀ᶠ n : ℕ in atTop, ∀ p D eta : ℝ,
      0≤p → 2≤D → D≤4*(n:ℝ)^(2*sharedCutEta) →
      (n:ℝ)*p^2≤(11/10:ℝ)*D → 0≤eta → eta≤1/10 →
      (n:ℝ)*(tetraNamedCapConstant*(n:ℝ)*p^9*moderateSixAnalytic n p D eta 19)≤
        (n:ℝ)^(-9/4:ℝ) := by
  have hK : 0≤tetraNamedCapConstant := by unfold tetraNamedCapConstant; positivity
  have h := eventually_six_analytic_exponent tetraNamedCapConstant hK 2 9 19
    (b:=(-9/4:ℝ)) (by norm_num [sharedCutEta,markedTimeExponent])
  filter_upwards [h] with n hn
  intro p D eta hp hD hDu hRel hEta hEtaU
  convert hn p D eta hp hD hDu hRel hEta hEtaU using 1
  rw [Real.rpow_two]
  ring

end
end JSP960.TrueFourCycle
