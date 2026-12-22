module

public import TrueFourCycleNativeInitialFixedHostActualBound
public import TrueFourCycleNativeSeedSignedDiscard
public import BookJointSurvivalMeasurable
@[expose] public section

/-! Measurability and the signed initial effective brace. The support
uses the *common* all-selector raw guard, not a guard sampled
independently of the two active legs. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B d : ℕ}

theorem measurableSet_rawReach_after_clock_map {X O C : Type*} [MeasurableSpace X]
    (cat : C→List O) (next : O→C) (get : X→O→ℝ)
    (hGet : ∀ o,Measurable (fun x=>get x o)) (q : ℕ) (c : C) (t : X→ℝ)
    (ht : Measurable t) :
    MeasurableSet {x | RawReach (get x) cat next q c (t x)} := by
  classical
  induction q generalizing c t with
  | zero =>
    change MeasurableSet Set.univ
    exact MeasurableSet.univ
  | succ q IH =>
    let l := (cat c).toFinset
    have hAll (o : ↥l) : MeasurableSet ({x | get x o.val < t x} ∩
        {x | RawReach (get x) cat next q (next o.val) (get x o.val)}) :=
      (measurableSet_lt (hGet _) ht).inter (IH _ _ (hGet _))
    have he : {x | RawReach (get x) cat next (q+1) c (t x)} =
        ⋃ o : ↥l, ({x | get x o.val < t x} ∩
          {x | RawReach (get x) cat next q (next o.val) (get x o.val)}) := by
      ext x
      simp only [RawReach,mem_ofPred_eq,mem_iUnion,mem_inter_iff,Subtype.exists]
      exact ⟨fun ⟨o,ho,h⟩=>⟨o,List.mem_toFinset.mpr ho,h⟩,
        fun ⟨o,ho,h⟩=>⟨o,List.mem_toFinset.mp ho,h⟩⟩
    rw [he]
    exact MeasurableSet.iUnion hAll

theorem measurable_routedBraceScore [Fintype Root] (ban : Finset Offer)
    (num : EffectiveScopedBase g os B ban≃Fin d) (q : ℕ) (a : Call Root g os B)
    (t : ℝ) :
    Measurable (routedBraceScore ban num q a t) := by
  classical
  let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  let next := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  let get (x : Fin d→ℝ) := x∘num∘realRoutedEffectiveKey (Root:=Root) ban
  let O := RealRoutedEffectiveAddress Root g os ban B
  let : Fintype O := Fintype.ofFinite _
  let y (x : Fin d→ℝ) := ((JSP960.BookSingleSurvival.Eager.scanner
    (cat∘next) q t (cat (.inl a))).run (get x)).2
  have hGet (o : O) : Measurable (fun x=>get x o) := measurable_pi_apply _
  have hf := scanner_measurable get hGet (cat∘next) q (fun _=>t) measurable_const (cat (.inl a))
  have hY : MeasurableSet {x | y x=true} := hf.event (fun z=>z.2=true)
  have hEq : routedBraceScore ban num q a t = fun x=>if y x=true then 1 else 0 := by
    funext x
    have hh := congrArg Prod.snd (timed_reads (get x) cat next q (.inl a) t)
    change pathBoolWeight ((timed (get x) cat next q (.inl a) t).2)=_
    rw [hh]
    change pathBoolWeight (y x) = _
    cases y x <;> simp [pathBoolWeight]
  rw [hEq]
  exact Measurable.ite hY measurable_const measurable_const

def actualEffectiveInitialGuard (ban : Finset Offer) (q : ℕ)
    (a b : Call Root g os B) (t₀ t₁ : ℝ) :
    Set (ScopeKeys g os B ban Bool→ℝ) :=
  let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  let next := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  let key := realRoutedEffectiveKey (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  {x | Function.Injective x ∧ (∀ w,x w∈Icc (0:ℝ) 1) ∧
    (∀ s : EffectiveScopedBase g os B ban→Bool,
      ¬RawReach (fun z=>x (key z,s (key z))) cat next q (.inl a) t₀) ∧
    (∀ s : EffectiveScopedBase g os B ban→Bool,
      ¬RawReach (fun z=>x (key z,s (key z))) cat next q (.inl b) t₁)}

theorem measurableSet_actualEffectiveInitialGuard (ban : Finset Offer) (q : ℕ)
    (a b : Call Root g os B) (t₀ t₁ : ℝ) :
    MeasurableSet (actualEffectiveInitialGuard ban q a b t₀ t₁) := by
  classical
  let K := ScopeKeys g os B ban Bool
  let R := EffectiveScopedBase g os B ban
  let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  let next := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  let key := realRoutedEffectiveKey (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  have hI : MeasurableSet {x : K→ℝ | Function.Injective x} := by
    show MeasurableSet {x : K→ℝ | ∀ (i j : K),x i=x j→i=j}
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro j
    by_cases h : i=j
    · simp [h]
    · simp only [h,imp_false]
      change MeasurableSet ({x : K→ℝ | x i = x j}ᶜ)
      exact (measurableSet_eq_fun (show Measurable (fun x : K→ℝ=>x i) from measurable_pi_apply i)
        (measurable_pi_apply j)).compl
  have hU : MeasurableSet {x : K→ℝ | ∀ w,x w∈Icc (0:ℝ) 1} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun w=>measurableSet_Icc.preimage (measurable_pi_apply w))
  have hA (c : Call Root g os B) (t : ℝ) :
      MeasurableSet {x : K→ℝ | ∀ s : R→Bool,
        ¬RawReach (fun z=>x (key z,s (key z))) cat next q (.inl c) t} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun s=>(measurableSet_rawReach_after_clock_map cat next
      (fun (x : K→ℝ) z=>x (key z,s (key z))) (fun _=>measurable_pi_apply _)
      q (.inl c) (fun _=>t) measurable_const).compl)
  exact hI.inter (hU.inter ((hA a t₀).inter (hA b t₁)))

theorem abs_integral_guarded_bit_by_support {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (clean : Set X) (hClean : MeasurableSet clean)
    (f : X→ℝ) (hf : Measurable f) (hF : ∀ x,|f x|≤1) :
    |∫ x,clean.indicator f x ∂μ| ≤ (μ (clean∩{x | f x≠0})).toReal := by
  let E := clean∩{x | f x≠0}
  have he : MeasurableSet E := hClean.inter (measurableSet_eq_fun hf measurable_const).compl
  have hi : Integrable (clean.indicator f) μ :=
    (integrate_bounded_real μ hf 1 hF).indicator hClean
  have ho : Integrable (E.indicator (fun _=> (1:ℝ))) μ := (integrable_const _).indicator he
  refine abs_integral_le_integral_abs.trans ((integral_mono hi.abs ho ?_).trans_eq ?_)
  · intro x
    by_cases hx : x∈clean
    · by_cases h0 : f x=0
      · simp [E,hx,h0]
      · simpa [E,hx,h0] using hF x
    · simp [E,hx]
  · rw [integral_indicator he]
    simp [E,Measure.real]

end
end JSP960.TrueFourCycle
