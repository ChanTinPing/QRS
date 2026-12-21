module

public import CriticalQueryActualLateMaskedHazard
public import CriticalQueryActualLateBernoulliMarker
@[expose] public section

namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample Poissonization
noncomputable section
variable {A : Type*} [Fintype A] [DecidableEq A]

theorem masked_categorical_push_exact (S : Finset A) (w : ↥S→ℝ) (hw : ∀ i,0≤w i)
    (hSum : (∑ i,w i)≤1) :
    let h0 := masked_ordinal_rate_nonneg S w hw
    let h1 := (sum_masked_ordinal_rates S w).trans_le hSum
    mapLaw (categoricalHazard w hw hSum) (Option.map Subtype.val)=
      categoricalHazard (maskedOrdinalRates S w) h0 h1 := by
  classical
  let P := categoricalHazard w hw hSum
  let Q := mapLaw P (Option.map Subtype.val)
  have hSome (a : A) : Q.mass (some a)=maskedOrdinalRates S w a := by
    change (∑ i : Option ↥S,if Option.map Subtype.val i=some a then P.mass i else 0)=_
    rw [Fintype.sum_option]
    change 0+(∑ i : ↥S,if some i.val=some a then P.mass (some i) else 0)=_
    rw [zero_add]
    by_cases ha : a∈S
    · let j : ↥S := ⟨a,ha⟩
      rw [sum_eq_single j]
      · simp [j,maskedOrdinalRates,ha,P,categoricalHazard]
      · intro k _ hk
        have hn : k.val≠a := fun he=>hk (Subtype.ext he)
        simp [hn]
      · intro hNot
        exact (hNot (mem_univ _)).elim
    · have hn (k : ↥S) : k.val≠a := fun he=>ha (he ▸ k.property)
      simp [maskedOrdinalRates,ha,hn]
  have H : (∑ i,Q.mass (some i))≤1 := by
    simp_rw [hSome]
    exact (sum_masked_ordinal_rates S w).trans_le hSum
  have he : (fun i=>Q.mass (some i))=maskedOrdinalRates S w := funext hSome
  dsimp only
  symm
  exact Eq.subst (motive:=fun t=>∀ (ht : ∀ i,0≤t i) (hs : (∑ i,t i)≤1),
    categoricalHazard t ht hs=Q) he
    (fun _ _=>raw_categorical_of_some_masses Q H) _ _

theorem masked_reference_exact_mark_step_tv (S : Finset A) (q : ℝ)
    (hq : 0≤q) (hq1 : q≤1) (hs : (∑ _i : ↥S,q)≤1) :
    let code : ↥S↪A := Function.Embedding.subtype (fun a=>a∈S)
    let P := mapLaw (iidExactMarkSet (A:=↥S) q hq hq1) (fun z=>z.map code)
    let v := maskedOrdinalRates S (fun _=>q)
    let h0 := masked_ordinal_rate_nonneg S (fun _=>q) (fun _=>hq)
    let h1 := (sum_masked_ordinal_rates S (fun _=>q)).trans_le hs
    halfMassL1 P (mapLaw (categoricalHazard v h0 h1) singletonMark) ≤
      (3/2)*((S.card:ℝ)*q)^2 := by
  let code : ↥S↪A := Function.Embedding.subtype (fun a=>a∈S)
  let Q := categoricalHazard (fun _ : ↥S=>q) (fun _=>hq) hs
  have h := halfMassL1_mapLaw_contraction (iidExactMarkSet (A:=↥S) q hq hq1)
    (mapLaw Q singletonMark) (fun z=>z.map code)
  have hs' : mapLaw (mapLaw Q singletonMark) (fun z=>z.map code)=
      mapLaw (mapLaw Q (Option.map Subtype.val)) singletonMark := by
    rw [map_comp_law,map_comp_law]
    congr 1
    funext a
    cases a with
    | none => simp [Function.comp_apply,singletonMark]
    | some b => simp [Function.comp_apply,singletonMark,code]
  rw [hs',masked_categorical_push_exact] at h
  have hi := iid_exact_marker_categorical_tv (A:=↥S) q hq hq1 hs
  rw [Fintype.card_coe] at hi
  exact h.trans hi

#print axioms masked_reference_exact_mark_step_tv
end
end JSP960.CriticalQuery.Predictable

