module

public import CriticalQueryActualLateNativeHoleUniformInjection
public import CriticalQueryActualLateNativeQueryObservationScope
@[expose] public section

/-! A quenched support bound. Only one ordered injection is drawn; the
physical host is treated as fixed. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section

theorem native_query_small_support_tv_lower {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (P : FiniteLaw A) (Q : FiniteLaw B)
    (f : A→B) (bad : B→Prop) (β : ℝ) (hβ : 0≤β)
    (hAtom : ∀ y, ¬bad y → Q.mass y≤β) :
    1-eventProb Q bad-(Fintype.card A:ℝ)*β≤halfMassL1 (mapLaw P f) Q := by
  classical
  let S := (univ : Finset A).image f
  have hP : eventProb (mapLaw P f) (fun y=>y∈S)=1 := by
    rw [native_eventProb_mapLaw_pullback]
    have he : (fun y=>y∈S) ∘ f = (fun _ : A=>True) := by
      funext a
      exact propext ⟨fun _=>trivial,fun _=>mem_image.mpr ⟨a,mem_univ _,rfl⟩⟩
    rw [he,eventProb_true]
  have hQ : eventProb Q (fun y=>y∈S)≤eventProb Q bad+(S.card:ℝ)*β := by
    unfold eventProb
    have hc : (S.card:ℝ)*β=∑ y : B,if y∈S then β else 0 := by
      rw [←sum_filter]
      simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    rw [hc,←sum_add_distrib]
    apply sum_le_sum
    intro y _
    by_cases hs : y∈S
    · by_cases hb : bad y
      · simpa only [ite_eq_left hs,ite_eq_left hb] using le_add_of_nonneg_right hβ (a:=Q.mass y)
      · simpa only [ite_eq_left hs,ite_eq_right hb,zero_add] using hAtom y hb
    · rw [ite_eq_right hs,ite_eq_right hs,add_zero]
      split
      · exact Q.nonneg y
      · exact le_rfl
  have hCard : S.card≤Fintype.card A :=
    card_image_le.trans_eq (card_univ)
  have hV := eventTV_of_halfMassL1 (mapLaw P f) Q S
  have hV' : |eventProb (mapLaw P f) (fun y=>y∈S)-eventProb Q (fun y=>y∈S)|≤
      halfMassL1 (mapLaw P f) Q := by
    have hSome (L : FiniteLaw B) : eventProb L (fun y=>y∈S)=∑ y∈S,L.mass y := by
      unfold eventProb
      calc
        _ = ∑ x : B,if x∈S then L.mass x else 0 := by
          apply sum_congr rfl
          intro x hx
          by_cases h : x∈S <;> simp [h]
        _ = _ := by rw [←sum_filter]; simp only [filter_mem_eq_inter,univ_inter]
    rw [hSome,hSome]
    exact hV
  rw [hP] at hV'
  have hD := (le_abs_self _).trans hV'
  have hCard' := mul_le_mul_of_nonneg_right (show (S.card:ℝ)≤Fintype.card A by exact_mod_cast hCard) hβ
  linarith only [hQ,hD,hCard']

theorem native_quenched_support_tv_lower {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (k : ℕ) (hk : k≤U.card) (d : V)
    (Q : FiniteLaw (Finset (Fin k×Fin k))) (bad : Finset (Fin k×Fin k)→Prop)
    (β : ℝ) (hβ : 0≤β) (hAtom : ∀ y, ¬bad y → Q.mass y≤β) :
    1-eventProb Q bad-(U.card:ℝ)^k*β≤halfMassL1 (nativeHostHoleLabelledLaw G U k hk d) Q := by
  let : Fintype (Fin k ↪ ↥U) := Fintype.ofFinite _
  let : Nonempty (Fin k ↪ ↥U) := physical_rank_injection_nonempty U k hk
  rw [native_labelled_hole_is_uniform_injection]
  have hC : Fintype.card (Fin k ↪ ↥U)≤U.card^k := by
    have h := Fintype.card_le_of_injective
      (fun g : Fin k↪ ↥U=> (g : Fin k→↥U))
      (fun e f hf=>Function.Embedding.ext fun x=>congrFun hf x)
    simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using h
  have hC' : (Fintype.card (Fin k↪ ↥U):ℝ)≤(U.card:ℝ)^k := by exact_mod_cast hC
  refine le_trans ?_ (native_query_small_support_tv_lower (uniformFinite (Fin k↪ ↥U)) Q
    (nativeInjectionPairs G U k) bad β hβ hAtom)
  linarith only [mul_le_mul_of_nonneg_right hC' hβ]

#print axioms native_quenched_support_tv_lower
end
end JSP960.CriticalQuery.FixedSample

