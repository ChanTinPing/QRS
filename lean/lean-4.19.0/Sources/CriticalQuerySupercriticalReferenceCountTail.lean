module

public import CriticalQuerySupercriticalReferenceAtoms
public import CriticalQueryActualLateReferencePhysicalCount
public import CriticalQueryActualLateNativeCyclicForestRefinement
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Reference Predictable
open scoped Classical
noncomputable section

theorem native_raw_iid_lower_count_tail (q : ℝ) (hq : 0≤q) (h1 : q≤1) (m L : ℕ)
    (t : ℝ) (ht : 0≤t) :
    eventProb (iid q hq h1 m) (fun w=>rawIidCount m w<L)≤
      Real.exp ((m:ℝ)*q*(Real.exp (-t)-1)+t*L) := by
  let P := iid q hq h1 m
  have h' : eventProb P (fun w=>rawIidCount m w<L)≤
      Real.exp (t*L)*pathMean P (fun w=>Real.exp ((-t)*(rawIidCount m w:ℝ))) := by
    unfold eventProb pathMean
    rw [mul_sum]
    apply sum_le_sum
    intro w _
    by_cases h : rawIidCount m w<L
    · rw [ite_eq_left h,mul_left_comm,←Real.exp_add]
      have he : 1≤Real.exp (t*L+(-t)*(rawIidCount m w:ℝ)) := by
        apply Real.one_le_exp
        have hR : (rawIidCount m w:ℝ)≤L := by exact_mod_cast h.le
        nlinarith only [mul_nonneg ht (sub_nonneg.mpr hR)]
      nlinarith only [mul_le_mul_of_nonneg_left he (P.nonneg w)]
    · rw [ite_eq_right h]
      exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (P.nonneg w) (Real.exp_nonneg _))
  apply h'.trans
  rw [raw_iid_count_mgf]
  have hBase : 1-q+q*Real.exp (-t)≤Real.exp (q*(Real.exp (-t)-1)) := by
    linarith only [Real.add_one_le_exp (q*(Real.exp (-t)-1))]
  have h0 : 0≤1-q+q*Real.exp (-t) :=
    add_nonneg (sub_nonneg.mpr h1) (mul_nonneg hq (Real.exp_nonneg _))
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hBase m) (Real.exp_nonneg _)).trans_eq
  rw [←Real.exp_natCast_mul,←Real.exp_add]
  congr 1
  ring

theorem native_bitfield_mask_lower_count_tail {X : Type*} [Fintype X] [DecidableEq X]
    (S : Finset X) (q : ℝ) (hq : 0≤q) (h1 : q≤1) (L : ℕ) (t : ℝ) (ht : 0≤t) :
    eventProb (bitField (E:=X) q hq h1) (fun w=>(S.filter (fun e=>w e=true)).card<L)≤
      Real.exp ((S.card:ℝ)*q*(Real.exp (-t)-1)+t*L) := by
  let C : (↥S→Bool)→Prop := fun w=>((univ : Finset ↥S).filter (fun e=>w e=true)).card<L
  have hR := eventProb_bit_restrict S q hq h1 C
  have hh (w : X→Bool) : ((univ : Finset ↥S).filter (fun e=>w e.val=true)).card=
      (S.filter (fun e=>w e=true)).card := by
    rw [←card_map (f:=Function.Embedding.subtype (fun e=>e∈S))]
    congr 1
    ext e
    simp [and_comm]
  have he₀ : (fun w : X→Bool=>C (fun e=>w e.val))=(fun w=>(S.filter (fun e=>w e=true)).card<L) := by
    funext w
    dsimp only [C]
    rw [hh]
  rw [he₀] at hR
  rw [hR]
  let m := S.card
  let e : ↥S ≃ Fin m := (Fintype.equivFin ↥S).trans (finCongr (Fintype.card_coe S))
  have hRe := reference_bitfield_reindex e q hq h1 C
  have hC (w : Fin m→Bool) : ((univ : Finset ↥S).filter (fun x=>w (e x)=true)).card=
      rawIidCount m ((pathEquiv Bool m).symm w) := by
    rw [raw_iid_count_eq_coordinates,Equiv.apply_symm_apply,card_filter]
    apply Fintype.sum_equiv e
    intro x
    cases w (e x) <;> simp
  have hC' : (fun w=>C (w ∘ e))=
      (fun w=>rawIidCount m ((pathEquiv Bool m).symm w)<L) := by
    funext w
    dsimp only [C,Function.comp_apply]
    rw [hC]
  rw [hC'] at hRe
  rw [←hRe]
  change eventProb (bitField (E:=Fin m) q hq h1)
    ((fun w : Path Bool m=>rawIidCount m w<L) ∘ (pathEquiv Bool m).symm)≤_
  rw [←native_eventProb_mapLaw_pullback, iid_path_law_is_bitfield]
  exact native_raw_iid_lower_count_tail q hq h1 m L t ht

set_option maxHeartbeats 2700000 in
theorem native_tf_ER_lower_count_tail (k L : ℕ) (q : ℝ) (hq : 0<q) (h1 : q<1)
    (hh : q≤1/2) (t : ℝ) (ht : 0≤t) :
    eventProb (nativeERResidualOrdinalLaw k q hq h1)
      (fun F=>(nativeCanvasPositivePairs k F).card<L)≤
      Real.exp ((k.choose 2:ℝ)*q*(Real.exp (-t)-1)+t*L+2*((k:ℝ)*q)^3) := by
  let R : Finset (Fin k) := univ
  let S := R.powersetCard 2
  let P := bitField (E:=Finset (Fin k)) q hq.le h1.le
  let F := (univ : Finset (Finset (Fin k×Fin k))).filter (fun y=>(nativeCanvasPositivePairs k y).card<L)
  have he := native_er_residual_ordinal_exact_mass k q hq h1 F
  have hEvent : eventProb (nativeERResidualOrdinalLaw k q hq h1)
      (fun y=>(nativeCanvasPositivePairs k y).card<L)=
      eventProb P (fun w=>erTriangleFree R w ∧ nativeRawERPairs k w∈F) /
        eventProb P (erTriangleFree R) := by
    unfold eventProb
    calc
      _ = ∑ y∈F,(nativeERResidualOrdinalLaw k q hq h1).mass y := by
        unfold F
        rw [sum_filter]
        apply sum_congr rfl
        intro y _
        by_cases h : (nativeCanvasPositivePairs k y).card<L <;> simp [h]
      _ = _ := he
  rw [hEvent]
  have hRaw := native_bitfield_mask_lower_count_tail S q hq.le h1.le L t ht
  have hSc : S.card=k.choose 2 := by simp [S,R]
  rw [hSc] at hRaw
  have hTop : eventProb P (fun w=>erTriangleFree R w ∧ nativeRawERPairs k w∈F)≤
      Real.exp ((k.choose 2:ℝ)*q*(Real.exp (-t)-1)+t*L) := by
    refine (eventProb_mono _ _ (fun w=>(S.filter (fun e=>w e=true)).card<L) ?_).trans hRaw
    intro w hw
    have hs := (mem_filter.mp hw.2).2
    rw [native_raw_er_canvas_positive_exact] at hs
    exact hs
  have hZ := native_reference_triangle_veto_positive_bound k q hq.le h1 hh
  refine ((div_le_div_of_nonneg_right hTop ((Real.exp_pos _).le.trans hZ)).trans
    (div_le_div_of_nonneg_left (Real.exp_nonneg _) (Real.exp_pos _) hZ)).trans_eq ?_
  rw [←Real.exp_sub]
  ring_nf

#print axioms native_tf_ER_lower_count_tail
end
end JSP960.CriticalQuery.FixedSample

