module

public import TrueFourCycleIndependentOffFreshNativeMaskCutPayments
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix
open scoped Classical BigOperators Matrix
noncomputable section

/-- Relative fixed-endpoint simple-path count on the original
frozen-host link. The input ε is the actual one-endpoint power
error; the separate forbidden/repeat error is (m+1)(m+1+|F|)
times the short×long matrix bound. -/
theorem off_fresh_actual_simple_endpoint_relative {I : Type*} [Fintype I] [DecidableEq I]
    (A : I→I→Prop) (h D C δ : ℝ) (hh : 0<h) (hD : 0<D) (hC : 0≤C)
    (m R s : ℕ) (hLen : 2*s≤m) (hR : m≤R) (x y : I) (F : Finset I) :
    let K := offFreshNormalizedLink A h
    (∀ t x y,0≤(K^t) x y) →
    (∀ t,0<t→t≤R→∀ x y,(K^t) x y≤C/h) →
    (∀ t,s≤t→t≤R→∀ x y,(K^t) x y≤C/D) →
    |(K^m) x y-D⁻¹|≤δ/D →
    |((offFreshSimpleEndpointRoster A m x y F).card:ℝ)-h^m/D| ≤
      (δ+((m+1:ℕ):ℝ)*(((m+1:ℕ):ℝ)+(F.card:ℝ))*C^2/h)*(h^m/D) := by
  intro K hP hShort hLong hCenter
  let all := offFreshWalkClosedRoster A m x y
  let good := offFreshSimpleEndpointRoster A m x y F
  let rep (q : Fin (m+1)×Fin (m+1)) := all.filter fun w=>
    offFreshWalkVertex m x w q.2=offFreshWalkVertex m x w q.1
  let ban (q : Fin (m+1)×I) := all.filter fun w=>offFreshWalkVertex m x w q.1=q.2
  have hCover : all\good⊆(offFreshRepeatTags m).biUnion rep∪
      ((offFreshInteriorTags m)×ˢF).biUnion ban := by
    intro w hw
    have h := off_fresh_endpoint_mask_cover A m x y F hw
    simpa only [Finset.mem_union,Finset.mem_biUnion,Finset.mem_filter,rep,ban,all] using h
  have hAll : |(all.card:ℝ)*(h⁻¹)^m-D⁻¹|≤δ/D := by
    rw [show (all.card:ℝ)*(h⁻¹)^m=(K^m) x y from
       off_fresh_normalized_link_endpoint_walk_count A h m x y]
    exact hCenter
  have hRep q (hq : q∈offFreshRepeatTags m) :
      ((rep q).card:ℝ)*(h⁻¹)^m≤(C/h)*(C/D) := by
    obtain ⟨_,hLt,hNot⟩ := Finset.mem_filter.mp hq
    let a := q.1.val
    let d := q.2.val-q.1.val
    let b := m-q.2.val
    have hl : b+d+a=m := by
      have hQ := q.2.isLt
      omega
    have hd : 0<d := by omega
    have hOut : 0<a+b := by
      have hQ := q.2.isLt
      omega
    have hi : (⟨a,by omega⟩ : Fin (m+1))=q.1 := Fin.ext rfl
    have hj : (⟨a+d,by omega⟩ : Fin (m+1))=q.2 := Fin.ext (by
      change a+d=q.2.val
      omega)
    have hPay := off_fresh_native_vertex_repeat_payment A h x y m a d b R s
      (C/h) (C/D) hl hd hOut (by omega) (by omega) (by positivity) (by positivity)
      hP hShort hLong
    simpa only [rep,all,hi,hj] using hPay
  have hBan q (hq : q∈(offFreshInteriorTags m)×ˢF) :
      ((ban q).card:ℝ)*(h⁻¹)^m≤(C/h)*(C/D) := by
    obtain ⟨_,ha,hb⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hq).1
    let a := q.1.val
    let b := m-a
    have hPay := off_fresh_native_vertex_ban_payment A h x y q.2 m a b R s (C/h) (C/D)
      (by omega) ha (by omega) (by omega) (by omega) (by positivity) (by positivity)
      hP hShort hLong
    have hq1 : (⟨a,by omega⟩ : Fin (m+1))=q.1 := Fin.ext rfl
    simpa only [ban,all,hq1] using hPay
  have hSubset : good ⊆ all := by
    intro w hw
    simp only [good,offFreshSimpleEndpointRoster,Finset.mem_filter] at hw
    exact hw.1
  have hM := off_fresh_link_endpoint_remove_masks all good (offFreshRepeatTags m)
    ((offFreshInteriorTags m)×ˢF) rep ban ((h⁻¹)^m) ((C/h)*(C/D)) D⁻¹ (δ/D)
    (by positivity) hSubset hAll hCover hRep hBan
  have hTag : ((offFreshRepeatTags m).card:ℝ)+(((offFreshInteriorTags m)×ˢF).card:ℝ) ≤
      ((m+1:ℕ):ℝ)*(((m+1:ℕ):ℝ)+(F.card:ℝ)) := by
    have hRepN := off_fresh_repeat_tags_card m
    have hBanN := off_fresh_ban_tags_card m F
    exact_mod_cast (show (offFreshRepeatTags m).card+((offFreshInteriorTags m)×ˢF).card≤
      (m+1)*((m+1)+F.card) by rw [Nat.mul_add,←pow_two]; exact Nat.add_le_add hRepN hBanN)
  have hhP : 0<h^m := pow_pos hh _
  have hRes := mul_le_mul_of_nonneg_right
    (hM.trans (add_le_add_right (mul_le_mul_of_nonneg_right hTag (by positivity)) (δ/D))) hhP.le
  have hLeft :
      |(good.card:ℝ)*(h⁻¹)^m-D⁻¹| * h^m=|(good.card:ℝ)-h^m/D| := by
    have hUnit : (h⁻¹)^m*h^m=1 := by rw [←mul_pow,inv_mul_cancel₀ hh.ne',one_pow]
    have hProd : ((good.card:ℝ)*(h⁻¹)^m-D⁻¹)*h^m=(good.card:ℝ)-h^m/D := by
      calc
        _ = (good.card:ℝ)*((h⁻¹)^m*h^m)-D⁻¹*h^m := by ring
        _ = _ := by rw [hUnit]; ring
    calc
      _ = |((good.card:ℝ)*(h⁻¹)^m-D⁻¹)*h^m| := by rw [abs_mul,abs_of_pos hhP]
      _ = _ := congrArg abs hProd
  rw [hLeft] at hRes
  refine hRes.trans_eq ?_
  ring

#print axioms off_fresh_actual_simple_endpoint_relative
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
