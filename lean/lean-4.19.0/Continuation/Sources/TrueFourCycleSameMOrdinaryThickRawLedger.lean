module

public import TrueFourCycleSameMOrdinaryThickUnsigned
public import TrueFourCycleSameMOrdinaryThickFluxActual
@[expose] public section

/-! Source-only weighted forecast drift on the actual next live
triangle. Only the codegree-centered occupied flux survives at first
order. -/
namespace JSP960.TrueFourCycle
open Finset Real JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open scoped Classical BigOperators
noncomputable section

theorem ordinary_thick_box_mean_abs {X : Type*} (T : Finset X) (hT : T.Nonempty)
    (f : X→ℝ) (a : ℝ) (hf : ∀ x∈T,|f x|≤a) :
    |(∑ x∈T,f x)/(T.card:ℝ)|≤a := by
  have hQ : 0<(T.card:ℝ) := by exact_mod_cast card_pos.mpr hT
  rw [abs_div,abs_of_pos hQ]
  apply (div_le_iff₀ hQ).mpr
  refine ((abs_sum_le_sum_abs f T).trans (sum_le_sum hf)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]

theorem ordinary_thick_native_affine_step (n i : ℕ) :
    sharedBFLp n (i+1)=sharedBFLp n i-3/(n.choose 2:ℝ) := by
  unfold sharedBFLp bflNoiseDensity
  push_cast
  rw [←sub_div]
  congr 1
  ring

theorem ordinary_thick_actual_raw_step_ledger (n i : ℕ) (G : Graph) (hNo : G.Nodup)
    (hGeo : ∀ e∈G,e.1<e.2 ∧ e.2<n) :
    let N := (n:ℝ)
    let T := physicalCompleteOffers n
    let Q := liveProposals T G
    let p := sharedBFLp n i
    let d := N*p
    let h := N*p^2
    let M := (n.choose 2:ℝ)
    let m := (G.toFinset.card:ℝ)
    let x := 3/m
    let w := (ordinaryNominalCenter n/p)^4
    let Y := 256*N^2*h^2
    let W : Fin n→Fin n→ℝ := prefixAdjacency G
    0<M → p∈Set.Ioc 0 (1:ℝ) → m=M*p → x∈Set.Icc 0 (1/2:ℝ) →
    Q.Nonempty → 1≤d → 1≤h → (3/M)*N^2≤12 →
    (∀ u,∑ v,W u v≤3*d) →
    (∀ u v,u≠v → signedSquare W u v≤2*h) →
    ∀ F₀ : ℝ, |ordinaryThickFlux n T G p|/(Q.card:ℝ)≤F₀ →
    |ordinaryLiveMean T (fun j S t=>ordinaryThickRawScore n (j+1) (removeOffer S t)-
      ordinaryThickRawScore n j S) i G|≤16*w*(F₀+4096*h+6*x^2*Y) ∧
    (∀ t∈Q, |ordinaryThickRawScore n (i+1) (removeOffer G t)-ordinaryThickRawScore n i G|≤
      16*w*(4096*d*h+4*x*Y)) := by
  intro N T Q p d h M m x w Y W hM hp hMass hx hQ hd hh hδ hR hC F₀ hF
  let B := signedCenter W p
  let δ := 3/M
  let Z := signedC4 B
  let Z' (t : Offer) := signedC4 (signedCenter (prefixAdjacency (N:=n) (removeOffer G t)) (p-δ))
  let L (t : Offer) := ordinaryThickDifferential B (fun u v =>
    signedCenter (prefixAdjacency (removeOffer G t)) (p-δ) u v-B u v)
  let w' := w/(1-x)^4
  have hQ0 : 0<(Q.card:ℝ) := by exact_mod_cast card_pos.mpr hQ
  have hm : 0<m := by rw [hMass]; exact mul_pos hM hp.1
  have hpNext : sharedBFLp n (i+1)=p-δ := ordinary_thick_native_affine_step n i
  have hδeq : δ=p*x := by unfold x δ; rw [hMass]; field_simp [hp.1.ne',hM.ne']; ring
  have hδI : δ∈Set.Icc 0 p := by
    rw [hδeq]
    exact ⟨mul_nonneg hp.1.le hx.1,mul_le_of_le_one_right hp.1.le (hx.2.trans (by norm_num))⟩
  have hjump (t : Offer) (ht : t∈Q) :
      |Z' t-Z-L t|≤4096*h ∧ |Z' t-Z|≤4096*d*h :=
    ordinary_thick_actual_step_costs n G t hNo hGeo (mem_filter.mp ht).2 p δ ⟨hp.1.le,hp.2⟩ hδI hδ hd hh hR hC
  have hLin : (∑ t∈Q,L t)/(Q.card:ℝ)=-(12/m)*Z-ordinaryThickFlux n T G p/(Q.card:ℝ) :=
    ordinary_thick_actual_adjacency_linear_drift n T G hNo hQ M p hM hp.1 hMass
  have hZ : |Z|≤Y := by
    have hBox := ordinary_thick_unsigned_box W p ⟨hp.1.le,hp.2⟩
      (fun j k=>by unfold W prefixAdjacency; split <;> simp) (prefixAdjacency_symm G)
    dsimp only at hBox
    rw [Fintype.card_fin] at hBox
    exact hBox hh hR hC
  have hWnext : (ordinaryNominalCenter n/sharedBFLp n (i+1))^4=w' := by
    rw [hpNext,hδeq,show p-p*x=p*(1-x) by ring]
    unfold w' w
    rw [div_mul_eq_div_div,div_pow]
  have hWeighted (t : Offer) :
      ordinaryThickRawScore n (i+1) (removeOffer G t)-ordinaryThickRawScore n i G = w'*Z' t-w*Z := by
    unfold ordinaryThickRawScore
    rw [hWnext]
    change w'*signedC4 (signedCenter (prefixAdjacency (removeOffer G t)) (sharedBFLp n (i+1)))-
      w*Z = w'*Z' t-w*Z
    rw [hpNext]
  let U := (∑ t∈Q,Z' t)/(Q.card:ℝ)
  have hDecomp : U-(1-4*x)*Z =
      (∑ t∈Q,(Z' t-Z-L t))/(Q.card:ℝ)-ordinaryThickFlux n T G p/(Q.card:ℝ) := by
    unfold U
    rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,sub_div,sub_div,mul_div_cancel_left₀ _ hQ0.ne',hLin]
    unfold x
    ring
  have hTay := ordinary_thick_box_mean_abs Q hQ (fun t=>Z' t-Z-L t) (4096*h) (fun t ht=>(hjump t ht).1)
  have hD : |U-(1-4*x)*Z|≤F₀+4096*h := by
    rw [hDecomp]
    refine (abs_sub _ _).trans ((add_le_add hTay ?_).trans_eq (add_comm _ _))
    rw [abs_div,abs_of_pos hQ0]
    exact hF
  have hMeanStep :
      ordinaryLiveMean T (fun j S t=>ordinaryThickRawScore n (j+1) (removeOffer S t)-
        ordinaryThickRawScore n j S) i G=w'*U-w*Z := by
    unfold ordinaryLiveMean U
    change (∑ t∈Q,(ordinaryThickRawScore n (i+1) (removeOffer G t)-
      ordinaryThickRawScore n i G))/(Q.card:ℝ)=_
    simp_rw [hWeighted]
    rw [sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,sub_div,mul_div_cancel_left₀ _ hQ0.ne',mul_div_assoc]
  have hw0 : 0≤w := by unfold w; positivity
  rw [hMeanStep]
  refine ⟨?_,?_⟩
  · exact (ordinary_thick_step_rescale x w Z U Y (F₀+4096*h) |U-Z|
      hx hw0 (by positivity) hZ hD le_rfl).1
  · intro t ht
    rw [hWeighted]
    exact (ordinary_thick_step_rescale x w Z (Z' t) Y |Z' t-(1-4*x)*Z| (4096*d*h)
      hx hw0 (by positivity) hZ le_rfl (hjump t ht).2).2

#print axioms ordinary_thick_actual_raw_step_ledger
end
end JSP960.TrueFourCycle
