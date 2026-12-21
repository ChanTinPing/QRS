module

public import Response.QRS.MomentFinite
@[expose] public section

namespace Response.QRS
open Finset Polynomial Filter Topology
open Response.ER.Probe (Law avg)

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem MomentWT.find_direction (K : MomentWT ι κ) (q : Posterior ι)
    (hS : ¬ K.constantMassAt q) (hT : ¬ K.constantPosteriorAt q) :
    ∃ d : ι→ℝ,(∑ i,d i)=0 ∧ K.mass d≠0 ∧
      ∃ o,K.out d o*K.mass q.val-K.out q.val o*K.mass d≠0 := by
  classical
  unfold MomentWT.constantMassAt at hS
  unfold MomentWT.constantPosteriorAt at hT
  push Not at hS hT
  obtain ⟨p,hp⟩ := hS
  obtain ⟨u,o,hu⟩ := hT
  let d := p.val-q.val
  let e := u.val-q.val
  let f (v : ι→ℝ) := K.out v o*K.mass q.val-K.out q.val o*K.mass v
  have hd : ∑ i,d i=0 := by simp [d,Pi.sub_apply,Finset.sum_sub_distrib,p.property.2,q.property.2]
  have he : ∑ i,e i=0 := by simp [e,Pi.sub_apply,Finset.sum_sub_distrib,u.property.2,q.property.2]
  have hD : K.mass d≠0 := by
    unfold d MomentWT.mass
    rw [form_sub]
    exact sub_ne_zero.2 hp
  have hE : f e≠0 := by
    have hne := sub_ne_zero.2 hu
    change K.out u.val o*K.mass q.val-K.out q.val o*K.mass u.val≠0 at hne
    have hEq : f e=K.out u.val o*K.mass q.val-K.out q.val o*K.mass u.val := by
      unfold e f MomentWT.out MomentWT.mass
      rw [form_sub,form_sub]
      ring
    rwa [hEq]
  by_cases h₁ : f d=0
  · by_cases h₂ : K.mass e=0
    · refine ⟨d+e,?_,?_,o,?_⟩
      · simp only [Pi.add_apply,Finset.sum_add_distrib,hd,he,zero_add]
      · have de : K.mass (d+e)=K.mass d+K.mass e := form_add _ _ _
        rwa [de,h₂,add_zero]
      · have de : f (d+e)=f d+f e := by
          unfold f MomentWT.mass MomentWT.out
          rw [form_add,form_add]
          ring
        change f (d+e)≠0
        rwa [de,h₁,zero_add]
    · exact ⟨e,he,h₂,o,hE⟩
  · exact ⟨d,hd,hD,o,h₁⟩

/-- A finite full-support prior has a genuinely open segment in every
zero-mass direction. The size is chosen once for the whole stencil,
including its one common calibration record. -/
theorem posterior_small_line (q : Posterior ι) (hq : ∀ i,0<q.val i)
    (d : ι→ℝ) (hd : ∑ i,d i=0) (m : ℕ) :
    ∃ h : ℝ,0<h ∧ ∀ x : ℝ,|x|≤(m:ℝ)→
      ((∀ i,0<q.val i+(h*x)*d i)∧(∑ i, (q.val i+(h*x)*d i))=1) := by
  have hp : ∀ᶠ v : ℝ in 𝓝 0,∀ i,0<q.val i+v*d i := by
    apply Filter.eventually_all.2
    intro i
    have hF : Continuous (fun v:ℝ=>q.val i+v*d i) := by fun_prop
    exact continuousAt_const.eventually_lt hF.continuousAt (by simpa using hq i)
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.1 hp
  let h := ε/(m+1:ℝ)
  have hh : 0<h := by dsimp [h]; positivity
  refine ⟨h,hh,?_⟩
  intro x hx
  have hM : (m:ℝ)<(m:ℝ)+1 := by linarith
  have hδ : dist (h*x) 0<ε := by
    rw [Real.dist_0_eq_abs,abs_mul,abs_of_pos hh]
    have H := mul_lt_mul_of_pos_left (lt_of_le_of_lt hx hM) hh
    have hE : h*((m:ℝ)+1)=ε := by unfold h; field_simp
    rwa [hE] at H
  refine ⟨he hδ,?_⟩
  rw [Finset.sum_add_distrib,← Finset.mul_sum,hd,mul_zero,add_zero,q.property.2]

/-- The core obstruction realized by two genuine finite experiments
with the given prior, not by a signed measure pretending to be a law. -/
theorem MomentWT.exists_finite_separation (K : MomentWT ι κ) (q : Posterior ι)
    (hq : ∀ i,0<q.val i) (hK : ∃ o i,0<K.coef o i) {k : ℕ} (hk : 1≤k)
    (hS : ¬ K.constantMassAt q) (hT : ¬ K.constantPosteriorAt q) :
    ∃ (μ ν : Law (Option (Fin (k+2)))) (p : Option (Fin (k+2))→Posterior ι),
      FinitePrior μ p q ∧ FinitePrior ν p q ∧ FiniteMomentMatch k μ ν p p ∧
        ∃ o,K.outputMoment μ p (fun _ : Fin 2=>o)≠K.outputMoment ν p (fun _ : Fin 2=>o) := by
  classical
  let m := k+1
  have hm : 0<m := by dsimp [m]; omega
  have hm₂ : 1<m := by dsimp [m]; omega
  obtain ⟨d,hd,hM,o,hD⟩ := K.find_direction q hS hT
  obtain ⟨h,hh,hSmall⟩ := posterior_small_line q hq d hd m
  let P := stencilPlus m
  let Q := stencilMinus m hm
  let g (j : Fin (m+1)) : ℝ := j.val
  let c := avg P g
  have hc0 : 0≤c := Response.ER.Probe.nonneg P (fun j=>by unfold g; positivity)
  have hc1 : c≤(m:ℝ) := (Response.ER.Probe.mono P (g:=fun _=>(m:ℝ)) (fun j=>by
    unfold g
    exact_mod_cast (Nat.le_of_lt_succ j.isLt))).trans_eq (Response.ER.Probe.avg_const _ _)
  have hf : avg Q g=c := by
    change avg (stencilMinus m hm) g=avg (stencilPlus m) g
    have H : avg (stencilPlus m) g=avg (stencilMinus m hm) g := by
      simpa only [g,eval_X] using stencil_avg_poly hm (X : ℝ[X])
        (by rwa [natDegree_X])
    exact H.symm
  let v (i : Option (Fin (m+1))) : ℝ := i.elim (-c) g
  have hv (i : Option (Fin (m+1))) : |v i|≤(m:ℝ) := by
    cases i with
    | none => simpa [v,abs_of_nonneg hc0] using hc1
    | some j =>
      change |(j.val:ℝ)|≤(m:ℝ)
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast (Nat.le_of_lt_succ j.isLt)
  let L (i : Option (Fin (m+1))) : Posterior ι :=
    ⟨fun z=>q.val z+(h*v i)*d z, (fun z=>((hSmall (v i) (hv i)).1 z).le),(hSmall (v i) (hv i)).2⟩
  have hV₁ : avg (halfAnchor P) v=0 := by
    change avg (halfAnchor P) (fun i=>i.elim (-c) g)=0
    rw [halfAnchor_avg]
    unfold c
    ring
  have hV₂ : avg (halfAnchor Q) v=0 := by
    change avg (halfAnchor Q) (fun i=>i.elim (-c) g)=0
    rw [halfAnchor_avg,hf]
    ring
  have hPrior {U : Law (Option (Fin (m+1)))} (hU : avg U v=0) : FinitePrior U L q := by
    intro i
    change avg U (fun x=>q.val i+(h*v x)*d i)=q.val i
    simp only [show ∀ x, h*v x*d i=(h*d i)*v x by intro; ring,Response.ER.Probe.add,Response.ER.Probe.scale,
      Response.ER.Probe.avg_const,hU,mul_zero,add_zero]
  refine ⟨halfAnchor P,halfAnchor Q,L,hPrior hV₁,hPrior hV₂,?_,o,?_⟩
  · intro r hr w
    let poly : ℝ[X] := ∏ j : Fin r,(C (q.val (w j))+C (h*d (w j))*X)
    have hpoly : poly.natDegree≤r := by
      unfold poly
      apply (Polynomial.natDegree_prod_le _ _).trans
      calc
        _ ≤ ∑ _ : Fin r,(1:ℕ) := Finset.sum_le_sum fun j _ => by
          refine (natDegree_add_le _ _).trans ?_
          have hdeg : (C (h*d (w j))*(X : ℝ[X])).natDegree≤1 := natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X,zero_add])
          simp only [natDegree_C,max_eq_right (Nat.zero_le _)]
          exact hdeg
        _ = r := by simp
    have hEq (j : Fin (m+1)) : (∏ i,(L (some j)).val (w i))=poly.eval (j.val:ℝ) := by
      simp only [poly,eval_prod,eval_add,eval_mul,eval_C,eval_X]
      exact Finset.prod_congr rfl fun i _=>by change q.val (w i)+(h*(j.val:ℝ))*d (w i)=_; ring
    have hE : (fun j=>∏ i,(L j).val (w i)) =
        fun x=>x.elim (∏ i,(L none).val (w i)) (fun j=>poly.eval (j.val:ℝ)) := by
      funext j
      cases j with
      | none => rfl
      | some j => exact hEq j
    rw [hE,halfAnchor_avg,halfAnchor_avg]
    have H := stencil_avg_poly hm poly (lt_of_le_of_lt (hpoly.trans hr) (by dsimp [m]; omega))
    change avg P _=avg Q _ at H
    rw [H]
  · let a := K.mass q.val
    let b := h*K.mass d
    let c' := K.out q.val o
    let e := h*K.out d o
    have hMass (j : Option (Fin (m+1))) : K.mass (L j).val=a+b*v j := by
      change form K.column (q.val+(fun i=>(h*v j)*d i))=_
      rw [form_add,form_scale]
      unfold a b MomentWT.mass
      ring
    have hOut (j : Option (Fin (m+1))) : K.out (L j).val o=c'+e*v j := by
      change form (K.coef o) (q.val+(fun i=>(h*v j)*d i))=_
      rw [form_add,form_scale]
      unfold c' e MomentWT.out
      ring
    have ha : 0<a := K.mass_pos_of_hasResponse hq hK
    have hb : b≠0 := mul_ne_zero hh.ne' hM
    have hdet : a*e-b*c'≠0 := by
      have H := mul_ne_zero hh.ne' hD
      have he : a*e-b*c'=h*(K.out d o*K.mass q.val-K.out q.val o*K.mass d) := by unfold a e b c'; ring
      rwa [he]
    have hs (j : ℕ) (hj : j≤m) : a+b*(j:ℝ)≠0 := by
      let i : Fin (m+1) := ⟨j, Nat.lt_succ_of_le hj⟩
      have hp : 0<K.mass (L (some i)).val :=
        K.mass_pos_of_hasResponse (hSmall (v (some i)) (hv _)).1 hK
      rw [hMass] at hp
      exact hp.ne'
    have hEq (j : Fin (m+1)) : K.paidSquare (L (some j)) o=
        (c'+e*(j.val:ℝ))^2/(a+b*(j.val:ℝ)) := by rw [MomentWT.paidSquare,hOut,hMass]; rfl
    have hF : (fun j=>K.paidSquare (L j) o)=
        (fun x=>x.elim (K.paidSquare (L none) o) (fun j=>(c'+e*(j.val:ℝ))^2/(a+b*(j.val:ℝ)))) := by
      funext j
      cases j with
      | none => rfl
      | some j => exact hEq j
    have hP : avg (halfAnchor P) (fun x=>K.mass (L x).val)=K.mass q.val := avg_form_prior K.column (hPrior hV₁)
    have hQ : avg (halfAnchor Q) (fun x=>K.mass (L x).val)=K.mass q.val := avg_form_prior K.column (hPrior hV₂)
    rw [K.outputSquare_eq,K.outputSquare_eq,hP,hQ]
    rw [hF,halfAnchor_avg,halfAnchor_avg]
    intro H
    have HH := (div_left_inj₀ (show K.mass q.val≠0 from ha.ne')).1 H
    have Hraw := stencil_paid_square_averages_differ hm₂ hb hdet hs
    apply Hraw
    change avg P _=avg Q _
    linarith only [HH]

end Response.QRS
