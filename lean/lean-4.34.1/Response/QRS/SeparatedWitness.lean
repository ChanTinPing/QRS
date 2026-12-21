module

public import Response.QRS.EvenStencil
public import Response.QRS.MomentWitness
@[expose] public section

open Finset Polynomial
open Response.ER.Probe (Law avg)
open scoped Classical
noncomputable section
namespace Response.QRS.Separated

variable {ι κ V : Type} [Fintype ι] [Fintype κ] [Fintype V]

/-- Two experiments on precisely the same interior points, with one
extra common point offsetting the mean shift. This packages the
stencil construction independently of any chosen background. -/
theorem calibrated (q : Posterior ι) (hq : ∀ i,0<q.val i)
    (d : ι→ℝ) (hd : ∑ i,d i=0) {m k : ℕ} (hm₂ : 1<m) (hk : k<m) :
    let P := halfAnchor (stencilPlus m)
    let Q := halfAnchor (stencilMinus m (by omega))
    ∃ (h : ℝ) (L : Option (Fin (m+1))→Posterior ι),
      0 < h ∧ FinitePrior P L q ∧ FinitePrior Q L q ∧ FiniteMomentMatch k P Q L L ∧
      (∀ x a, 0 < (L x).val a) ∧
      ∀ j : Fin (m+1), (L (some j)).val = q.val + (fun i => (h*(j.val:ℝ))*d i) := by
  have hm : 0 < m := by omega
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
  refine ⟨h,L,hh,hPrior hV₁,hPrior hV₂,?_,fun x => (hSmall (v x) (hv x)).1,fun _ => rfl⟩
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
    have H := stencil_avg_poly hm poly (lt_of_le_of_lt (hpoly.trans hr) hk)
    change avg P _=avg Q _ at H
    rw [H]

theorem residue (K : MomentWT ι κ) (q : Posterior ι)
    (d : ι→ℝ) (o : κ) {m : ℕ} (hm : 0<m)
    {h : ℝ} {L : Option (Fin (m+1))→Posterior ι}
    (line : ∀ j : Fin (m+1), (L (some j)).val = q.val + (fun i => (h*(j.val:ℝ))*d i)) :
    avg (halfAnchor (stencilPlus m)) (fun x => K.paidSquare (L x) o) -
      avg (halfAnchor (stencilMinus m hm)) (fun x => K.paidSquare (L x) o) =
      delta m (K.mass q.val) (h*K.mass d) (K.out q.val o) (h*K.out d o) /
        stencilNorm m / 2 := by
  let f := fun x : ℝ => (K.out q.val o + h*K.out d o*x)^2/(K.mass q.val+h*K.mass d*x)
  have he : (fun j=>K.paidSquare (L j) o)=
      (fun x=>x.elim (K.paidSquare (L none) o) (fun j=>f (j.val:ℝ))) := by
    funext x
    cases x with
    | none => rfl
    | some j =>
      change K.paidSquare (L (some j)) o = f (j.val:ℝ)
      unfold MomentWT.paidSquare f MomentWT.out MomentWT.mass
      rw [line,form_add,form_add,form_scale,form_scale]
      ring
  rw [he,halfAnchor_avg,halfAnchor_avg,←sub_div,add_sub_add_left_eq_sub,stencil_avg_diff hm f]
  rfl

def FeeLive (K : MomentWT ι κ) : Prop := ∃ o i,0<K.coef o i

theorem grid_pos {K : MomentWT ι κ} (hK : FeeLive K) {q : Posterior ι}
    {d : ι→ℝ} {m : ℕ} {h : ℝ} {L : Option (Fin (m+1))→Posterior ι}
    (lp : ∀ x a, 0 < (L x).val a)
    (line : ∀ j : Fin (m+1), (L (some j)).val = q.val + (fun i => (h*(j.val:ℝ))*d i)) :
    ∀ j ≤ m, 0 < K.mass q.val + h*K.mass d*(j:ℝ) := by
  intro j hj
  let l : Fin (m+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  have hs := K.mass_pos_of_hasResponse (lp (some l)) hK
  rw [line] at hs
  unfold MomentWT.mass at *
  rw [form_add,form_scale] at hs
  change 0 < form K.column q.val + (h*(j:ℝ))*form K.column d at hs
  rwa [mul_right_comm h]

/-- The fee is charged once for the entire background and input pair,
not once for each completion and not normalized separately per context. -/
def agreement {X : Type} [Fintype X] (K : V → MomentWT ι κ) (η : Law V)
    (μ : Law X) (p : X → Posterior ι) : ℝ :=
  (avg η fun v => ∑ o, avg μ (fun x => (K v).paidSquare (p x) o)) /
  (avg η fun v => avg μ (fun x => (K v).mass (p x).val))

/-- One responsive, non-flat slice forces strictly greater agreement for
the plus stencil in the whole random background. No sign assumptions on
the other fee slopes or on individual changes of output mass are needed. -/
theorem separates (q : Posterior ι) (hq : ∀ i,0<q.val i)
    (K : V → MomentWT ι κ) (η : Law V) (hK : ∀ v, FeeLive (K v))
    (v : V) (hv : 0 < η.w v)
    (hS : ¬ (K v).constantMassAt q) (hT : ¬ (K v).constantPosteriorAt q)
    (k : ℕ) :
    let m := 2*(k+2)
    ∃ (μ ν : Law (Option (Fin (m+1)))) (p : Option (Fin (m+1))→Posterior ι),
      FinitePrior μ p q ∧ FinitePrior ν p q ∧ FiniteMomentMatch k μ ν p p ∧
      (∀ x a, 0 < (p x).val a) ∧ agreement K η ν p < agreement K η μ p := by
  let m := 2*(k+2)
  have hm : 2 < m := by unfold m; omega
  have he : Even m := ⟨k+2,by unfold m; omega⟩
  obtain ⟨d,hd,hM,o,hD⟩ := (K v).find_direction q hS hT
  obtain ⟨h,p,hh,hP,hQ,hmom,hp,line⟩ :=
    calibrated q hq d hd (show 1 < m by omega) (show k < m by unfold m; omega)
  let P := halfAnchor (stencilPlus m)
  let Q := halfAnchor (stencilMinus m (by omega))
  refine ⟨P,Q,p,hP,hQ,hmom,hp,?_⟩
  let f := fun (μ : Law (Option (Fin (m+1)))) (t : V) (z : κ) =>
    avg μ (fun x => (K t).paidSquare (p x) z)
  have hn (t : V) (z : κ) : f Q t z ≤ f P t z := by
    apply sub_nonneg.mp
    unfold f Q P
    rw [residue _ q d z _ line]
    exact div_nonneg (div_nonneg (delta_nonneg hm he (grid_pos (hK t) hp line))
      (stencilNorm_pos _).le) (by norm_num)
  have hs : f Q v o < f P v o := by
    apply sub_pos.mp
    unfold f Q P
    rw [residue _ q d o _ line]
    apply div_pos _ (by norm_num)
    apply div_pos _ (stencilNorm_pos m)
    apply delta_pos hm he (grid_pos (hK v) hp line) (mul_ne_zero hh.ne' hM)
    convert mul_ne_zero hh.ne' hD using 1
    ring
  have hn' (t : V) : (∑ z, f Q t z) ≤ ∑ z, f P t z := sum_le_sum fun z _ => hn t z
  have hs' : (∑ z, f Q v z) < ∑ z, f P v z :=
    sum_lt_sum (fun z _ => hn v z) ⟨o,mem_univ _,hs⟩
  have hu : 0 < avg η (fun t => (K t).mass q.val) :=
    sum_pos' (fun t _ => mul_nonneg (η.nonneg _) ((K t).mass_nonneg q))
      ⟨v,mem_univ _,mul_pos hv ((K v).mass_pos_of_hasResponse hq (hK _))⟩
  have hp' (t : V) : avg P (fun x => (K t).mass (p x).val) = (K t).mass q.val :=
    avg_form_prior (K t).column hP
  have hq' (t : V) : avg Q (fun x => (K t).mass (p x).val) = (K t).mass q.val :=
    avg_form_prior (K t).column hQ
  unfold agreement
  rw [funext hq',funext hp']
  apply (div_lt_div_iff_of_pos_right hu).mpr
  exact sum_lt_sum (fun t _ => mul_le_mul_of_nonneg_left (hn' t) (η.nonneg _))
    ⟨v,mem_univ _,mul_lt_mul_of_pos_left hs' hv⟩


/-- Testing only the common-support experiments with at most 2k+6
records already forces the dichotomy on every positive slice. -/
theorem necessary (q : Posterior ι) (hq : ∀ i,0<q.val i)
    (K : V → MomentWT ι κ) (η : Law V) (hK : ∀ v, FeeLive (K v)) (k : ℕ)
    (test : ∀ (μ ν : Law (Option (Fin (2*(k+2)+1))))
      (p : Option (Fin (2*(k+2)+1)) → Posterior ι),
      FinitePrior μ p q → FinitePrior ν p q → FiniteMomentMatch k μ ν p p →
      (∀ x a, 0 < (p x).val a) → agreement K η μ p = agreement K η ν p)
    (v : V) (hv : 0 < η.w v) :
    (K v).constantMassAt q ∨ (K v).constantPosteriorAt q := by
  by_contra! h
  obtain ⟨μ,ν,p,hμ,hν,hm,hp,hlt⟩ := separates q hq K η hK v hv h.1 h.2 k
  exact hlt.ne' (test _ _ _ hμ hν hm hp)

end Response.QRS.Separated
