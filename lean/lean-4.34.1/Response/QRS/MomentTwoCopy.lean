module

public import Response.QRS.MomentFinite
public import Response.QRS.MomentCheb
@[expose] public section

namespace Response.QRS
open Finset Polynomial
open Response.ER.Probe (Law avg)

variable {ι κ A B : Type} [Fintype ι] [Fintype κ] [Fintype A] [Fintype B]

private theorem avg_finset_sum {X Y : Type} [Fintype X] (μ : Law X) (D : Finset Y)
    (f : Y→X→ℝ) : avg μ (fun x=>∑ y ∈ D,f y x)=∑ y ∈ D,avg μ (f y) := by
  unfold avg
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

theorem MomentWT.match_pair_times_poly (K : MomentWT ι κ) {k : ℕ} (hk : 2≤k)
    {μ : Law A} {ν : Law B} {p : A→Posterior ι} {p' : B→Posterior ι}
    (h : FiniteMomentMatch k μ ν p p') (G : ℝ[X]) (hG : G.natDegree≤k-2) (i j : κ) :
    avg μ (fun x=>K.out (p x).val i*K.out (p x).val j*G.eval (K.mass (p x).val))=
    avg ν (fun x=>K.out (p' x).val i*K.out (p' x).val j*G.eval (K.mass (p' x).val)) := by
  have hpow (n : ℕ) (hn : n<k-1) :
      avg μ (fun x=>K.out (p x).val i*K.out (p x).val j*K.mass (p x).val^n)=
      avg ν (fun x=>K.out (p' x).val i*K.out (p' x).val j*K.mass (p' x).val^n) := by
    let v : Fin (n+2)→ι→ℝ := Fin.cons (K.coef i) (Fin.cons (K.coef j) fun _ : Fin n=>K.column)
    have H := finiteMatch_forms (show n+2≤k by omega) h v
    simpa [v,Fin.prod_univ_succ,MomentWT.mass,MomentWT.out,mul_assoc] using H
  have expand {Y : Type} [Fintype Y] (E : Law Y) (z : Y→Posterior ι) :
      avg E (fun x=>K.out (z x).val i*K.out (z x).val j*G.eval (K.mass (z x).val))=
        ∑ n ∈ range (k-1), G.coeff n * avg E
          (fun x=>K.out (z x).val i*K.out (z x).val j*K.mass (z x).val^n) := by
    have he (x : Y) :=
      G.eval_eq_sum_range' (show G.natDegree<k-1 by omega) (K.mass (z x).val)
    simp_rw [he,Finset.mul_sum]
    rw [avg_finset_sum]
    exact Finset.sum_congr rfl fun n _=>by
      rw [← Response.ER.Probe.scale]
      congr 1
      funext x
      ring
  rw [expand,expand]
  exact Finset.sum_congr rfl fun n hn=>congrArg (G.coeff n*·) (hpow n (mem_range.mp hn))

noncomputable def MomentWT.paidPair (K : MomentWT ι κ) (x : Posterior ι) (i j : κ) : ℝ :=
  K.out x.val i*K.out x.val j/K.mass x.val

theorem MomentWT.outputPair_eq (K : MomentWT ι κ) (μ : Law A) (p : A→Posterior ι) (i j : κ) :
    K.outputMoment μ p (![i,j])=
      avg μ (fun x=>K.paidPair (p x) i j)/avg μ (fun x=>K.mass (p x).val) := by
  unfold MomentWT.outputMoment MomentWT.paidPair
  congr 1
  congr 1
  funext x
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  by_cases hs : K.mass (p x).val=0
  · simp [hs]
  field_simp [hs]

theorem MomentWT.paidPair_nonneg (K : MomentWT ι κ) (x : Posterior ι) (i j : κ) :
    0≤K.paidPair x i j :=
  div_nonneg (mul_nonneg (K.out_nonneg x i) (K.out_nonneg x j)) (K.mass_nonneg x)

theorem MomentWT.paidPair_sum (K : MomentWT ι κ) (x : Posterior ι) :
    (∑ i, ∑ j,K.paidPair x i j)=K.mass x.val := by
  unfold MomentWT.paidPair
  simp only [← Finset.sum_div,← Finset.mul_sum,← Finset.sum_mul,← K.mass_sum]
  by_cases hs : K.mass x.val=0
  · simp [hs]
  field_simp [hs]

/-- Total variation bound for the weighted two-copy law; there is no
strict lower bound on the retention of an individual input report. The
polynomial comparison table may have signed entries, but both residual
tables are nonnegative, which is all total variation needs. -/
theorem MomentWT.twoCopy_tv_le (K : MomentWT ι κ) (q : Posterior ι)
    {k : ℕ} (hk : 2≤k) {b : ℝ} (hb : 0<b) (hc : 0<K.mass q.val)
    {μ : Law A} {ν : Law B} {p : A→Posterior ι} {p' : B→Posterior ι}
    (hp : FinitePrior μ p q) (hp' : FinitePrior ν p' q)
    (h : FiniteMomentMatch k μ ν p p')
    (hμ : ∀ x,K.mass (p x).val≤b) (hν : ∀ x,K.mass (p' x).val≤b) :
    (∑ i, ∑ j,|K.outputMoment μ p (![i,j])-K.outputMoment ν p' (![i,j])|)/2
      ≤ b/(K.mass q.val*(k:ℝ)^2) := by
  let P := chebApprox k b
  let R := chebResidual k b
  let c := K.mass q.val
  have hk₀ : 0<k := by omega
  let err (x : Posterior ι) (i j : κ) := K.paidPair x i j*R.eval (K.mass x.val)
  have decomp (x : Posterior ι) (i j : κ) :
      K.paidPair x i j = K.out x.val i*K.out x.val j*P.eval (K.mass x.val)+err x i j := by
    dsimp only [err]
    have H := chebApprox_relation hk₀ hb (K.mass x.val)
    change K.mass x.val*P.eval (K.mass x.val)=1-R.eval (K.mass x.val) at H
    rw [show R.eval (K.mass x.val)=1-K.mass x.val*P.eval (K.mass x.val) by linarith only [H]]
    unfold MomentWT.paidPair
    by_cases hs : K.mass x.val=0
    · have hz : ∀ o,K.out x.val o=0 := by
        intro o
        have hle : K.out x.val o≤K.mass x.val := by
          rw [K.mass_sum]
          exact Finset.single_le_sum (fun o _=>K.out_nonneg x o) (mem_univ o)
        exact le_antisymm (hle.trans_eq hs) (K.out_nonneg x o)
      simp [hz]
    · field_simp [hs]
      ring
  have separate {Y : Type} [Fintype Y] (E : Law Y) (z : Y→Posterior ι)
      (hz : FinitePrior E z q) (i j : κ) :
      K.outputMoment E z (![i,j])=
      avg E (fun x=>K.out (z x).val i*K.out (z x).val j*P.eval (K.mass (z x).val))/c+
      avg E (fun x=>err (z x) i j)/c := by
    rw [K.outputPair_eq,
      show avg E (fun x=>K.mass (z x).val)=c from avg_form_prior K.column hz]
    simp_rw [decomp,Response.ER.Probe.add,add_div]
  have sub (i j : κ) : K.outputMoment μ p (![i,j])-K.outputMoment ν p' (![i,j]) =
      avg μ (fun x=>err (p x) i j)/c-avg ν (fun x=>err (p' x) i j)/c := by
    rw [separate μ p hp,separate ν p' hp',K.match_pair_times_poly hk h P (chebApprox_degree hk b) i j]
    ring
  have nonneg (x : Posterior ι) (hx : K.mass x.val≤b) (i j : κ) : 0≤err x i j :=
    mul_nonneg (K.paidPair_nonneg x i j)
      (chebResidual_nonneg hk₀ hb (K.mass_nonneg x) hx)
  have budget {Y : Type} [Fintype Y] (E : Law Y) (z : Y→Posterior ι)
      (hz : ∀ x,K.mass (z x).val≤b) :
      (∑ i, ∑ j,avg E (fun x=>err (z x) i j))≤ b/(k:ℝ)^2 := by
    simp_rw [← avg_finset_sum]
    refine (Response.ER.Probe.mono E (g:=fun _=>b/(k:ℝ)^2) fun x=>?_).trans_eq
      (Response.ER.Probe.avg_const E _)
    simp only [err,← Finset.sum_mul,K.paidPair_sum]
    exact (chebResidual_mass hk₀ hb (K.mass_nonneg (z x)) (hz x)).2
  have H : (∑ i,∑ j,|K.outputMoment μ p (![i,j])-K.outputMoment ν p' (![i,j])|)
      ≤ 2*(b/(k:ℝ)^2/c) := by
    calc
      _ ≤ ∑ i,∑ j,(avg μ (fun x=>err (p x) i j)/c+avg ν (fun x=>err (p' x) i j)/c) := by
        refine Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>?_
        rw [sub,abs_sub_le_iff]
        constructor
        · have h0 : 0≤avg ν (fun x=>err (p' x) i j)/c :=
            div_nonneg (Response.ER.Probe.nonneg ν fun x=>nonneg _ (hν x) i j) hc.le
          linarith
        · have h0 : 0≤avg μ (fun x=>err (p x) i j)/c :=
            div_nonneg (Response.ER.Probe.nonneg μ fun x=>nonneg _ (hμ x) i j) hc.le
          linarith
      _ ≤ 2*(b/(k:ℝ)^2/c) := by
        simp only [Finset.sum_add_distrib,← Finset.sum_div]
        have h1 := div_le_div_of_nonneg_right (budget μ p hμ) hc.le
        have h2 := div_le_div_of_nonneg_right (budget ν p' hν) hc.le
        linarith only [h1,h2]
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  convert H using 1
  simp only [c,div_eq_mul_inv,mul_inv_rev]
  ring

end Response.QRS
