module

public import Response.QRS.MomentWitness
@[expose] public section

namespace Response.QRS
open Finset Polynomial
open Response.ER.Probe (Law avg)

variable {ι κ A B : Type} [Fintype ι] [Fintype κ] [Fintype A] [Fintype B]

/-- A constant retention mass eliminates all denominators except a
common constant, so ordered completions retain their original degree. -/
theorem MomentWT.constantMass_closes (K : MomentWT ι κ) (q : Posterior ι)
    (hK : K.constantMassAt q) {k r : ℕ} (hr : r≤k)
    {μ : Law A} {ν : Law B} {p : A→Posterior ι} {p' : B→Posterior ι}
    (h : FiniteMomentMatch k μ ν p p') (w : Fin r→κ) :
    K.outputMoment μ p w=K.outputMoment ν p' w := by
  let c := K.mass q.val
  have H {X : Type} [Fintype X] (η : Law X) (z : X→Posterior ι) :
      K.outputMoment η z w=(c/(c^r))*avg η (fun x=>∏ j,K.out (z x).val (w j))/c := by
    unfold MomentWT.outputMoment
    have hs (x : X) : K.mass (z x).val=c := hK (z x)
    simp only [hs,Finset.prod_div_distrib,prod_const,card_univ,Fintype.card_fin,
      Response.ER.Probe.avg_const]
    have he (x : X) : c*((∏ j,K.out (z x).val (w j))/(c^r))=
        (c/(c^r))*(∏ j,K.out (z x).val (w j)) := by simp only [div_eq_mul_inv]; ring
    simp only [he,Response.ER.Probe.scale]
  rw [H,H]
  exact congrArg (fun x=>(c/(c^r))*x/c)
    (finiteMatch_forms hr h (fun j=>K.coef (w j)))

/-- A constant posterior eliminates all dependence on the old record.
The formula uses no division at zero-mass records. -/
theorem MomentWT.constantPosterior_value (K : MomentWT ι κ) (q : Posterior ι)
    (hK : K.constantPosteriorAt q) (hq : 0<K.mass q.val)
    {r : ℕ} (μ : Law A) (p : A→Posterior ι) (hp : FinitePrior μ p q) (w : Fin r→κ) :
    K.outputMoment μ p w=∏ j,K.out q.val (w j)/K.mass q.val := by
  let c := K.mass q.val
  let M := ∏ j,K.out q.val (w j)/c
  have hM (x : A) : K.mass (p x).val*(∏ j,K.out (p x).val (w j)/K.mass (p x).val)=
      M*K.mass (p x).val := by
    by_cases hs : K.mass (p x).val=0
    · simp [hs]
    have ht (j : Fin r) : K.out (p x).val (w j)/K.mass (p x).val=K.out q.val (w j)/c :=
      (div_eq_div_iff hs hq.ne').2 (hK (p x) (w j))
    simp only [M,ht,mul_comm]
  have hPrior : avg μ (fun x=>K.mass (p x).val)=c := avg_form_prior K.column hp
  unfold MomentWT.outputMoment
  simp only [hM,Response.ER.Probe.scale,hPrior,M]
  exact mul_div_cancel_right₀ _ hq.ne'

/-- Universal preservation through order k at a fixed prior. Only comparing
laws on the same finite report alphabet is enough to detect failure. -/
def MomentWT.closesAt (K : MomentWT ι κ) (q : Posterior ι) (k : ℕ) : Prop :=
  ∀ (X : Type) [Fintype X] (μ ν : Law X) (p p' : X→Posterior ι),
    FinitePrior μ p q→FinitePrior ν p' q→FiniteMomentMatch k μ ν p p'→
    ∀ r≤k,∀ w : Fin r→κ,K.outputMoment μ p w=K.outputMoment ν p' w

/-- One-slot finite WT classification: all completion moments through any
finite order k≥2 are preserved exactly only in the two affine degeneracies.
Every failure is seen already by repeating one output letter twice. -/
theorem MomentWT.closesAt_iff (K : MomentWT ι κ) (q : Posterior ι)
    (hq : ∀ i,0<q.val i) (hK : ∃ o i,0<K.coef o i) {k : ℕ} (hk : 2≤k) :
    K.closesAt q k ↔ K.constantMassAt q ∨ K.constantPosteriorAt q := by
  constructor
  · intro H
    by_contra hh
    push Not at hh
    obtain ⟨μ,ν,p,hμ,hν,hmatch,o,hne⟩ := K.exists_finite_separation q hq hK (k:=k) (by omega) hh.1 hh.2
    exact hne (H _ μ ν p p hμ hν hmatch 2 hk (fun _=>o))
  · rintro (h | h) X _ μ ν p p' hμ hν hmatch r hr w
    · exact K.constantMass_closes q h hr hmatch w
    · have hQ := K.mass_pos_of_hasResponse hq hK
      rw [K.constantPosterior_value q h hQ μ p hμ,K.constantPosterior_value q h hQ ν p' hν]

end Response.QRS
