module

public import Response.QRS.MomentQuotient
@[expose] public section

namespace Response.QRS
open Finset MeasureTheory Polynomial
open Response.ER.Probe (Law avg)

abbrev Posterior (ι : Type) [Fintype ι] :=
  {p : ι→ℝ // (∀ i,0≤p i) ∧ (∑ i,p i)=1}

variable {ι κ A B : Type} [Fintype ι] [Fintype κ] [Fintype A] [Fintype B]

/-- These are the ordered completion probabilities, rather than only
the marginal powers of each letter. -/
def FiniteMomentMatch (k : ℕ) (μ : Law A) (ν : Law B) (p : A→Posterior ι) (q : B→Posterior ι) : Prop :=
  ∀ r≤k,∀ w : Fin r→ι,
    avg μ (fun x=>∏ j,(p x).val (w j))=avg ν (fun x=>∏ j,(q x).val (w j))

def MomentMatch (k : ℕ) (μ ν : Measure (Posterior ι)) : Prop :=
  ∀ r≤k,∀ w : Fin r→ι,
    (∫ p,∏ j,p.val (w j) ∂μ)=(∫ p,∏ j,p.val (w j) ∂ν)

def FinitePrior (μ : Law A) (p : A→Posterior ι) (q : Posterior ι) : Prop :=
  ∀ i,avg μ (fun x=>(p x).val i)=q.val i

def form (v x : ι→ℝ) : ℝ := ∑ i,v i*x i

theorem form_add (v x y : ι→ℝ) : form v (x+y)=form v x+form v y := by
  simp only [form,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem form_sub (v x y : ι→ℝ) : form v (x-y)=form v x-form v y := by
  simp only [form,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem form_scale (v x : ι→ℝ) (t : ℝ) : form v (fun i=>t*x i)=t*form v x := by
  unfold form
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _=>by ring

theorem avg_form (v : ι→ℝ) (μ : Law A) (p : A→Posterior ι) :
    avg μ (fun x=>form v (p x).val)=∑ i,v i*avg μ (fun x=>(p x).val i) := by
  simp only [form,avg,Finset.mul_sum]
  rw [sum_comm]
  exact Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _=>by ring

theorem avg_form_prior (v : ι→ℝ) {μ : Law A} {p : A→Posterior ι} {q : Posterior ι}
    (h : FinitePrior μ p q) : avg μ (fun x=>form v (p x).val)=form v q.val := by
  rw [avg_form]
  unfold form
  exact Finset.sum_congr rfl fun i _=>congrArg (v i*·) (h i)

theorem finiteMatch_forms {k r : ℕ} (hr : r≤k)
    {μ : Law A} {ν : Law B} {p : A→Posterior ι} {q : B→Posterior ι}
    (h : FiniteMomentMatch k μ ν p q) (v : Fin r→ι→ℝ) :
    avg μ (fun x=>∏ j,form (v j) (p x).val)=avg ν (fun x=>∏ j,form (v j) (q x).val) := by
  classical
  have he {X : Type} [Fintype X] (Xlaw : Law X) (z : X→Posterior ι) :
      avg Xlaw (fun x=>∏ j,form (v j) (z x).val)=
        ∑ w : Fin r→ι,(∏ j,v j (w j))*avg Xlaw (fun x=>∏ j,(z x).val (w j)) := by
    simp only [form,Finset.prod_univ_sum (fun _ : Fin r=>univ),Fintype.piFinset_univ,
      Finset.prod_mul_distrib,avg,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _=>by ring
  rw [he,he]
  simp only [h r hr]

/-- The real array form of one-slot WT, obtained by coercion from
nonnegative pure masses. Its entries are column responses. -/
structure MomentWT (ι κ : Type) where
  coef : κ→ι→ℝ
  nonneg : ∀ o i,0≤coef o i

def MomentWT.column (K : MomentWT ι κ) (i : ι) : ℝ := ∑ o,K.coef o i

def MomentWT.out (K : MomentWT ι κ) (p : ι→ℝ) (o : κ) : ℝ := form (K.coef o) p

def MomentWT.mass (K : MomentWT ι κ) (p : ι→ℝ) : ℝ := form K.column p

theorem MomentWT.mass_sum (K : MomentWT ι κ) (p : ι→ℝ) : K.mass p=∑ o,K.out p o := by
  simp only [MomentWT.mass,MomentWT.column,MomentWT.out,form,Finset.sum_mul]
  rw [Finset.sum_comm]

omit [Fintype κ] in
theorem MomentWT.out_nonneg (K : MomentWT ι κ) (p : Posterior ι) (o : κ) :
    0≤K.out p.val o :=
  Finset.sum_nonneg fun i _=>mul_nonneg (K.nonneg o i) (p.property.1 i)

theorem MomentWT.mass_nonneg (K : MomentWT ι κ) (p : Posterior ι) : 0≤K.mass p.val := by
  rw [K.mass_sum]
  exact Finset.sum_nonneg fun o _=>K.out_nonneg p o

omit [Fintype ι] in
theorem MomentWT.column_nonneg (K : MomentWT ι κ) (i : ι) : 0≤K.column i :=
  Finset.sum_nonneg fun o _=>K.nonneg o i

theorem MomentWT.mass_pos_of_hasResponse (K : MomentWT ι κ) {q : Posterior ι}
    (hq : ∀ i,0<q.val i) (hK : ∃ o i,0<K.coef o i) : 0<K.mass q.val := by
  obtain ⟨o,i,hpos⟩ := hK
  have hi : K.coef o i≤K.column i :=
    Finset.single_le_sum (s:=univ) (fun j _=>K.nonneg j i) (mem_univ o)
  have H : K.column i*q.val i≤K.mass q.val :=
    Finset.single_le_sum (s:=univ) (fun j _=>mul_nonneg (K.column_nonneg j) (q.property.1 j)) (mem_univ i)
  exact (mul_pos (hpos.trans_le hi) (hq i)).trans_le H

def MomentWT.constantMassAt (K : MomentWT ι κ) (q : Posterior ι) : Prop :=
  ∀ p : Posterior ι,K.mass p.val=K.mass q.val

def MomentWT.constantPosteriorAt (K : MomentWT ι κ) (q : Posterior ι) : Prop :=
  ∀ (p : Posterior ι) (o : κ),K.out p.val o*K.mass q.val=K.out q.val o*K.mass p.val

/-- Ordered output moments at an old finite record law, with the actual
likelihood in the numerator. This convention includes the empty tuple
and zero-mass records. -/
noncomputable def MomentWT.outputMoment {r : ℕ} (K : MomentWT ι κ)
    (μ : Law A) (p : A→Posterior ι) (w : Fin r→κ) : ℝ :=
  avg μ (fun x=>K.mass (p x).val*(∏ j,K.out (p x).val (w j)/K.mass (p x).val))/
    avg μ (fun x=>K.mass (p x).val)

noncomputable def MomentWT.paidSquare (K : MomentWT ι κ) (p : Posterior ι) (o : κ) : ℝ :=
  (K.out p.val o)^2/K.mass p.val

theorem MomentWT.outputSquare_eq (K : MomentWT ι κ) (μ : Law A) (p : A→Posterior ι) (o : κ) :
    K.outputMoment μ p (fun _ : Fin 2=>o)=
      avg μ (fun x=>K.paidSquare (p x) o)/avg μ (fun x=>K.mass (p x).val) := by
  unfold MomentWT.outputMoment MomentWT.paidSquare
  congr 1
  congr 1
  funext u
  rw [Fin.prod_univ_two]
  by_cases hs : K.mass (p u).val=0
  · simp [hs]
  field_simp [hs]

end Response.QRS
