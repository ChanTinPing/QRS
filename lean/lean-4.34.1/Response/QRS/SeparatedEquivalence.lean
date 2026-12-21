module

public import Response.QRS.SeparatedCriterion
@[expose] public section
open Finset
open Response.ER.Probe (Law avg)
open scoped Classical NNReal
noncomputable section
namespace Response.QRS.Separated

variable {J κ : Type} {A X Y : J → Type} [Fintype J] [∀ j, Fintype (A j)]
  [∀ j, Fintype (X j)] [∀ j, Fintype (Y j)] [Fintype κ]

def Reads (m : J → Prop) (f : (∀ j, X j) → ℝ) : Prop :=
  ∀ x y, (∀ j, m j → x j = y j) → f x = f y

/-- Exchange the marked coordinates of two independent experiments.
Only the marginal laws on these coordinates need to coincide. -/
lemma exchange {m : J → Prop} {f g : (∀ j, X j) → ℝ}
    (hf : Reads m f) (hg : Reads (fun j => ¬ m j) g)
    {μ ν : ∀ j, Law (X j)} (he : ∀ j, m j → μ j = ν j) :
    avg (independent μ) f * avg (independent ν) g =
      avg (independent ν) (fun x => f x * g x) := by
  let D := (∀ j, X j)
  let sw : D × D → D × D := fun u =>
    (fun j => if m j then u.2 j else u.1 j,fun j => if m j then u.1 j else u.2 j)
  have hi (t : D × D) : sw (sw t) = t := by
    apply Prod.ext <;> funext j <;> by_cases h : m j <;> simp [sw,h]
  let e : D × D ≃ D × D := ⟨sw,sw,hi,hi⟩
  let w (u : D × D) := (independent μ).w u.1 * (independent ν).w u.2
  have hw (u : D × D) : w u = w (e u) := by
    change _ = w (sw u)
    simp only [w,independent,←prod_mul_distrib]
    apply prod_congr rfl
    intro j _
    by_cases h : m j
    · simp [sw,h,he j h,mul_comm]
    · simp [sw,h]
  have hs := Fintype.sum_equiv e (fun u => w u * (f u.1 * g u.2))
      (fun u => w u * (f u.2 * g u.2)) (by
        intro u
        rw [hw u,hf u.1 (e u).2 (fun j h => by simp [e,sw,h]),
          hg u.2 (e u).2 (fun j h => by simp [e,sw,h])])
  simp only [Fintype.sum_prod_type,w] at hs
  calc
    _ = ∑ x, ∑ y, (independent μ).w x * (independent ν).w y * (f x * g y) := by
      unfold avg
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by
      rw [hs,sum_comm]
      simp only [←sum_mul, Law.total,one_mul]
      rfl

lemma same_reads {m : J → Prop} {f : (∀ j, X j) → ℝ} (hf : Reads m f)
    {μ ν : ∀ j, Law (X j)} (he : ∀ j, m j → μ j = ν j) :
    avg (independent μ) f = avg (independent ν) f := by
  simpa only [Response.ER.Probe.avg_const,mul_one] using exchange hf
    (g:=fun _ => 1) (fun _ _ _ => rfl) he

def tracks (p : Inputs A) (j : J) : Law (A j) :=
  ⟨(p j).val, (p j).property.1, (p j).property.2⟩

def AnswerPart (K F : Table A κ) : Prop :=
  Stochastic F ∧ (∀ a b, K a b = massTotal (K a) * F a b) ∧
    (∀ a a', (∀ j, ¬Marked K j → a j = a' j) → F a = F a')

lemma total_avg (K : Table A κ) (p : Inputs A) :
    total K p = avg (independent (tracks p)) (fun a => (massTotal (K a) : ℝ)) := by
  unfold total value avg
  rw [sum_comm]
  simp only [←mul_sum,independent,tracks,massTotal,NNReal.coe_sum]

lemma total_reads (K : Table A κ) (p p' : Inputs A)
    (h : ∀ j, Marked K j → p j = p' j) : total K p = total K p' := by
  rw [total_avg,total_avg]
  exact same_reads (m:=Marked K) (fun x y he => by simp only [price_ignores x y he])
    (fun j hj => by simp [tracks,h j hj])

lemma answer_reads {K F : Table A κ} (hF : AnswerPart K F) (b : κ)
    (p p' : Inputs A) (h : ∀ j, ¬Marked K j → p j = p' j) :
    value F p b = value F p' b := by
  exact same_reads (m:=fun j => ¬Marked K j) (f:=fun a => (F a b:ℝ))
    (fun x y he => by simp only [hF.2.2 x y he])
    (μ:=tracks p) (ν:=tracks p') (fun j hj => by simp [tracks,h j hj])

lemma value_split {K F : Table A κ} (hF : AnswerPart K F) (p : Inputs A) (b : κ) :
    value K p b = total K p * value F p b := by
  rw [total_avg]
  have he := exchange (m:=Marked K) (μ:=tracks p) (ν:=tracks p)
    (f:=fun a => (massTotal (K a):ℝ)) (g:=fun a => (F a b:ℝ))
    (fun x y he => by simp only [price_ignores x y he])
    (fun x y he => by simp only [hF.2.2 x y he]) (fun _ _ => rfl)
  rw [←show avg (independent (tracks p)) (fun a => (F a b:ℝ)) = value F p b from rfl,he]
  unfold value avg
  exact sum_congr rfl fun a _ => by rw [hF.2.1, NNReal.coe_mul];rfl

variable {U : Type} [Fintype U]

theorem paid_square {K F : Table A κ} (hF : AnswerPart K F) (j : J)
    (x : Inputs A) (p : Posterior (A j)) (b : κ) :
    (freeze K j x).paidSquare p b =
      (freeze K j x).mass p.val * ((freeze F j x).out p.val b)^2 := by
  rw [MomentWT.paidSquare,freeze_eval,freeze_total,freeze_eval,value_split hF]
  by_cases hs : total K (Function.update x j p) = 0
  · simp [hs]
  field_simp

lemma paid_agree {K F : Table A κ} (hF : AnswerPart K F) (j : J)
    (x : Inputs A) (p : U → Posterior (A j)) (b : κ) {q : Posterior (A j)}
    {μ ν : Law U} (hm : FinitePrior μ p q) (hn : FinitePrior ν p q)
    {k : ℕ} (hk : 2 ≤ k) (hh : FiniteMomentMatch k μ ν p p) :
    avg μ (fun a => (freeze K j x).paidSquare (p a) b) =
      avg ν (fun a => (freeze K j x).paidSquare (p a) b) := by
  simp only [paid_square hF]
  by_cases h : Marked K j
  · have he (a : U) : (freeze F j x).out (p a).val b = value F x b := by
      rw [freeze_eval]
      apply answer_reads hF
      intro i hi
      exact Function.update_of_ne (show i ≠ j from fun e => hi (e.symm ▸ h)) _ _
    have eg (a : U) :
        (freeze K j x).mass (p a).val * ((freeze F j x).out (p a).val b)^2 =
          (value F x b)^2 * form (freeze K j x).column (p a).val := by
      rw [he,mul_comm]; rfl
    simp only [eg,Response.ER.Probe.scale,avg_form_prior _ hm,avg_form_prior _ hn]
  · have he (a : U) : (freeze K j x).mass (p a).val = total K x := by
      rw [freeze_total]
      apply total_reads
      intro i hi
      exact Function.update_of_ne (show i ≠ j from fun e => h (e ▸ hi)) _ _
    simp only [he,Response.ER.Probe.scale]
    refine congrArg (total K x * ·) ?_
    simpa only [MomentWT.out,prod_const,card_univ,Fintype.card_fin] using
      finiteMatch_forms hk hh (fun _ => (freeze F j x).coef b)

/-- Restricted, calibrated two-copy trials characterize separation
on the original alphabets. The forward implication also works for
zero fees at some records. -/
theorem factors_iff {K : Table A κ} (hK : Live K) {q : Inputs A} (hq : Full q)
    {k : ℕ} (hk : 2 ≤ k) : Factors K ↔ ∀ j, Tests K q j k := by
  refine ⟨?_,forces_factors hK hq⟩
  rintro ⟨F,hF⟩ j μ z _ _ u v p hu hv hh _
  have hf : AnswerPart K F := hF
  unfold agreement
  congr 1
  · refine congrArg (avg _) ?_
    funext x
    exact sum_congr rfl fun b _ => paid_agree hf j _ p b hu hv hk hh
  · refine congrArg (avg _) ?_
    funext x
    exact (avg_form_prior (backgrounds K j z x).column hu).trans
      (avg_form_prior _ hv).symm

/-- No relabeling or prior regrouping. Evaluate K on the actual independent
records, pay once and take r conditionally independent answers. -/
def weighted (K : Table A κ) (μ : ∀ j, Law (X j))
    (p : ∀ j, X j → Posterior (A j)) {r : ℕ} (w : Fin r → κ) : ℝ :=
  let x := fun a : (∀ j, X j) => fun j => p j (a j)
  (avg (independent μ) fun a => total K (x a) *
    ∏ l, value K (x a) (w l) / total K (x a)) /
  (avg (independent μ) fun a => total K (x a))

theorem weighted_eq {K F : Table A κ} (hF : AnswerPart K F)
    (μ : ∀ j, Law (X j)) (p : ∀ j, X j → Posterior (A j))
    (hs : 0 < avg (independent μ) fun a => total K (fun j => p j (a j)))
    {r : ℕ} (w : Fin r → κ) : weighted K μ p w = words F μ p w := by
  let x := fun a : (∀ j, X j) => fun j => p j (a j)
  let s := fun a => total K (x a)
  let g := fun a => ∏ l, value F (x a) (w l)
  have hg : Reads (fun j => ¬Marked K j) g := by
    intro a a' he
    exact prod_congr rfl fun l _ => answer_reads hF _ _ _ (fun j hj => by simp [x,he j hj])
  have ht : Reads (Marked K) s := by
    intro a a' he
    exact total_reads _ _ _ fun j hj => by simp [x,he j hj]
  have hw : words F μ p w = avg (independent μ) g := by
    simp only [words,g,value,x,response,evalTable,NNReal.coe_sum,
      NNReal.coe_mul,NNReal.coe_prod,payload_val]
  have ha (a : ∀ j, X j) :
      total K (x a) * (∏ l, value K (x a) (w l) / total K (x a)) = s a * g a := by
    by_cases h : total K (x a) = 0
    · simp [s,h]
    simp only [value_split hF,mul_div_cancel_left₀ _ h,s,g]
  change (avg (independent μ) (fun a =>
    total K (x a) * (∏ l, value K (x a) (w l) / total K (x a)))) /
    avg (independent μ) s = words F μ p w
  simp only [ha,hw]
  rw [←exchange ht hg (μ:=μ) (ν:=μ) (fun _ _ => rfl)]
  exact mul_div_cancel_left₀ _ hs.ne'

/-- For every word of every order, on the original ungrouped table,
matching through the order read is sufficient. The two experiments need
not have the same support nor put positive mass on every row. -/
theorem all_words {K : Table A κ} (h : Factors K) {μ : ∀ j, Law (X j)}
    {ν : ∀ j, Law (Y j)} {p : ∀ j, X j → Posterior (A j)}
    {q : ∀ j, Y j → Posterior (A j)}
    (hs : 0 < avg (independent μ) fun a => total K (fun j => p j (a j)))
    (ht : 0 < avg (independent ν) fun a => total K (fun j => q j (a j)))
    {k r : ℕ} (hh : ∀ j, FiniteMomentMatch k (μ j) (ν j) (p j) (q j))
    (hr : r ≤ k) (w : Fin r → κ) :
    weighted K μ p w = weighted K ν q w := by
  obtain ⟨F,hF⟩ := h
  have hf : AnswerPart K F := hF
  rw [weighted_eq hf _ _ hs,weighted_eq hf _ _ ht]
  exact words_eq hh hr w

end Response.QRS.Separated
