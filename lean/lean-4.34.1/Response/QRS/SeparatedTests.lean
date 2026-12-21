module

public import Response.QRS.SeparatedFreeze
@[expose] public section
open Finset Polynomial
open Response.ER.Probe (Law avg)
open scoped Classical NNReal
noncomputable section
namespace Response.QRS.Separated

variable {J ι κ : Type} {A : J → Type} [Fintype J] [∀ j, Fintype (A j)]
  [Fintype ι] [Fintype κ]

/-- One interior point of any prescribed prior's posterior simplex may
be installed on a positive probability atom, with a second interior
point paying for it. -/
theorem install (q p : Posterior ι) (hq : ∀ a, 0 < q.val a) (hp : ∀ a, 0 < p.val a) :
    ∃ (μ : Law Bool) (z : Bool → Posterior ι), FinitePrior μ z q ∧
      (∀ b a, 0 < (z b).val a) ∧ 0 < μ.w true ∧ z true = p := by
  let d := q.val - p.val
  have hd : ∑ i,d i = 0 := by simp [d,Pi.sub_apply,sum_sub_distrib,q.property.2,p.property.2]
  obtain ⟨t,ht,hs⟩ := posterior_small_line q hq d hd 1
  have he := hs 1 (by norm_num)
  let r : Posterior ι := ⟨fun i => q.val i+t*1*d i,fun i => (he.1 i).le,he.2⟩
  let μ : Law Bool := {
    w := fun b => if b then t/(1+t) else 1/(1+t)
    nonneg := by intro b;cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> positivity
    total := by rw [Fintype.sum_bool];simp only [Bool.false_eq_true,↓reduceIte];field_simp; ring }
  let z := fun b : Bool => if b then p else r
  refine ⟨μ,z,?_,?_,show 0 < t/(1+t) by positivity,rfl⟩
  · intro i
    rw [avg,Fintype.sum_bool]
    change t/(1+t)*p.val i+1/(1+t)*(q.val i+t*1*(q.val i-p.val i)) = q.val i
    field_simp;ring
  · intro b i
    cases b with
    | false => exact he.1 i
    | true => exact hp i

abbrev Trial (J : Type) := J → Bool

def backgrounds (K : Table A κ) (j : J) (z : ∀ l, Bool → Posterior (A l))
    (x : Trial J) := freeze K j (fun l => z l (x l))

/-- A minimal obstruction test. The selected input uses a common
candidate record set for both experiments. Other inputs independently
use just two reports with their specified priors. The j-coordinate of
the background is a dummy: it gets overwritten in every evaluation. -/
def Tests (K : Table A κ) (q : Inputs A) (j : J) (k : ℕ) : Prop :=
  ∀ (μ : J → Law Bool) (z : ∀ l, Bool → Posterior (A l)),
    (∀ l, FinitePrior (μ l) (z l) (q l)) → (∀ l b a, 0 < (z l b).val a) →
    ∀ (u v : Law (Option (Fin (2*(k+2)+1)))) (p : Option (Fin (2*(k+2)+1)) → Posterior (A j)),
      FinitePrior u p (q j) → FinitePrior v p (q j) → FiniteMomentMatch k u v p p →
      (∀ x a, 0 < (p x).val a) →
      agreement (backgrounds K j z) (independent μ) u p =
        agreement (backgrounds K j z) (independent μ) v p

theorem at_interior {K : Table A κ} (hk : Live K) {q : Inputs A} (hq : Full q)
    (j : J) {k : ℕ} (test : Tests K q j k) (p : Inputs A) (hp : Full p) :
    (freeze K j p).constantMassAt (q j) ∨ (freeze K j p).constantPosteriorAt (q j) := by
  choose μ z hz using fun l => install (q l) (p l) (hq l) (hp l)
  have hl (x : Trial J) : FeeLive (backgrounds K j z x) :=
    live_freeze hk j (fun l => (hz l).2.1 (x l))
  have ht (l : J) := (hz l).2.2.1
  have ha := necessary (q j) (hq j) _ (independent μ) hl k
    (test μ z (fun l => (hz l).1) (fun l => (hz l).2.1)) (fun _ => true)
    (prod_pos fun l _ => ht l)
  have he : (fun l => z l true) = p := funext fun l => (hz l).2.2.2
  unfold backgrounds at ha
  rwa [he] at ha

end Response.QRS.Separated
