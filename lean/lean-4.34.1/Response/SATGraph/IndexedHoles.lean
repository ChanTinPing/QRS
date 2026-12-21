module

public import Response.SATGraph.GlobalBlock
public import Response.SATGraph.Outward
@[expose] public section

/-!
# Identifying the observation kernel with physical block insertion

A side can use the same index set as the other side. Thus a tuple can
repeat an index if it names different physical sockets. No probability
measure on type counts or empirical histograms appears in this interface:
all equalities hold separately at each underlying word.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

theorem after_event {X : Type} [Fintype X] [Nonempty X]
    (J : Query X) (E : X → Prop) [DecidablePred E] [Nonempty {x // E x}]
    (h : ∀ x, J.bit x = if E x then 1 else 0) (f : X → ℝ) :
    avg (after (uniform X) J) f = avg (uniform {x // E x}) (fun a => f a.val) := by
  have he (g : X → ℝ) : avg (uniform X) (fun x => J.bit x * g x) =
      (Fintype.card X:ℝ)⁻¹ * ∑ x : {x // E x}, g x.val := by
    simp only [avg,uniform,h,ite_mul,zero_mul,one_mul,← mul_sum]
    rw [← sum_filter,sum_subtype (p := E) _ (by simp)]
  have hm : prob (uniform X) J = (Fintype.card X:ℝ)⁻¹ * Fintype.card {x // E x} := by
    simpa [prob] using he (fun _ => 1)
  have hpos : 0 < prob (uniform X) J := hm.symm ▸ by positivity
  apply mul_left_cancel₀ hpos.ne'
  rw [bayes,he,hm]
  simp only [avg,uniform,← mul_sum]
  field_simp

/-- A numbering of holes, shared across all hidden states giving the
same visible base graph. A tag contains a side when sides are present. -/
structure Tables (A I S : Type) where
  pick : A → I ↪ S
  separate : ∀ {a b : A} {i j}, pick a i = pick b j → i = j

namespace Tables

variable {A I S W : Type} {rev : A → A} {w : S → A} (T : Tables A I S)

def Exact (P : Pairing rev w) : Prop :=
  (∀ a i, P.Hole (T.pick a i)) ∧ ∀ x, P.Hole x → ∃ i, T.pick (w x) i = x

def colour (words : W → S → A) (j : S × A) : Query W where
  bit z := if words z j.1 = j.2 then 1 else 0
  nn z := by split <;> simp
  le z := by split <;> simp

def tests (words : W → S → A) (j : I × A) : Query W :=
  colour words (T.pick j.2 j.1, j.2)

theorem covered [Fintype I] [Fintype S] [Fintype A] [Nonempty I] [Nonempty S] [Nonempty A]
    (words : W → S → A) (a : A) :
    Covers (uniform (S × A)) (colour words) (uniform I) (fun i => T.tests words (i,a))
      ((Fintype.card (S × A):ℝ)/Fintype.card I) := by
  let e : I ↪ S × A := ⟨fun i => (T.pick a i,a),
    fun _ _ h => (T.pick a).injective (congrArg Prod.fst h)⟩
  exact covers_uniform e (fun _ => rfl)

def supply (P : Pairing rev w) (h : T.Exact P) (s : A) :
    {i // w (T.pick s i) = s} ≃ P.Supply s := by
  let F : {i // w (T.pick s i) = s} → P.Supply s :=
    fun i => ⟨T.pick s i.val,i.property,h.1 s i.val⟩
  refine Equiv.ofBijective F ⟨fun _ _ e => Subtype.ext ((T.pick s).injective ?_),?_⟩
  · exact congrArg Subtype.val e
  · rintro ⟨x,hx,hh⟩
    obtain ⟨i,hi⟩ := h.2 x hh
    rw [hx] at hi
    exact ⟨⟨i,(congrArg w hi).trans hx⟩,Subtype.ext hi⟩

theorem available_eq [Fintype I] [Fintype S] [Nonempty I] (words : W → S → A)
    (z : W) (P : Pairing rev (words z)) (h : T.Exact P) (s : A) :
    available (T.tests words) s z = (P.stock s:ℝ)/Fintype.card I := by
  have e := Fintype.card_congr (T.supply P h s)
  simp only [available,tests,colour,avg,uniform,← mul_sum,← sum_filter]
  rw [sum_subtype (p := fun i => words z (T.pick s i) = s) (F := inferInstance) _ (by simp)]
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,e,Pairing.stock,div_eq_mul_inv]
  ring

variable {k : ℕ}

def read (a : Fin k → A) (u : Fin k → I) (j : Fin k) := T.pick (a j) (u j)
def legal (a : Fin k → A) (u : Fin k → I) := Function.Injective (T.read a u)
def accepted (a : Fin k → A) (w : S → A) (u : Fin k → I) :=
  T.legal a u ∧ ∀ j, w (T.read a u j) = a j

theorem includes (a : Fin k → A) (u : Fin k → I) (h : Function.Injective u) :
    T.legal a u := fun _ _ e => h (T.separate e)

theorem offer_value (words : W → S → A) (z : W) (a : Fin k → A) (u : Fin k → I) :
    (offer (T.tests words) a (T.legal a) z).bit u =
      if T.accepted a (words z) u then 1 else 0 := by
  by_cases ha : T.legal a u
  · by_cases he : ∀ i, words z (T.read a u i) = a i
    · have h₁ : T.accepted a (words z) u := ⟨ha,he⟩
      unfold read at he
      simp [offer,incoming,tests,colour,ha,h₁,he]
    have h₁ : ¬ T.accepted a (words z) u := fun h => he h.2
    push Not at he
    obtain ⟨i,hi⟩ := he
    simp only [offer,ha,h₁,ite_true,ite_false,incoming]
    exact prod_eq_zero (mem_univ i) (by simpa [tests,colour,read] using hi)
  · have h₁ : ¬ T.accepted a (words z) u := fun h => ha h.1
    simp only [offer,ha,h₁,ite_false]

def realise (P : Pairing rev w) (h : T.Exact P) (v : Fin k → A) :
    {u // T.accepted (rev ∘ v) w u} ≃ Pairing.Attachment P v := by
  let F : {u // T.accepted (rev ∘ v) w u} → Pairing.Attachment P v := fun u =>
    { old := T.read (rev ∘ v) u.val
      inj := u.property.1
      label := u.property.2
      unused := fun j => h.1 _ _ }
  refine Equiv.ofBijective F ⟨?_,?_⟩
  · intro u v' e
    exact Subtype.ext (funext fun j => (T.pick _).injective (congrArg (fun a => a.old j) e))
  · intro b
    let z (j : Fin k) := (T.supply P h (rev (v j))).symm ⟨b.old j,b.label j,b.unused j⟩
    let u := fun j => (z j).val
    have he : T.read (rev ∘ v) u = b.old := by
      funext j
      have h₁ := (T.supply P h (rev (v j))).apply_symm_apply ⟨b.old j,b.label j,b.unused j⟩
      exact congrArg Subtype.val h₁
    have hu : T.accepted (rev ∘ v) w u := by
      unfold accepted legal
      rw [he]
      exact ⟨b.inj,b.label⟩
    exact ⟨⟨u,hu⟩,Pairing.Attachment.ext (congrFun he)⟩

variable [Fintype I] [Nonempty I]

def kernel (words : W → S → A) (a : Fin k → A) (z : W) :=
  after (uniform (Fin k → I)) (offer (T.tests words) a (T.legal a) z)

theorem weighted (words : W → S → A) (a : Fin k → A) (z : W) :
    Reweights (uniform _) (T.kernel words a z)
      (offer (T.tests words) a (T.legal a) z).bit :=
  reweight_after _ _

theorem rows (words : W → S → A) (z : W) (P : Pairing rev (words z)) (h : T.Exact P)
    (v : Fin k → A) [Fintype S] [Nonempty (Pairing.Attachment P v)]
    (f : (Fin k → S) → ℝ) :
    avg (T.kernel words (rev ∘ v) z) (fun j => f (T.read (rev ∘ v) j)) =
      avg (uniform (Pairing.Attachment P v)) (fun a => f a.old) := by
  let e := T.realise P h v
  have : Nonempty {u // T.accepted (rev ∘ v) (words z) u} :=
    ⟨e.symm (Classical.choice ‹Nonempty (Pairing.Attachment P v)›)⟩
  unfold kernel
  rw [after_event _ _ (T.offer_value words z (rev ∘ v))]
  unfold avg
  refine Fintype.sum_equiv e _ _ (fun u => ?_)
  simp only [uniform, Fintype.card_congr e]
  rfl

theorem physical [Fintype S] (words : W → S → A) (z : W)
    (P : Pairing rev (words z)) (h : T.Exact P)
    (v : Fin k → A) [Nonempty (Pairing.Attachment P v)]
    (f : (Fin k → S) → ℝ) (p : A → ℝ) (hp : ∀ a, p a ∈ Set.Ioc (0:ℝ) 1)
    (hf : ∀ u, |f u| ≤ 1) :
    |avg (uniform (Pairing.Attachment P v)) (fun a => f a.old) -
      avg (uniform (Fin k → I)) (fun j => f (T.read (rev ∘ v) j) *
        (normalizer p (rev ∘ v) * incoming (T.tests words) (rev ∘ v) z j))| ≤
    normalizer p (rev ∘ v) *
      ((∑ i, |(P.stock (rev (v i)):ℝ) / Fintype.card I - p (rev (v i))|) +
        2*((k:ℝ)^2 / Fintype.card I)) := by
  let a := rev ∘ v
  have he := offer_error (T.tests words) a (T.legal a) p hp (T.kernel words a)
    (T.weighted words a) (T.includes a) z
  have hg := avg_change (dominated_uniform (T.kernel words a z))
    (fun j => f (T.read a j))
  rw [← T.rows words z P h v f,← hg,← SATGraph.avg_sub]
  apply (abs_avg _ _).trans
  have heq : shortfall (T.tests words) p a z =
      ∑ i, |(P.stock (rev (v i)):ℝ) / Fintype.card I - p (rev (v i))| := by
    simp only [shortfall,T.available_eq words z P h,a,Function.comp_apply]
  rw [heq] at he
  apply le_trans _ he
  apply Probe.mono
  intro j
  dsimp only [a]
  rw [mul_comm (f _),← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf _)

end Tables
end Response.SATGraph
