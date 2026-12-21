module

public import Response.SumFree.Core.Process
@[expose] public section

/-! ## Scalar flow and root survival for the mixed comparison -/

namespace Response.SumFree
open Real Set
noncomputable section

theorem interval_compare {f g df dg : ℝ → ℝ} {d : ℝ}
    (h0 : f 0 ≤ g 0)
    (hf : ∀ t ∈ Icc 0 d, HasDerivAt f (df t) t)
    (hg : ∀ t ∈ Icc 0 d, HasDerivAt g (dg t) t)
    (h : ∀ t ∈ Icc 0 d, df t ≤ dg t) :
    ∀ t ∈ Icc 0 d, f t ≤ g t := by
  intro t ht
  exact image_le_of_deriv_right_le_deriv_boundary (f' := df) (B' := dg)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    h0 (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hg x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    (fun x hx => h x (Ico_subset_Icc_self hx)) ht

def mixedRate (ρ : ℝ) (a : ℝ → ℝ) (t : ℝ) :=
  exp (-a t - ρ * (a t)^2)

structure MixedFlow (ρ d : ℝ) (a : ℝ → ℝ) : Prop where
  nonnegative : 0 ≤ ρ
  initial : a 0 = 0
  derivative : ∀ t ∈ Icc 0 d, HasDerivAt a (mixedRate ρ a t) t

variable {ρ d : ℝ} {a : ℝ → ℝ}

theorem MixedFlow.bounds (h : MixedFlow ρ d a) :
    ∀ t ∈ Icc 0 d, 0 ≤ a t ∧ a t ≤ log (1+t) := by
  intro t ht
  constructor
  · exact interval_compare (f := fun _ => 0) (df := fun _ => 0)
      h.initial.ge (fun x _ => hasDerivAt_const x 0) h.derivative
      (fun _ _ => (exp_pos _).le) t ht
  · rw [le_log_iff_exp_le (by linarith [ht.1] : 0 < 1+t)]
    refine interval_compare (f := fun t => exp (a t)) (g := fun t => 1+t)
      (df := fun t => exp (a t) * mixedRate ρ a t) (dg := fun _ => 1)
      (by simp [h.initial]) (fun x hx => (h.derivative x hx).exp)
      (fun x _ => (hasDerivAt_id' x).const_add 1) ?_ t ht
    intro x _
    unfold mixedRate
    rw [← exp_add,exp_le_one_iff]
    linarith [mul_nonneg h.nonnegative (sq_nonneg (a x))]

theorem MixedFlow.inverse_derivative (h : MixedFlow ρ d a) (t : ℝ) (ht : t ∈ Icc 0 d) :
    HasDerivAt (fun x => exp (a x + ρ*(a x)^2)) (1+2*ρ*a t) t := by
  have ha := h.derivative t ht
  have he := (ha.add ((ha.mul ha).const_mul ρ)).exp
  simp only [← sq] at he
  convert he using 1
  unfold mixedRate
  have h1 : exp (a t + ρ*(a t)^2) * exp (-a t - ρ*(a t)^2) = 1 := by
    rw [← exp_add, show a t + ρ*(a t)^2 + (-a t - ρ*(a t)^2) = 0 by ring, exp_zero]
  linear_combination -(1+2*ρ*a t)*h1

theorem MixedFlow.survival (h : MixedFlow ρ d a) (t : ℝ) (ht : t ∈ Icc 0 d) :
    1/(1+(1+2*ρ*log (1+d))*t) ≤ mixedRate ρ a t ∧ mixedRate ρ a t ≤ 1/(1+t) := by
  let f := fun x => exp (a x + ρ*(a x)^2)
  let C := 1+2*ρ*log (1+d)
  have hf : ∀ x ∈ Icc 0 d, HasDerivAt f (1+2*ρ*a x) x := h.inverse_derivative
  have hlow : 1+t ≤ f t := by
    refine interval_compare (f := fun x => 1+x) (df := fun _ => 1)
      (by simp [f,h.initial]) (fun x _ => (hasDerivAt_id' x).const_add 1) hf ?_ t ht
    intro x hx
    exact le_add_of_nonneg_right (mul_nonneg (by linarith [h.nonnegative]) (h.bounds x hx).1)
  have hupp : f t ≤ 1+C*t := by
    refine interval_compare (g := fun x => 1+C*x) (dg := fun _ => C)
      (by simp [f,h.initial]) hf ?_ ?_ t ht
    · intro x _
      simpa using ((hasDerivAt_id' x).const_mul C).const_add 1
    · intro x hx
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ((h.bounds x hx).2.trans (log_le_log (by linarith [hx.1]) (by linarith [hx.2])))
        (by linarith [h.nonnegative]))
  have he : mixedRate ρ a t = 1/f t := by
    unfold mixedRate f
    rw [one_div, ← exp_neg, neg_add,sub_eq_add_neg]
  rw [he]
  exact ⟨one_div_le_one_div_of_le (exp_pos _) hupp,
    one_div_le_one_div_of_le (by linarith [ht.1]) hlow⟩

theorem MixedFlow.root_budget (h : MixedFlow ρ d a) (hd : 0 < d)
    (F f : ℝ → ℝ) (h0 : F 0 = 0)
    (hf : ∀ t ∈ Icc 0 d, HasDerivAt F (f t) t)
    (hb : ∀ t ∈ Icc 0 d, f t ≤ 2*mixedRate ρ a t) :
    F d / d ≤ 2*log (1+d)/d := by
  have ht : d ∈ Icc 0 d := ⟨hd.le,le_rfl⟩
  have hh := interval_compare (g := fun x => 2*a x) (dg := fun x => 2*mixedRate ρ a x)
    (by simp [h0,h.initial]) hf (fun x hx => (h.derivative x hx).const_mul 2) hb d ht
  exact div_le_div_of_nonneg_right (hh.trans (by linarith [(h.bounds d ht).2])) hd.le

end
end Response.SumFree

/-! ## Deferred decisions and the law of a stopped search -/

namespace Response.SumFree
open Finset
noncomputable section

/-- A finite adaptive read strategy. A leaf can record any output, including
    the complete transcript and whether the first repeated label was reached. -/
inductive ClockRead (L V A : Type*) where
  | done : A → ClockRead L V A
  | ask : L → (V → ClockRead L V A) → ClockRead L V A

namespace ClockRead
variable {L V A : Type*} [DecidableEq L]

def fresh : ClockRead L V A → Finset L → Prop
  | .done _, _ => True
  | .ask x next, used => x ∉ used ∧ ∀ v, (next v).fresh (insert x used)

def evaluate (table : L → V) : ClockRead L V A → A
  | .done a => a
  | .ask x next => (next (table x)).evaluate table

theorem unchanged (p : ClockRead L V A) (used : Finset L) (h : p.fresh used)
    (table : L → V) (x : L) (v : V) (hx : x ∈ used) :
    p.evaluate (Function.update table x v) = p.evaluate table := by
  induction p generalizing used with
  | done => rfl
  | ask y next ih =>
    have hne : y ≠ x := fun e => h.1 (e.symm ▸ hx)
    rw [evaluate,evaluate,Function.update_of_ne hne]
    exact ih _ _ (h.2 _) (mem_insert_of_mem hx)

variable [Fintype V] [Nonempty V]
def draw (payoff : A → ℝ) : ClockRead L V A → ℝ
  | .done a => payoff a
  | .ask _ next => (∑ v, (next v).draw payoff) / Fintype.card V

variable [Fintype L]

def average (payoff : A → ℝ) (p : ClockRead L V A) : ℝ :=
  (∑ table : L → V, payoff (p.evaluate table)) / Fintype.card (L → V)

def swapClock (x : L) (a : (L → V) × V) : (L → V) × V :=
  (Function.update a.1 x a.2, a.1 x)

omit [Fintype V] [Nonempty V] [Fintype L] in
theorem swapClock_twice (x : L) : Function.Involutive (swapClock (V := V) x) := by
  rintro ⟨table,v⟩
  simp [swapClock]

theorem deferred (p : ClockRead L V A) (used : Finset L) (h : p.fresh used)
    (payoff : A → ℝ) : p.average payoff = p.draw payoff := by
  have hc : (Fintype.card (L → V) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hv : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  induction p generalizing used with
  | done a =>
    simp [average, evaluate, draw]
  | ask x next ih =>
    let f := fun a : (L → V) × V => payoff ((next (a.1 x)).evaluate a.1)
    let g := fun a : (L → V) × V => payoff ((next a.2).evaluate a.1)
    have hsum := Fintype.sum_bijective (swapClock (V := V) x) (swapClock_twice x).bijective f g
      (by
        rintro ⟨table,v⟩
        unfold f g swapClock
        simp only
        rw [unchanged _ _ (h.2 _) table x v (mem_insert_self _ _)])
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm (f := fun table v => g (table,v))] at hsum
    simp only [f,g,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at hsum
    have hh : ∀ v, (next v).draw payoff = (next v).average payoff := fun v => (ih v _ (h.2 v)).symm
    rw [draw]
    simp only [hh,average,evaluate,div_eq_mul_inv,← sum_mul,← hsum]
    field_simp

variable {L' : Type*}
def relabel (f : L → L') : ClockRead L V A → ClockRead L' V A
  | .done a => .done a
  | .ask x next => .ask (f x) (fun v => (next v).relabel f)

omit [DecidableEq L] [Nonempty V] [Fintype L] in
theorem draw_relabel (p : ClockRead L V A) (f : L → L') (payoff : A → ℝ) :
    (p.relabel f).draw payoff = p.draw payoff := by
  induction p with
  | done => rfl
  | ask x next ih => simp only [relabel,draw,ih]

/-- The map from occurrences to real vertices need not be globally injective.
    Freshness is checked only along the realized branches before abort. -/
theorem same_transcript [DecidableEq L'] [Fintype L'] (p : ClockRead L V A)
    (f : L → L') (hp : p.fresh ∅) (hf : (p.relabel f).fresh ∅) (payoff : A → ℝ) :
    (p.relabel f).average payoff = p.average payoff := by
  rw [deferred _ _ hf,deferred _ _ hp,draw_relabel]

omit [DecidableEq L] [Fintype V] [Nonempty V] [Fintype L] in
theorem relabel_evaluate (p : ClockRead L V A) (f : L → L') (table : L' → V) :
    (p.relabel f).evaluate table = p.evaluate (table ∘ f) := by
  induction p with
  | done => rfl
  | ask x next ih => simp only [relabel,evaluate,ih,Function.comp_apply]

omit [DecidableEq L] [Fintype L] [Nonempty V] [Fintype V] in
theorem fresh_swap [DecidableEq L'] (p : ClockRead L V A) (f : L → L')
    (used : Finset L') (h : (p.relabel f).fresh used) (e : L' ≃ L') :
    (p.relabel (e ∘ f)).fresh (used.image e) := by
  induction p generalizing used with
  | done => trivial
  | ask x next ih =>
    simp only [relabel,fresh,Function.comp_apply] at h ⊢
    refine ⟨?_,?_⟩
    · intro hm
      obtain ⟨y,hy,he⟩ := mem_image.mp hm
      exact h.1 ((e.injective he) ▸ hy)
    · intro v
      simpa [image_insert] using ih v _ (h.2 v)

variable [DecidableEq L'] [Fintype L']

def Symmetric (w : (L' → V) → ℝ) (used : Finset L') : Prop :=
  ∀ x ∉ used, ∀ y ∉ used, ∀ table, w (table ∘ Equiv.swap x y) = w table

omit [Fintype L'] [Fintype V] [Nonempty V] in
theorem condition_symmetric {w : (L' → V) → ℝ} {used : Finset L'}
    (h : Symmetric w used) (x : L') (v : V) [DecidableEq V] :
    Symmetric (fun table => if table x = v then w table else 0) (insert x used) := by
  intro a ha b hb table
  simp only [mem_insert,not_or] at ha hb
  simp only [h a ha.2 b hb.2,Function.comp_apply,Equiv.swap_apply_of_ne_of_ne
    (Ne.symm ha.1) (Ne.symm hb.1)]

omit [Nonempty V] in
theorem split_value (u : L') (w : (L' → V) → ℝ)
    (F : V → (L' → V) → ℝ) [DecidableEq V] :
    (∑ table, w table * F (table u) table) =
      ∑ v, ∑ table, (if table u = v then w table else 0) * F v table := by
  rw [sum_comm (f := fun v table => (if table u = v then w table else 0) * F v table)]
  apply Fintype.sum_congr
  intro table
  simp [ite_mul]

omit [Fintype L] [DecidableEq L] [Nonempty V] in
theorem symmetric_read [DecidableEq V] (p : ClockRead L V A) (payoff : A → ℝ)
    (f g : L → L') (used : Finset L') (w : (L' → V) → ℝ)
    (hf : (p.relabel f).fresh used) (hg : (p.relabel g).fresh used)
    (hw : Symmetric w used) :
    (∑ table : L' → V, w table * payoff ((p.relabel f).evaluate table)) =
    ∑ table : L' → V, w table * payoff ((p.relabel g).evaluate table) := by
  induction p generalizing g used w with
  | done => rfl
  | ask x next ih =>
    let e := Equiv.swap (f x) (g x)
    have he : e (g x) = f x := Equiv.swap_apply_right _ _
    have hf' : f x ∉ used := hf.1
    have hg' : g x ∉ used := hg.1
    have hu : used.image e = used := by
      have hfix : ∀ y ∈ used, e y = y := fun y hy =>
        Equiv.swap_apply_of_ne_of_ne (fun a => hf' (a ▸ hy)) (fun a => hg' (a ▸ hy))
      exact (image_congr hfix).trans image_id
    have hinv : Function.Involutive (fun table : L' → V => table ∘ e) := by
      intro table
      funext y
      simp [e]
    let P := ClockRead.ask x next
    have hs :
        (∑ table : L' → V, w table * payoff ((P.relabel (e ∘ g)).evaluate table)) =
        ∑ table : L' → V, w table * payoff ((P.relabel g).evaluate table) := by
      apply Fintype.sum_bijective _ hinv.bijective
      intro table
      rw [hw (f x) hf' (g x) hg' table, relabel_evaluate,relabel_evaluate]
      rfl
    apply Eq.trans _ hs
    unfold P
    simp only [relabel,evaluate,Function.comp_apply,he]
    rw [split_value (f x) w (fun v table => payoff (((next v).relabel f).evaluate table)),
        split_value (f x) w (fun v table => payoff (((next v).relabel (e ∘ g)).evaluate table))]
    apply Fintype.sum_congr
    intro v
    apply ih v _ _ _ (hf.2 v) _ (condition_symmetric hw (f x) v)
    have hr := fresh_swap (next v) g _ (hg.2 v) e
    rwa [image_insert,hu,he] at hr

omit [Fintype L] [DecidableEq L] [Nonempty V] in
theorem rank_read [DecidableEq V] (p : ClockRead L V A) (payoff : A → ℝ)
    (f g : L → L') (hf : (p.relabel f).fresh ∅) (hg : (p.relabel g).fresh ∅) :
    let w := fun table : L' → V => by
      classical
      exact if Function.Injective table then (1:ℝ) else 0
    (∑ table : L' → V, w table * payoff ((p.relabel f).evaluate table)) =
    ∑ table : L' → V, w table * payoff ((p.relabel g).evaluate table) := by
  classical
  intro w
  apply symmetric_read p payoff f g ∅ w hf hg
  intro x _ y _ table
  have he : Function.Injective (table ∘ Equiv.swap x y) ↔ Function.Injective table := by
    constructor
    · intro h a b h1
      have ht := h (a₁ := Equiv.swap x y a) (a₂ := Equiv.swap x y b) (by simpa using h1)
      exact (Equiv.swap x y).injective ht
    · exact fun h => h.comp (Equiv.swap x y).injective
  unfold w
  simp only [he]

end ClockRead

variable {Ω : Type*} [Fintype Ω]

def mass (ω : Ω → Outcome) (w : Ω → ℝ) (o : Outcome) : ℝ :=
  ∑ i, if ω i = o then w i else 0

theorem push_mass (ω : Ω → Outcome) (w : Ω → ℝ) (p : Outcome → ℝ) :
    ∑ o ∈ univ.image ω, mass ω w o * p o = ∑ i, w i * p (ω i) := by
  simp only [mass,sum_mul]
  rw [sum_comm]
  apply Fintype.sum_congr
  intro i
  simp [ite_mul]

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {s : Finset G} {x : G}

def pushCoupling (ω : Ω → Outcome) (w : Ω → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (ha : ∑ i, w i * (if (ω i).actual then 1 else 0) = realAccept s x)
    (he : ∀ i, (ω i).abort = false → (ω i).actual = (ω i).ideal) :
    RootCoupling s x where
  support := univ.image ω
  weight := mass ω w
  nonnegative o _ := by
    apply sum_nonneg
    intro i _
    split
    · exact hw i
    · exact le_rfl
  total := by simpa using (push_mass ω w (fun _ => 1)).trans (by simpa using ht)
  marginal := by simpa [mul_ite] using (push_mass ω w (fun o => if o.actual then 1 else 0)).trans ha
  agree := by
    intro o ho
    obtain ⟨i,_,rfl⟩ := mem_image.mp ho
    exact he i


def successful : Option Bool → ℝ
  | some true => 1
  | _ => 0

def aborted : Option Bool → ℝ
  | none => 1
  | _ => 0

/-- Transfer a stopped search from fresh occurrence slots to fresh real slots.
    An aborted search contributes zero to the reference decision. Its abort
    probability is preserved exactly. Both are evaluated in the ideal model. -/
theorem stopped_clock_coupling {L I V : Type*} [DecidableEq I] [Fintype I] [Fintype V]
    [DecidableEq V] (p : ClockRead L V (Option Bool)) (occ real : L → I)
    (ho : (p.relabel occ).fresh ∅) (hr : (p.relabel real).fresh ∅)
    (w : (I → V) → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hsym : ClockRead.Symmetric w ∅)
    (actual : (I → V) → Bool)
    (ha : ∑ i, w i * (if actual i then 1 else 0) = realAccept s x)
    (he : ∀ i b, (p.relabel real).evaluate i = some b → actual i = b) :
    ∃ c : RootCoupling s x,
      c.reference = ∑ i, w i * successful ((p.relabel occ).evaluate i) ∧
      c.failure = ∑ i, w i * aborted ((p.relabel occ).evaluate i) := by
  let out := fun i : I → V => (p.relabel real).evaluate i
  let ω := fun i => Outcome.mk (actual i) ((out i).getD false) (out i).isNone
  have hagree : ∀ i, (ω i).abort = false → (ω i).actual = (ω i).ideal := by
    intro i h
    change (out i).isNone = false at h
    change actual i = (out i).getD false
    cases hh : out i with
    | none => simp [hh] at h
    | some b => exact he i b hh
  refine ⟨pushCoupling ω w hw ht ha hagree,?_,?_⟩
  · apply Eq.trans _ (ClockRead.symmetric_read p successful real occ ∅ w hr ho hsym)
    have hc := push_mass ω w (fun o => if o.ideal then 1 else 0)
    have hp : ∀ i, (if (ω i).ideal then (1:ℝ) else 0) = successful (out i) := by
      intro i
      change (if (out i).getD false then (1:ℝ) else 0) = successful (out i)
      rcases out i with _ | (_|_) <;> rfl
    simp only [hp] at hc
    simpa [RootCoupling.reference, pushCoupling, mul_ite, out] using hc
  · apply Eq.trans _ (ClockRead.symmetric_read p aborted real occ ∅ w hr ho hsym)
    have hc := push_mass ω w (fun o => if o.abort then 1 else 0)
    have hp : ∀ i, (if (ω i).abort then (1:ℝ) else 0) = aborted (out i) := by
      intro i
      change (if (out i).isNone then (1:ℝ) else 0) = aborted (out i)
      cases out i <;> rfl
    simp only [hp] at hc
    simpa [RootCoupling.failure, pushCoupling, mul_ite, out] using hc

end
end Response.SumFree

/-! ## Real priority marginal under exchangeable rankings -/

namespace Response.SumFree
open Finset
noncomputable section
variable {G I V : Type*} [DecidableEq G] [DecidableEq I] [LinearOrder V]

def earliest (d : Finset G) (hd : d.Nonempty) (r : G → V) :=
  Classical.choose (exists_min_image d r hd)

omit [DecidableEq G] in
theorem earliest_spec (d : Finset G) (hd : d.Nonempty) (r : G → V) :
    earliest d hd r ∈ d ∧ ∀ y ∈ d, r (earliest d hd r) ≤ r y :=
  Classical.choose_spec (exists_min_image d r hd)

theorem earliest_swap (d : Finset G) (hd : d.Nonempty) {x y : G}
    (hx : x ∈ d) (hy : y ∈ d) (e : G → I) (he : Function.Injective e)
    (r : I → V) (hr : Function.Injective r) :
    earliest d hd ((r ∘ Equiv.swap (e x) (e y)) ∘ e) =
      Equiv.swap x y (earliest d hd (r ∘ e)) := by
  have hm : ∀ a ∈ d, Equiv.swap x y a ∈ d := by
    intro a ha
    rw [Equiv.swap_apply_def]
    split_ifs <;> assumption
  have eq : (r ∘ Equiv.swap (e x) (e y)) ∘ e = (r ∘ e) ∘ Equiv.swap x y := by
    funext a
    simp only [Function.comp_apply, Equiv.swap_apply_def, he.eq_iff]
    split_ifs <;> rfl
  rw [eq]
  let u := earliest d hd (r ∘ e)
  let v := earliest d hd ((r ∘ e) ∘ Equiv.swap x y)
  have hu := earliest_spec d hd (r ∘ e)
  have hv := earliest_spec d hd ((r ∘ e) ∘ Equiv.swap x y)
  have hc : (r ∘ e) (Equiv.swap x y v) ≤ (r ∘ e) u := by
    simpa [v,u] using hv.2 _ (hm _ hu.1)
  have hf : (r ∘ e) u ≤ (r ∘ e) (Equiv.swap x y v) := hu.2 _ (hm _ hv.1)
  have h := (hr.comp he) (hc.antisymm hf)
  exact (Equiv.swap x y).injective (by rw [Equiv.swap_apply_self]; exact h)

def DeckLaw (e : G → I) (w : (I → V) → ℝ) (d : Finset G) : Prop :=
  (∀ r, w r ≠ 0 → Function.Injective r) ∧
  ∀ x ∈ d, ∀ y ∈ d, ∀ r, w (r ∘ Equiv.swap (e x) (e y)) = w r

def firstMass (e : G → I) (w : (I → V) → ℝ) (d : Finset G) (hd : d.Nonempty)
    (x : G) (r : I → V) : ℝ :=
  if earliest d hd (r ∘ e) = x then w r else 0

theorem next_law (e : G → I) (he : Function.Injective e) (w : (I → V) → ℝ)
    (d : Finset G) (hd : d.Nonempty) (h : DeckLaw e w d) (x : G) :
    DeckLaw e (firstMass e w d hd x) (d.erase x) := by
  constructor
  · intro r hr
    apply h.1
    intro hn
    simp [firstMass,hn] at hr
  intro a ha b hb r
  obtain ⟨hna,ha⟩ := mem_erase.mp ha
  obtain ⟨hnb,hb⟩ := mem_erase.mp hb
  unfold firstMass
  rw [h.2 a ha b hb]
  by_cases hw : w r = 0
  · simp [hw]
  rw [earliest_swap d hd ha hb e he r (h.1 r hw)]
  have hx := Equiv.swap_apply_of_ne_of_ne (Ne.symm hna) (Ne.symm hnb)
  have hh : ∀ u, Equiv.swap a b u = x ↔ u = x := fun u => by
    exact (show Equiv.swap a b u = x ↔ Equiv.swap a b u = Equiv.swap a b x by rw [hx]).trans
      (Equiv.swap a b).injective.eq_iff
  simp only [hh]

variable [Fintype I] [Fintype V]

theorem first_mass_eq (e : G → I) (he : Function.Injective e) (w : (I → V) → ℝ)
    (d : Finset G) (hd : d.Nonempty) (h : DeckLaw e w d) {x y : G}
    (hx : x ∈ d) (hy : y ∈ d) :
    (∑ r, firstMass e w d hd x r) = ∑ r, firstMass e w d hd y r := by
  have hh : Function.Involutive (fun r : I → V => r ∘ Equiv.swap (e x) (e y)) := by
    intro r
    funext i
    simp
  apply Fintype.sum_bijective _ hh.bijective
  intro r
  unfold firstMass
  rw [h.2 x hx y hy]
  by_cases hw : w r = 0
  · simp [hw]
  rw [earliest_swap d hd hx hy e he r (h.1 r hw)]
  have ht : ∀ a, Equiv.swap x y a = y ↔ a = x := fun a =>
    (show Equiv.swap x y a = y ↔ Equiv.swap x y a = Equiv.swap x y x by
      rw [Equiv.swap_apply_left]).trans (Equiv.swap x y).injective.eq_iff
  simp only [ht]

theorem first_uniform (e : G → I) (he : Function.Injective e) (w : (I → V) → ℝ)
    (d : Finset G) (hd : d.Nonempty) (h : DeckLaw e w d) {x : G} (hx : x ∈ d) :
    (∑ r, firstMass e w d hd x r) = (∑ r, w r) / d.card := by
  have hc : (d.card : ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr hd
  rw [eq_div_iff hc, mul_comm, ← nsmul_eq_mul, ← sum_const]
  have hi : ∀ y ∈ d, (∑ r, firstMass e w d hd x r) = ∑ r, firstMass e w d hd y r :=
    fun _ hy => first_mass_eq e he w d hd h hx hy
  rw [sum_congr rfl hi,sum_comm]
  apply Fintype.sum_congr
  intro r
  simp [firstMass,(earliest_spec d hd (r ∘ e)).1]

variable [AddCommGroup G] [Fintype G]

def play (r : G → V) : ℕ → Finset G → Finset G → Finset G
  | 0, _, s => s
  | k+1, d, s => if hd : d.Nonempty then
      let x := earliest d hd r
      play r k (d.erase x) (scanNext s x)
    else s

theorem rank_scan (e : G → I) (he : Function.Injective e) (w : (I → V) → ℝ)
    (f : Finset G → ℝ) (k : ℕ) (d s : Finset G) (h : DeckLaw e w d) :
    (∑ r, w r * f (play (r ∘ e) k d s)) = (∑ r, w r) * scan f k d s := by
  induction k generalizing d s w with
  | zero => simp [scan,play,sum_mul]
  | succ k ih =>
    by_cases hd : d.Nonempty
    · have hx : (∑ r, w r * f (play (r ∘ e) (k+1) d s)) = ∑ x ∈ d, ∑ r,
          firstMass e w d hd x r * f (play (r ∘ e) k (d.erase x) (scanNext s x)) := by
        rw [sum_comm (f := fun x r => firstMass e w d hd x r *
          f (play (r ∘ e) k (d.erase x) (scanNext s x)))]
        apply Fintype.sum_congr
        intro r
        simp [firstMass,ite_mul,(earliest_spec d hd (r ∘ e)).1,play,hd]
      rw [hx]
      have hstep : ∀ x ∈ d, (∑ r, firstMass e w d hd x r *
            f (play (r ∘ e) k (d.erase x) (scanNext s x))) =
          ((∑ r, w r) / d.card) * scan f k (d.erase x) (scanNext s x) := by
        intro x hxd
        rw [ih _ _ _ (next_law e he w d hd h x),first_uniform e he w d hd h hxd]
      rw [sum_congr rfl hstep, ← mul_sum, scan]
      simp only [hd.ne_empty,↓reduceIte]
      ring
    · simp [scan,play,not_nonempty_iff_eq_empty.mp hd,sum_mul]

def acceptedAt (s : Finset G) (x : G) (r : G → V) : Bool :=
  decide (x ∈ play r (available s).card (available s) s)

theorem rank_marginal (s : Finset G) (x : G)
    (e : G → I) (he : Function.Injective e) (w : (I → V) → ℝ)
    (ht : ∑ r, w r = 1) (hinj : ∀ r, w r ≠ 0 → Function.Injective r)
    (hsym : ClockRead.Symmetric w ∅) :
    (∑ r, w r * (if acceptedAt s x (r ∘ e) then 1 else 0)) = realAccept s x := by
  have hd : DeckLaw e w (available s) :=
    ⟨hinj,fun a _ b _ => hsym (e a) (by simp) (e b) (by simp)⟩
  have h := rank_scan e he w (indicator (fun t => x ∈ t)) (available s).card (available s) s hd
  rw [ht,one_mul] at h
  apply Eq.trans _ h
  apply Fintype.sum_congr
  intro r
  by_cases hx : x ∈ play (r ∘ e) (available s).card (available s) s
  · simp [acceptedAt,indicator,hx]
  · simp [acceptedAt,indicator,hx]

theorem ranked_clock_coupling {L : Type*} (s : Finset G) (x : G)
    (e : G → I) (he : Function.Injective e)
    (p : ClockRead L V (Option Bool)) (occ : L → I) (lab : L → G)
    (ho : (p.relabel occ).fresh ∅) (hr : (p.relabel (e ∘ lab)).fresh ∅)
    (w : (I → V) → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hsym : ClockRead.Symmetric w ∅) (hinj : ∀ r, w r ≠ 0 → Function.Injective r)
    (hag : ∀ i b, Function.Injective i → (p.relabel (e ∘ lab)).evaluate i = some b → acceptedAt s x (i ∘ e) = b) :
    ∃ c : RootCoupling s x,
      c.reference = ∑ i, w i * successful ((p.relabel occ).evaluate i) ∧
      c.failure = ∑ i, w i * aborted ((p.relabel occ).evaluate i) :=
  by
    classical
    let r := p.relabel (e ∘ lab)
    let act := fun i => if Function.Injective i then acceptedAt s x (i ∘ e)
      else (r.evaluate i).getD false
    apply stopped_clock_coupling p occ (e ∘ lab) ho hr w hw ht hsym act
    · apply Eq.trans _ (rank_marginal s x e he w ht hinj hsym)
      apply Fintype.sum_congr
      intro i
      by_cases hi : w i = 0
      · simp [hi]
      · simp [act,hinj i hi]
    · intro i b hb
      change r.evaluate i = some b at hb
      unfold act
      split
      · exact hag i b (by assumption) hb
      · simp [hb]

variable (I : Type*) [Fintype I] [DecidableEq I]

open scoped Classical in
def uniformRanks (r : I → Fin (Fintype.card I)) : ℝ :=
  if Function.Injective r then
    1 / ((univ.filter fun f : I → Fin (Fintype.card I) => Function.Injective f).card : ℝ)
  else 0

theorem uniformRanks_spec :
    (∀ r, 0 ≤ uniformRanks I r) ∧ (∑ r, uniformRanks I r) = 1 ∧
    ClockRead.Symmetric (uniformRanks I) ∅ ∧
    ∀ r, uniformRanks I r ≠ 0 → Function.Injective r := by
  classical
  let R := (univ.filter fun f : I → Fin (Fintype.card I) => Function.Injective f)
  have hn : R.Nonempty := ⟨Fintype.equivFin I,mem_filter.mpr
    ⟨mem_univ _,(Fintype.equivFin I).injective⟩⟩
  have hc : (R.card : ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr hn
  refine ⟨?_,?_,?_,?_⟩
  · intro r
    unfold uniformRanks
    split <;> positivity
  · unfold uniformRanks
    rw [← sum_filter (fun r : I → Fin (Fintype.card I) => Function.Injective r)
      (fun _ => 1 / (R.card : ℝ)),sum_const,nsmul_eq_mul]
    exact mul_div_cancel₀ _ hc
  · intro a _ b _ r
    have h : Function.Injective (r ∘ Equiv.swap a b) ↔ Function.Injective r := by
      constructor
      · intro hr x y he
        exact (Equiv.swap a b).injective (hr (by simpa using he))
      · exact fun hr => hr.comp (Equiv.swap a b).injective
    simp only [uniformRanks,h]
  · intro r h
    by_contra hn'
    simp [uniformRanks, hn'] at h

end
end Response.SumFree

/-! ## Decisions from earlier accepted blockers and finite certificates -/

namespace Response.SumFree
open Finset
noncomputable section
variable {G V : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [LinearOrder V]

theorem scanNext_contains (s : Finset G) (x : G) : s ⊆ scanNext s x := by
  unfold scanNext
  split
  · exact subset_insert _ _
  · rfl

theorem scanNext_subset (s : Finset G) (x : G) : scanNext s x ⊆ insert x s := by
  unfold scanNext
  split
  · rfl
  · exact subset_insert _ _

theorem play_invariants (r : G → V) (k : ℕ) (d s : Finset G) (hs : Legal s) :
    s ⊆ play r k d s ∧ play r k d s ⊆ s ∪ d ∧ Legal (play r k d s) := by
  induction k generalizing d s with
  | zero => exact ⟨by rfl,subset_union_left,hs⟩
  | succ k ih =>
    rw [play]
    split
    · rename_i hd
      let x := earliest d hd r
      have hx : x ∈ d := (earliest_spec d hd r).1
      have hl : Legal (scanNext s x) := by
        unfold scanNext
        split
        · exact (mem_available.mp (by assumption : x ∈ available s)).2
        · exact hs
      obtain ⟨h1,h2,h3⟩ := ih (d.erase x) _ hl
      refine ⟨(scanNext_contains s x).trans h1, h2.trans ?_,h3⟩
      intro y hy
      rcases mem_union.mp hy with h|h
      · rcases mem_insert.mp (scanNext_subset s x h) with rfl|h
        · exact mem_union_right _ hx
        · exact mem_union_left _ h
      · exact mem_union_right _ (mem_erase.mp h).2
    · exact ⟨by rfl,subset_union_left,hs⟩

def before (r : G → V) (s t : Finset G) (x : G) :=
  s ∪ t.filter (fun y => r y < r x)

theorem play_before (r : G → V) (hr : Function.Injective r)
    (k : ℕ) (d s : Finset G) (hk : d.card ≤ k) (hs : Legal s)
    (hdis : Disjoint s d) {x : G} (hx : x ∈ d) :
    x ∈ play r k d s ↔ x ∈ available (before r s (play r k d s) x) := by
  induction k generalizing d s with
  | zero => have := card_pos.mpr (show d.Nonempty from ⟨_,hx⟩); omega
  | succ k ih =>
    have hd : d.Nonempty := ⟨_,hx⟩
    let y := earliest d hd r
    let t := scanNext s y
    let T := play r k (d.erase y) t
    have hy : y ∈ d := (earliest_spec d hd r).1
    have hm : ∀ v ∈ d, r y ≤ r v := (earliest_spec d hd r).2
    have he : play r (k+1) d s = T := by simp only [play,hd,↓reduceDIte]; rfl
    have ht : Legal t := by
      unfold t scanNext
      split
      · exact (mem_available.mp (by assumption : y ∈ available s)).2
      · exact hs
    obtain ⟨h1,h2,_⟩ := play_invariants r k (d.erase y) t ht
    have h3 : s ⊆ t := scanNext_contains s y
    rw [he]
    by_cases hxy : x = y
    · have ha : before r s T x = s := by
        apply Subset.antisymm _ subset_union_left
        intro v hv
        rcases mem_union.mp hv with h|h
        · exact h
        obtain ⟨h,hlt⟩ := mem_filter.mp h
        have hu : v ∈ s ∪ d :=
          (play_invariants r (k+1) d s hs).2.1 (by rwa [he])
        rcases mem_union.mp hu with h|h
        · exact h
        · exact False.elim (not_lt.mpr (hm v h) (by rwa [← hxy]))
      rw [ha]
      constructor
      · intro h
        rcases mem_union.mp (h2 h) with h|h
        · unfold t scanNext at h
          split at h
          · rwa [hxy]
          · exact False.elim (disjoint_left.mp hdis h hx)
        · exact False.elim ((mem_erase.mp h).1 hxy)
      · intro h
        apply h1
        unfold t scanNext
        rw [←hxy]
        simp [h]
    · have hlt : r y < r x := lt_of_le_of_ne (hm _ hx) (hr.ne (Ne.symm hxy))
      have hb : before r s T x = before r t T x := by
        apply Subset.antisymm (union_subset_union h3 (by rfl))
        intro v hv
        rcases mem_union.mp hv with h|h
        · rcases mem_insert.mp (scanNext_subset s y h) with hvy|h'
          · exact mem_union_right _ (mem_filter.mpr ⟨h1 h, by rwa [hvy]⟩)
          · exact mem_union_left _ h'
        · exact mem_union_right _ h
      have hdk : (d.erase y).card ≤ k := by
        have := card_erase_add_one hy
        omega
      have hds : Disjoint t (d.erase y) := by
        rw [disjoint_left]
        intro v hv he'
        obtain ⟨hn,hd'⟩ := mem_erase.mp he'
        exact disjoint_left.mp hdis ((mem_insert.mp (scanNext_subset s y hv)).resolve_left hn) hd'
      rw [hb]
      exact ih _ _ hdk ht hds (mem_erase.mpr ⟨hxy,hx⟩)

def Candidate (s : Finset G) (x : G) (B : Finset G) : Prop :=
  (∃ y ∈ available s, x ≠ y ∧ Conflict s x y ∧ B = {y}) ∨
  (∃ y ∈ available s, ∃ z ∈ available s,
    x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ Triple x y z ∧ B = {y,z})

def earlierAccepted (s : Finset G) (r : G → V) (x y : G) : Prop :=
  r y < r x ∧ acceptedAt s y r = true

theorem earlier_iff {s : Finset G} (x y : G) (r : G → V) :
    y ∈ before r s (play r (available s).card (available s) s) x \ s ↔
    y ∈ available s ∧ earlierAccepted s r x y := by
  have hy : y ∈ play r (available s).card (available s) s → y ∈ s ∪ available s := by
    intro h
    by_cases hs : Legal s
    · exact (play_invariants _ _ _ _ hs).2.1 h
    · have he : available s = ∅ := by
        by_contra hn
        obtain ⟨z,hz⟩ := ne_empty_iff_nonempty.mp hn
        exact hs (legal_mono (subset_insert z s) (mem_available.mp hz).2)
      simp [he,play] at h
      exact mem_union_left _ h
  rw [Finset.mem_sdiff]
  simp only [before,mem_union,mem_filter,earlierAccepted,acceptedAt,decide_eq_true_eq]
  constructor
  · rintro ⟨h,hn⟩
    obtain ⟨hm,hl⟩ := h.resolve_left hn
    exact ⟨(mem_union.mp (hy hm)).resolve_left hn,hl,hm⟩
  · rintro ⟨h,hl,hm⟩
    exact ⟨.inr ⟨hm,hl⟩,(mem_available.mp h).1⟩

/-- The real decision is characterized entirely by strictly earlier decisions.
    A binary candidate is a singleton and a triple contributes one unordered pair. -/
theorem blocker_equation {s : Finset G} (hs : Legal s) {x : G} (hx : x ∈ available s)
    (r : G → V) (hr : Function.Injective r) :
    acceptedAt s x r = true ↔
    ¬ ∃ B, Candidate s x B ∧ ∀ y ∈ B, earlierAccepted s r x y := by
  let T := play r (available s).card (available s) s
  let t := before r s T x
  have hd : Disjoint s (available s) := disjoint_left.mpr (fun _ h ha => (mem_available.mp ha).1 h)
  obtain ⟨hst,_,hl⟩ := play_invariants r (available s).card (available s) s hs
  have ht : Legal t := legal_mono (union_subset hst (filter_subset _ _)) hl
  have hn : x ∉ t := by
    intro h
    rcases mem_union.mp h with h|h
    · exact (mem_available.mp hx).1 h
    · exact lt_irrefl _ (mem_filter.mp h).2
  have hn' : ∀ y ∈ t \ s, x ≠ y := fun y hy e => hn (e.symm ▸ (Finset.mem_sdiff.mp hy).1)
  rw [acceptedAt,decide_eq_true_eq,play_before r hr _ _ s le_rfl hs hd hx,
    mixed_update (show s ⊆ t from subset_union_left) ht hx]
  constructor
  · rintro ⟨_,h1,h2⟩ ⟨B,hB,he⟩
    rcases hB with ⟨y,hy,_,hc,rfl⟩|⟨y,hy,z,hz,_,_,hne,hc,rfl⟩
    · exact h1 y ((earlier_iff _ _ _).mpr ⟨hy,he _ (by simp)⟩) hc
    · exact h2 y ((earlier_iff _ _ _).mpr ⟨hy,he _ (by simp)⟩)
        z ((earlier_iff _ _ _).mpr ⟨hz,he _ (by simp)⟩) hne hc
  · intro h
    refine ⟨hn,?_,?_⟩
    · intro y hy hc
      obtain ⟨ha,hb⟩ := (earlier_iff _ _ _).mp hy
      exact h ⟨{y},.inl ⟨y,ha,hn' _ hy,hc,rfl⟩,by simpa using hb⟩
    · intro y hy z hz hne hc
      obtain ⟨ha,hb⟩ := (earlier_iff _ _ _).mp hy
      obtain ⟨ha',hb'⟩ := (earlier_iff _ _ _).mp hz
      refine h ⟨{y,z},.inr ⟨y,ha,z,ha',hn' _ hy,hn' _ hz,hne,hc,rfl⟩,?_⟩
      intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl <;> assumption

/-- A finite decision certificate. For a rejected pair test one failed child
    suffices. This permits the chronological race to stop before resolving
    the other child. -/
def Certified (s : Finset G) (r : G → V) : ℕ → G → Bool → Prop
  | 0, _, _ => False
  | k+1, x, true => x ∈ available s ∧ ∀ B, Candidate s x B → ∃ y ∈ B,
      r x ≤ r y ∨ (r y < r x ∧ Certified s r k y false)
  | k+1, x, false => x ∈ available s ∧ ∃ B, Candidate s x B ∧
      ∀ y ∈ B, r y < r x ∧ Certified s r k y true

theorem Certified.sound {s : Finset G} (hs : Legal s) {r : G → V} (hr : Function.Injective r)
    {k : ℕ} {x : G} {b : Bool} (proof : Certified s r k x b) : acceptedAt s x r = b := by
  induction k generalizing x b with
  | zero => simp [Certified] at proof
  | succ k ih =>
    cases b with
    | true =>
      obtain ⟨hx,fail⟩ := proof
      rw [blocker_equation hs hx r hr]
      rintro ⟨B,hB,he⟩
      obtain ⟨y,hy,h⟩ := fail B hB
      rcases h with h | ⟨_,h⟩
      · exact (not_lt.mpr h) (he _ hy).1
      · exact Bool.false_ne_true ((ih h).symm.trans (he _ hy).2)
    | false =>
      obtain ⟨hx,B,hB,success⟩ := proof
      apply Bool.eq_false_iff.mpr
      intro h
      exact (blocker_equation hs hx r hr).mp h ⟨B,hB,fun y hy => ⟨(success _ hy).1, ih (success _ hy).2⟩⟩

theorem candidate_available {s : Finset G} {x : G} {B : Finset G}
    (h : Candidate s x B) : B ⊆ available s := by
  rcases h with ⟨y,hy,_,_,rfl⟩|⟨y,hy,z,hz,_,_,_,_,rfl⟩
  · exact singleton_subset_iff.mpr hy
  · exact insert_subset hy (singleton_subset_iff.mpr hz)

theorem certified_complete {m : ℕ} {r : G → Fin m} (hr : Function.Injective r)
    {s : Finset G} (hs : Legal s) (k : ℕ) {x : G} (hx : x ∈ available s)
    (hk : (r x).val < k) : Certified s r k x (acceptedAt s x r) := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    cases he : acceptedAt s x r with
    | true =>
      have hh := (blocker_equation hs hx r hr).mp he
      refine ⟨hx,?_⟩
      intro B hB
      by_contra hn
      apply hh
      refine ⟨B,hB,?_⟩
      intro y hy
      have hcomp : r y < r x := lt_of_not_ge (fun h => hn ⟨y,hy,.inl h⟩)
      have hp := ih (candidate_available hB hy)
        (by have : (r y).val < (r x).val := hcomp; omega)
      refine ⟨hcomp,?_⟩
      cases hf : acceptedAt s y r with
      | true => rfl
      | false => exact (hn ⟨y,hy,.inr ⟨hcomp,by rwa [hf] at hp⟩⟩).elim
    | false =>
      have hh : ¬ acceptedAt s x r = true := by simp [he]
      rw [blocker_equation hs hx r hr, not_not] at hh
      obtain ⟨B,hB,h⟩ := hh
      refine ⟨hx,B,hB,?_⟩
      intro y hy
      obtain ⟨hcomp,htrue⟩ := h y hy
      refine ⟨hcomp,?_⟩
      rw [← htrue]
      exact ih (candidate_available hB hy) (by have : (r y).val < (r x).val := hcomp; omega)

variable {L : Type} [Fintype L] [DecidableEq L]

/-- Use disjoint slots for ideal occurrences and real labels. The only
    semantic check for a successful leaf is its finite local certificate. -/
structure CheckedSearch (L : Type) [Fintype L] [DecidableEq L] (s : Finset G) (x : G) where
  tree : ClockRead L (Fin (Fintype.card (L ⊕ G))) (Option Bool)
  label : L → G
  fresh_occ : (tree.relabel (Sum.inl : L → L ⊕ G)).fresh ∅
  fresh_real : (tree.relabel (fun v => (Sum.inr (label v) : L ⊕ G))).fresh ∅
  certificate : ∀ r : L ⊕ G → Fin (Fintype.card (L ⊕ G)), ∀ b,
    Function.Injective r →
    (tree.relabel (fun v => (Sum.inr (label v) : L ⊕ G))).evaluate r = some b →
    ∃ k, Certified s (r ∘ Sum.inr) k x b

variable {s : Finset G} {x : G}

def CheckedSearch.mass (P : CheckedSearch L s x) (f : Option Bool → ℝ) : ℝ :=
  ∑ r, uniformRanks (L ⊕ G) r * f ((P.tree.relabel (Sum.inl : L → L ⊕ G)).evaluate r)

theorem CheckedSearch.coupling (P : CheckedSearch L s x) (hs : Legal s) :
    ∃ c : RootCoupling s x, c.reference = P.mass successful ∧ c.failure = P.mass aborted := by
  obtain ⟨hw,ht,hsym,hinj⟩ := uniformRanks_spec (L ⊕ G)
  apply ranked_clock_coupling s x Sum.inr Sum.inr_injective P.tree Sum.inl P.label
    P.fresh_occ P.fresh_real _ hw ht hsym hinj
  intro i b hi h
  obtain ⟨k,hk⟩ := P.certificate i b hi h
  exact Certified.sound hs (hi.comp Sum.inr_injective) hk

theorem bennett_of_checked_searches
    (r p d : ℕ → ℝ) (g : ∀ k, ℕ → Finset (Residues k) → Prop)
    (loss : ∀ k, Finset (Residues k) → Residues k → ℝ)
    (hr : ∀ᶠ k in Filter.atTop, 0 ≤ r k)
    (hsmall : Filter.Tendsto (fun k => r k / Real.log (parameter k)) Filter.atTop (nhds 0))
    (hscale : ∀ᶠ k in Filter.atTop, 0 < p k ∧ d k = 3*(cutoff r k : ℝ)*p k ∧
      Real.log (1+d k) ≤ 2*r k)
    (hbad : Filter.Tendsto (fun k =>
      1 - restricted (trackingGuard r g k) (fun _ => 1) (cutoff r k) 0 ∅)
      Filter.atTop (nhds 0))
    (hc : ∀ᶠ k in Filter.atTop, ∀ t, trackingGuard r g k (cutoff r k) t →
      Legal t ∧ ((available t).card : ℝ) ≤ 4*parameter k*p k ∧
      ∀ x ∈ available t, ∃ m : ℕ, ∃ P : CheckedSearch (Fin m) t x,
        P.mass successful ≤ 2*Real.log (1+d k)/d k ∧ P.mass aborted ≤ loss k t x)
    (hl : ∀ᶠ k in Filter.atTop, restricted (trackingGuard r g k)
      (badRate (loss k)) (cutoff r k) 0 ∅ ≤ 1/(4*d k)) :
    Bennett := by
  apply bennett_of_bad_read_rate r p d g loss hr hsmall hscale hbad _ hl
  filter_upwards [hc] with k hk
  intro t ht
  obtain ⟨hlegal,hq,hsearch⟩ := hk t ht
  refine ⟨hlegal,hq,?_⟩
  intro x hx
  obtain ⟨_,P,hi,hf⟩ := hsearch x hx
  obtain ⟨c,h1,h2⟩ := P.coupling hlegal
  exact ⟨c,h1.le.trans hi,h2.le.trans hf⟩

end
end Response.SumFree

/-! ## Chronological mixed races -/

namespace Response.SumFree
open Finset
noncomputable section
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {m : ℕ}

abbrev Event (G : Type*) := G × Finset G

def activation (r : G → Fin m) (e : Event G) : ℕ :=
  e.2.sup (fun y => (r y).val)

open scoped Classical in
def possibilities (s targets : Finset G) : Finset (Event G) :=
  univ.filter fun e => e.1 ∈ targets ∧ Candidate s e.1 e.2

def agenda (s : Finset G) (r : G → Fin m) (targets : Finset G) : List (Event G) := by
  classical
  exact (((possibilities s targets).filter fun e => ∀ y ∈ e.2, r y < r e.1).toList).mergeSort
    (fun a b => decide (activation r a ≤ activation r b))

theorem mem_agenda (s : Finset G) (r : G → Fin m) (targets : Finset G) (e : Event G) :
    e ∈ agenda s r targets ↔
      (e.1 ∈ targets ∧ Candidate s e.1 e.2) ∧ ∀ y ∈ e.2, r y < r e.1 := by
  simp [agenda,possibilities]

theorem agenda_ordered (s : Finset G) (r : G → Fin m) (targets : Finset G) :
    (agenda s r targets).Pairwise (fun a b => activation r a ≤ activation r b) := by
  classical
  let le := fun a b => decide (activation r a ≤ activation r b)
  have ht : ∀ a b c, le a b = true → le b c = true → le a c = true := by
    simp only [le,decide_eq_true_eq]
    exact fun _ _ _ h h' => h.trans h'
  have htot : ∀ a b, (le a b || le b a) = true := by
    simp only [le,Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => le_total _ _
  unfold agenda
  simpa only [le,decide_eq_true_eq] using List.pairwise_mergeSort ht htot
    (((possibilities s targets).filter fun e => ∀ y ∈ e.2, r y < r e.1).toList)

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
def race (test : Event G → Option Bool) : List (Event G) → Option Bool
  | [] => some true
  | e :: es => match test e with
    | none => none
    | some true => some false
    | some false => race test es

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
theorem race_accept (test : Event G → Option Bool) (es : List (Event G)) :
    race test es = some true ↔ ∀ e ∈ es, test e = some false := by
  induction es with
  | nil => simp [race]
  | cons e es ih =>
    cases he : test e with
    | none => simp [race,he]
    | some b => cases b <;> simp [race,he,ih]

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
theorem race_reject (test : Event G → Option Bool) (es : List (Event G))
    (h : race test es = some false) : ∃ e ∈ es, test e = some true := by
  induction es with
  | nil => simp [race] at h
  | cons e es ih =>
    cases he : test e with
    | none => simp [race,he] at h
    | some b =>
      cases b with
      | true => exact ⟨e,by simp,he⟩
      | false =>
        obtain ⟨e',hm,ht⟩ := ih (by simpa [race,he] using h)
        exact ⟨e',List.mem_cons_of_mem _ hm,ht⟩

def search (s : Finset G) (r : G → Fin m) : ℕ → Finset G → Option Bool
  | 0, _ => none
  | k+1, targets =>
    race (fun e => search s r k e.2) (agenda s r targets)

def Proves (s : Finset G) (r : G → Fin m) (k : ℕ) (targets : Finset G) : Bool → Prop
  | true => ∀ x ∈ targets, Certified s r k x true
  | false => ∃ x ∈ targets, Certified s r k x false

theorem search_certificate (s : Finset G) (r : G → Fin m)
    (k : ℕ) (targets : Finset G) (ht : targets ⊆ available s) {b : Bool}
    (h : search s r k targets = some b) : Proves s r k targets b := by
  induction k generalizing targets b with
  | zero => simp [search] at h
  | succ k ih =>
    rw [search] at h
    cases b with
    | true =>
      intro x hx
      refine ⟨ht hx,?_⟩
      intro B hB
      by_cases hl : ∀ y ∈ B, r y < r x
      · have hm := (mem_agenda s r targets (x,B)).mpr ⟨⟨hx,hB⟩,hl⟩
        have hh := (race_accept _ _).mp h (x,B) hm
        obtain ⟨y,hy,hf⟩ := ih B (candidate_available hB) hh
        exact ⟨y,hy,.inr ⟨hl _ hy,hf⟩⟩
      · push Not at hl
        obtain ⟨y,hy,hgt⟩ := hl
        exact ⟨y,hy,.inl hgt⟩
    | false =>
      obtain ⟨e,he,hb⟩ := race_reject _ _ h
      obtain ⟨⟨hx,hc⟩,hl⟩ := (mem_agenda _ _ _ _).mp he
      have hh := ih e.2 (candidate_available hc) hb
      exact ⟨e.1,hx,ht hx,e.2,hc,fun y hy => ⟨hl _ hy,hh y hy⟩⟩

theorem Candidate.nonempty {s : Finset G} {x : G} {B : Finset G}
    (h : Candidate s x B) : B.Nonempty := by
  rcases h with ⟨y,_,_,_,rfl⟩|⟨y,_,z,_,_,_,_,_,rfl⟩ <;> exact ⟨y,by simp⟩

theorem decreasing_activation (s : Finset G) (r : G → Fin m)
    (e e' : Event G) (he : e' ∈ agenda s r e.2) :
    activation r e' < activation r e := by
  obtain ⟨⟨hx,hc⟩,hl⟩ := (mem_agenda _ _ _ _).mp he
  obtain ⟨y,hy⟩ := hc.nonempty
  have hp : (⊥ : ℕ) < (r e'.1).val := lt_of_le_of_lt (Nat.zero_le _) (hl _ hy)
  unfold activation
  exact lt_of_lt_of_le ((Finset.sup_lt_iff hp).mpr (fun _ hz => hl _ hz)) (Finset.le_sup (f := fun y => (r y).val) hx)

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
theorem race_resolves (test : Event G → Option Bool) (es : List (Event G))
    (h : ∀ e ∈ es, test e ≠ none) : race test es ≠ none := by
  induction es with
  | nil => simp [race]
  | cons e es ih =>
    have hh := h e (by simp)
    have hf := ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    cases he : test e with
    | none => exact False.elim (hh he)
    | some v => cases v <;> simp [race,he,hf]

theorem search_resolves (s : Finset G) (r : G → Fin m)
    (k : ℕ) (targets : Finset G) (hn : targets.Nonempty)
    (ht : ∀ x ∈ targets, (r x).val < k) :
    search s r k targets ≠ none := by
  induction k generalizing targets with
  | zero =>
    obtain ⟨x,hx⟩ := hn
    exact False.elim (Nat.not_lt_zero _ (ht _ hx))
  | succ k ih =>
    rw [search]
    apply race_resolves
    intro e he
    obtain ⟨⟨hx,hc⟩,hl⟩ := (mem_agenda _ _ _ _).mp he
    apply ih _ hc.nonempty
    intro y hy
    have h1 : (r y).val < (r e.1).val := hl _ hy
    have h2 := ht _ hx
    omega

theorem search_singleton (s : Finset G) (hs : Legal s) (r : G → Fin m)
    (hr : Function.Injective r) (x : G) (hx : x ∈ available s) :
    search s r m {x} = some (acceptedAt s x r) := by
  have hu := search_resolves s r m {x} (singleton_nonempty _) (fun y _ => (r y).isLt)
  cases he : search s r m {x} with
  | none => exact (hu he).elim
  | some b =>
    have hp := search_certificate s r m {x} (singleton_subset_iff.mpr hx) he
    cases b with
    | true => rw [Certified.sound hs hr (hp x (by simp))]
    | false =>
      obtain ⟨y,hy,hy'⟩ := hp
      obtain rfl := mem_singleton.mp hy
      rw [Certified.sound hs hr hy']

end
end Response.SumFree

/-! ## The stopped adaptive race on the actual prefix -/

namespace Response.SumFree
open Finset
noncomputable section

namespace ClockRead
variable {L V : Type*} [DecidableEq L]

def prune : ClockRead L V (Option Bool) → Finset L → ClockRead L V (Option Bool)
  | .done a, _ => .done a
  | .ask x next, used => if x ∈ used then .done none else
      .ask x (fun v => (next v).prune (insert x used))

theorem prune_fresh (p : ClockRead L V (Option Bool)) (used : Finset L) :
    (p.prune used).fresh used := by
  induction p generalizing used with
  | done => trivial
  | ask x next ih =>
    rw [prune]
    split
    · trivial
    · exact ⟨by assumption,fun v => ih v _⟩

theorem prune_ok (p : ClockRead L V (Option Bool)) (used : Finset L)
    (table : L → V) (b : Bool) (h : (p.prune used).evaluate table = some b) :
    p.evaluate table = some b := by
  induction p generalizing used with
  | done => exact h
  | ask x next ih =>
    rw [prune] at h
    split at h
    · contradiction
    · exact ih _ _ h

theorem fresh_injective {L' : Type*} [DecidableEq L']
    (p : ClockRead L V (Option Bool)) (used : Finset L)
    (f : L → L') (hf : Function.Injective f) (h : p.fresh used) :
    (p.relabel f).fresh (used.image f) := by
  induction p generalizing used with
  | done => trivial
  | ask x next ih =>
    simp only [relabel,fresh] at h ⊢
    refine ⟨?_,fun v => ?_⟩
    · intro hm
      obtain ⟨y,hy,he⟩ := mem_image.mp hm
      exact h.1 (hf he ▸ hy)
    · simpa [image_insert] using ih v _ (h.2 v)

omit [DecidableEq L] in
def continueWith (f : Bool → ClockRead L V (Option Bool)) :
    ClockRead L V (Option Bool) → ClockRead L V (Option Bool)
  | .done none => .done none
  | .done (some b) => f b
  | .ask x next => .ask x (fun v => (next v).continueWith f)

omit [DecidableEq L] in
theorem continue_eval (p : ClockRead L V (Option Bool)) (f : Bool → ClockRead L V (Option Bool))
    (r : L → V) :
    (p.continueWith f).evaluate r = (p.evaluate r).bind (fun b => (f b).evaluate r) := by
  induction p with
  | done b => cases b <;> rfl
  | ask x next ih => exact ih _

def load (k : (L → V) → ClockRead L V (Option Bool)) :
    List L → (L → V) → ClockRead L V (Option Bool)
  | [], env => k env
  | y :: ys, env => .ask y (fun v => load k ys (Function.update env y v))

theorem load_eval (k : (L → V) → ClockRead L V (Option Bool))
    (ys : List L) (env r : L → V) :
    ∃ env', (∀ y, y ∈ ys ∨ env y = r y → env' y = r y) ∧
      (load k ys env).evaluate r = (k env').evaluate r := by
  induction ys generalizing env with
  | nil => exact ⟨env,by simp,rfl⟩
  | cons y ys ih =>
    obtain ⟨env',he,h⟩ := ih (Function.update env y (r y))
    refine ⟨env',?_,h⟩
    intro z hz
    by_cases hzy : z = y
    · exact he z (.inr (by simp [hzy]))
    · apply he z
      simpa [List.mem_cons,hzy,Function.update_of_ne] using hz

end ClockRead

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {m : ℕ}

def slots (s targets parent : Finset G) : List G :=
  (((possibilities s targets).filter (fun e => insert e.1 e.2 ≠ parent)).toList).flatMap
    (fun e => e.2.toList)

theorem slots_cover {s targets parent : Finset G} {r env env' : G → Fin m}
    (ht : ∀ y ∈ targets, env y = r y) (hp : ∀ y ∈ parent, env y = r y)
    (he : ∀ y, y ∈ slots s targets parent ∨ env y = r y → env' y = r y)
    {x : G} (hx : x ∈ targets) {B : Finset G} (h : Candidate s x B) :
    ∀ y ∈ insert x B, env' y = r y := by
  classical
  intro y hy
  apply he y
  by_cases hb : insert x B = parent
  · exact .inr (hp y (hb ▸ hy))
  rcases mem_insert.mp hy with rfl|hy
  · exact .inr (ht _ hx)
  refine .inl (List.mem_flatMap.mpr ⟨(x,B),?_,?_⟩)
  · exact mem_toList.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hx,h⟩,hb⟩)
  · exact mem_toList.mpr hy

def runAgenda (child : Event G → ClockRead G (Fin m) (Option Bool)) :
    List (Event G) → ClockRead G (Fin m) (Option Bool)
  | [] => .done (some true)
  | e :: es => (child e).continueWith (fun b => if b then .done (some false) else runAgenda child es)

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
theorem agenda_eval (child : Event G → ClockRead G (Fin m) (Option Bool))
    (es : List (Event G)) (r : G → Fin m) :
    (runAgenda child es).evaluate r = race (fun e => (child e).evaluate r) es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [runAgenda,ClockRead.continue_eval,race]
    cases (child e).evaluate r with
    | none => rfl
    | some b => cases b <;> first | exact ih | rfl

def adaptive (s : Finset G) (allow : Finset G → Finset G → Bool) :
    ℕ → Finset G → Finset G → (G → Fin m) → ClockRead G (Fin m) (Option Bool)
  | 0, _, _, _ => .done none
  | k+1, targets, parent, env =>
    if allow targets parent then
      ClockRead.load (fun env' => runAgenda
        (fun e => adaptive s allow k e.2 (insert e.1 e.2) env')
        (agenda s env' targets)) (slots s targets parent) env
    else .done none

theorem adaptive_certificate (s : Finset G) (allow : Finset G → Finset G → Bool)
    (k : ℕ) (targets parent : Finset G) (env r : G → Fin m)
    (ht : ∀ y ∈ targets, env y = r y) (hp : ∀ y ∈ parent, env y = r y)
    (hQ : targets ⊆ available s) {b : Bool}
    (h : (adaptive s allow k targets parent env).evaluate r = some b) :
    Proves s r k targets b := by
  induction k generalizing targets parent env b with
  | zero => contradiction
  | succ k ih =>
    rw [adaptive] at h
    split at h
    case isFalse => contradiction
    obtain ⟨env',he,heval⟩ := ClockRead.load_eval
      (fun t => runAgenda (fun e => adaptive s allow k e.2 (insert e.1 e.2) t)
        (agenda s t targets)) (slots s targets parent) env r
    rw [heval,agenda_eval] at h
    cases b with
    | true =>
      intro x hx
      refine ⟨hQ hx,?_⟩
      intro B hB
      have hv := slots_cover ht hp he hx hB
      have h0 := hv x (mem_insert_self _ _)
      have h1 : ∀ y ∈ B, env' y = r y := fun y hy => hv y (mem_insert_of_mem hy)
      by_cases hl : ∀ y ∈ B, r y < r x
      · have hm := (mem_agenda s env' targets (x,B)).mpr ⟨⟨hx,hB⟩,
          fun y hy => by change env' y < env' x; rw [h0,h1 y hy]; exact hl _ hy⟩
        have hh := (race_accept _ _).mp h (x,B) hm
        obtain ⟨y,hy,hf⟩ := ih B (insert x B) env' h1 hv (candidate_available hB) hh
        exact ⟨y,hy,.inr ⟨hl _ hy,hf⟩⟩
      · push Not at hl
        obtain ⟨y,hy,hgt⟩ := hl
        exact ⟨y,hy,.inl hgt⟩
    | false =>
      obtain ⟨e,hm,hb⟩ := race_reject _ _ h
      obtain ⟨⟨hx,hc⟩,hl⟩ := (mem_agenda _ _ _ _).mp hm
      have hv := slots_cover ht hp he hx hc
      have h0 := hv e.1 (mem_insert_self _ _)
      have h1 : ∀ y ∈ e.2, env' y = r y := fun y hy => hv y (mem_insert_of_mem hy)
      have hh := ih e.2 (insert e.1 e.2) env' h1 hv (candidate_available hc) hb
      refine ⟨e.1,hx,hQ hx,e.2,hc,?_⟩
      intro y hy
      exact ⟨by rw [←h0,←h1 y hy]; exact hl _ hy,hh y hy⟩

section Concrete
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]

def rootTree (s : Finset H) (x : H) (allow : Finset H → Finset H → Bool)
    (k : ℕ) : ClockRead H (Fin (Fintype.card (H ⊕ H))) (Option Bool) :=
  .ask x (fun v => adaptive s allow k {x} ∅ (fun _ => v))

def raceProgram (s : Finset H) (x : H) (hx : x ∈ available s)
    (allow : Finset H → Finset H → Bool) (k : ℕ) : CheckedSearch H s x where
  tree := (rootTree s x allow k).prune ∅
  label := id
  fresh_occ := by
    simpa using ClockRead.fresh_injective _ ∅ (Sum.inl : H → H ⊕ H)
      Sum.inl_injective ((rootTree s x allow k).prune_fresh ∅)
  fresh_real := by
    simpa using ClockRead.fresh_injective _ ∅ (Sum.inr : H → H ⊕ H)
      Sum.inr_injective ((rootTree s x allow k).prune_fresh ∅)
  certificate := by
    intro table b _ he
    let r := table ∘ (Sum.inr : H → H ⊕ H)
    rw [ClockRead.relabel_evaluate] at he
    have h := ClockRead.prune_ok (rootTree s x allow k) ∅ r b he
    have hp := adaptive_certificate s allow k {x} ∅ (fun _ => r x) r
      (by simp) (by simp) (singleton_subset_iff.mpr hx) h
    refine ⟨k,?_⟩
    cases b with
    | true => exact hp x (by simp)
    | false =>
      obtain ⟨y,hy,hc⟩ := hp
      obtain rfl := mem_singleton.mp hy
      exact hc

theorem raceProgram_bound (s : Finset H) (hs : Legal s) (x : H) (hx : x ∈ available s)
    (allow : Finset H → Finset H → Bool) (k : ℕ) :
    realAccept s x ≤ (raceProgram s x hx allow k).mass successful +
      (raceProgram s x hx allow k).mass aborted := by
  obtain ⟨c,h1,h2⟩ := (raceProgram s x hx allow k).coupling hs
  rw [← h1, ← h2]
  exact c.compare

def clean (s : Finset H) (x : H) : Prop :=
  x ≠ -x ∧ -x ∉ s ∧ -x ∉ available s

def SafeRows (s targets : Finset H) : Prop :=
  ∀ x ∈ targets, clean s x ∧
    (∀ B, Candidate s x B → ∀ y ∈ B, clean s y) ∧
    (∀ y ∈ available s, x ≠ y → Conflict s x y →
      x+x ≠ y ∧ y+y ≠ x ∧ ∀ a ∈ s, (a,y) ∈ link x → clean s a)

open scoped Classical in
def safeMask (s targets parent : Finset H) : Bool :=
  decide (SafeRows s targets ∧ (slots s targets parent).Nodup ∧
    ∀ y ∈ slots s targets parent, y ∉ targets ∧ y ∉ parent)

def raceMass (k : ℕ) (s : Finset H) (x : H) (f : Option Bool → ℝ) : ℝ :=
  if hx : x ∈ available s then (raceProgram s x hx (safeMask s) k).mass f else 0

def raceLoss (k : ℕ) (s : Finset H) (x : H) := raceMass k s x aborted

theorem raceMass_bound (s : Finset H) (hs : Legal s) (x : H) (hx : x ∈ available s) (k : ℕ) :
    realAccept s x ≤ raceMass k s x successful + raceLoss k s x := by
  simpa only [raceLoss, raceMass, hx, ↓reduceDIte] using raceProgram_bound s hs x hx (safeMask s) k

/-- Both terminal estimates now concern a fully specified finite search, with
    the comparison coupling built internally. -/
theorem bennett_of_races
    (r p d : ℕ → ℝ) (g : ∀ k, ℕ → Finset (Residues k) → Prop) (depth : ℕ → ℕ)
    (hr : ∀ᶠ k in Filter.atTop, 0 ≤ r k)
    (hsmall : Filter.Tendsto (fun k => r k / Real.log (parameter k)) Filter.atTop (nhds 0))
    (hscale : ∀ᶠ k in Filter.atTop, 0 < p k ∧ d k = 3*(cutoff r k : ℝ)*p k ∧
      Real.log (1+d k) ≤ 2*r k)
    (hbad : Filter.Tendsto (fun k =>
      1 - restricted (trackingGuard r g k) (fun _ => 1) (cutoff r k) 0 ∅)
      Filter.atTop (nhds 0))
    (hc : ∀ᶠ k in Filter.atTop, ∀ t, trackingGuard r g k (cutoff r k) t →
      Legal t ∧ ((available t).card : ℝ) ≤ 4*parameter k*p k ∧
      ∀ x ∈ available t, raceMass (depth k) t x successful ≤ 2*Real.log (1+d k)/d k)
    (hl : ∀ᶠ k in Filter.atTop, restricted (trackingGuard r g k)
      (badRate (raceLoss (depth k))) (cutoff r k) 0 ∅ ≤ 1/(4*d k)) :
    Bennett := by
  apply bennett_of_bad_read_rate r p d g (fun k => raceLoss (depth k)) hr hsmall hscale hbad _ hl
  filter_upwards [hc] with k hk
  intro t ht
  obtain ⟨hlegal,hq,hi⟩ := hk t ht
  refine ⟨hlegal,hq,?_⟩
  intro x hx
  obtain ⟨c,h1,h2⟩ := (raceProgram t x hx (safeMask t) (depth k)).coupling hlegal
  refine ⟨c,?_,?_⟩
  · rw [h1]
    simpa only [raceMass,hx,↓reduceDIte] using hi x hx
  · simp only [h2,raceLoss,raceMass,hx,↓reduceDIte,le_refl]

end Concrete

end
end Response.SumFree

/-! ## Independent finite clocks and conditioning on distinct ranks -/

namespace Response.SumFree
open Finset
noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Nonempty V]

def tieRead (x y : I) : ClockRead I V Bool :=
  .ask x fun u => .ask y fun v => .done (decide (u=v))

theorem tie_mass {x y : I} (hx : x ≠ y) :
    (∑ t : I → V, if t x = t y then (1 : ℝ) else 0) / Fintype.card (I → V) =
      1 / Fintype.card V := by
  have hc : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h : (tieRead (V := V) x y).fresh ∅ := by
    simp [tieRead,ClockRead.fresh,Ne.symm hx]
  have he := ClockRead.deferred _ _ h (fun b => if b then (1:ℝ) else 0)
  simpa [tieRead,ClockRead.average,ClockRead.evaluate,ClockRead.draw,mul_div_cancel₀ _ hc] using he

open scoped Classical in
def tied (t : I → V) : ℝ := if Function.Injective t then 0 else 1

def equalityHit (x y : I) (t : I → V) : ℝ :=
  if x = y then 0 else if t x = t y then 1 else 0

omit [Fintype V] [Nonempty V] in
theorem tie_union (t : I → V) :
    tied t ≤ ∑ x, ∑ y, equalityHit x y t := by
  have hn : ∀ x y, 0 ≤ equalityHit x y t := by
    intro x y
    unfold equalityHit
    split_ifs <;> norm_num
  unfold tied
  split
  · exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => hn _ _))
  · rename_i ht
    unfold Function.Injective at ht
    push Not at ht
    obtain ⟨x,y,he,hxy⟩ := ht
    apply le_trans _ (single_le_sum (f := fun a => ∑ b, equalityHit a b t)
      (fun _ _ => sum_nonneg (fun _ _ => hn _ _)) (mem_univ x))
    apply le_trans _ (single_le_sum (f := fun b => equalityHit x b t)
      (fun _ _ => hn _ _) (mem_univ y))
    simp [equalityHit,hxy,he]

theorem tied_rate :
    (∑ t : I → V, tied t) / Fintype.card (I → V) ≤
      (Fintype.card I : ℝ)^2 / Fintype.card V := by
  have h : ∀ x y : I, (∑ t : I → V, equalityHit x y t) ≤
      (1 / Fintype.card V : ℝ) * Fintype.card (I → V) := by
    intro x y
    by_cases hx : x = y
    · simp only [equalityHit,hx,↓reduceIte,sum_const_zero]
      positivity
    have hc : (Fintype.card (I → V) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simpa only [equalityHit,hx,↓reduceIte] using ((div_eq_iff hc).mp (tie_mass (V := V) hx)).le
  have hc : 0 < (Fintype.card (I → V) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hc]
  refine (sum_le_sum (fun t _ => tie_union t)).trans ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : I, ∑ _ : I, (1 / Fintype.card V : ℝ) * Fintype.card (I → V) := by
      apply sum_le_sum
      intro x _
      rw [sum_comm]
      exact sum_le_sum fun y _ => h x y
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul]; ring

def freeWeight (t : I → V) : ℝ := 1 - tied t

def retained (I V : Type*) [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V] : ℝ :=
  ∑ t : I → V, freeWeight t

def rankGrid (t : I → V) : ℝ := freeWeight t / retained I V

theorem retained_lower
    (hsize : 4 * (Fintype.card I : ℝ)^2 ≤ Fintype.card V) :
    3/4 * (Fintype.card (I → V) : ℝ) ≤ retained I V := by
  have hc : 0 < (Fintype.card (I → V) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hv : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hu : (Fintype.card I : ℝ)^2 / Fintype.card V ≤ 1/4 :=
    (div_le_iff₀ hv).mpr (by linarith)
  have he := (div_le_iff₀ hc).mp (tied_rate.trans hu)
  unfold retained freeWeight
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  linarith

omit [Fintype V] [Nonempty V] [DecidableEq I] in
theorem freeWeight_bounds (t : I → V) : 0 ≤ freeWeight t ∧ freeWeight t ≤ 1 := by
  unfold freeWeight tied
  split <;> norm_num

theorem rankGrid_spec
    (hsize : 4 * (Fintype.card I : ℝ)^2 ≤ Fintype.card V) :
    (∀ t : I → V, 0 ≤ rankGrid t) ∧ (∑ t : I → V, rankGrid t) = 1 ∧
    ClockRead.Symmetric (rankGrid (I := I) (V := V)) ∅ ∧
    ∀ t : I → V, rankGrid t ≠ 0 → Function.Injective t := by
  have hc : 0 < (Fintype.card (I → V) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hr : 0 < retained I V :=
    lt_of_lt_of_le (by positivity) (retained_lower hsize)
  refine ⟨?_,?_,?_,?_⟩
  · exact fun t => div_nonneg (freeWeight_bounds t).1 hr.le
  · unfold rankGrid
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ hr.ne'
  · intro x _ y _ t
    have h : Function.Injective (t ∘ Equiv.swap x y) ↔ Function.Injective t := by
      constructor
      · intro hi a b he
        exact (Equiv.swap x y).injective (hi (by simpa using he))
      · exact fun hi => hi.comp (Equiv.swap x y).injective
    simp only [rankGrid,freeWeight,tied,h]
  · intro t ht
    by_contra hn
    simp [rankGrid,freeWeight,tied,hn] at ht

theorem rankGrid_draw {A : Type*} (p : ClockRead I V A) (hf : p.fresh ∅)
    (pay : A → ℝ) (hp : ∀ a, 0 ≤ pay a)
    (hsize : 4 * (Fintype.card I : ℝ)^2 ≤ Fintype.card V) :
    (∑ t, rankGrid t * pay (p.evaluate t)) ≤ (4/3) * p.draw pay := by
  have hc : 0 < (Fintype.card (I → V) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hr : 0 < retained I V :=
    lt_of_lt_of_le (by positivity) (retained_lower hsize)
  rw [← ClockRead.deferred p ∅ hf]
  unfold rankGrid ClockRead.average
  simp only [div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, ← sum_mul]
  have hu : (∑ t, freeWeight t * pay (p.evaluate t)) ≤ (∑ t, pay (p.evaluate t)) := by
    apply sum_le_sum
    intro t _
    exact mul_le_of_le_one_left (hp _) (freeWeight_bounds _).2
  have hh : (retained I V)⁻¹ ≤ 4/3 * (Fintype.card (I → V) : ℝ)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hr, mul_right_comm,← div_eq_mul_inv,le_div_iff₀ hc]
    linarith [retained_lower hsize]
  have hs : 0 ≤ (∑ t, pay (p.evaluate t)) := by exact sum_nonneg fun _ _ => hp _
  refine (mul_le_mul hu hh (inv_nonneg.mpr hr.le) hs).trans_eq ?_
  ring

section GridSearch
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H] {m : ℕ} [NeZero m]

def gridTree (m : ℕ) (s : Finset H) (x : H) (k : ℕ) : ClockRead H (Fin m) (Option Bool) :=
  ClockRead.prune (.ask x (fun v => adaptive s (safeMask s) k {x} ∅ (fun _ => v))) ∅

def gridPay (m : ℕ) (s : Finset H) (x : H) (k : ℕ) (f : Option Bool → ℝ) :=
  (gridTree m s x k).draw f

theorem grid_coupling (s : Finset H) (hs : Legal s) (x : H) (hx : x ∈ available s)
    (k : ℕ) (hm : 4 * (Fintype.card H : ℝ)^2 ≤ m) :
    ∃ c : RootCoupling s x,
      c.reference ≤ 4/3 * gridPay m s x k successful ∧
      c.failure ≤ 4/3 * gridPay m s x k aborted := by
  have hm' : 4 * (Fintype.card H : ℝ)^2 ≤ Fintype.card (Fin m) := by simpa
  obtain ⟨hw,ht,hsym,hinj⟩ := rankGrid_spec hm'
  let T := gridTree m s x k
  have hT : T.fresh ∅ := ClockRead.prune_fresh _ _
  have hf : (T.relabel (id : H → H)).fresh ∅ := by
    simpa using ClockRead.fresh_injective T ∅ id Function.injective_id hT
  have he : ∀ i : H → Fin m, ∀ b, Function.Injective i →
      (T.relabel id).evaluate i = some b → acceptedAt s x i = b := by
    intro i b hi hb
    rw [ClockRead.relabel_evaluate] at hb
    have h := ClockRead.prune_ok _ _ i b hb
    have hp := adaptive_certificate s (safeMask s) k {x} ∅ (fun _ => i x) i
      (by simp) (by simp) (singleton_subset_iff.mpr hx) h
    cases b with
    | true => exact Certified.sound hs hi (hp x (by simp))
    | false =>
      obtain ⟨y,hy,hc⟩ := hp
      obtain rfl := mem_singleton.mp hy
      exact Certified.sound hs hi hc
  obtain ⟨c,h1,h2⟩ := ranked_clock_coupling s x id Function.injective_id T id id
    hf hf _ hw ht hsym hinj he
  refine ⟨c,h1.le.trans ?_,h2.le.trans ?_⟩
  · have hn : ∀ a, 0 ≤ successful a := by rintro (_|(_|_)) <;> norm_num [successful]
    have h := rankGrid_draw (T.relabel id) hf successful hn hm'
    rwa [ClockRead.draw_relabel] at h
  · have hn : ∀ a, 0 ≤ aborted a := by rintro (_|(_|_)) <;> norm_num [aborted]
    have h := rankGrid_draw (T.relabel id) hf aborted hn hm'
    rwa [ClockRead.draw_relabel] at h

def gridLoss (m depth : ℕ) (s : Finset H) (x : H) : ℝ :=
  gridPay m s x depth aborted

theorem bennett_of_iid_grid
    (r p d : ℕ → ℝ) (g : ∀ k, ℕ → Finset (Residues k) → Prop)
    (depth M : ℕ → ℕ)
    (hr : ∀ᶠ k in Filter.atTop, 0 ≤ r k)
    (hsmall : Filter.Tendsto (fun k => r k / Real.log (parameter k)) Filter.atTop (nhds 0))
    (hscale : ∀ᶠ k in Filter.atTop, 0 < p k ∧ d k = 3*(cutoff r k : ℝ)*p k ∧
      Real.log (1+d k) ≤ 2*r k)
    (hsize : ∀ᶠ k in Filter.atTop, 4 * (Fintype.card (Residues k) : ℝ)^2 ≤ M k)
    (hbad : Filter.Tendsto (fun k =>
      1 - restricted (trackingGuard r g k) (fun _ => 1) (cutoff r k) 0 ∅)
      Filter.atTop (nhds 0))
    (hc : ∀ᶠ k in Filter.atTop, ∀ t, trackingGuard r g k (cutoff r k) t →
      Legal t ∧ ((available t).card : ℝ) ≤ 4*parameter k*p k ∧
      ∀ x ∈ available t, gridPay (M k) t x (depth k) successful ≤ 3*Real.log (1+d k)/(2*d k))
    (hl : ∀ᶠ k in Filter.atTop, restricted (trackingGuard r g k)
      (badRate (gridLoss (M k) (depth k))) (cutoff r k) 0 ∅ ≤ 3/(16*d k)) :
    Bennett := by
  let loss := fun k (s : Finset (Residues k)) x => 4/3 * gridLoss (M k) (depth k) s x
  apply bennett_of_bad_read_rate r p d g loss hr hsmall hscale hbad
  · filter_upwards [hc,hsize] with k hk hm
    intro t ht
    obtain ⟨hlegal,hq,hi⟩ := hk t ht
    refine ⟨hlegal,hq,?_⟩
    intro x hx
    have hpos : 0 < Fintype.card (Residues k) := Fintype.card_pos
    have : NeZero (M k) := ⟨by
      intro he
      rw [he,Nat.cast_zero] at hm
      exact (not_lt.mpr hm) (by positivity)⟩
    obtain ⟨c,h1,h2⟩ := grid_coupling t hlegal x hx (depth k) hm
    refine ⟨c,h1.trans ?_,h2⟩
    refine (mul_le_mul_of_nonneg_left (hi x hx) (by norm_num : (0 : ℝ) ≤ 4/3)).trans_eq ?_
    ring
  · filter_upwards [hl] with k hk
    have h : badRate (loss k) = fun s =>
        4/3 * badRate (gridLoss (M k) (depth k)) s := by
      funext s
      unfold loss badRate
      rw [← mul_sum,mul_div_assoc]
    rw [h,restricted_scale]
    refine (mul_le_mul_of_nonneg_left hk (by norm_num : (0 : ℝ) ≤ 4/3)).trans_eq ?_
    ring

end GridSearch

end
end Response.SumFree

/-! ## Two-sided comparisons under independently drawn clocks -/

namespace Response.SumFree
open Finset
noncomputable section
variable {L V G : Type*} [Fintype V] [Nonempty V]

def failed : Option Bool → ℝ
  | some false => 1
  | _ => 0

namespace ClockRead

theorem draw_nonneg {A : Type*} (p : ClockRead L V A) (f : A → ℝ)
    (hf : ∀ a, 0 ≤ f a) : 0 ≤ p.draw f := by
  induction p with
  | done a => exact hf a
  | ask x next ih =>
    rw [draw]
    exact div_nonneg (sum_nonneg (fun _ _ => ih _)) (by positivity)

theorem prune_le [DecidableEq L] (p : ClockRead L V (Option Bool)) (used : Finset L)
    (f : Option Bool → ℝ) (hf : ∀ a, 0 ≤ f a) (h0 : f none = 0) :
    (p.prune used).draw f ≤ p.draw f := by
  induction p generalizing used with
  | done => exact le_rfl
  | ask x next ih =>
    rw [prune]
    split
    · rw [draw,h0]
      exact draw_nonneg _ f hf
    · rw [draw,draw]
      exact div_le_div_of_nonneg_right (sum_le_sum (fun v _ => ih v _)) (by positivity)

omit [Nonempty V] in
theorem draw_continue (p : ClockRead L V (Option Bool))
    (next : Bool → ClockRead L V (Option Bool))
    (f : Option Bool → ℝ) (h0 : f none = 0) :
    (p.continueWith next).draw f =
      p.draw successful * (next true).draw f + p.draw failed * (next false).draw f := by
  induction p with
  | done a =>
    rcases a with _|(_|_) <;> simp [continueWith,draw,successful,failed,h0]
  | ask x n ih =>
    simp only [continueWith,draw,ih,sum_add_distrib,← sum_mul]
    ring

end ClockRead

structure Bracket (p : ClockRead L V (Option Bool)) (u : ℝ) : Prop where
  accept : p.draw successful ≤ u
  reject : p.draw failed ≤ 1-u

theorem success_nonneg (o : Option Bool) : 0 ≤ successful o := by
  rcases o with _|(_|_) <;> norm_num [successful]

theorem failure_nonneg (o : Option Bool) : 0 ≤ failed o := by
  rcases o with _|(_|_) <;> norm_num [failed]

theorem Bracket.range {p : ClockRead L V (Option Bool)} {u : ℝ}
    (h : Bracket p u) : 0 ≤ u ∧ u ≤ 1 :=
  ⟨(p.draw_nonneg _ success_nonneg).trans h.accept,
    sub_nonneg.mp ((p.draw_nonneg _ failure_nonneg).trans h.reject)⟩

variable {m : ℕ} [NeZero m]

theorem agenda_bracket (es : List (Event G)) (child : Event G → ClockRead G (Fin m) (Option Bool))
    (q : Event G → ℝ) (h : ∀ e ∈ es, Bracket (child e) (q e)) :
    Bracket (runAgenda child es) (es.map (fun e => 1-q e)).prod := by
  induction es with
  | nil => constructor <;> simp [runAgenda, ClockRead.draw,successful,failed]
  | cons e es ih =>
    have he := h e (by simp)
    have ht := ih (fun e' h' => h e' (List.mem_cons_of_mem _ h'))
    rw [runAgenda, List.map_cons,List.prod_cons]
    constructor
    · rw [ClockRead.draw_continue _ _ _ (by rfl)]
      simp only [↓reduceIte, Bool.false_eq_true,ClockRead.draw,successful,mul_zero,zero_add]
      exact mul_le_mul he.reject ht.accept (ClockRead.draw_nonneg _ _ success_nonneg)
        (sub_nonneg.mpr he.range.2)
    · rw [ClockRead.draw_continue _ _ _ (by rfl)]
      simp only [↓reduceIte,Bool.false_eq_true,ClockRead.draw,failed,mul_one]
      refine (add_le_add he.accept (mul_le_mul he.reject ht.reject
        (ClockRead.draw_nonneg _ _ failure_nonneg) (sub_nonneg.mpr he.range.2))).trans_eq ?_
      ring

end
end Response.SumFree
