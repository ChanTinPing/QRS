module

public import ERPortWalk
@[expose] public section

/-! Reveal one partner in a finite pool. The symmetry acts on the
physical sockets. No conditioning on a positive-probability history
or lower bound for a colour class is required. -/
noncomputable section
namespace Response.ERLower.PortPool
open Finset Equiv Response.ER Response.ER.Profile Response.ER.Probe
open scoped Classical

variable {X : Type} [Fintype X]

def prob (q : Probe.Law X) (E : X → Prop) : ℝ := avg q (fun x => if E x then 1 else 0)

theorem prob_nonneg (q : Probe.Law X) (E : X → Prop) : 0 ≤ prob q E :=
  Probe.nonneg q fun _ => by split <;> norm_num

theorem prob_mono (q : Probe.Law X) {E F : X → Prop}
    (h : ∀ x, q.w x ≠ 0 → E x → F x) : prob q E ≤ prob q F := by
  apply sum_le_sum
  intro x _
  by_cases a : q.w x = 0
  · simp [a]
  by_cases b : E x
  · simp [b,h x a b]
  simp only [ite_eq_right b,mul_zero]
  split <;> simp [q.nonneg]

theorem prob_union {Y : Type} (q : Probe.Law X) (E : X → Prop)
    (s : Finset Y) (F : Y → X → Prop)
    (h : ∀ x, q.w x ≠ 0 → E x → ∃ y ∈ s, F y x) :
    prob q E ≤ ∑ y ∈ s, prob q (F y) := by
  unfold prob avg
  rw [sum_comm (s:=s)]
  refine sum_le_sum fun x _ => ?_
  have nn (y) (_ : y ∈ s) : 0 ≤ q.w x * (if F y x then 1 else 0) := by
    split <;> simp [q.nonneg]
  by_cases a : q.w x = 0
  · simp [a]
  by_cases b : E x
  · obtain ⟨y,hy,hx⟩ := h x a b
    simpa only [ite_eq_left b,ite_eq_left hx] using
      (single_le_sum (f:=fun y => q.w x * (if F y x then 1 else 0)) nn hy)
  simpa only [ite_eq_right b,mul_zero] using sum_nonneg nn

variable {m : ℕ} {A : Type}
abbrev Shuffle (m : ℕ) := Perm (Slots m)

def partner (e : Shuffle m) (x : Slots m) := e (opposite (e.symm x))

def old (h : ℕ) (e : Shuffle m) (x : Slots m) := (e.symm x).1.val < m-h

theorem partner_inv (e : Shuffle m) (x : Slots m) : partner e (partner e x) = x := by
  simp [partner]

theorem partner_ne (e : Shuffle m) (x : Slots m) : partner e x ≠ x := by
  intro h
  have a : opposite (e.symm x) = e.symm x := e.injective (h.trans (e.apply_symm_apply x).symm)
  generalize e.symm x = y at a
  obtain ⟨i,b⟩ := y
  cases b <;> simp [opposite] at a

theorem partner_move (e f : Shuffle m) (x : Slots m) (h : f x = x) :
    partner (f * e) x = f (partner e x) := by
  have he : (f * e).symm x = e.symm x := by
    apply (f * e).injective
    simp [h]
  rw [partner,he]
  rfl

def Free (E : Shuffle m → Prop) (B : Finset (Slots m)) :=
  (∀ e x y, x ∉ B → y ∉ B → (E (Equiv.swap x y * e) ↔ E e)) ∧
  ∀ e, E e → ∀ u ∈ B, partner e u ∈ B

def pin (E : Shuffle m → Prop) (x y : Slots m) (e : Shuffle m) :=
  E e ∧ partner e x = y

theorem Free.pin {E : Shuffle m → Prop} {B : Finset (Slots m)}
    (f : Free E B) (x y : Slots m) : Free (PortPool.pin E x y) (insert x (insert y B)) := by
  constructor
  · intro e a b ha hb
    simp only [mem_insert,not_or] at ha hb
    have hx := Equiv.swap_apply_of_ne_of_ne (Ne.symm ha.1) (Ne.symm hb.1)
    have hy := Equiv.swap_apply_of_ne_of_ne (Ne.symm ha.2.1) (Ne.symm hb.2.1)
    have eq : ∀ u, Equiv.swap a b u = y ↔ u = y := fun u =>
      (show Equiv.swap a b u = y ↔ Equiv.swap a b u = Equiv.swap a b y by rw [hy]).trans
        (Equiv.swap a b).injective.eq_iff
    rw [PortPool.pin,PortPool.pin,f.1 e a b ha.2.2 hb.2.2,partner_move _ _ x hx,eq]
  · rintro e ⟨h,xy⟩ u hu
    rcases mem_insert.mp hu with rfl|hu
    · simp [xy]
    rcases mem_insert.mp hu with rfl|hu
    · rw [← xy,partner_inv]
      simp
    exact mem_insert_of_mem (mem_insert_of_mem (f.2 e h u hu))

variable (q : Probe.Law (Shuffle m)) (tag : Slots m → A)

def Symmetric := ∀ u v, tag u = tag v → ∀ e : Shuffle m,
  q.w (Equiv.swap u v * e) = q.w e

def pool (a : A) := univ.filter (fun x => tag x = a)

def targets (B : Finset (Slots m)) (x : Slots m) (a : A) := pool tag a \ insert x B

theorem pin_eq (sym : Symmetric q tag)
    {E : Shuffle m → Prop} {B : Finset (Slots m)} (free : Free E B)
    {a : A} {x y z : Slots m} (hy : y ∈ targets tag B x a) (hz : z ∈ targets tag B x a) :
    prob q (pin E x y) = prob q (pin E x z) := by
  simp only [targets,pool,mem_sdiff,mem_filter,mem_univ,true_and,mem_insert,not_or] at hy hz
  have hx := Equiv.swap_apply_of_ne_of_ne (Ne.symm hy.2.1) (Ne.symm hz.2.1)
  have eq (u : Slots m) : Equiv.swap y z u = z ↔ u = y := by
    simpa only [Equiv.swap_apply_left] using (show Equiv.swap y z u = Equiv.swap y z y ↔ u = y from (Equiv.swap y z).injective.eq_iff)
  unfold prob avg
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft (Equiv.swap y z : Shuffle m))]
  apply sum_congr rfl
  intro e _
  change _ = q.w (Equiv.swap y z * e) * (if pin E x z (Equiv.swap y z * e) then 1 else 0)
  dsimp only
  rw [sym y z (hy.1.trans hz.1.symm),pin,pin,free.1 e y z hy.2.2 hz.2.2,
    partner_move _ _ x hx,eq]

theorem pin_bound (sym : Symmetric q tag)
    {E : Shuffle m → Prop} {B : Finset (Slots m)} (free : Free E B)
    {a : A} {x y : Slots m} (hy : y ∈ targets tag B x a) :
    ((targets tag B x a).card:ℝ) * prob q (pin E x y) ≤ prob q E := by
  calc
    _ = ∑ z ∈ targets tag B x a, prob q (pin E x z) := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun _ hz => pin_eq q tag sym free hy hz
    _ ≤ _ := by
      unfold prob avg
      rw [sum_comm]
      apply sum_le_sum
      intro e _
      by_cases h : partner e x ∈ targets tag B x a
      · rw [sum_eq_single_of_mem _ h]
        · simp [pin]
        · intro z _ hz
          simp [pin,hz.symm]
      · rw [sum_eq_zero]
        · dsimp only
          split <;> simp [q.nonneg]
        intro z hz
        have ne : partner e x ≠ z := by rintro rfl; contradiction
        simp [pin,ne]

#print axioms pin_bound
end Response.ERLower.PortPool
