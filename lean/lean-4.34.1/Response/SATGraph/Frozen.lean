module

public import Response.SATGraph.Pressure
@[expose] public section

/-!
# A fixed-count split of the reference formula

A clause increases the optimum by one iff *all* its literals are false on
*all* old optimizers.  The three literal slots are independent.  The cube of
the frozen-literal fraction is therefore the exact marginal increment,
even if the old objective has many minimizers. Restricting the three
positions to the same random block increases this cube by Jensen.
-/

noncomputable section
open scoped Classical BigOperators
open Response.ER Response.ER.Probe Response.SATModel Finset
namespace Response.SATGraph

abbrev Landscape (n : ℕ) := Assignment n → ℕ
abbrev Payment (n : ℕ) := Landscape n → ℝ
variable {a b n m : ℕ}

def ground (E : Landscape n) := univ.inf' univ_nonempty E
def value (E : Landscape n) : ℝ := ground E

theorem lowest (E : Landscape n) (σ : Assignment n) : ground E ≤ E σ :=
  inf'_le _ (mem_univ σ)

theorem attained (E : Landscape n) : ∃ σ, ground E = E σ := by
  obtain ⟨σ,_,h⟩ := exists_mem_eq_inf' univ_nonempty E
  exact ⟨σ,h⟩

def charge (E : Landscape n) (c : Clause n) : Landscape n := fun σ =>
  (if ∀ j, σ (c j).1 ≠ (c j).2 then 1 else 0) + E σ

theorem two_charges (E : Landscape n) (c d : Clause n) :
    charge (charge E c) d = charge (charge E d) c := by
  funext σ
  unfold charge
  exact add_left_comm _ _ _

def Locked (E : Landscape n) (l : Lit n) : Prop :=
  ∀ σ : Assignment n, ground E = E σ → σ l.1 ≠ l.2

def frozen (E : Landscape n) (l : Lit n) : ℝ :=
  if Locked E l then 1 else 0

theorem ground_change (E : Landscape n) (c : Clause n) :
    ground (charge E c) = (if ∀ i, Locked E (c i) then 1 else 0) + ground E := by
  obtain ⟨σ,h⟩ := attained E
  obtain ⟨τ,h'⟩ := attained (charge E c)
  have lo := lowest E τ
  split
  · rename_i all
    have up := lowest (charge E c) σ
    unfold charge at h' up ⊢
    rw [ite_eq_left (fun i => all i σ h)] at up
    by_cases he : ground E = E τ
    · rw [ite_eq_left (fun i => all i τ he)] at h'
      omega
    · split at h' <;> omega
  · rename_i ha
    simp only [Locked, not_forall, not_not] at ha
    obtain ⟨i,u,hu,hi⟩ := ha
    have up := lowest (charge E c) u
    unfold charge at h' up ⊢
    rw [ite_eq_right (fun hd => hd i hi)] at up
    split at h' <;> omega

theorem value_change (E : Landscape n) (c : Clause n) :
    value (charge E c) = value E + ∏ j, frozen E (c j) := by
  unfold value
  rw [ground_change]
  by_cases h : ∀ i, Locked E (c i)
  · simp [frozen,h,add_comm]
  · obtain ⟨j,hj⟩ := not_forall.mp h
    rw [ite_eq_right h, zero_add, prod_eq_zero (mem_univ j) (show frozen E (c j) = 0 from ite_eq_right hj)]
    simp

def draw [NeZero m] (e : Lit m → Lit n) (f : Payment n) : Payment n :=
  fun E => avg (uniform (Clause m)) (fun c => f (charge E (e ∘ c)))

def mass [NeZero m] (e : Lit m → Lit n) (E : Landscape n) :=
  avg (uniform (Lit m)) (fun l => frozen E (e l))

theorem mass_nn [NeZero m] (e : Lit m → Lit n) (E : Landscape n) : 0 ≤ mass e E :=
  Probe.nonneg _ fun _ => by unfold frozen; split <;> simp

theorem draw_ground [NeZero m] (e : Lit m → Lit n) (E : Landscape n) :
    draw e value E = value E + mass e E ^ 3 := by
  unfold draw mass
  simp only [value_change,Probe.add,avg_const,Function.comp_apply]
  congr 1
  simp only [avg,uniform,← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun _ : Fin 3 => fun l => frozen E (e l))]
  norm_num [Clause,mul_pow]

def leftLit (a b : ℕ) (l : Lit a) : Lit (a+b) := (Fin.castAdd b l.1,l.2)
def rightLit (a b : ℕ) (l : Lit b) : Lit (a+b) := (Fin.natAdd a l.1,l.2)
def fraction (a b : ℕ) : ℝ := (a:ℝ) / ((a:ℝ) + b)

theorem fraction_nn (a b : ℕ) : 0 ≤ fraction a b := by unfold fraction; positivity
theorem fraction_add (a b : ℕ) [NeZero a] :
    fraction a b + fraction b a = 1 := by
  unfold fraction
  have ha : 0 < (a:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne a)
  rw [add_comm (b:ℝ),← add_div,div_self (by positivity)]

theorem fraction_le (a b : ℕ) [NeZero a] : fraction a b ≤ 1 :=
  (le_add_of_nonneg_right (fraction_nn b a)).trans_eq (fraction_add a b)

variable [NeZero a] [NeZero b]

theorem mass_split (E : Landscape (a+b)) :
    mass id E =
      fraction a b * mass (leftLit a b) E + fraction b a * mass (rightLit a b) E := by
  have ha : 0 < (a:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne a)
  have hb : 0 < (b:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  simp only [mass, avg, uniform, Lit, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, ← mul_sum,
    Fintype.sum_prod_type,id_eq, Fin.sum_univ_add, fraction,leftLit,rightLit]
  rw [add_comm (b:ℝ)]
  field_simp

theorem mix_cube {p q x y : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p + q = 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (p*x + q*y)^3 ≤ p*x^3 + q*y^3 := by
  rw [show q = 1-p by linarith] at hq ⊢
  have h := mul_nonneg (mul_nonneg (mul_nonneg hp hq) (sq_nonneg (x-y)))
    (add_nonneg (mul_nonneg (add_nonneg zero_le_one hp) hx)
      (mul_nonneg (add_nonneg zero_le_one hq) hy))
  linarith

def blockDraw (f : Payment (a+b)) : Payment (a+b) := fun E =>
  fraction a b * draw (leftLit a b) f E + fraction b a * draw (rightLit a b) f E

theorem split_one (E : Landscape (a+b)) :
    draw id value E ≤ blockDraw value E := by
  rw [blockDraw,draw_ground,draw_ground,draw_ground,mass_split]
  have h := mix_cube (fraction_nn a b) (fraction_nn b a) (fraction_add a b)
    (mass_nn (leftLit a b) E) (mass_nn (rightLit a b) E)
  linarith [congrArg (fun z => z * value E) (fraction_add a b)]

theorem draw_swap [NeZero m] [NeZero n] {k : ℕ}
    (i : Lit m → Lit k) (j : Lit n → Lit k) (f : Payment k) :
    draw i (draw j f) = draw j (draw i f) := by
  funext E
  unfold draw
  rw [Probe.swap]
  simp only [two_charges E (i ∘ _) (j ∘ _)]

theorem draw_mono [NeZero m] (i : Lit m → Lit n) {f g : Payment n} (h : f ≤ g) :
    draw i f ≤ draw i g := by
  intro E
  exact Probe.mono _ fun _ => h _

theorem blocks_commute :
    Function.Commute (draw (id : Lit (a+b) → Lit (a+b))) blockDraw := by
  intro f
  have h (i : Lit (a+b) → Lit (a+b)) (p q : ℝ) (f g : Payment (a+b)) :
      draw i (fun E => p*f E + q*g E) = fun E => p*draw i f E + q*draw i g E := by
    funext E
    simp only [draw, Probe.add, Probe.scale]
  unfold blockDraw
  rw [h, draw_swap id (leftLit a b), draw_swap id (rightLit a b)]

theorem blocks_mono : Monotone (blockDraw (a := a) (b := b)) := by
  intro f g h E
  exact add_le_add
    (mul_le_mul_of_nonneg_left (draw_mono _ h E) (fraction_nn _ _))
    (mul_le_mul_of_nonneg_left (draw_mono _ h E) (fraction_nn _ _))

/-- Replace one trial at a time. Commutation moves the trial under
comparison to the final position, where the old optimum is known. -/
theorem split_many (m : ℕ) :
    (draw (id : Lit (a+b) → Lit (a+b)))^[m] value ≤
      (blockDraw (a := a) (b := b))^[m] value := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    apply (draw_mono id ih).trans
    rw [(blocks_commute (a := a) (b := b)).iterate_right m value,
      ← Function.iterate_succ_apply' (blockDraw (a := a) (b := b)),
      Function.iterate_succ_apply (blockDraw (a := a) (b := b))]
    exact ((blocks_mono (a := a) (b := b)).iterate m) (split_one (a := a) (b := b))

end Response.SATGraph
