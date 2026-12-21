module

public import ERPoolPath
@[expose] public section

/-! A residual step uses blank letters at both ends. Two distinct
missing colours pay for the overlap and the entire next list. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe PortPool
open scoped Classical Topology

variable {d : ℝ} {k l n : ℕ} {A J : Type} [Fintype A]
    (hd : 0 < d) (π : Stars l A k)

theorem palm_mono {f g : ∀ j, Star l A k j → ℝ}
    (h : ∀ j w, (π j).w w ≠ 0 → f j w ≤ g j w) : palm hd π f ≤ palm hd π g := by
  apply Probe.mono
  intro j
  apply sum_le_sum
  intro w _
  by_cases hw : (π j).w w = 0
  · simp [hw]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (h j w hw)
    (by positivity)) ((π j).nonneg _)

theorem palm_zero : palm hd π (fun _ _ => 0) = 0 := by simp [palm]

theorem palm_scale (a : ℝ) (f : ∀ j, Star l A k j → ℝ) :
    palm hd π (fun j w => a * f j w) = a * palm hd π f := by
  simp only [palm,mul_div_assoc,Probe.scale]

theorem palm_sum {Y : Type} (S : Finset Y) (f : ∀ j, Star l A k j → Y → ℝ) :
    palm hd π (fun j w => ∑ y ∈ S, f j w y) =
      ∑ y ∈ S, palm hd π (fun j w => f j w y) := by
  simp only [palm,sum_div,avg_finset_sum']

theorem supply_nonneg (a : A) : 0 ≤ supply hd π a := by
  unfold supply
  refine (palm_zero hd π).ge.trans ?_
  exact palm_mono _ _ fun _ _ _ => sum_nonneg fun _ _ => by split <;> norm_num

variable (rev : A → A) (send : A → Option (Fin k)) (side : A → J)

def emptyPort (a : A) := send a = none ∧ send (rev a) = none

def liftMass (f : J → ℝ) (a : A) : ℝ :=
  if emptyPort rev send a then f (side a) else 0

def liftBound (f : J → ℝ) (s : Mark A k) : ℝ :=
  ((s.2.card:ℝ)+1) * liftMass rev send side f s.1

def Controls (v : Mark A k → ℝ) (f : J → ℝ) :=
  ∀ j w, (π j).w w ≠ 0 → ∀ b, v (state w b) ≤ liftBound rev send side f (state w b)

omit [Fintype A] in
theorem lift_nn {f : J → ℝ} (nf : ∀ u, 0 ≤ f u) (a : A) :
    0 ≤ liftMass rev send side f a := by
  unfold liftMass
  split
  · exact nf _
  exact le_rfl

theorem soft_blank (legalW : starRules rev send π) (j w) (hw : (π j).w w ≠ 0)
    (b) (soft : 2 ≤ (remaining w).card) : send (w b).tag = none := by
  have ok := legalW j w hw
  rw [← (ok.1 b).2]
  cases he : (w b).outgoing with
  | none => rfl
  | some a =>
    have sub : remaining w ⊆ {a} := by
      rw [← (ok.2.2 b a).mp he]
      intro t ht
      exact mem_filter.mpr ⟨mem_univ _,fun c _ => (mem_filter.mp ht).2 c⟩
    have := card_le_card sub
    rw [card_singleton] at this
    omega

def through (f : J → ℝ) (w : Fin n → PortPool.Letter A k) (b : Fin n) : ℝ :=
  ∑ c ∈ univ.erase b, if (w c).incoming = none then f (side (w c).tag) else 0

def pairAt (a : A) (x y : Fin k) (f : J → ℝ) (w : Fin n → PortPool.Letter A k) (b : Fin n) :=
  if (w b).tag = rev a ∧ x ≠ y ∧ x ∈ remaining w ∧ y ∈ remaining w
    then through side f w b else 0

def pairRead (a : A) (x y : Fin k) (f : J → ℝ) :=
  palm hd π (fun _ w => ∑ b, pairAt rev side a x y f w b)

omit [Fintype A] in
theorem through_nonneg {f : J → ℝ} (nf : ∀ u, 0 ≤ f u)
    (w : Fin n → PortPool.Letter A k) (b : Fin n) : 0 ≤ through side f w b := by
  refine sum_nonneg fun _ _ => ?_
  split
  · exact nf _
  exact le_rfl

omit [Fintype A] in
theorem pair_nn {f : J → ℝ} (nf : ∀ u, 0 ≤ f u)
    (w : Fin n → PortPool.Letter A k) (b : Fin n) (a : A) (x y : Fin k) :
    0 ≤ pairAt rev side a x y f w b := by
  unfold pairAt
  split
  · exact through_nonneg _ nf _ _
  exact le_rfl

omit [Fintype A] in
theorem pay_list {f : J → ℝ} (nf : ∀ u, 0 ≤ f u)
    (w : Fin n → PortPool.Letter A k) (b : Fin n) (s : Mark A k)
    (hit : (w b).tag = rev s.1) (meet : overlap s (state w b)) :
    ((remaining w).card + 1:ℝ) * through side f w b ≤
      3 * ∑ x ∈ s.2, ∑ y, pairAt rev side s.1 x y f w b := by
  obtain ⟨_,soft,x,hx,miss⟩ := meet
  change 2 ≤ (remaining w).card at soft
  change x ∈ remaining w at miss
  let T := (remaining w).erase x
  have bound : ((remaining w).card:ℝ)+1 ≤ 3*(T.card:ℝ) := by
    exact_mod_cast (show (remaining w).card+1 ≤ 3*T.card by
      unfold T
      rw [card_erase_of_mem miss]
      omega)
  refine (mul_le_mul_of_nonneg_right bound (through_nonneg side nf w b)).trans ?_
  rw [mul_assoc,← nsmul_eq_mul,← sum_const]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans ?_ (single_le_sum (f:=fun i => ∑ y, pairAt rev side s.1 i y f w b)
    (fun i _ => sum_nonneg fun y _ => pair_nn rev side nf w b s.1 i y) hx)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ T)
    (fun y _ _ => pair_nn rev side nf w b s.1 x y))
  exact sum_le_sum fun y hy => (ite_eq_left
    (And.intro hit (And.intro (mem_erase.mp hy).1.symm (And.intro miss
      (mem_erase.mp hy).2)))).ge

#print axioms pay_list
end Response.ERLower.Macro
