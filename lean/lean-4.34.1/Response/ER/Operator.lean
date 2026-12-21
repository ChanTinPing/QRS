module

public import Response.ER.Ensemble
@[expose] public section
open Real Finset
noncomputable section
namespace Response.ER
variable {V I Ω : Type} {k : ℕ}

theorem unary_run (hk : 2 ≤ k) (E : Ensemble V k) (i : V) (x : UnitInterval) :
    (advance (unary hk i x) E).run survives = E.run (fun s => mark s i x) := by
  classical
  have h₀ (s : Solutions V k) : restrictBy (unary hk i x) none s = s := by
    ext σ; rw [restrictBy,mem_filter]; simp [unary]
  have h₁ (s : Solutions V k) (c : Fin k) :
      restrictBy (unary hk i x) (some c) s = forbid s i c := by
    ext σ; rw [restrictBy,mem_filter]; simp [unary,forbid]
  simp only [advance,Fintype.sum_option,h₀,h₁,mark]
  simp only [unary,← mul_sum]

theorem edge_run (E : Ensemble V k) (i j : V) :
    (advance (edgeTrial k i j) E).run survives = E.run (fun s => survives (addEdge s i j)) := by
  classical
  have h (s : Solutions V k) (a : Unit) : restrictBy (edgeTrial k i j) a s = addEdge s i j := by
    ext σ; rw [restrictBy,mem_filter]; simp [edgeTrial,addEdge]
  simp only [advance,Fintype.sum_unique,h]
  simp only [edgeTrial,one_mul]

theorem scalar_run (hk : 2 ≤ k) (E : Ensemble V k) (x y : UnitInterval) :
    (advance (scalarTrial V hk x y) E).run survives = E.run survives * q k x y := by
  obtain ⟨Γ,h,w,s,hw,hs,he⟩ := E.rep
  let _ := h
  classical
  have hz (t : Solutions V k) (a : Unit) : restrictBy (scalarTrial V hk x y) a t = t := by
    ext σ; rw [restrictBy,mem_filter]; simp [scalarTrial]
  simp only [advance,Fintype.sum_unique,hz,he,average,sum_mul]
  apply sum_congr rfl
  intro o _
  change w o * (q k x y * survives (s o)) = _
  ring

variable [Fintype V] [Fintype I]

def singleOp (hk : 2 ≤ k) (p : V → ℝ) (r : I → ℝ) (u : I → UnitInterval)
    (f : Ensemble V k → ℝ) (E : Ensemble V k) :=
  ∑ i, p i * ∑ a, r a * f (advance (unary hk i (u a)) E)

def pairOp (hk : 2 ≤ k) (p : V → ℝ) (r : I → ℝ) (u : I → UnitInterval)
    (f : Ensemble V k → ℝ) (E : Ensemble V k) :=
  ((∑ i, p i * ∑ j, p j * f (advance (edgeTrial k i j) E)) +
    (∑ a, r a * ∑ b, r b * f (advance (scalarTrial V hk (u a) (u b)) E)))/2

theorem one_slot (hk : 2 ≤ k) {p : V → ℝ} {r : I → ℝ} (u : I → UnitInterval)
    (hp : ∑ i, p i = 1) (hr : ∑ i, r i = 1) (hp' : ∀ i, 0 ≤ p i) (m : ℕ) :
    pairOp hk p r u (survival m) ≤ singleOp hk p r u (survival m) := by
  intro E
  obtain ⟨Γ,h,w,s,hw,hs,he⟩ := E.rep
  let _ := h
  simp only [pairOp,singleOp,survival,edge_run,scalar_run,unary_run,he]
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm _ (2:ℝ)]
  exact finite_comparison hk hw s u m hp hr hp'

theorem pair_mono (hk : 2 ≤ k) {p : V → ℝ} {r : I → ℝ} (u : I → UnitInterval)
    (hp' : ∀ i, 0 ≤ p i) (hr' : ∀ i, 0 ≤ r i) : Monotone (pairOp hk p r u) := by
  intro f g h E
  unfold pairOp
  gcongr <;> first | apply h | apply hp' | apply hr'

theorem single_advance (hk : 2 ≤ k) (p : V → ℝ) (r : I → ℝ) (u : I → UnitInterval)
    [Fintype Ω] (T : Trial V k Ω) (f : Ensemble V k → ℝ) (E : Ensemble V k) :
    singleOp hk p r u (f ∘ advance T) E = singleOp hk p r u f (advance T E) := by
  simp only [singleOp,Function.comp_apply,advance_comm T]

theorem iterate_advance (hk : 2 ≤ k) (p : V → ℝ) (r : I → ℝ) (u : I → UnitInterval)
    [Fintype Ω] (T : Trial V k Ω) (f : Ensemble V k → ℝ) (n : ℕ) :
    (singleOp hk p r u)^[n] (f ∘ advance T) = (singleOp hk p r u)^[n] f ∘ advance T := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    exact funext (single_advance hk p r u T _)

theorem single_sum {Γ : Type} [Fintype Γ] (hk : 2 ≤ k) (p : V → ℝ) (r : I → ℝ)
    (u : I → UnitInterval) (g : Γ → Ensemble V k → ℝ) (w : Γ → ℝ) :
    singleOp hk p r u (fun E => ∑ x, w x * g x E) =
      fun E => ∑ x, w x * singleOp hk p r u (g x) E := by
  funext E
  simp only [singleOp,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [mul_left_comm]

theorem op_commute (hk : 2 ≤ k) (p : V → ℝ) (r : I → ℝ) (u : I → UnitInterval) :
    Function.Commute (singleOp hk p r u) (pairOp hk p r u) := by
  intro f
  let S := singleOp hk p r u
  have h {Γ Λ : Type} [Fintype Γ] [Fintype Λ] (w : Γ → ℝ) (t : Γ → Γ → Trial V k Λ) :
      S (fun E => ∑ a, w a * ∑ b, w b * f (advance (t a b) E)) =
        fun E => ∑ a, w a * ∑ b, w b * S f (advance (t a b) E) := by
    unfold S
    rw [single_sum hk p r u (fun a E => ∑ b, w b * f (advance (t a b) E)) w]
    funext E
    apply sum_congr rfl
    intro a _
    erw [single_sum hk p r u (fun b => f ∘ advance (t a b)) w]
    simp_rw [single_advance]
  have hl (a b : Ensemble V k → ℝ) :
      S (fun E => (a E + b E) / 2) = fun E => (S a E + S b E)/2 := by
    funext E
    simp only [S,singleOp,← mul_div_assoc,mul_add,sum_add_distrib,← Finset.sum_div]
  unfold pairOp
  unfold S at h hl
  rw [hl (fun E => ∑ i, p i * ∑ j, p j * f (advance (edgeTrial k i j) E))
    (fun E => ∑ a, r a * ∑ b, r b * f (advance (scalarTrial V hk (u a) (u b)) E)),
    h p (edgeTrial k),h r (fun a b => scalarTrial V hk (u a) (u b))]

theorem many_slots (hk : 2 ≤ k) {p : V → ℝ} {r : I → ℝ} (u : I → UnitInterval)
    (hp : ∑ i, p i = 1) (hr : ∑ i, r i = 1) (hp' : ∀ i, 0 ≤ p i)
    (hr' : ∀ a, 0 ≤ r a) (m n : ℕ) :
    (pairOp hk p r u)^[n] (survival m) ≤ (singleOp hk p r u)^[n] (survival m) := by
  have hs : Monotone (singleOp hk p r u) := by
    intro f g h E
    unfold singleOp
    gcongr <;> first | apply h | apply hp' | apply hr'
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply]
    apply le_trans (pair_mono hk u hp' hr' ih)
    rw [← (op_commute hk p r u).iterate_left n (survival m)]
    exact hs.iterate n (one_slot hk u hp hr hp' m)
end Response.ER
