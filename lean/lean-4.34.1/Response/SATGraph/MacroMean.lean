module

public import Response.SATGraph.Deck
@[expose] public section

/-!
# Removing one macro from iid real-valued type weights

The distinguished macro is not revealed before the noisy-count
comparison. Conditional on the words and all other auxiliary randomness
we average its requested histogram over the *whole* table. The error
depends on the square root of the number of macros, not on the number
of public types nor on their least mass.
-/

open scoped Classical
open Real Finset Response.ER Response.ER.Probe Response.Observation
noncomputable section
namespace Response.SATGraph

variable {U W A : Type} [Fintype U]

theorem iid_add_sq (q : Probe.Law U) (f : U → ℝ) (hf : avg q f = 0) (n : ℕ) :
    avg (iid q (Fin n)) (fun w => (∑ i, f (w i))^2) =
      (n:ℝ) * avg q (fun u => (f u)^2) := by
  induction n with
  | zero => simp [avg_const]
  | succ n ih =>
    rw [iid_cons]
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,add_sq,
      Probe.add,Probe.scale,avg_const,Probe.scale_right,hf,ih]
    push_cast
    ring

theorem uniform_dev (q : Probe.Law U) (f : U → ℝ) {H : ℝ}
    (h0 : 0 ≤ H) (hf : ∀ u, 0 ≤ f u ∧ f u ≤ H) (n : ℕ) [NeZero n] :
    avg (iid q (Fin n)) (fun w => |avg (uniform (Fin n)) (fun i => f (w i)) - avg q f|) ≤
      H / √(n:ℝ) := by
  let g := fun u => f u - avg q f
  have hg : avg q g = 0 := by simp [g,Observation.avg_sub,avg_const]
  have hbound : avg q (fun u => (g u)^2) ≤ H^2 := by
    have lo := Probe.mono q fun u => (hf u).1
    have hi := Probe.mono q fun u => (hf u).2
    rw [avg_const] at lo hi
    refine le_trans (Probe.mono q (g := fun _ => H^2) ?_) (avg_const q _).le
    intro u
    exact sq_le_sq' (by unfold g; linarith [(hf u).1]) (by unfold g; linarith [(hf u).2])
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hs := sq_mean (iid q (Fin n)) (fun w => |∑ i, g (w i)|)
  simp only [sq_abs,iid_add_sq q g hg] at hs
  have hp : avg (iid q (Fin n)) (fun w => |∑ i, g (w i)|) ≤ √(n:ℝ)*H := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,sq_sqrt hn.le]
    exact hs.trans (mul_le_mul_of_nonneg_left hbound hn.le)
  have he (w : Fin n → U) :
      |avg (uniform (Fin n)) (fun i => f (w i)) - avg q f| =
        (n:ℝ)⁻¹ * |∑ i, g (w i)| := by
    rw [← avg_const (uniform (Fin n)) (avg q f),← Observation.avg_sub]
    simp only [avg,uniform,Fintype.card_fin,← Finset.mul_sum,abs_mul,abs_inv,abs_of_pos hn]
    rfl
  simp only [he,Probe.scale]
  refine (mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ (n:ℝ)⁻¹)).trans_eq ?_
  field_simp
  rw [sq_sqrt hn.le]

variable [Fintype W] [Fintype A] [DecidableEq A]

omit [Fintype A] in
theorem vector_cap (l : List A) (a : A) : vector l a ≤ l.length := by
  induction l with
  | nil => simp [vector]
  | cons x l ih =>
    simp only [vector, List.map_cons, List.sum_cons,Pi.add_apply,unit,List.length_cons] at *
    split <;> omega

theorem fresh_mean (p : Probe.Law A) (h : ℕ) (a : A) :
    centre (iid p (Fin h)) (fun w => List.ofFn w) a = h*p.w a := by
  exact (histogram_walk p h (fun v => (v a:ℝ))).trans (bin_mean p h a)

/-- Correlations of the slots within a single macro are unrestricted.
In particular the macro can contain many stars of one common type.
The weight of the public type need not be rational. -/
theorem macro_drift (τ : Probe.Law W) (q : Probe.Law U) (p : Probe.Law A)
    (n h : ℕ) [NeZero n] (x : W → Fin n → U) (hx : push τ x = iid q (Fin n))
    (word : U → List A) (hlen : ∀ u, (word u).length = h)
    (hm : ∀ a, centre q word a = h*p.w a) :
    driftCost τ (uniform (Fin n)) (iid p (Fin h))
      (fun w i => word (x w i)) (fun _ z => List.ofFn z) ≤
      (Fintype.card A:ℝ) * ((h:ℝ)/√(n:ℝ)) := by
  unfold driftCost
  rw [Probe.avg_sum]
  refine (sum_le_sum (g := fun _ => (h:ℝ)/√(n:ℝ)) ?_).trans_eq ?_
  · intro a _
    simp only [fresh_mean,← hm]
    have hf (u : U) : (0:ℝ) ≤ vector (word u) a ∧ (vector (word u) a:ℝ) ≤ h := by
      constructor
      · positivity
      · exact_mod_cast (vector_cap (word u) a).trans_eq (hlen u)
    have he := uniform_dev q (fun u => (vector (word u) a:ℝ)) (Nat.cast_nonneg h) hf n
    rw [← hx,avg_push] at he
    exact he
  · simp

variable {S J : Type} [Fintype S] [Fintype J]

/-- The fixed-block comparison with a real mixture of public types.
The two residual terms a,b allow repairs of the requested law and
changes in the observable pins. -/
theorem macro_entropy (decks : W → Deck A S) (bits : W → J → Bool)
    (τ : Probe.Law W) (q : Probe.Law U) (p : Probe.Law A)
    (n h m : ℕ) [NeZero n] (x : W → Fin n → U) (hx : push τ x = iid q (Fin n))
    (word : U → List A) (hlen : ∀ u, (word u).length = h)
    (hm : ∀ a, centre q word a = h*p.w a)
    (o : A) {c ε : ℝ} (hc : 0 ≤ c) (he : 0 ≤ ε)
    (hp : ∀ b, 0 < p.w b) (ht : ∀ b, 4*c / √(((m:ℝ)+1)*p.w b) ≤ ε)
    {Q P : Probe.Law (((S × S) ⊕ J) → Bool)} {a b : ℝ}
    (add : Move id c Q (noisyCounts τ p m (fun w => (decks w).record (bits w))
      (uniform (Fin n)) (fun w i => word (x w i))) a)
    (target : Move id c (noisyCounts τ p m (fun w => (decks w).record (bits w))
      (iid p (Fin h)) (fun _ z => List.ofFn z)) P b) :
    Profile.entropy Q - Profile.entropy P ≤ 4*c * (Fintype.card A * ((h:ℝ)/√(n:ℝ))) +
      4*(h:ℝ)^2*ε + a + b + Fintype.card ((S × S) ⊕ J) * exp (-c) := by
  have hs := Deck.entropy_step decks bits τ p m (uniform (Fin n)) (iid p (Fin h))
      (fun w i => word (x w i)) (fun _ z => List.ofFn z)
      (fun _ _ => hlen _) (by simp) o hc he hp ht add target
  have hd := macro_drift τ q p n h x hx word hlen hm
  exact hs.trans (by gcongr)

end Response.SATGraph
