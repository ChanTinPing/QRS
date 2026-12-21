module

public import Response.SATGraph.HoleTariff
public import Response.ERLower.FixedOffset
@[expose] public section

/-!
# Randomize the counts after the marked deletion

There are two restrictions to the inventory bands. A bounded score
is charged at most twice the discarded probability on either side.
Only the *large* side must meet the local tariff. The smaller iid
sample need not be selected by a condition depending on the deleted word.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

open Response.Observation

variable {X A W Z J : Type} [Fintype X] [Fintype A] [Fintype W] [Fintype Z]

theorem select_bias (p : Probe.Law X) (P : X → Prop) (h : bad p P < 1)
    {F : X → ℝ} (hF : ∀ x, |F x| ≤ 1) :
    |avg (select p P h) (fun x => F x.val) - avg p F| ≤ 2*bad p P := by
  rw [avg_select h]
  let a := avg (after p (keep P)) F
  have ha : |a| ≤ 1 := abs_avg_bound _ hF
  have he (x) : F x = (keep P).bit x*F x + (if P x then 0 else F x) := by
    by_cases hx : P x <;> simp [keep,hx]
  have hf : |avg p (fun x => if P x then 0 else F x)| ≤ bad p P := by
    rw [bad_avg]
    refine (abs_avg _ _).trans (Probe.mono p fun x => ?_)
    split
    · simp
    exact hF x
  have hn : 0 ≤ bad p P := sub_nonneg.mpr (Pins.mem p (keep P)).2
  conv_lhs => arg 1; rhs; rw [funext he,Probe.add,← bayes]
  have h₁ : a - (prob p (keep P)*a + avg p (fun x => if P x then 0 else F x)) =
      bad p P*a - avg p (fun x => if P x then 0 else F x) := by unfold bad; ring
  rw [h₁]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hn]
  linarith only [hf,mul_le_mul_of_nonneg_left ha hn]

namespace Bipartite

variable {m n h : ℕ} {q : ℝ}

/-- Offset a count-only score by the multiset of a deterministic packet. -/
theorem unsigned_shift [DecidableEq A] (p : Probe.Law A)
    (h₀ : 0 < q) (hp : ∀ a, q ≤ p.w a) (g : Fin h → Bool × A)
    (hn : n = m+h) {F : Counts A → ℝ} (hF : ∀ v, |F v| ≤ 1) :
    |avg (iid p (Fin n)) (fun v => F (markedRest (pile v) g)) -
     avg (iid p (Fin m)) (fun v => F (pile v))| ≤ h*(1/Real.sqrt ((m+1:ℝ)*q)) := by
  have aux (l : List A) (hl : n = m + l.length) :
      |avg (iid p (Fin n)) (fun v => F (pile v - vector l)) -
       avg (iid p (Fin m)) (fun v => F (pile v))| ≤
      l.length*(1/Real.sqrt ((m+1:ℝ)*q)) := by
    clear hn
    subst n
    simpa only [pile_vector] using Response.ERLower.iid_delete_offset p m l F h₀ hp hF
  simpa only [List.length_ofFn,pile_vector,markedRest] using
    aux (List.ofFn (fun i => (g i).2)) (by rw [List.length_ofFn,hn])

variable (p : Probe.Law A) (new : Probe.Law X) (base : Probe.Law Z)
    (extra : Probe.Law W) (old : X → Z) (fresh : X → W)
    (split : ∀ f : Z → W → ℝ,
      avg new (fun x => f (old x) (fresh x)) = avg base (fun z => avg extra (f z)))
    (g : W → Fin h → Bool × A)

include split in
/-- The second selection is on the original old law, not on a
word-dependent shifted band. -/
theorem deleted_seed [DecidableEq A]
    (h₀ : 0 < q) (hp : ∀ a, q ≤ p.w a) (hn : n = m+h)
    {P : X × (Fin n → A) → Prop} (hn₁ : bad (sample new p (Fin n)) P < 1)
    {Q : Z × (Fin m → A) → Prop} (hn₂ : bad (sample base p (Fin m)) Q < 1)
    (F : Z → W → Counts A → ℝ) (hF : ∀ z w v, |F z w v| ≤ 1) :
    |avg (select _ _ hn₁) (fun x =>
        F (old x.val.1) (fresh x.val.1) (markedRest (pile x.val.2) (g (fresh x.val.1)))) -
      avg (select _ _ hn₂) (fun z => avg extra fun w => F z.val.1 w (pile z.val.2))| ≤
      2*bad (sample new p (Fin n)) P + h*(1/Real.sqrt ((m+1:ℝ)*q)) +
        2*bad (sample base p (Fin m)) Q := by
  let G := fun x : X × (Fin n → A) =>
    F (old x.1) (fresh x.1) (markedRest (pile x.2) (g (fresh x.1)))
  let H := fun z : Z × (Fin m → A) => avg extra fun w => F z.1 w (pile z.2)
  have a := select_bias _ _ hn₁ (F:=G) (fun _ => hF _ _ _)
  have c := select_bias _ _ hn₂ (F:=H) (fun _ => abs_avg_bound _ (fun _ => hF _ _ _))
  rw [abs_sub_comm] at c
  refine (abs_sub_le _ (avg (sample base p (Fin m)) H) _).trans
    (add_le_add ((abs_sub_le _ (avg (sample new p (Fin n)) G) _).trans (add_le_add a ?_)) c)
  rw [sample,sample,avg_joint,avg_joint]
  change |avg new (fun x => avg (iid p (Fin n)) fun u =>
      F (old x) (fresh x) (markedRest (pile u) (g (fresh x)))) - _| ≤ _
  rw [split (fun z w => avg (iid p (Fin n)) fun u => F z w (markedRest (pile u) (g w)))]
  refine (abs_avg_sub _ _ _).trans ?_
  refine le_trans (Probe.mono base (g:=fun _ => (h:ℝ)*(1/Real.sqrt ((m+1:ℝ)*q))) ?_)
    (avg_const _ _).le
  intro z
  dsimp only [H]
  rw [Probe.swap (iid p (Fin m)) extra]
  refine (abs_avg_sub _ _ _).trans ?_
  exact (Probe.mono extra (g:=fun _ => (h:ℝ)*(1/Real.sqrt ((m+1:ℝ)*q)))
    fun w => unsigned_shift p h₀ hp (g w) hn (hF z w)).trans_eq (avg_const _ _)

end Bipartite

end Response.SATGraph
