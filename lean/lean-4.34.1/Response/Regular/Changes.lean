module

public import Response.Regular.ProductStars
public import Response.Regular.HardMoments
public import Response.Regular.Singleton
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ}

def changed (x : Fin (d+1) → Option C) (i : Fin (d+1)) : Bool :=
  decide (1 ≤ (absent (hardSet C) x).card ∧ signal (without x i) ≠ signal x)

theorem changed_spec (x : Fin (d+1) → Option C) (i : Fin (d+1)) (e : changed x i = true) :
    signal x ≠ none ∧ signal (without x i) = none ∧ x i ≠ none ∧
      ∀ j, x j = x i → j = i := by
  obtain ⟨a,b⟩ := of_decide_eq_true e
  exact change_only x i a b

theorem changed_output (x : Fin (d+1) → Option C) (i : Fin (d+1))
    (v : 1 ≤ (absent (hardSet C) x).card) :
    signal (without x i) = if changed x i then none else signal x := by
  split
  next h => exact (changed_spec x i h).2.1
  next h => by_contra n; exact h (decide_eq_true ⟨v,n⟩)

theorem paired_mask (x : StarPair C (d+1)) (i : Fin (d+1))
    (v : 1 ≤ (absent (hardSet C) x.1).card)
    (w : 1 ≤ (absent (hardSet C) x.2).card) :
    (doublePort x i).1 = mask (signal x.1,signal x.2) (changed x.1 i,changed x.2 i) := by
  simp only [doublePort,mask,changed_output x.1 i v,changed_output x.2 i w]

theorem missing_centre (x : Fin (d+1) → Option C) (c : C)
    (h : signal x = some c) (i : Fin (d+1)) : x i ≠ some c := by
  unfold signal at h
  split at h
  next u =>
    have e := (Finset.card_eq_one.mp u).choose_spec
    rw [h] at e
    have m : some c ∈ absent (hardSet C) x := by simp [e]
    exact fun g => (Finset.mem_sdiff.mp m).2 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,g⟩)
  next => contradiction

theorem star_changes {p : ℝ} (hp : 0 ≤ p) (small : Fintype.card C*p ≤ 1)
    (ht : 3*p ≤ 1) (hz : 0 < Z p (Fintype.card C) (d+1)) :
    let n := d+1
    let u := p/(1-p)
    let V := Z p (Fintype.card C) n / (1-p)^n
    (∑ x : Fin (d+1) → Option C, starLaw p x * marks (changed x)) ≤
      Fintype.card C * (n*(1-u)^(n-1)/V) ∧
    (∑ x : Fin (d+1) → Option C, starLaw p x * (marks (changed x)*(marks (changed x)-1))) ≤
      Fintype.card C * ((n:ℝ)^2*(1-2*u)^(n-2)/V) := by
  have nn (a : Option C) : 0 ≤ plantedLetter C p a := by
    cases a
    · exact sub_nonneg.mpr small
    · exact hp
  have h (x : Fin (d+1) → Option C) :
      Z p (Fintype.card C) (d+1)*starLaw p x ≤ ∏ i, plantedLetter C p (x i) := by
    rw [starLaw,mul_div_cancel₀ _ hz.ne']
    split
    · exact le_rfl
    · exact Finset.prod_nonneg fun i _ => nn _
  have g := hard_moments (plantedLetter C p) (starLaw p) signal changed nn
    (letter_unit p) (fun _ => rfl) ht hz h missing_centre
    (fun x h i => Bool.eq_false_iff.mpr (fun g => (changed_spec x i g).1 h))
    (fun x i g => (changed_spec x i g).2.2.1) (fun x i g => (changed_spec x i g).2.2.2)
  simpa only [Fintype.card_fin] using g

end Response.Regular
