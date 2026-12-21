module

public import SATEnergyProjectiveTrajectory
@[expose] public section

/-!
# Adjacent coherence and one-window laws determine all joint reads

Every coordinate of a finite set of reads is a deterministic coarse
read of its largest window. Hence its complete joint distribution,
including multigeneration reports, is forced by that one-window law.
This uniqueness is not an assertion of independence between windows.
-/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Finset Preorder
namespace Response.SATModel.EnergyBridge

section
variable {X : ℕ → Type} [∀ n,MeasurableSpace (X n)]
    (coarse : (n : ℕ) → X (n+1) → X n)

def downWindow : (n i : ℕ) → i ≤ n → X n → X i
  | 0,i,h,x => (Nat.eq_zero_of_le_zero h).symm ▸ x
  | n+1,i,h,x =>
    if e : i=n+1 then e.symm ▸ x else downWindow n i (by omega) (coarse n x)

theorem downWindow_measurable (hc : ∀ n,Measurable (coarse n)) (n i : ℕ) (hi : i ≤ n) :
    Measurable (downWindow coarse n i hi) := by
  induction n with
  | zero =>
    have h : i=0 := Nat.eq_zero_of_le_zero hi
    subst i
    exact measurable_id
  | succ n ih =>
    by_cases h : i=n+1
    · subst i
      have he : downWindow coarse (n+1) (n+1) hi = id := by
        funext x
        simp [downWindow]
      rw [he]
      exact measurable_id
    · simpa only [downWindow,dite_eq_right h,Function.comp_def] using
        (ih (show i≤n by omega)).comp (hc n)

omit [∀ n,MeasurableSpace (X n)] in
theorem downWindow_eq_path (p : (n : ℕ) → X n)
    (hp : ∀ n,p n = coarse n (p (n+1))) (n i : ℕ) (hi : i ≤ n) :
    downWindow coarse n i hi (p n) = p i := by
  induction n with
  | zero =>
    have h : i=0 := Nat.eq_zero_of_le_zero hi
    subst i
    rfl
  | succ n ih =>
    by_cases h : i=n+1
    · subst i
      simp [downWindow]
    · simp only [downWindow,dite_eq_right h,← hp n]
      exact ih (by omega)

def windowFanout (S : Finset ℕ) (n : ℕ) (hn : ∀ i : S,i.val ≤ n) :
    X n → (i : S) → X i :=
  fun x i => downWindow coarse n i.val (hn i) x

theorem windowFanout_measurable (hc : ∀ n,Measurable (coarse n))
    (S : Finset ℕ) (n : ℕ) (hn : ∀ i : S,i.val ≤ n) :
    Measurable (windowFanout coarse S n hn) :=
  Measurable.of_eval (fun i => downWindow_measurable coarse hc n i.val (hn i))

theorem wholeLaw_joint_of_last (hc : ∀ n,Measurable (coarse n))
    (P : Measure ((n : ℕ) → X n))
    (hP : ∀ᵐ p ∂P, ∀ n,p n = coarse n (p (n+1)))
    (S : Finset ℕ) (n : ℕ) (hn : ∀ i : S,i.val ≤ n) :
    P.map S.restrict =
      (P.map (fun p : (n : ℕ) → X n => p n)).map (windowFanout coarse S n hn) := by
  rw [Measure.map_map (windowFanout_measurable coarse hc S n hn) (measurable_pi_apply n)]
  apply Measure.map_congr
  filter_upwards [hP] with p hp
  funext i
  exact (downWindow_eq_path coarse p hp n i.val (hn i)).symm

theorem coherentLaws_unique (hc : ∀ n,Measurable (coarse n))
    (P Q : Measure ((n : ℕ) → X n)) [IsFiniteMeasure P]
    (hP : ∀ᵐ p ∂P, ∀ n,p n = coarse n (p (n+1)))
    (hQ : ∀ᵐ p ∂Q, ∀ n,p n = coarse n (p (n+1)))
    (hEq : ∀ n,P.map (fun p : (n : ℕ) → X n => p n) = Q.map (fun p : (n : ℕ) → X n => p n)) :
    P = Q := by
  let F := fun S : Finset ℕ => P.map S.restrict
  have hPF : IsProjectiveLimit P F := fun _ => rfl
  let _ : ∀ S,IsFiniteMeasure (F S) := fun _ => inferInstance
  refine hPF.unique (fun S => ?_)
  let n := S.sup id
  have hn (i : S) : i.val ≤ n := Finset.le_sup (f := id) i.2
  unfold F
  rw [wholeLaw_joint_of_last coarse hc Q hQ S n hn,
      wholeLaw_joint_of_last coarse hc P hP S n hn,hEq]
end

#print axioms wholeLaw_joint_of_last
#print axioms coherentLaws_unique
end Response.SATModel.EnergyBridge