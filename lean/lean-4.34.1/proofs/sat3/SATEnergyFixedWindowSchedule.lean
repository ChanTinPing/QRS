module

public import SATEnergyFixedWindowGeneral
@[expose] public section

/-! Exchange of adjacent live tasks. The actual table exposes children
in physical owner order, while the limiting tree exposes them in word
order. They agree as *named records*, not in general as chronological
lists. This comparison charges zero to an unfinished queue, so that it
also holds at a finite deadline. A task may include its full address. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory
namespace Response.SATModel.EnergyBridge.WindowTrace.Schedule

variable {S P : Type} (K : S → P → ℝ≥0∞) (C : S → P → List S)

def scan : ℕ → List S → (List (S × P) → ℝ≥0∞) → ℝ≥0∞
  | _, [], f => f []
  | 0, _::_, _ => 0
  | k+1, s::tail, f =>
      ∑' p, K s p * scan k (tail ++ C s p) (fun l => f ((s,p)::l))

def Symmetric (f : List (S × P) → ℝ≥0∞) : Prop :=
  ∀ ⦃u v⦄, List.Perm u v → f u = f v

theorem Symmetric.cons {f : List (S × P) → ℝ≥0∞} (hf : Symmetric f) (a : S × P) :
    Symmetric (fun l => f (a::l)) :=
  fun _ _ h => hf (List.Perm.cons a h)

theorem scan_perm (k : ℕ) {u v : List S} (h : List.Perm u v)
    {f : List (S × P) → ℝ≥0∞} (hf : Symmetric f) : scan K C k u f = scan K C k v f := by
  induction k using Nat.strong_induction_on generalizing u v f with
  | ind k ih =>
    induction h with
    | nil => rfl
    | cons a h _ =>
      cases k with
      | zero => rfl
      | succ k =>
        rw [scan,scan]
        exact tsum_congr fun p => congrArg (K a p * ·)
          (ih k (by omega) (h.append_right _) (hf.cons _))
    | swap a b l =>
      match k with
      | 0 => rfl
      | 1 => simp [scan]
      | k+2 =>
        simp only [scan,List.cons_append,← ENNReal.tsum_mul_left]
        rw [(_root_.tsum_comm (α := ENNReal))]
        apply tsum_congr
        intro x
        apply tsum_congr
        intro y
        have hp : List.Perm ((l ++ C b y) ++ C a x) ((l ++ C a x) ++ C b y) := by
          rw [List.append_assoc,List.append_assoc]
          exact (List.perm_append_comm).append_left l
        rw [ih k (by omega) hp ((hf.cons _).cons _),mul_left_comm]
        congr 3
        funext z
        exact hf (List.Perm.swap _ _ _)
    | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem scan_children {D : S → P → List S}
    (exchange : ∀ s p, K s p ≠ 0 → List.Perm (C s p) (D s p))
    (k : ℕ) (u : List S) {f : List (S × P) → ℝ≥0∞} (hf : Symmetric f) :
    scan K C k u f = scan K D k u f := by
  induction k generalizing u f with
  | zero => cases u <;> rfl
  | succ k ih =>
    cases u with
    | nil => rfl
    | cons s tail =>
      rw [scan,scan]
      apply tsum_congr
      intro p
      by_cases hp : K s p = 0
      · simp [hp]
      · exact congrArg (K s p * ·) ((ih _ (hf.cons _)).trans
          (scan_perm K D k ((exchange s p hp).append_left tail) (hf.cons _)))

#print axioms scan_perm
#print axioms scan_children

/-- One-step comparison need not describe impossible kernel outputs.
A hidden ordering or extra population index can be forgotten as soon
as the visible children form the right multiset. -/
theorem project_scan {T Q : Type} (L : T → Q → ℝ≥0∞) (D : T → Q → List T)
    (state : T → S) (response : T → Q → P)
    (row : ∀ t (g : P → ℝ≥0∞), (∑' x, L t x * g (response t x)) =
      ∑' y, K (state t) y * g y)
    (offspring : ∀ t x, L t x ≠ 0 →
      List.Perm ((D t x).map state) (C (state t) (response t x)))
    (k : ℕ) (u : List T) {f : List (S × P) → ℝ≥0∞} (hf : Symmetric f) :
    scan L D k u (fun l => f (l.map fun v => (state v.1,response v.1 v.2))) =
    scan K C k (u.map state) f := by
  induction k generalizing u f with
  | zero => cases u <;> rfl
  | succ k ih =>
    cases u with
    | nil => rfl
    | cons t tail =>
      rw [List.map_cons,scan,scan,← row t (fun y =>
        scan K C k (tail.map state ++ C (state t) y) (fun l => f ((state t,y)::l)))]
      apply tsum_congr
      intro x
      by_cases hx : L t x = 0
      · simp [hx]
      · apply congrArg (L t x * ·)
        simp only [List.map_cons]
        refine (ih (tail ++ D t x) (hf.cons (state t,response t x))).trans ?_
        rw [List.map_append]
        exact scan_perm K C k ((offspring t x hx).append_left _) (hf.cons _)

#print axioms project_scan

attribute [local instance] listSpace listSingle
variable {X : Type} [Countable X] (K₀ : Queue X → Measure (AtWordPort X)) (r : ℕ)
variable (state : S → Item X) (D : S → AtWordPort X → List S)

def labelled : List S → List (AtWordPort X) → List (S × AtWordPort X)
  | s::tail, p::l => (s,p)::labelled (tail ++ D s p) l
  | _, _ => []

theorem scan_le (row : ∀ (s : S) tail, K₀ (some (state s :: tail)) = K₀ (some [state s]))
    (desc : ∀ s tail p,
      expand r (some (state s :: tail)) p = some (tail ++ (D s p).map state))
    (k : ℕ) (u : List S) (f : List (S × AtWordPort X) → Prop) :
    scan (fun s p => K₀ (some [state s]) {p}) D k u (fun a => if f a then 1 else 0) ≤
      complete K₀ r (some (u.map state)) {l | f (labelled D u l)} := by
  have hm (E : Set (List (AtWordPort X))) : MeasurableSet E := trivial
  have base (k : ℕ) (f : List (S × AtWordPort X) → Prop) :
      scan (fun s p => K₀ (some [state s]) {p}) D k [] (fun a => if f a then 1 else 0) ≤
        complete K₀ r (some ([].map state)) {l | f (labelled D [] l)} := by
    rw [List.map_nil,complete_empty,Measure.dirac_apply' _ (hm _)]
    simp [scan,Set.indicator,labelled]
  induction k generalizing u f with
  | zero => cases u with
    | nil => exact base _ _
    | cons => rw [scan]; exact bot_le
  | succ k ih =>
    cases u with
    | nil => exact base _ _
    | cons s tail =>
      rw [scan,List.map_cons,complete_cons K₀ r _ (by simp),
        Measure.sum_apply _ (hm _)]
      apply (_root_.tsum_le_tsum (α := ENNReal))
      intro p
      dsimp only
      rw [_root_.smul_apply,smul_eq_mul,Measure.map_apply (measurable_of_countable _)
        (hm _),row s (tail.map state),desc]
      exact mul_le_mul le_rfl (by
        simpa only [List.map_append,labelled,Set.preimage_ofPred_eq] using
          ih (tail ++ D s p) (fun l => f ((s,p)::l))) bot_le bot_le

#print axioms scan_le

end Response.SATModel.EnergyBridge.WindowTrace.Schedule
