module

public import Response.SATGraph.Alignment
@[expose] public section

/-!
# Exact signed occupancy recurrence in the ordinary formula

The third category is "another name", of mass 1-1/n. Moving one slot
from there to either of the two marked letters is an exact finite
change of measure. This avoids an estimate for a multinomial coefficient.
-/

open scoped Classical
open Finset Equiv Response.ER Response.Regular Response.SATModel Response.ER.Probe
noncomputable section
namespace Response.SATGraph

section Products
variable {I X Y : Type} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I]

theorem uniform_iid [Nonempty X] :
    uniform (I → X) = iid (uniform X) I := by
  apply law_ext
  intro f
  simp [avg,uniform,iid]

theorem avg_prod_iid (p : Probe.Law X) (f : I → X → ℝ) :
    avg (iid p I) (fun x => ∏ i, f i (x i)) = ∏ i, avg p (f i) := by
  simp only [iid,avg,Fintype.prod_sum, Finset.prod_mul_distrib]

theorem push_iid (p : Probe.Law X) (g : X → Y) :
    push (iid p I) (fun x => g ∘ x) = iid (push p g) I := by
  apply law_ext
  intro f
  unfold avg
  apply sum_congr rfl
  intro y _
  congr 1
  have eq (x : I → X) :
      (atom (g ∘ x)).w y = ∏ i, (atom (g (x i))).w (y i) := by
    simp [atom,prod_boole,funext_iff]
  change avg (iid p I) (fun x => (atom (g ∘ x)).w y) = _
  simp_rw [eq]
  exact avg_prod_iid p (fun i x => (atom (g x)).w (y i))

end Products

variable {n m : ℕ} [NeZero n]

def readLit (i : Fin n) (l : Lit n) : Option Bool :=
  if l.1 = i then some l.2 else none

omit [NeZero n] in
theorem read_iff (i : Fin n) (l : Lit n) (b : Bool) :
    readLit i l = some b ↔ l = (i,b) := by
  simp [readLit,Prod.ext_iff]

def tripleLaw (n : ℕ) [NeZero n] : Probe.Law (Option Bool) where
  w t := match t with
    | none => 1 - 1/(n:ℝ)
    | some _ => 1 / (2*(n:ℝ))
  nonneg t := by
    have hp : (1:ℝ) ≤ n := by exact_mod_cast Nat.succ_le_iff.mpr (NeZero.pos n)
    cases t
    · exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr hp)
    · dsimp; positivity
  total := by
    have hp : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
    rw [Fintype.sum_option,Fintype.sum_bool]
    dsimp
    field_simp
    ring

theorem readLaw (i : Fin n) : push (uniform (Lit n)) (readLit i) = tripleLaw n := by
  let q := push (uniform (Lit n)) (readLit i)
  have h (b : Bool) : q.w (some b) = 1 / (2*(n:ℝ)) := by
    simp [q,push,mix,avg,atom,read_iff,uniform,Lit,mul_comm]
  have hp : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have he : q.w = (tripleLaw n).w := by
    funext x
    cases x with
    | some b => exact h b
    | none =>
      have hh := q.total
      rw [Fintype.sum_option,Fintype.sum_bool,h,h] at hh
      change q.w none = 1 - 1 / (n:ℝ)
      rw [eq_sub_iff_add_eq.mpr hh]
      field_simp
      ring
  apply law_ext
  intro f
  change avg q f = _
  simp [avg,he]

def census (m : ℕ) (a : Shape) : Option Bool → ℕ
  | none => 3*m - degree a
  | some b => a b

omit [NeZero n] in
theorem readCounts (v : Inventory n m) (i : Fin n) :
    histogram (readLit i ∘ v) = census m (shape v i) := by
  have hs (b : Bool) : histogram (readLit i ∘ v) (some b) = shape v i b := by
    simp [shape,Profile.hist_sum,read_iff]
  funext x
  cases x with
  | some b => exact hs b
  | none =>
    have h := Profile.total (readLit i ∘ v)
    rw [Fintype.sum_option,Fintype.sum_bool,hs,hs] at h
    simp only [Ports,Fintype.card_prod,Fintype.card_fin] at h
    rw [census,degree,Fintype.sum_bool,Nat.mul_comm 3 m]
    omega

omit [NeZero n] in
theorem readShape (v : Inventory n m) (i : Fin n) (a : Shape) :
    histogram (readLit i ∘ v) = census m a ↔ shape v i = a := by
  rw [readCounts]
  exact ⟨fun h => funext fun b => congrFun h (some b),fun h => h ▸ rfl⟩

def shapeMass (n m : ℕ) [NeZero n] := fun a =>
  Profile.mass (Ports m) (tripleLaw n) (census m a)

theorem count_mean (a : Shape) :
    avg (uniform (Inventory n m)) (fun v => (histogram (shape v) a:ℝ)) =
      n * shapeMass n m a := by
  have he (i : Fin n) :
      avg (uniform (Inventory n m)) (fun v => if shape v i = a then 1 else 0) =
        shapeMass n m a := by
    unfold shapeMass Profile.mass
    rw [← readLaw i,← push_iid,avg_push,← uniform_iid]
    simp only [readShape]
  simp only [Profile.hist_sum,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    Probe.avg_sum,he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem shapeMass_zero (n m : ℕ) [NeZero n] :
    shapeMass n m 0 = (1 - 1/(n:ℝ))^(3*m) := by
  have hc : Fintype.card (Ports m) = 3*m := by simp [Ports,Nat.mul_comm]
  have hz (v : Ports m → Option Bool) :
      histogram v = census m 0 ↔ ∀ i, v i = none := by
    constructor
    · intro h i
      have ha := congrFun h none
      have hu : (univ.filter fun i => v i = none) = univ := by
        apply eq_of_subset_of_card_le (filter_subset _ _)
        rw [card_univ,hc]
        simpa [histogram,Fintype.card_subtype,census,degree] using ha.ge
      exact (mem_filter.mp (show i ∈ univ.filter fun j => v j = none by rw [hu]; exact mem_univ _)).2
    · intro h
      funext b
      cases b <;> simp [Profile.hist_sum,census,degree,h,hc]
  have hf (v : Ports m → Option Bool) :
      (if histogram v = census m 0 then (1:ℝ) else 0) =
      ∏ i, if v i = none then (1:ℝ) else 0 := by
    simp [hz,prod_boole]
  unfold shapeMass Profile.mass
  simp_rw [hf]
  rw [avg_prod_iid (tripleLaw n) (fun (_ : Ports m) x => if x = none then (1:ℝ) else 0)]
  simp [avg,hc,tripleLaw]

def bump (a : Shape) (b : Bool) : Shape := fun c => a c + if b = c then 1 else 0

theorem degree_bump (a : Shape) (b : Bool) : degree (bump a b) = degree a + 1 := by
  simp [degree,bump,sum_add_distrib]

theorem shapeMass_step (a : Shape) (b : Bool) (h : degree a < 3*m) :
    shapeMass n m (bump a b) * ((a b:ℝ)+1) * (1-1/(n:ℝ)) =
      shapeMass n m a * (↑(3*m - degree a) : ℝ) * (1/(2*(n:ℝ))) := by
  have ht (s : Option Bool) : census m a s + (if some b = s then 1 else 0) =
      census m (bump a b) s + (if none = s then 1 else 0) := by
    cases s with
    | none => simp [census,degree_bump]; omega
    | some c => simp [census,bump]
  have h' := Profile.tilt (I := Ports m) (tripleLaw n) ht
  simpa [shapeMass,census,bump,tripleLaw] using h'

end Response.SATGraph
