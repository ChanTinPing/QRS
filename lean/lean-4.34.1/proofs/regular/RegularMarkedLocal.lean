module

public import RegularMarkedLimit
public import Response.Regular.PrescribedTape
@[expose] public section

/-! Local marked cycle expectations on a product tape. -/
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit.Marked

variable {V W J : Type} [Fintype V] [DecidableEq V] [Fintype W]

def mean (π : W → ℝ) (f : (V → W) → ℝ) :=
  ∑ x : V → W, (∏ v, π (x v)) * f x

def onSet (s : Finset V) (f : (V → W) → ℝ) :=
  ∀ x y, (∀ v ∈ s, x v = y v) → f x = f y

variable (π : W → ℝ) (hπ : ∑ x, π x = 1)

include hπ in
theorem mean_one : mean π (fun _ : V → W => 1) = 1 := by
  simp only [mean,mul_one,← Fintype.prod_sum (κ:=fun _ : V => W) (fun _ x => π x),
    hπ,prod_const_one]

include hπ in
theorem mean_mul (s : Finset V) (f g : (V → W) → ℝ)
    (hf : onSet s f)
    (hg : ∀ x y, (∀ v, v ∉ s → x v = y v) → g x = g y) :
    mean π (fun x => f x * g x) = mean π f * mean π g := by
  let T := V → W
  let swap (z : T × T) : T × T :=
    (fun v => if v ∈ s then z.1 v else z.2 v,fun v => if v ∈ s then z.2 v else z.1 v)
  have inv : Function.Involutive swap := by
    intro z
    apply Prod.ext <;> funext v <;> by_cases h : v ∈ s <;> simp [swap,h]
  let e : T × T ≃ T × T := ⟨swap,swap,inv,inv⟩
  have apply_e (z : T × T) : e z = swap z := rfl
  let w (x : T) := ∏ v, π (x v)
  have h (z : T × T) : (w (e z).1 * f (e z).1) * (w (e z).2 * g (e z).2) =
      (w z.1 * (f z.1 * g z.1)) * (w z.2 * 1) := by
    have mass : w (e z).1 * w (e z).2 = w z.1 * w z.2 := by
      unfold w
      rw [← prod_mul_distrib,← prod_mul_distrib]
      exact prod_congr rfl fun v _ => by
        by_cases h : v ∈ s <;> simp [apply_e,swap,h,mul_comm]
    have a := hf (e z).1 z.1 (by intro v hv; simp [apply_e,swap,hv])
    have b := hg (e z).2 z.1 (by intro v hv; simp [apply_e,swap,hv])
    rw [a,b,mul_mul_mul_comm,mass]
    ring
  have t := e.sum_comp (fun y => (w y.1 * f y.1) * (w y.2 * g y.2))
  simp_rw [h] at t
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at t
  simp only [← mul_sum,← sum_mul] at t
  rw [← mul_one (mean π _),← mean_one (V:=V) π hπ]
  simpa only [mean,w,mul_one] using t

include hπ in
theorem mean_prod (S : Finset J) (support : J → Finset V)
    (f : J → (V → W) → ℝ) (hd : (S : Set J).PairwiseDisjoint support)
    (hf : ∀ i ∈ S, onSet (support i) (f i)) :
    mean π (fun x => ∏ i ∈ S, f i x) = ∏ i ∈ S, mean π (f i) := by
  induction S using Finset.induction_on with
  | empty => simpa only [prod_empty] using mean_one (V:=V) π hπ
  | @insert i S hn ih =>
    simp only [prod_insert hn]
    rw [mean_mul π hπ (support i) (f i) _ (hf i (mem_insert_self _ _))]
    · rw [ih (fun _ ha _ hb => hd (mem_insert_of_mem ha) (mem_insert_of_mem hb))
        (fun j hj => hf j (mem_insert_of_mem hj))]
    intro x y he
    refine prod_congr rfl fun j hj => hf j (mem_insert_of_mem hj) x y fun v hv => he v ?_
    have dj := hd (mem_insert_self i S) (mem_insert_of_mem hj) (by rintro rfl; contradiction)
    exact disjoint_right.mp dj hv

include hπ in
theorem mean_restrict (s : Finset V) (f : (↥s → W) → ℝ) :
    mean π (fun x : V → W => f (fun v => x v.val)) = mean π f := by
  have h (y : ↥s → W) : (∑ x : V → W,
      if (fun v : ↥s => x v.val) = y then ∏ v, π (x v) else 0) = ∏ v, π (y v) := by
    simpa [funext_iff] using tape_marginal s π hπ (fun v x => x = y v)
  unfold mean
  conv_rhs => enter [2,y]; rw [← h y,sum_mul]
  rw [sum_comm (s:=univ) (t:=univ)]
  simp [ite_mul]

end Response.Regular.PairingLimit.Marked
