module

public import ERHistoryDepth
@[expose] public section

/-! To charge all possible perturbations at depth r, take a maximum
for one replaced subtree and add over its possible locations.
Sublinearity lets us average exact transition probabilities before
reversing a single step. -/
noncomputable section
namespace Response.ERLower.WordKernel
open Finset Response.ER Response.ER.Probe
open scoped Classical

structure Gauge (J : Type) where
  read : J → (J → ℝ) → ℝ
  mono (y : J) {f g : J → ℝ} : (∀ x, f x ≤ g x) → read y f ≤ read y g
  add (y : J) (f g : J → ℝ) : read y (fun x => f x + g x) ≤ read y f + read y g
  scale (y : J) (f : J → ℝ) {a : ℝ} : 0 ≤ a → read y (fun x => a * f x) = a * read y f

namespace Gauge

variable {J I : Type} (G : Gauge J)

theorem zero (y : J) : G.read y (fun _ => 0) = 0 := by
  simpa only [zero_mul] using G.scale y (fun _ => 0) (le_refl (0:ℝ))

theorem nonneg (y : J) {f : J → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ G.read y f :=
  (G.zero y).ge.trans (G.mono y h)

theorem sum (y : J) (s : Finset I) (f : I → J → ℝ) :
    G.read y (fun x => ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, G.read y (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [G.zero]
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (G.add _ _ _).trans (add_le_add le_rfl ih)

theorem average [Fintype I] (y : J) (μ : Probe.Law I) (f : I → J → ℝ) :
    G.read y (fun x => avg μ (fun i => f i x)) ≤ avg μ (fun i => G.read y (f i)) := by
  simpa only [avg,G.scale _ _ (μ.nonneg _)] using G.sum y univ (fun i x => μ.w i * f i x)

def empty (J : Type) : Gauge J where
  read _ _ := 0
  mono _ _ _ _ := le_rfl
  add _ _ _ := by simp
  scale _ _ _ _ := by simp

def root (J : Type) [Fintype J] : Gauge J where
  read y f := univ.sup' ⟨y,mem_univ _⟩ f
  mono y f g h := sup'_le _ _ fun x hx => (h x).trans (le_sup' g hx)
  add y f g := sup'_le _ _ fun x hx => add_le_add (le_sup' f hx) (le_sup' g hx)
  scale y f a ha := by
    obtain ⟨x,hx,max⟩ := exists_max_image univ f ⟨y,mem_univ _⟩
    have e : univ.sup' ⟨y,mem_univ _⟩ f = f x :=
      le_antisymm (sup'_le _ _ max) (le_sup' _ hx)
    rw [e]
    exact le_antisymm (sup'_le _ _ fun z hz => mul_le_mul_of_nonneg_left (max z hz) ha)
      (le_sup' (fun z => a*f z) hx)

theorem le_root [Fintype J] (x y : J) (f : J → ℝ) : f x ≤ (root J).read y f :=
  le_sup' f (mem_univ x)

variable {l : ℕ}

def changeAt (y : Layer J l) (a : Fin y.1.val) (z : J) : Layer J l :=
  ⟨y.1,Function.update y.2 a z⟩

def below (l : ℕ) : Gauge (Layer J l) where
  read y f := ∑ a, G.read (y.2 a) (f ∘ changeAt y a)
  mono y f g h := sum_le_sum fun _ _ => G.mono _ fun _ => h _
  add y f g := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun _ _ => G.add _ _ _
  scale y f a ha := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => G.scale _ _ ha

end Gauge

variable {l k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (P : ER.Law)

def osc (l : ℕ) : (D r : ℕ) → Gauge (tree hk hd P l D).J
  | _, 0 => Gauge.root _
  | 0, _ + 1 => Gauge.empty _
  | D+1, r+1 => (osc l D r).below l

theorem osc_terminal (D : ℕ) (y : (tree hk hd P l D).J) (f : (tree hk hd P l D).J → ℝ)
    (hy : f y = 0) : (osc hd hk P l D D).read y f = 0 := by
  induction D with
  | zero =>
    have e : f = fun _ => 0 := funext fun x => by
      rw [show x = y from @Subsingleton.elim Unit _ _ _,hy]
    rw [e,Gauge.zero]
  | succ D ih =>
    rw [osc]
    simp only [Gauge.below]
    apply sum_eq_zero
    intro a _
    apply ih
    have hz (y : Layer (tree hk hd P l D).J l) (a : Fin y.1.val) :
        Gauge.changeAt y a (y.2 a) = y := by
      unfold Gauge.changeAt
      rw [Function.update_eq_self]
    exact (congrArg f (hz y a)).trans hy

#print axioms osc_terminal
end Response.ERLower.WordKernel
