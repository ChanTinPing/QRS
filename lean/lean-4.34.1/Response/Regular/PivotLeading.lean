module

public import Response.Regular.PivotPortScale
public import Response.Regular.PivotCounts
@[expose] public section

open Finset Filter Topology Real
noncomputable section
namespace Response.Regular.Pivot

variable {ι : Type*} {l : Filter ι} {N m : ι → ℕ}
    {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n : ℕ} {τ : A → A}

theorem orbit_sizes (inv : Function.Involutive τ) (b : Set.range (cls τ)) :
    histogram (label τ) b = 1 ∨ histogram (label τ) b = 2 := by
  obtain ⟨a,rfl⟩ := label_onto τ b
  rw [label_size inv]
  split <;> simp

theorem leading (inv : Function.Involutive τ) (f : X → Fin (n+1) → A)
    (t : ι → X → ℕ)
    (hn : Tendsto N l atTop) (hm : Tendsto m l atTop)
    (size : ∀ᶠ i in l, ∑ x, t i x = N i)
    (slots : ∀ᶠ i in l, N i*(n+1) = m i*2)
    (z : A) (hz : τ z = z)
    (only : ∀ᶠ i in l, ∀ a, τ a = a → a ≠ z → joinedCounts f (t i) a = 0)
    (sym : ∀ᶠ i in l, ∀ a, joinedCounts f (t i) a = joinedCounts f (t i) (τ a))
    {p : X → ℝ} (pos : ∀ x, 0 < p x)
    (freq : ∀ x, Tendsto (fun i => (t i x:ℝ) / N i) l (𝓝 (p x)))
    (S : Finset (Set.range (cls τ))) (two : ∀ b ∈ S, histogram (label τ) b = 2)
    (zero : ∀ᶠ i in l, ∀ b, b ≠ label τ z → b ∉ S → collapsed τ (joinedCounts f (t i)) b = 0)
    (live : Tendsto (fun i => collapsed τ (joinedCounts f (t i)) (label τ z)) l atTop)
    {q : Set.range (cls τ) → ℝ} (hp : ∀ b ∈ S, 0 < q b)
    (share : ∀ b ∈ S, Tendsto (fun i =>
      (collapsed τ (joinedCounts f (t i)) b:ℝ) / N i) l (𝓝 (q b)))
    {r : ℕ} (dim : Fintype.card X = r + S.card + 1) :
    Tendsto (fun i => coefficient (m i) (N i) τ f (t i) /
      exp (action (N i) (t i) - action (m i*2) (joinedCounts f (t i))/2) *
      √(N i:ℝ)^r) l
      (𝓝 ((√(2*π) / ∏ x, (√(2*π)*√(p x))) * ∏ b ∈ S, (√(2*π)*√(q b)))) := by
  have a := scale_limit (s:=t) hn univ (fun x _ => freq x) (fun x _ => pos x)
    (Eventually.of_forall fun _ _ h => (h (mem_univ _)).elim)
  have one : histogram (label τ) (label τ z) = 1 := by rw [label_size inv,ite_eq_left hz.symm]
  have b := supported_limit (label τ) (orbit_sizes inv) (fun i => joinedCounts f (t i))
    (fun i => collapsed τ (joinedCounts f (t i))) (by
      filter_upwards [size,slots,sym,only] with i h s y u
      exact (orbit_laws (m:=m i) inv (joinedCounts f (t i)) (by rw [joined_size,h,s]) y z u).1)
    _ one S two zero hn hm live hp share
  refine (a.mul b).congr' ?_
  filter_upwards [size,slots,sym,only,hn.eventually (eventually_gt_atTop 0)] with i h s y u hi
  rw [extract inv f (t i) h s z u y,card_univ,dim,pow_succ,pow_add]
  have r : 0 < √(N i:ℝ) := by positivity
  field_simp

end Response.Regular.Pivot
