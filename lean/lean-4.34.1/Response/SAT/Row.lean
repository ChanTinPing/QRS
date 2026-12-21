module

public import Response.SAT.Trial
public import Response.SAT.Test
@[expose] public section
noncomputable section
namespace Response.SAT.Barrier
open Trial
variable {X J : Type*} {K L : X → X → ℝ} {w : J → ℝ} {f : J → X → ℝ} {B : ℝ}

theorem square (hw : ∀ n, 0 ≤ w n)
    (hs : ∀ i j, HasSum (fun n => w n*f n i*f n j) (K i j)) (x y : Trial X) (r : ℝ) :
    0 ≤ form K y y - r*(form K x y + form K x y) + r^2*form K x x := by
  have hh := ((series hs y y).sub (((series hs x y).add (series hs x y)).mul_left r)).add
    ((series hs x x).mul_left (r^2))
  refine hasSum_le (f := fun _ : J => (0:ℝ)) ?_ hasSum_zero hh
  intro j
  linarith only [mul_nonneg (hw j) (sq_nonneg (y.val (f j)-r*x.val (f j)))]

/-- At each point, the comparison column preserves lower bounds of differences.
A subprobability average of the reference columns suffices. -/
def Row (K L : X → X → ℝ) := ∀ (i : X) (x y : Trial X) (r C : ℝ), 1 < r → C ≤ 0 →
  (∀ j, C ≤ form K y (point j)-r*form K x (point j)) →
    C ≤ form L y (point i)-r*form L x (point i)

theorem compare (hb : 0 < B) (hk : ∀ i j, |K i j| ≤ B)
    (hl : ∀ i j, |L i j| ≤ B) (hk' : ∀ i j, K i j = K j i)
    (hl' : ∀ i j, L i j = L j i) (hw : ∀ n, 0 ≤ w n)
    (hs : ∀ i j, HasSum (fun n => w n*f n i*f n j) (K i j))
    (h : Row K L) (x : Trial X) : form L x x ≤ form K x x := by
  have t : Test (form K) (form L) B := by
    refine ⟨hb,fun u v => u.budget hb.le (fun i => v.budget hb.le (hk i)),
      fun u => u.budget hb.le (fun i => u.budget hb.le (hl i)),
      reverse hk',reverse hl',square hw hs,?_,?_⟩
    · intro u v a h₀ h₁
      exact ⟨mix u v a h₀ h₁,fun _ => ⟨rfl,rfl⟩⟩
    intro u v r hr C hc
    have hz : C ≤ 0 := by simpa [form,val,zero] using hc empty
    rw [reverse hl' v u]
    unfold form
    rw [← Trial.sub]
    refine u.low hz (fun i => ?_)
    have hh := h i u v r C hr hz (fun j => hc (point j))
    rw [reverse hl' v (point i),reverse hl' u (point i)] at hh
    exact hh
  exact t.boundary x
end Response.SAT.Barrier
