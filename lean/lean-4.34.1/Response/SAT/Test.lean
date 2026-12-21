module

public import Response.SAT.Barrier
@[expose] public section
noncomputable section
namespace Response.SAT.Barrier
variable {ι : Type*} {K L : ι → ι → ℝ} {B : ℝ}

theorem obstruction {A : ι → ι → ℝ} (hb : 0 < B) (ha : ∀ x, 0 ≤ A x x ∧ A x x ≤ B)
    (hm : Blends A) {δ : ℝ} (hp : 0 < δ)
    (h : ∀ x, ∃ y, A x y ≤ -δ) (x : ι) : False := by
  let D (x y : ι) := B+1-A x y
  have hd (z : ι) : |D z z| ≤ B+1 := by
    unfold D
    rw [abs_le]
    constructor <;> linarith [(ha z).1,(ha z).2]
  have hm' : Blends D := by
    intro u v t ht hu
    obtain ⟨z,hz⟩ := hm u v t ht hu
    exact ⟨z,by unfold D; rw [hz]; ring⟩
  have hr := bounded (by positivity) hd hm' (by
    intro a _
    refine ⟨δ,hp,fun z _ => ?_⟩
    obtain ⟨y,hy⟩ := h z
    exact ⟨y,by unfold D; linarith [(ha z).1]⟩) x
  unfold D at hr
  linarith [(ha x).2]

structure Test (K L : ι → ι → ℝ) (B : ℝ) : Prop where
  pos : 0 < B
  bound : ∀ x y, |K x y| ≤ B
  cost : ∀ x, |L x x| ≤ B
  sym : ∀ x y, K x y = K y x
  rev : ∀ x y, L x y = L y x
  square : ∀ x y r, 0 ≤ K y y - r*(K x y + K x y) + r^2*K x x
  mix : ∀ x y, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ z, ∀ w,
    K z w = (1-t)*K x w+t*K y w ∧ L z w = (1-t)*L x w+t*L y w
  row : ∀ x y, ∀ r : ℝ, 1 < r → ∀ C : ℝ,
    (∀ z, C ≤ K y z-r*K x z) → C ≤ L y x-r*L x x

variable (h : Test K L B)
include h

theorem Test.shift (x : ι) (r : ℝ) :
    Blends (fun y z => K y z-r*(K x y+K x z)+r^2*K x x) := by
  intro u v t ht hu
  obtain ⟨w,hw⟩ := h.mix u v t ht hu
  refine ⟨w,?_⟩
  dsimp only
  rw [(hw w).1,h.sym u w,h.sym v w,h.sym x w,(hw u).1,(hw v).1,(hw x).1,
    h.sym v u,h.sym u x,h.sym v x]
  ring

theorem Test.blend (r : ℝ) : Blends (fun x y => L x y-r*K x y) := by
  intro u v t ht hu
  obtain ⟨w,hw⟩ := h.mix u v t ht hu
  refine ⟨w,?_⟩
  dsimp only
  rw [(hw w).1,(hw w).2,h.sym u w,h.sym v w,h.rev u w,h.rev v w,
    (hw u).1,(hw v).1,(hw u).2,(hw v).2,h.sym v u,h.rev v u]
  ring

theorem Test.strict (x : ι) {r : ℝ} (hr : 1 < r) : L x x ≤ r*K x x := by
  have hp := h.pos
  have hr₀ : 0 < r := by linarith
  apply sub_nonpos.mp
  apply bounded (B := B+r*B) (by positivity) _ (h.blend r) _ x
  · intro y
    refine (abs_sub _ _).trans (add_le_add (h.cost y) ?_)
    rw [abs_mul,abs_of_pos hr₀]
    exact mul_le_mul_of_nonneg_left (h.bound y y) hr₀.le
  intro a ha
  let c := (r-1)*a/2
  have hc : 0 < c := by unfold c; exact half_pos (mul_pos (by linarith) ha)
  refine ⟨c,hc,?_⟩
  intro u hu
  change a ≤ L u u - r*K u u at hu
  by_contra! hno
  apply obstruction (B := B+r*(B+B)+r^2*B) (by positivity) _ (h.shift u r) hc _ u
  · intro y
    refine ⟨h.square u y r,?_⟩
    have hh := mul_le_mul_of_nonneg_left (abs_le.mp (h.bound u y)).1 hr₀.le
    linarith only [hh,(abs_le.mp (h.bound y y)).2,
      mul_le_mul_of_nonneg_left (abs_le.mp (h.bound u u)).2 (sq_nonneg r)]
  intro y
  by_contra! hn
  have hh := h.row u y r hr (-c+r*K u y-r^2*K u u) (fun z => by linarith only [hn z])
  have hy : L u y-r*K u y < L u u-r*K u u+c := hno y
  rw [h.rev y u] at hh
  unfold c at hh hy
  linarith only [hh,hy,mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hr.le)]

theorem Test.boundary (x : ι) : L x x ≤ K x x := by
  by_contra! ht
  have hp := h.pos
  let e := (L x x-K x x)/(2*B)
  have he : 0 < e := div_pos (sub_pos.mpr ht) (by positivity)
  have hx : e*(2*B) = L x x-K x x := div_mul_cancel₀ _ (by positivity)
  linarith only [ht,hx,h.strict x (show 1 < 1+e by linarith),
    mul_le_mul_of_nonneg_left (abs_le.mp (h.bound x x)).2 he.le]
end Response.SAT.Barrier
#print axioms Response.SAT.Barrier.Test.boundary
