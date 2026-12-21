module

public import Response.QRS.Gram.Projection
public import Response.Observation.Major
@[expose] public section

/-!
# Posterior Gram comparison under selection

The measured weights and the likelihood scale change in opposite
directions. After their cancellation, each term is the product of
a posterior tensor power and a prior tensor power. Both may be
projected. The prior law is not size biased.

This file treats finite signed tables in chart coordinates. The raw
calibration and linear chart hypotheses imply the balancing condition
by `balance_chart`; it is enough to check it on the input side.
-/
noncomputable section
namespace Response.QRS.Gram
open Finset Real
open Observation (coeff adjusted point)

variable {X ι I J K : Type} [Fintype ι] [Fintype I] [Fintype J] [Fintype K]
variable {I' J' K' : Type} [Fintype I'] [Fintype J'] [Fintype K']


/-- The entropy expansion holds on the entire closed ball, not just
on nonnegative dot products. At opposite unit vectors the argument
of the logarithm is two, and at coincident ones we use zero log zero. -/
theorem selected_series {z : ℝ} (hz : |z| ≤ 1) :
    HasSum (fun n : ℕ => coeff n * z^(n+2)) (Observation.logCost (1-z)+z) := by
  let f (n : ℕ) (x : ℝ) := coeff n * min 1 (max (-1) x) ^ (n+2)
  have hc : Summable coeff := by
    simpa only [one_pow,mul_one] using (Observation.log_series (z := 1) (by simp)).summable
  have hbound (n : ℕ) (x : ℝ) : ‖f n x‖ ≤ coeff n := by
    have he : |min 1 (max (-1) x)| ≤ 1 :=
      abs_le.mpr ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩
    unfold f
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg
      (show 0 ≤ coeff n by unfold coeff; positivity)]
    exact mul_le_of_le_one_right (by unfold coeff; positivity)
      (pow_le_one₀ (abs_nonneg _) he)
  have hcont : Continuous (fun x => ∑' n, f n x) :=
    continuous_tsum (fun n => by unfold f; fun_prop) hc hbound
  have hsum (x : ℝ) (hx : |x| ≤ 1) :
      HasSum (fun n : ℕ => coeff n * x^(n+2)) (∑' n, f n x) := by
    have hh : Summable (fun n => f n x) :=
      Summable.of_norm_bounded hc (fun n => hbound n x)
    apply hh.hasSum.congr_fun
    intro n
    simp only [f,max_eq_right (abs_le.mp hx).1,min_eq_right (abs_le.mp hx).2]
  have he : Set.EqOn (fun x => ∑' n, f n x) (fun x => Observation.logCost (1-x)+x)
      (Set.Ioo (-1:ℝ) 1) := by
    intro x hx
    have hx' : |x| < 1 := abs_lt.mpr hx
    apply (hsum x hx'.le).unique
    have hh := Real.hasSum_pow_div_log_of_abs_lt_one hx'
    have ht := (hasSum_nat_add_iff' 1).mpr hh
    convert (hh.mul_left x).sub ht using 1
    · funext s
      simp only [Nat.cast_add,Nat.cast_one,pow_succ,coeff]
      field_simp
      ring
    simp [Observation.logCost]
    ring
  have he' := he.closure hcont
    ((Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).add continuous_id)
  rw [closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)] at he'
  have hh : (∑' n, f n z) = Observation.logCost (1-z)+z := he' (abs_le.mp hz)
  rw [← hh]
  exact hsum z hz

set_option maxHeartbeats 800000 in
theorem pair_series {z a : ℝ} (hz : |z| ≤ 1) (ha : |a| < 1) :
    HasSum (fun i => point i z a) (adjusted z a) := by
  have hh := selected_series hz
  have hr := hasSum_geometric_of_abs_lt_one ha
  rw [adjusted,div_eq_mul_inv]
  exact hh.mul hr (summable_mul_of_summable_norm hh.summable.norm hr.summable.norm)

/-- A second set of independent tensor slots preserves quadratic order. -/
private theorem tensor_mono {k l : X → X → ℝ} (v : X → K → ℝ) (x : ι → X)
    (h : ∀ c, energy k c x ≤ energy l c x) (n : ℕ) (c : ι → ℝ) :
    energy (fun a b => k a b * dot v a b ^ n) c x ≤
      energy (fun a b => l a b * dot v a b ^ n) c x := by
  induction n generalizing c with
  | zero => simpa only [pow_zero,mul_one] using h c
  | succ n ih =>
    simp only [pow_succ,← mul_assoc,mul_dot_energy]
    exact sum_le_sum fun j _ => ih _

theorem mixed_project (w : X → I → ℝ) (u : X → J → ℝ) (v : X → K → ℝ)
    (w' : X → I' → ℝ) (u' : X → J' → ℝ) (v' : X → K' → ℝ)
    (h : ∀ a b, dot w a b = dot u a b + dot v a b)
    (h' : ∀ a b, dot w' a b = dot u' a b + dot v' a b)
    (x : ι → X) (m n : ℕ) (c : ι → ℝ) :
    energy (fun a b => dot u a b ^ m * dot u' a b ^ n) c x ≤
      energy (fun a b => dot w a b ^ m * dot w' a b ^ n) c x := by
  have h₁ := tensor_mono u' x (powers_project w u v h x m) n c
  have h₂ := tensor_mono w x (powers_project w' u' v' h' x n) m c
  apply le_trans h₁
  simpa only [mul_comm (_ ^ n) (_ ^ m)] using h₂

theorem mixed_nonneg (w : X → I → ℝ) (w' : X → I' → ℝ) (x : ι → X) (m n : ℕ)
    (c : ι → ℝ) :
    0 ≤ energy (fun a b => dot w a b ^ m * dot w' a b ^ n) c x := by
  have h (d : ι → ℝ) : energy (fun _ _ => 0) d x ≤
      energy (fun a b => dot w a b ^ m) d x := by
    simpa only [energy,cross,mul_zero,sum_const_zero] using dot_powers w x m d
  simpa only [energy,cross,zero_mul,mul_zero,sum_const_zero] using tensor_mono w' x h n c

theorem dot_closed {u : X → I → ℝ} {x y : X}
    (hx : dot u x x ≤ 1) (hy : dot u y y ≤ 1) : |dot u x y| ≤ 1 := by
  have hm : 0 ≤ ∑ j, (u x j - u y j)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hp : 0 ≤ ∑ j, (u x j + u y j)^2 := sum_nonneg fun _ _ => sq_nonneg _
  simp only [sub_sq,add_sq] at hm hp
  simp only [sq,mul_assoc,sum_add_distrib,sum_sub_distrib,←mul_sum] at hm hp
  unfold dot at *
  rw [abs_le]
  constructor <;> linarith only [hm,hp,hx,hy]

def centeredCost (p : X → I → ℝ) (a : X → I' → ℝ) (x y : X) :=
  adjusted (dot p x y) (dot a x y)

theorem centered_series (p : X → I → ℝ) (a : X → I' → ℝ)
    (hp : ∀ x, dot p x x ≤ 1) (ha : ∀ x, dot a x x < 1)
    (x : ι → X) (c : ι → ℝ) :
    HasSum (fun i : ℕ × ℕ => coeff i.1 *
      energy (fun y z => dot p y z ^ (i.1+2) * dot a y z ^ i.2) c x)
      (energy (centeredCost p a) c x) := by
  have h := hasSum_sum (s := univ) fun i _ => hasSum_sum (s := univ) fun j _ =>
    (pair_series (dot_closed (hp (x i)) (hp (x j)))
      (dot_abs (ha (x i)) (ha (x j)))).mul_left (c i*c j)
  apply h.congr_fun
  intro t
  simp only [energy,cross,point,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem centered_project (w : X → I → ℝ) (u : X → J → ℝ) (v : X → K → ℝ)
    (w' : X → I' → ℝ) (u' : X → J' → ℝ) (v' : X → K' → ℝ)
    (hw : ∀ x, dot w x x ≤ 1) (hw' : ∀ x, dot w' x x < 1)
    (h : ∀ a b, dot w a b = dot u a b + dot v a b)
    (h' : ∀ a b, dot w' a b = dot u' a b + dot v' a b)
    (x : ι → X) (c : ι → ℝ) :
    0 ≤ energy (centeredCost u u') c x ∧
      energy (centeredCost u u') c x ≤ energy (centeredCost w w') c x := by
  have aux {J K : Type} [Fintype J] [Fintype K] (f : X → J → ℝ) (g : X → K → ℝ)
      (a : X) : dot f a a ≤ dot f a a + dot g a a :=
    le_add_of_nonneg_right (sum_nonneg fun _ _ => mul_self_nonneg _)
  have hu (a : X) := (aux u v a).trans ((h a a).symm.le.trans (hw a))
  have hu' (a : X) := (aux u' v' a).trans_lt ((h' a a).symm.le.trans_lt (hw' a))
  have h₁ := centered_series u u' hu hu' x c
  constructor
  · rw [← h₁.tsum_eq]
    exact tsum_nonneg fun i => mul_nonneg (by unfold coeff; positivity)
      (mixed_nonneg u u' x _ _ c)
  · exact hasSum_le (fun i => mul_le_mul_of_nonneg_left
      (mixed_project w u v w' u' v' h h' x _ _ c) (by unfold coeff; positivity))
      h₁ (centered_series w w' hw hw' x c)

/-- The two channels agree on mass and first moments within every
prior fibre. The weights already include the chart scale. -/
structure Balanced (g : ι → X) (p : ι → I → ℝ) (w : ι → ℝ) : Prop where
  mass : ∀ F : X → ℝ, ∑ i, w i * F (g i) = 0
  first : ∀ k, ∀ F : X → ℝ, ∑ i, w i * p i k * F (g i) = 0

private theorem dot_square (p : ι → I → ℝ) (c : ι → ℝ) :
    energy (dot p) c id = ∑ k, (∑ i, c i * p i k)^2 := by
  simp only [energy,cross,dot,id_eq,sq,sum_mul_sum]
  rw [sum_comm (s := (univ : Finset I))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := (univ : Finset I))]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  exact sum_congr rfl fun k _ => by ring

theorem Balanced.project {g : ι → X} {p : ι → I → ℝ} {w : ι → ℝ}
    (b : Balanced g p w) (u : ι → J → ℝ) (v : ι → K → ℝ)
    (h : ∀ i j, dot p i j = dot u i j + dot v i j) : Balanced g u w := by
  refine ⟨b.mass, ?_⟩
  intro k F
  let c (i : ι) := w i * F (g i)
  have h₁ (l : I) : ∑ i, c i * p i l = 0 := by
    simpa only [c,mul_right_comm _ (F _) (p _ _)] using b.first l F
  have h₂ := powers_project p u v h id 1 c
  simp only [pow_one,dot_square,h₁,show (0:ℝ)^2 = 0 by norm_num,sum_const_zero] at h₂
  have h₃ : (∑ i, c i * u i k)^2 ≤ 0 :=
    (single_le_sum (f := fun j => (∑ i, c i * u i j)^2)
      (fun _ _ => sq_nonneg _) (mem_univ k)).trans h₂
  have h₄ : ∑ i, c i * u i k = 0 := by nlinarith
  simpa only [c,mul_right_comm _ (F _) (u _ _)] using h₄

private theorem zero_row {g : ι → X} {p : ι → I → ℝ} {w : ι → ℝ}
    (b : Balanced g p w) (i : ι) (F G : X → ℝ) :
    ∑ j, w i * w j * (F (g j) + dot p i j * G (g j)) = 0 := by
  have hd : ∑ j, w j * (dot p i j * G (g j)) = 0 := by
    simp only [dot,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro k _
    rw [show (∑ j, w j * (p i k * p j k * G (g j))) =
          p i k * ∑ j, w j * p j k * G (g j) from by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring,
      b.first k G,mul_zero]
  simp only [mul_assoc,←mul_sum]
  rw [show (∑ j, w j * (F (g j) + dot p i j * G (g j))) = 0 from by
      simp only [mul_add,sum_add_distrib,b.mass,hd,zero_add],mul_zero]

/-- For a raw table, the difference of two experiments has zero
posterior first moments against every test of the prior. If the chart
scale and the scaled coordinates are linear in the posterior over
each prior, the weighted chart is balanced. -/
theorem balance_chart {J : Type} {g : ι → X} (q : ι → I → ℝ) (p : ι → J → ℝ) (c t : ι → ℝ)
    (cal : ∀ k, ∀ F : X → ℝ, ∑ i, c i * q i k * F (g i) = 0)
    (s : X → I → ℝ) (d : J → X → I → ℝ)
    (hs : ∀ i, t i = ∑ k, q i k * s (g i) k)
    (hd : ∀ i j, t i * p i j = ∑ k, q i k * d j (g i) k) :
    Balanced g p (fun i => c i * t i) := by
  have aux (f : X → I → ℝ) (F : X → ℝ) :
      ∑ i, c i * (∑ k, q i k * f (g i) k) * F (g i) = 0 := by
    simp only [mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_eq_zero
    intro k _
    simpa only [mul_assoc] using cal k (fun x => f x k * F x)
  constructor
  · intro F
    simp only [hs]
    exact aux s F
  · intro j F
    simp only [mul_assoc (c _) (t _) (p _ _),hd]
    exact aux (d j) F

/-- The scale of the likelihood is kept inside its logarithm. -/
def channelCost (g : ι → X) (p : ι → I → ℝ) (a : X → I' → ℝ) (t : ι → ℝ)
    (i j : ι) := entropy (t i * t j * ((1-dot p i j)/(1-dot a (g i) (g j))))

private theorem split_cost (s t z a : ℝ) :
    entropy (s*t*((1-z)/(1-a))) = s*t*(adjusted z a +
      ((log s - log (1-a))/(1-a) + z*((log (1-a) - log s - 1)/(1-a))) +
      (log t/(1-a) + z*(-log t/(1-a)))) := by
  change Observation.logCost _ = _
  rw [div_eq_mul_inv,Observation.log_split,Observation.log_split,Observation.log_split]
  simp only [adjusted, Observation.logCost, log_inv, div_eq_mul_inv]
  ring

theorem center_channel {g : ι → X} {p : ι → I → ℝ} {w : ι → ℝ}
    (b : Balanced g p w) (a : X → I' → ℝ) (t c : ι → ℝ)
    (he : ∀ i, c i * t i = w i) :
    energy (channelCost g p a t) c id =
    energy (centeredCost p (a ∘ g)) w id := by
  let A (i : ι) (y : X) := 1-dot a (g i) y
  let f (i j : ι) := (log (t i)-log (A i (g j)))/A i (g j) +
    dot p i j * ((log (A i (g j))-log (t i)-1)/A i (g j))
  let h (i j : ι) := log (t i)/A i (g j) + dot p i j * (-log (t i)/A i (g j))
  have hf (i : ι) : ∑ j, w i*w j*f i j = 0 :=
    zero_row b i (fun y => (log (t i)-log (A i y))/A i y)
      (fun y => (log (A i y)-log (t i)-1)/A i y)
  have hh (i : ι) : ∑ j, w i*w j*h i j = 0 :=
    zero_row b i (fun y => log (t i)/A i y) (fun y => -log (t i)/A i y)
  have h₁ (i j : ι) : c i*c j*channelCost g p a t i j =
      w i*w j*centeredCost p (a ∘ g) i j + w i*w j*f i j + w j*w i*h j i := by
    have symm {J Y : Type} [Fintype J] (u : Y → J → ℝ) (r s : Y) :
        dot u r s = dot u s r := sum_congr rfl fun _ _ => mul_comm _ _
    rw [channelCost,split_cost,←he i,←he j]
    simp only [centeredCost,show dot (a ∘ g) i j = dot a (g i) (g j) by rfl,f,h,A,symm a (g j) (g i),symm p j i]
    ring
  have h₂ : ∑ i, ∑ j, w j*w i*h j i = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun j _ => hh j
  simp only [energy,cross,id_eq,h₁,sum_add_distrib,hf,h₂,add_zero]

/-- In a finite table, selection multiplies the signed weight by m
and divides the likelihood scale by exactly m. Zero selection
is allowed when the original scale also vanishes. -/
theorem selected_project {g : ι → X} {p : ι → I → ℝ} (a : X → I' → ℝ)
    (u : ι → J → ℝ) (v : ι → K → ℝ) (r : X → J' → ℝ) (d : X → K' → ℝ)
    (c t m : ι → ℝ) (b : Balanced g p (fun i => c i * t i))
    (hm : ∀ i, m i = 0 → t i = 0)
    (hp : ∀ i, dot p i i ≤ 1) (ha : ∀ x, dot a x x < 1)
    (h : ∀ i j, dot p i j = dot u i j + dot v i j)
    (h' : ∀ x y, dot a x y = dot r x y + dot d x y) :
    let E := energy (channelCost g u r (fun i => t i / m i)) (fun i => c i * m i) id
    0 ≤ E ∧ E ≤ energy (channelCost g p a t) c id := by
  have hx (i : ι) : c i * m i * (t i / m i) = c i * t i := by
    by_cases he : m i = 0
    · simp [he,hm i he]
    field_simp
  dsimp only
  rw [center_channel (b.project u v h) r _ _ hx, center_channel b a _ _ (fun _ => rfl)]
  exact centered_project p u v (a ∘ g) (r ∘ g) (d ∘ g) hp (fun i => ha (g i))
    h (fun i j => h' (g i) (g j)) id _

#print axioms centered_project
#print axioms balance_chart
#print axioms center_channel
#print axioms selected_project
end Response.QRS.Gram
