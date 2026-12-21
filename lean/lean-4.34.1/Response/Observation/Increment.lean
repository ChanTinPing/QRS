module

public import Response.Observation.Pin
public import Response.Observation.Affine
@[expose] public section
open Finset Response.ER Real
noncomputable section
namespace Response.Observation
open ER.Probe (avg)
variable {A W : Type} [Fintype A] [DecidableEq A] [Fintype W]

theorem group_by (g : A → ℝ) (l : List A) :
    (l.map g).sum = ∑ a, (vector l a:ℝ) * g a := by
  induction l with
  | nil => simp [vector]
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,ih,show vector (a::l) = unit a + vector l by simp [vector]]
    simp [unit,add_mul,sum_add_distrib,ite_mul]

def centre (q : Probe.Law W) (L : W → List A) (a : A) := avg q (fun w => (vector (L w) a:ℝ))

theorem approx (q : Probe.Law W) (L : W → List A) {h : ℕ} (hh : ∀ w, (L w).length = h)
    (H : Counts A → ℝ) (o : A) {r : ℝ} (hn : 0 ≤ r)
    (hr : ∀ a i z, |delta H o a (z+unit i) - delta H o a (z+unit o)| ≤ r) :
    |avg q (fun w => H (vector (L w))) - H (h • unit o) -
      ∑ a, centre q L a * price H o h a| ≤ (h:ℝ)^2 * r := by
  let f (w : W) := H (vector (L w)) - H (h • unit o) -
    ∑ a, (vector (L w) a:ℝ) * price H o h a
  have he (w : W) : |f w| ≤ (h:ℝ)^2 * r := by
    simpa only [hh w,zero_smul,zero_add,group_by] using expansion H o hn hr (L w) 0
  have hs : avg q (fun w => ∑ a, (vector (L w) a:ℝ) * price H o h a) =
      ∑ a, centre q L a * price H o h a := by
    unfold centre avg
    simp only [mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]
  have hu : |avg q f| ≤ (h:ℝ)^2 * r := by
    apply abs_le.mpr
    constructor
    · apply (Probe.avg_const q _).symm.le.trans
      exact Probe.mono _ fun w => (abs_le.mp (he w)).1
    exact (Probe.mono q (g := fun _ => (h:ℝ)^2*r) fun w => (abs_le.mp (he w)).2).trans_eq
      (Probe.avg_const _ _)
  unfold f at hu
  rwa [avg_sub,avg_sub,Probe.avg_const,hs] at hu

theorem perturbation {U : Type} [Fintype U] (q : Probe.Law W) (q' : Probe.Law U)
    (L : W → List A) (R : U → List A)
    {h : ℕ} (hh : ∀ w, (L w).length = h) (hh' : ∀ u, (R u).length = h)
    (p : Probe.Law A) (m : ℕ) (F : Counts A → ℝ)
    (o : A) {D ε : ℝ} (he : 0 ≤ ε) (hd : ∀ b v, |delta F o b v| ≤ D)
    (hp : ∀ b, 0 < p.w b) (ht : ∀ b, D / √(((m:ℝ)+1)*p.w b) ≤ ε) :
    |avg q (fun w => smooth p m F (vector (L w))) -
      avg q' (fun u => smooth p m F (vector (R u)))| ≤
      D * (∑ a, |centre q L a - centre q' R a|) + 4*(h:ℝ)^2*ε := by
  let H := smooth p m F
  have hr := fun a i z => smoothed_delta p m F o a i hd hp ht z
  have ha := approx q L hh H o (by positivity) hr
  have hb := approx q' R hh' H o (by positivity) hr
  have hx (a : A) : |price H o h a| ≤ D := by
    let v := (h-1) • unit o
    have hm : price H o h a = walk p m (fun w => delta F o a (w+v)) := by
      unfold price H delta smooth
      rw [← minus]
      simp [v,add_assoc]
    rw [hm]
    apply abs_le.mpr
    exact ⟨(constant p m _).symm.le.trans (walk_mono p m fun w =>
      (abs_le.mp (hd a (w+v))).1), (walk_mono p m (G := fun _ => D) fun w =>
      (abs_le.mp (hd a (w+v))).2).trans_eq (constant p m _)⟩
  have hy : |(∑ a, centre q L a * price H o h a) -
      ∑ a, centre q' R a * price H o h a| ≤ D * ∑ a, |centre q L a - centre q' R a| := by
    rw [← sum_sub_distrib,mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro a _
    rw [← sub_mul,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hx a) (abs_nonneg _)
  rw [abs_le] at ha hb hy ⊢
  unfold H at *
  constructor <;> linarith
end Response.Observation
#print axioms Response.Observation.perturbation
