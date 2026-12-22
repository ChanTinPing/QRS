module

public import SATDotNorthObjective
@[expose] public section

/-! Single-coordinate certificates for the real finite objective. The
checked box may be proposed by any program. It is used as a witness, not
as part of the mathematical argument. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite
open Set Finset Real
variable {I : Type} [Fintype I] [DecidableEq I]

private theorem sum_one_coordinate (f : I→ℝ) (i : I) (a : ℝ) :
    (∑ j,f j*(if j=i then a else 0))=f i*a := by
  rw [show (∑ j,f j*(if j=i then a else 0))=(∑ j,if j=i then f j*a else 0) by simp only [mul_ite,mul_zero],sum_ite_eq',ite_eq_left (Finset.mem_univ i)]

private theorem coordinate_shift (A : I→I→ℝ) (p w n x : I→ℝ) (r K : ℝ)
    (hA : ∀ i j,A i j=A j i) (i : I) (z : ℝ) :
    score A p w n r K (Function.update x i z) =
      score A p w n r K x + grad A p x i*(z-x i)+A i i*(z-x i)^2 -
         w i*(yLoss r (n i) z-yLoss r (n i) (x i)) := by
  let a := z-x i
  let t : I→ℝ := fun j=>if j=i then a else 0
  have he : x+t=Function.update x i z := by
    ext j
    by_cases h : j=i
    · subst j; simp [t,a]
    · simp [t,h]
  have h := score_translate A p w n r K hA x t
  rw [he] at h
  have hG : (∑ j,grad A p x j*t j)=grad A p x i*a := sum_one_coordinate _ _ _
  have hQ : form A t=A i i*a^2 := by
    unfold form
    change (∑ j,∑ k,(A j k*t j)*t k)=_
    simp_rw [show ∀ j, (∑ k,(A j k*t j)*t k)=(A j i*t j)*a from
      fun j => sum_one_coordinate _ _ _]
    have he (j : I) : (A j i*t j)*a=(A j i*a)*t j := by ring
    simp_rw [he]
    rw [show (∑ j,(A j i*a)*t j)=(A i i*a)*a from sum_one_coordinate _ _ _]
    ring
  have hS : (∑ j,w j*(yLoss r (n j) (x j+t j)-yLoss r (n j) (x j))) =
      w i*(yLoss r (n i) z-yLoss r (n i) (x i)) := by
    have hh (j : I) : w j*(yLoss r (n j) (x j+t j)-yLoss r (n j) (x j)) =
        (if j=i then w i*(yLoss r (n i) z-yLoss r (n i) (x i)) else 0) := by
      by_cases h : j=i
      · subst j; simp [t,a]
      · simp [t,h]
    simp_rw [hh]
    rw [sum_ite_eq',ite_eq_left (Finset.mem_univ i)]
  rw [hG,hQ,hS] at h
  exact h

theorem coordinate_derivative (A : I→I→ℝ) (p w n x : I→ℝ) (r K : ℝ)
    (hA : ∀ i j,A i j=A j i) (i : I) (hp : 0<(n i)^2+x i) :
    HasDerivAt (fun z=>score A p w n r K (Function.update x i z))
      (grad A p x i-w i*lossSlope r (√((n i)^2+x i)) (n i)) (x i) := by
  let e := (hasDerivAt_id (x i)).sub_const (x i)
  have h₁ := ((hasDerivAt_const (x i) (score A p w n r K x)).add
    (e.const_mul (grad A p x i))).add ((e.pow 2).const_mul (A i i))
  have h₂ := ((yLoss_derivative (r:=r) hp).sub_const (yLoss r (n i) (x i))).const_mul (w i)
  have h := h₁.sub h₂
  have he : (fun z=>score A p w n r K (Function.update x i z)) =
      fun z=> score A p w n r K x + grad A p x i*(z-x i)+A i i*(z-x i)^2 -
        w i*(yLoss r (n i) z-yLoss r (n i) (x i)) := funext (coordinate_shift A p w n x r K hA i)
  rw [he]
  have hh : HasDerivAt
      ((((fun _ : ℝ => score A p w n r K x)+fun z=>grad A p x i*(z-x i))+
          fun z=>A i i*(z-x i)^2) - fun z=>w i*(yLoss r (n i) z-yLoss r (n i) (x i)))
      (grad A p x i-w i*lossSlope r (√((n i)^2+x i)) (n i)) (x i) := by
    simpa only [Pi.mul_apply,Pi.pow_apply,Pi.sub_apply,id_eq,mul_one,zero_add,
      Nat.cast_ofNat,Nat.reduceSub,sub_self,zero_pow,ne_eq,one_ne_zero,not_false_eq_true,mul_zero,add_zero] using h
  exact hh

structure Window (I : Type) where
  left : I→ℝ
  right : I→ℝ

def Window.set (B : Window I) : Set (I→ℝ) := {x | ∀ i,x i∈Icc (B.left i) (B.right i)}
def Window.center (B : Window I) (i : I) : ℝ := (B.left i+B.right i)/2
def Window.radius (B : Window I) (i : I) : ℝ := (B.right i-B.left i)/2

omit [Fintype I] [DecidableEq I] in
theorem Window.abs_radius {B : Window I} {x : I→ℝ} (hx : x∈B.set) (i : I) :
    |x i-B.center i|≤B.radius i := by
  have h := hx i
  unfold Window.center Window.radius
  exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩

omit [Fintype I] in
theorem Window.update_mem {B : Window I} {x : I→ℝ} (hx : x∈B.set) (i : I)
    {z : ℝ} (hz : z∈Icc (B.left i) (B.right i)) : Function.update x i z∈B.set := by
  intro j
  by_cases h : j=i
  · subst j; simpa only [Function.update_self] using hz
  · simpa only [Function.update_of_ne h] using hx j

omit [Fintype I] [DecidableEq I] in
theorem Window.compact (B : Window I) : IsCompact B.set :=
  isCompact_pi_infinite (fun _=>isCompact_Icc)

def slopeCharge (r : ℝ) (w n : I→ℝ) (i : I) (z : ℝ) := w i*lossSlope r (√((n i)^2+z)) (n i)

def Window.gradLow (B : Window I) (A : I→I→ℝ) (p : I→ℝ) (i : I) : ℝ :=
  grad A p B.center i-2*(∑ j,|A i j| * B.radius j)
def Window.gradHigh (B : Window I) (A : I→I→ℝ) (p : I→ℝ) (i : I) : ℝ :=
  grad A p B.center i+2*(∑ j,|A i j| * B.radius j)

structure CheckedPrune (A : I→I→ℝ) (p w n : I→ℝ) (r : ℝ) (B C : Window I) : Prop where
  left_mem : ∀ i, C.left i∈Icc (B.left i) (B.right i)
  right_mem : ∀ i, C.right i∈Icc (B.left i) (B.right i)
  left_check : ∀ i, C.left i = B.left i ∨ slopeCharge r w n i (C.left i)≤B.gradLow A p i
  right_check : ∀ i, C.right i = B.right i ∨ B.gradHigh A p i≤slopeCharge r w n i (C.right i)

omit [DecidableEq I] in
theorem CheckedPrune.subset {A : I→I→ℝ} {p w n : I→ℝ} {r : ℝ} {B C : Window I}
    (h : CheckedPrune A p w n r B C) : C.set⊆B.set :=
  fun _ hx j => ⟨(h.left_mem j).1.trans (hx j).1,(hx j).2.trans (h.right_mem j).2⟩

theorem CheckedPrune.max_mem {A : I→I→ℝ} {p w n : I→ℝ} {r K : ℝ} {B C : Window I}
    (hA : ∀ i j,A i j=A j i) (hr : 1/2<r) (hr' : r≤1)
    (hW : ∀ i,0<w i) (hN : ∀ i,0<n i) (hL : ∀ i,0≤B.left i)
    (h : CheckedPrune A p w n r B C) {x : I→ℝ}
    (hx : x∈B.set) (hm : IsMaxOn (score A p w n r K) B.set x) :
    x∈C.set := by
  intro i
  have hf : IsMaxOn (fun z=>score A p w n r K (Function.update x i z))
      (Icc (B.left i) (B.right i)) (x i) := by
    intro z hz
    change score A p w n r K (Function.update x i z) ≤
      score A p w n r K (Function.update x i (x i))
    rw [Function.update_eq_self]
    exact hm (B.update_mem hx i hz)
  have he : 0≤x i := (hL i).trans (hx i).1
  have pos : 0<(n i)^2+x i := add_pos_of_pos_of_nonneg (pow_pos (hN i) _) he
  have hd := coordinate_derivative A p w n x r K hA i pos
  have hg : StrictMonoOn (slopeCharge r w n i) (Icc (B.left i) (B.right i)) := by
    intro u hu v hv huv
    unfold slopeCharge
    apply mul_lt_mul_of_pos_left _ (hW i)
    exact yLoss_slope_strictOn hr hr' (hN i) ((hL i).trans hu.1) ((hL i).trans hv.1) huv
  exact prune_endpoints (hx i) hf hd hg (h.left_mem i) (h.right_mem i)
    (grad_on_radius A p B.center x B.radius i (B.abs_radius hx)) (h.left_check i) (h.right_check i)

inductive PruneTrace (A : I→I→ℝ) (p w n : I→ℝ) (r : ℝ) : Window I→Window I→Prop
  | same (B) : PruneTrace A p w n r B B
  | step {B C D} : CheckedPrune A p w n r B C →
      PruneTrace A p w n r C D → PruneTrace A p w n r B D

theorem PruneTrace.retain {A : I→I→ℝ} {p w n : I→ℝ} {r K : ℝ} {B D : Window I}
    (hA : ∀ i j,A i j=A j i) (hr : 1/2<r) (hr' : r≤1)
    (hW : ∀ i,0<w i) (hN : ∀ i,0<n i)
    (trace : PruneTrace A p w n r B D) (hL : ∀ i,0≤B.left i) {x : I→ℝ}
    (hx : x∈B.set) (hm : IsMaxOn (score A p w n r K) B.set x) :
    x∈D.set := by
  induction trace with
  | same _ => exact hx
  | step h hd ih =>
    have hMem := h.max_mem hA hr hr' hW hN hL hx hm
    exact ih (fun i=>(hL i).trans (h.left_mem i).1) hMem (fun _ hy=>hm (h.subset hy))

theorem PruneTrace.objective_upper {A : I→I→ℝ} {p w n : I→ℝ} {r K bound : ℝ} {B D : Window I}
    (hA : ∀ i j,A i j=A j i) (hr : 1/2<r) (hr' : r≤1)
    (hW : ∀ i,0<w i) (hN : ∀ i,0<n i)
    (trace : PruneTrace A p w n r B D) (hL : ∀ i,0≤B.left i)
    (hEnd : ∀ y∈D.set, score A p w n r K y≤bound) {x : I→ℝ} (hx : x∈B.set) :
    score A p w n r K x≤bound := by
  have hC : Continuous (score A p w n r K) := by unfold score form yLoss loss; fun_prop
  obtain ⟨m,hm,hmx⟩ := B.compact.exists_isMaxOn ⟨x,hx⟩ hC.continuousOn
  exact (hmx hx).trans (hEnd m (trace.retain hA hr hr' hW hN hL hm hmx))

#print axioms coordinate_derivative
#print axioms CheckedPrune.max_mem
#print axioms PruneTrace.objective_upper
end Response.SATSign.Middle.NorthFinite
