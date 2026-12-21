module

public import SATDotRayPhysical
public import SATDotRayFlux
public import SATDotRayBalance
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Field
public import SATDotRayTensor
public import SATDotNorthMinusMoments
@[expose] public section

/-! Triple representation of the signed left factor, by finite homogeneous
layers. The endpoint at v=0 needs no division. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom.Flux
open Finset
set_option maxHeartbeats 650000
variable {v : ℝ}

def pair (x y : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range (n+1), x i * y (n-i)

theorem pair_swap (x y : ℕ → ℝ) : pair x y = pair y x := by
  funext n
  unfold pair
  rw [←sum_range_reflect _ (n+1)]
  refine sum_congr rfl ?_
  intro i hi
  have h : i ≤ n := by simpa using hi
  simp only [Nat.add_sub_cancel,Nat.sub_sub_self h,mul_comm]

def Tick (v : ℝ) (x y : ℕ → ℝ) :=
  y 0 = v*x 0 ∧ ∀ n, y (n+1) = v*x (n+1) - v*x n + v*y n

theorem tick (v : ℝ) (i : ℕ) : Tick v (B v i) (B v (i+1)) := by
  refine ⟨(outer_series v v (-v)).edge i, ?_⟩
  intro n
  rw [B,(outer_series v v (-v)).step]
  ring

theorem Tick.eq {x y z : ℕ → ℝ} (h : Tick v x y) (g : Tick v x z) : y=z := by
  funext n
  induction n with
  | zero => exact h.1.trans g.1.symm
  | succ n ih => rw [h.2,g.2,ih]

theorem Tick.left {x y : ℕ → ℝ} (h : Tick v x y) (z : ℕ → ℝ) :
    Tick v (pair x z) (pair y z) := by
  constructor
  · simp [pair,h.1,mul_assoc]
  intro n
  rw [pair,pair,pair,pair,sum_range_succ' _ (n+1),sum_range_succ' (fun i => x i*z (n+1-i)) (n+1)]
  simp only [Nat.sub_zero,Nat.succ_sub_succ_eq_sub,h.1,mul_add,mul_sum]
  have he : (∑ i ∈ range (n+1), y (i+1)*z (n-i)) =
      (∑ i ∈ range (n+1), v*(x (i+1)*z (n-i))) -
      (∑ i ∈ range (n+1), v*(x i*z (n-i))) +
      (∑ i ∈ range (n+1), v*(y i*z (n-i))) := by
    rw [←sum_sub_distrib,←sum_add_distrib]
    exact sum_congr rfl (fun i _ => by rw [h.2];ring)
  rw [he]
  ring

theorem Tick.right {x y : ℕ → ℝ} (h : Tick v x y) (z : ℕ → ℝ) :
    Tick v (pair z x) (pair z y) := by
  rw [pair_swap z x,pair_swap z y]
  exact h.left z

theorem mergeB (v : ℝ) (i j : ℕ) :
    pair (B v i) (B v j) = pair (B v 0) (B v (i+j)) := by
  induction i generalizing j with
  | zero => rw [Nat.zero_add]
  | succ i ih =>
    rw [((tick v i).left (B v j)).eq ((tick v j).right (B v i)), ih,
      Nat.succ_add, Nat.add_succ]

def layer (v : ℝ) (i j k : ℕ) := pair (B v i) (pair (B v j) (B v k))
theorem merge (v : ℝ) (i j k : ℕ) : layer v i j k = layer v 0 0 (i+j+k) := by
  unfold layer
  rw [mergeB,add_assoc]
  generalize j+k = l
  induction i generalizing l with
  | zero => rw [Nat.zero_add]
  | succ i ih =>
    rw [((tick v i).left _).eq (((tick v l).right (B v 0)).right (B v i)), ih,
      Nat.succ_add,Nat.add_succ]

theorem gp (v : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    pair (B v 0) f (n+1) = v * pair (B v 0) f n + f (n+1) := by
  have h (i) : B v 0 i = v^i := ((outer_series v v (-v)).init i).trans (bin_zero _ _)
  rw [pair,pair,sum_range_succ' _ (n+1),mul_sum]
  simp only [h,Nat.sub_zero,Nat.succ_sub_succ_eq_sub,pow_zero,one_mul,pow_succ',mul_assoc]

theorem gp0 (v : ℝ) (f : ℕ → ℝ) : pair (B v 0) f 0 = f 0 := by
  have h : B v 0 0 = 1 := ((outer_series v v (-v)).init 0).trans (by simp [bin_zero])
  simp [pair,h]

theorem shift (v : ℝ) (f : ℕ → ℝ) (n j : ℕ) :
    pair (B v 0) (fun i => ∑ h ∈ range j, f h * bin v (i+n) (h+n)) =
      fun i => ∑ h ∈ range j, f h * bin v (i+(n+1)) (h+(n+1)) := by
  funext i
  induction i with
  | zero =>
    rw [gp0]
    apply sum_congr rfl
    intro h _
    simp only [Nat.zero_add,←Nat.add_assoc,bin_step]
    rw [bin_over (by omega : n<h+n+1)]
    ring
  | succ i ih =>
    rw [gp,ih,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro h _
    rw [Nat.succ_add,Nat.succ_add]
    change v * (f h * bin v (i+n+1) (h+n+1)) + f h * bin v (i+n+1) (h+n) =
      f h * bin v ((i+n+1)+1) ((h+n)+1)
    rw [bin_step v (i+n+1) (h+n)]
    ring

theorem left_rep (v : ℝ) (i j k s : ℕ) :
    coeff (inner v) v v (-v) (s+2) (i+j+k+2) =
    v^2*(1-v)^2 * layer v i j k s := by
  rw [merge,inner_bulk (inner_series _ _ _)]
  generalize i+j+k = m
  let f := fun h => bin v m h * (-v+v*v)^h
  have h : B v m = fun i => ∑ h ∈ range (m+1), f h * bin v (i+0) (h+0) := rfl
  rw [layer,h,shift,shift,mul_sum]
  generalize hm : min s m = L
  let g := fun h => bin v (s+2) (h+2) * (-v+v*v)^(h+2) * bin v m h
  trans ∑ h ∈ range (L+1), g h
  · symm
    apply sum_subset (range_mono (by omega))
    intro a ha hb
    simp only [mem_range] at ha hb
    unfold g
    rw [bin_over (by omega : m<a),mul_zero]
  · trans ∑ h ∈ range (m+1), g h
    · apply sum_subset (range_mono (by omega))
      intro a ha hb
      simp only [mem_range] at ha hb
      unfold g
      rw [bin_over (by omega : s+2<a+2),zero_mul,zero_mul]
    · apply sum_congr rfl
      intro a _
      dsimp only [g,f]
      rw [pow_add]
      ring

#print axioms left_rep
end Response.SATSign.Middle.NorthFinite.Atom.Flux
end

/-! Compress homogeneous layers back to the actual weighted state space. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom.Flux
open Finset
set_option maxHeartbeats 750000

def fibre (s : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :=
  ∑ a ∈ range (s+1), ∑ b ∈ range (s-a+1), f a b (s-a-b)

theorem fibre_sum (m s : ℕ) (hs : s < m) (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ a ∈ range m, ∑ b ∈ range m, ∑ c ∈ range m,
      if a+b+c=s then f a b c else 0) = fibre s f := by
  unfold fibre
  rw [←sum_subset (f := fun a => ∑ b ∈ range m, ∑ c ∈ range m,
    if a+b+c=s then f a b c else 0) (range_mono (show s+1 ≤ m by omega))]
  · refine sum_congr rfl ?_
    intro a ha
    simp only [mem_range] at ha
    rw [←sum_subset (f := fun b => ∑ c ∈ range m, if a+b+c=s then f a b c else 0)
        (range_mono (show s-a+1 ≤ m by omega))]
    · refine sum_congr rfl ?_
      intro b hb
      simp only [mem_range] at hb
      rw [sum_eq_single_of_mem (s-a-b) (mem_range.mpr (by omega))]
      · rw [ite_eq_left (by omega)]
      · intro c _ h
        exact ite_eq_right (by omega)
    · intro b _ hb
      simp only [mem_range] at hb
      exact sum_eq_zero fun c _ => ite_eq_right (by omega)
  · intro a _ ha
    simp only [mem_range] at ha
    exact sum_eq_zero fun b _ => sum_eq_zero fun c _ => ite_eq_right (by omega)

theorem group_three (m : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ a ∈ range m, ∑ b ∈ range m, ∑ c ∈ range m,
      if a+b+c<m then f a b c else 0) = ∑ s ∈ range m, fibre s f := by
  have he (a b c : ℕ) :
      (if a+b+c<m then f a b c else 0) =
      ∑ s ∈ range m, if a+b+c=s then f a b c else 0 := by simp
  simp only [he]
  conv_lhs =>
    enter [2,a,2,b]
    rw [sum_comm]
  conv_lhs =>
    enter [2,a]
    rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun s hs => fibre_sum m s (mem_range.mp hs) f

theorem fibre_const (s : ℕ) (f : ℕ → ℝ) :
    fibre s (fun a b c => f (a+b+c)) = weight s/2 * f s := by
  have he : fibre s (fun a b c => f (a+b+c)) =
        (∑ a ∈ range (s+1), (((s-a:ℕ):ℝ)+1)) * f s := by
    unfold fibre
    rw [sum_mul]
    refine sum_congr rfl ?_
    intro a ha
    simp only [mem_range] at ha
    rw [show (((s-a:ℕ):ℝ)+1)*f s = ∑ _ ∈ range (s-a+1), f s by simp]
    refine sum_congr rfl ?_
    intro b hb
    simp only [mem_range] at hb
    dsimp only
    rw [show a+b+(s-a-b)=s by omega]
  rw [he]
  congr 1
  clear he
  induction s with
  | zero => norm_num [weight]
  | succ s ih =>
    rw [sum_range_succ' _ (s+1)]
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,ih]
    unfold weight
    push_cast
    ring

def level (i : Quad) := i.1+i.2.1+i.2.2.1
def degree (i : Quad) := level i+i.2.2.2
def liftQ (m : ℕ) (x : ℕ → ℕ → ℝ) (i : Quad) : ℝ :=
    if level i < m then x (level i) i.2.2.2 / weight (level i) else 0
def energy (m n : ℕ) (x : ℕ → ℕ → ℝ) :=
    ∑ s ∈ range m, ∑ t ∈ range n, x s t ^ 2 / weight s

theorem box_sum (m n : ℕ) (f : Quad → ℝ) :
    (∑ i ∈ box m n, if level i < m then f i else 0) =
      ∑ s ∈ range m, fibre s (fun a b c => ∑ t ∈ range n, f (a,b,c,t)) := by
  simp only [box,sum_product,level]
  rw [←group_three]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  by_cases h : a+b+c<m <;> simp only [h,↓reduceIte,sum_const_zero]

theorem priced (m n : ℕ) (x : ℕ → ℕ → ℝ) :
    (∑ i ∈ box m n, liftQ m x i ^ 2) = energy m n x /2 := by
  have he (i : Quad) : liftQ m x i ^ 2 =
      if level i < m then (x (level i) i.2.2.2 / weight (level i))^2 else 0 := by
    unfold liftQ
    split <;> simp
  simp only [he]
  rw [box_sum,energy,sum_div]
  simp only [level]
  refine sum_congr rfl ?_
  intro s _
  rw [fibre_const s (fun a => ∑ t ∈ range n, (x a t / weight a)^2),mul_sum,sum_div]
  refine sum_congr rfl ?_
  intro t _
  have hw : 0 < weight s := by unfold weight; positivity
  field_simp

#print axioms priced
end Response.SATSign.Middle.NorthFinite.Atom.Flux
end

/-! The actual two-dimensional signed matrix, without limits or radial
integrals. The left output is constant on each homogeneous layer. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom.Flux
open Finset
set_option maxHeartbeats 950000
variable {v : ℝ}

def full (v : ℝ) := tensor (B v) (tensor (B v) (tensor (B v) (B v)))
def factor (v : ℝ) := v^2*(1-v)^2
def entry (v : ℝ) (s t k l : ℕ) :=
  coeff (inner v) v v (-v) (s+2) (k+2) * B v t l
def row (v : ℝ) (m n : ℕ) (x : ℕ → ℕ → ℝ) (s t : ℕ) :=
  ∑ k ∈ range m, ∑ l ∈ range n, x k l * entry v s t k l
def form (v : ℝ) (m n : ℕ) (x y : ℕ → ℕ → ℝ) :=
  ∑ s ∈ range m, ∑ t ∈ range n, y s t * row v m n x s t / weight s

theorem fibre_full (v : ℝ) (q : Quad) (k l : ℕ) :
    factor v * fibre k (fun i j h => full v (i,j,h,l) q) / weight k =
      entry v (level q) q.2.2.2 k l / weight (level q) := by
  rcases q with ⟨a,b,c,t⟩
  have he : fibre k (fun i j h => full v (i,j,h,l) (a,b,c,t)) =
      layer v a b c k * B v t l := by
    simp only [fibre, layer, pair, sum_mul]
    refine sum_congr rfl ?_
    intro i _
    rw [mul_sum,sum_mul]
    refine sum_congr rfl ?_
    intro j _
    simp only [full,tensor,B]
    rw [outer_reciprocity v v (-v) i a,outer_reciprocity v v (-v) j b,
      outer_reciprocity v v (-v) (k-i-j) c,outer_reciprocity v v (-v) l t]
    ring
  rw [he,factor,←mul_assoc,←left_rep]
  dsimp only [level,entry]
  rw [mul_div_right_comm,inner_reciprocity,mul_div_right_comm]

theorem unfold_op (v : ℝ) (m n : ℕ) (x : ℕ → ℕ → ℝ) (q : Quad) :
    factor v * op (box m n) (full v) (liftQ m x) q =
    row v m n x (level q) q.2.2.2 / weight (level q) := by
  have he (i : Quad) : liftQ m x i * full v i q =
      if level i < m then x (level i) i.2.2.2 / weight (level i) * full v i q else 0 := by
    unfold liftQ
    split <;> simp
  simp only [op,he]
  rw [box_sum,row,mul_sum,sum_div]
  refine sum_congr rfl ?_
  intro k _
  have hu :
      fibre k (fun a b c => ∑ l ∈ range n,
        x (level (a,b,c,l)) l / weight (level (a,b,c,l)) * full v (a,b,c,l) q) =
      ∑ l ∈ range n, x k l / weight k * fibre k (fun a b c => full v (a,b,c,l) q) := by
    simp only [fibre,level,mul_sum]
    rw [sum_comm (s := range n)]
    apply sum_congr rfl
    intro i hi
    simp only [mem_range] at hi
    rw [sum_comm (s := range n)]
    refine sum_congr rfl ?_
    intro j hj
    simp only [mem_range] at hj
    rw [show i+j+(k-i-j) = k by omega]
  dsimp only
  rw [hu,mul_sum,sum_div]
  refine sum_congr rfl ?_
  intro l _
  rw [mul_div_assoc,←fibre_full v q k l]
  ring

def damp (v : ℝ) (m : ℕ) (x : ℕ → ℕ → ℝ) (i : Quad) :=
  r v ^ degree i * liftQ m x i

theorem act (hv : 0 ≤ v) (m n : ℕ) (x : ℕ → ℕ → ℝ) (q : Quad) :
    factor v * op (box m n) (four v) (damp v m x) q =
    row v m n x (level q) q.2.2.2 / weight (level q) := by
  rw [←unfold_op]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [damp,degree,level,pow_add,four,tensor,full,scaled hv]
  ring

theorem read (hv : 0 ≤ v) (m n : ℕ) (x y : ℕ → ℕ → ℝ) :
    factor v * (∑ q ∈ box m n, liftQ m y q * op (box m n) (four v) (damp v m x) q)
      = form v m n x y / 2 := by
  have he (q : Quad) :
      factor v * (liftQ m y q * op (box m n) (four v) (damp v m x) q) =
      if level q < m then y (level q) q.2.2.2 / weight (level q) *
         (row v m n x (level q) q.2.2.2 / weight (level q)) else 0 := by
    rw [mul_left_comm,act hv,liftQ]
    split <;> simp
  rw [mul_sum]
  simp only [he]
  rw [box_sum,form,sum_div]
  simp only [level]
  refine sum_congr rfl ?_
  intro s _
  rw [fibre_const s (fun a => ∑ t ∈ range n, y a t / weight a *
    (row v m n x a t / weight a)),mul_sum,sum_div]
  refine sum_congr rfl ?_
  intro t _
  have hw : 0 < weight s := by unfold weight; positivity
  field_simp

#print axioms read
end Response.SATSign.Middle.NorthFinite.Atom.Flux
end

/-! Replacement of FINE-CUT (8) for arbitrary finite rectangular cuts.
The radius may be zero: we never cancel its powers. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom.Flux
open Finset
set_option maxHeartbeats 820000
variable {v X Y : ℝ} {D : ℕ} {x y : ℕ → ℕ → ℝ} {m n : ℕ}

def Tail (x : ℕ → ℕ → ℝ) (D : ℕ) : Prop := ∀ s t, s+t < D → x s t = 0

theorem damp_bound (hv : 0 ≤ v ∧ v < 1) (hx : Tail x D) (m n : ℕ) :
    (∑ i ∈ box m n, damp v m x i ^ 2) ≤ (r v^D)^2 * (energy m n x / 2) := by
  rw [←priced,mul_sum]
  refine sum_le_sum ?_
  intro i _
  unfold damp
  rw [mul_pow]
  by_cases h : degree i < D
  · have hz : liftQ m x i = 0 := by
      unfold liftQ
      simp [hx (level i) i.2.2.2 h]
    rw [hz]
    simp
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact pow_le_pow_left₀ (pow_nonneg (r_mem hv).1 _)
    (pow_le_pow_of_le_one (r_mem hv).1 (r_mem hv).2.le (not_lt.mp h)) _

theorem energy_nonneg (m n : ℕ) (x : ℕ → ℕ → ℝ) : 0 ≤ energy m n x :=
  sum_nonneg fun s _ => sum_nonneg fun t _ => div_nonneg (sq_nonneg _) (by unfold weight; positivity)

theorem finite_cut (hv : 0 ≤ v ∧ v < 1) (hx : Tail x D)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (ex : energy m n x ≤ X^2) (ey : energy m n y ≤ Y^2) :
    |form v m n x y| ≤ Y * X * r v ^ (D+2) := by
  have he := (four_bound hv m n).bilinear (damp v m x) (liftQ m y)
  rw [priced] at he
  have ht := mul_le_mul_of_nonneg_left he (sq_nonneg (factor v))
  rw [←mul_pow,read hv.1] at ht
  have hd := damp_bound hv hx m n
  have hr := (r_mem hv).1
  have hu : 0 < 1-v^2 := by nlinarith [hv.1,hv.2]
  have hg : 0 ≤ gain v := div_nonneg (by norm_num) hu.le
  have hf : factor v * gain v^2 = r v^2 := normal hv
  have hp : 0 ≤ ∑ i ∈ box m n, damp v m x i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hs : (form v m n x y / 2)^2 ≤ (Y * X * r v^(D+2) / 2)^2 := by
    calc
      _ ≤ _ := ht
      _ ≤ factor v^2 * (Y^2/2 * (gain v^4 * ((r v ^ D)^2 * (X^2/2)))) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        apply mul_le_mul (by linarith only [ey]) _ (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hd.trans (mul_le_mul_of_nonneg_left (by linarith only [ex]) (sq_nonneg _))
      _ = (Y * X * (r v^D * (factor v*gain v^2)) /2)^2 := by ring
      _ = _ := by rw [hf,pow_add]
  rw [←sq_abs (form v m n x y / 2),abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hs
  have hh : |form v m n x y| / 2 ≤ Y * X * r v ^ (D+2) / 2 := (sq_le_sq₀ (by positivity) (by positivity)).mp hs
  linarith only [hh]

#print axioms finite_cut
end Response.SATSign.Middle.NorthFinite.Atom.Flux
end

/-! Two finite signed-tail rebates with the actual finite prior arms.
The test y and the input x may be zero-padded independently. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom.Flux
open Finset
set_option maxHeartbeats 920000

def matrix := branch Arms.w Arms.v Arms.v (fun i => -Arms.v i)
def charge (m n : ℕ) (x y : ℕ → ℕ → ℝ) :=
    ∑ s ∈ range m, ∑ t ∈ range n, y s t *
      (∑ k ∈ range m, ∑ l ∈ range n, matrix s t k l * x k l) / weight s

theorem each (m n : ℕ) (x y : ℕ → ℕ → ℝ) :
    charge m n x y = ∑ i, Arms.w i * form (Arms.v i) m n x y := by
  unfold charge matrix branch form row entry
  simp only [sum_mul,mul_sum,sum_div]
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro s _
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro t _
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro k _
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro i _
  unfold B
  ring

variable {S T Y price : ℝ} {D m n : ℕ} {x y z : ℕ → ℕ → ℝ}

section
attribute [local irreducible] Finset.sum energy Tail charge r Arms.w Arms.v
set_option maxRecDepth 12000

theorem avg (ht : Tail x D) (hx : 0 ≤ S) (hy : 0 ≤ Y) (ex : energy m n x ≤ S^2)
    (ey : energy m n y ≤ Y^2) (hp : ∑ i, Arms.w i * r (Arms.v i) ^ (D+2) < price) :
    |charge m n x y| ≤ Y*S*price := by
  rw [each]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left hp.le (show 0 ≤ Y*S by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_of_nonneg (Arms.w_nonneg i)]
  have h := finite_cut (Arms.v_mem i) ht hx hy ex ey
  exact (mul_le_mul_of_nonneg_left h (Arms.w_nonneg i)).trans_eq (by ring)

theorem on_slits (hs : Tail x 96) (ht : Tail z 26)
    (hS : 0 ≤ S) (hT : 0 ≤ T) (es : energy m n x ≤ S^2)
    (et : energy m n z ≤ T^2) (ey : energy m n y ≤ (S+T)^2) :
    |charge m n (fun a b => x a b + z a b) y| ≤
      (S+T)*(0.008634*S + 0.039045*T) := by
  have he : charge m n (fun a b => x a b + z a b) y = charge m n x y + charge m n z y := by
    simp only [charge,mul_add,sum_add_distrib,add_div]
  rw [he]
  have hY : 0 ≤ S+T := add_nonneg hS hT
  have h98 : (∑ i : Arms.Idx, Arms.w i * r (Arms.v i) ^ (96+2)) < 0.008634 := by
    rw [show 96+2=98 by decide]
    unfold r
    exact Arms.skew98
  have h28 : (∑ i : Arms.Idx, Arms.w i * r (Arms.v i) ^ (26+2)) < 0.039045 := by
    rw [show 26+2=28 by decide]
    unfold r
    exact Arms.skew28
  have hs' : |charge m n x y| ≤ (S+T)*S*0.008634 :=
    avg (D := 96) (price := 0.008634) hs hS hY es ey h98
  have ht' : |charge m n z y| ≤ (S+T)*T*0.039045 :=
    avg (D := 26) (price := 0.039045) ht hT hY et ey h28
  have habs : |charge m n x y + charge m n z y| ≤ |charge m n x y| + |charge m n z y| :=
    abs_add_le _ _
  have halg : (S+T)*S*0.008634 + (S+T)*T*0.039045 =
      (S+T)*(0.008634*S + 0.039045*T) := by ring
  exact habs.trans ((add_le_add hs' ht').trans_eq halg)

end

#print axioms on_slits
end Response.SATSign.Middle.NorthFinite.Atom.Flux
end

