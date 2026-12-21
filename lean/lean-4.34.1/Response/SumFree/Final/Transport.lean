module

public import Response.SumFree.Core
@[expose] public section

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Transport
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

def transfer (s : Finset (ZMod N)) (d C : ℝ) (m : ℕ) (x y : ZMod N) :=
  2*C^2*edgeWeight s d x y + (4*C^2/d*beta d m)*incidence s x y

omit [NeZero m] in
theorem symmetric (hx : x ∈ ordinarySet s) (hy : y ∈ ordinarySet s) :
    transfer s d C m x y = transfer s d C m y x := by
  rw [transfer,transfer,edge_symm hx hy,incidence_comm x hx y hy]

omit [NeZero m] in
theorem single_row (hx : x ∈ ordinarySet s) (f : ZMod N → ℝ) (d : ℝ) :
    (∑ y ∈ ordinarySet s, edgeWeight s d x y * f y) =
      ∑ e ∈ idealHost s ∅ x, if e.2.card = 1 then (1/d)*∑ y ∈ e.2, f y else 0 := by
  have hf : (ordinarySet s).filter (fun y => y ∈ trimmed s x) = trimmed s x := by
    ext y
    exact mem_filter.trans (and_iff_right_of_imp
      (fun hy => (mem_inter.mp (mem_erase.mp hy).2).2))
  simp only [edgeWeight,ite_mul,zero_mul,← sum_filter,hf,graph_fiber hx]
  rw [sum_image]
  · simp
  intro y _ z _ he
  exact singleton_inj.mp (congrArg Prod.snd he)

theorem identity (hx : x ∈ ordinarySet s) (f : ZMod N → ℝ) :
    (∑ e ∈ idealHost s ∅ x, pathWeight d C m e * ∑ y ∈ e.2, f y) =
      ∑ y ∈ ordinarySet s, transfer s d C m x y * f y := by
  simp only [transfer,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  rw [single_row hx,incidence_identity,mul_sum,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  have hh := (ideal_member s x he).2.2.2.2
  rw [pathWeight_eq]
  rcases hh with h|h <;> norm_num [h] <;> ring

def rowCap (d C E D : ℝ) (m : ℕ) := 2*C^2*(E/d) + 4*C^2/d*beta d m*D

omit [NeZero m] in
theorem row_bound (hd : 0 < d) (hx : x ∈ ordinarySet s)
    (he : graphDegree s x ≤ E) (ht : 2*tripleDegree s x ≤ D) :
    (∑ y ∈ ordinarySet s, transfer s d C m x y) ≤ rowCap d C E D m := by
  simp only [transfer,sum_add_distrib,← mul_sum,edge_sum hx,incidence_sum,rowCap]
  have hb := beta_nonneg hd m
  gcongr

end Transport
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Transport
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

abbrev FunctionAt (N : ℕ) := Finset (ZMod N) → Finset (ZMod N) → ℝ

def send (s : Finset (ZMod N)) (d C : ℝ) (m : ℕ) (F : FunctionAt N) (x : ZMod N) :=
  ∑ e ∈ idealHost s ∅ x, pathWeight d C m e * F e.2 (insert e.1 e.2)

def total (s : Finset (ZMod N)) (d C : ℝ) (m : ℕ) (F : FunctionAt N) :=
  ∑ x ∈ ordinarySet s, send s d C m F x

omit [NeZero m] in
theorem send_nonneg (hd : 0 < d) {F : FunctionAt N} (hf : ∀ T P, 0 ≤ F T P) :
    0 ≤ send s d C m F x :=
  sum_nonneg (fun e _ => mul_nonneg (pathWeight_nonneg hd C m e) (hf _ _))

omit [NeZero m] in
theorem passing (hd : 0 < d) {F : FunctionAt N} (hf : ∀ T P, 0 ≤ F T P)
    (C : ℝ) (m : ℕ) {T P : Finset (ZMod N)} (hs : SafeRows s T) :
    (∑ e ∈ rows s T P, pathWeight d C m e * F e.2 (insert e.1 e.2)) ≤
      ∑ x ∈ T, send s d C m F x := by
  have hr : ∀ e ∈ rows s T P, e.1 ∈ T := fun e he => (row_ideal hs e he).1
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) hr]
  apply sum_le_sum
  intro v _
  have hh : (rows s T P).filter (fun e => e.1 = v) ⊆ idealHost s ∅ v := by
    intro e h
    obtain ⟨hm,heq⟩ := mem_filter.mp h
    rw [← heq]
    exact (row_ideal hs _ hm).2
  exact sum_le_sum_of_subset_of_nonneg hh
    (fun e _ _ => mul_nonneg (pathWeight_nonneg hd C m e) (hf _ _))

theorem move (hd : 0 < d) (C : ℝ)
    (hh : ∀ x ∈ ordinarySet s, graphDegree s x ≤ E ∧ 2*tripleDegree s x ≤ D)
    (f : ZMod N → ℝ) (hf : ∀ y, 0 ≤ f y) :
    total s d C m (fun T _ => ∑ y ∈ T, f y) ≤
      rowCap d C E D m * ∑ y ∈ ordinarySet s, f y := by
  unfold total send
  rw [sum_congr rfl (fun x hx => identity (m := m) (C := C) (d := d) hx f),sum_comm,mul_sum]
  apply sum_le_sum
  intro y hy
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (hf y)
  rw [sum_congr rfl (fun x hx => symmetric (m := m) (C := C) (d := d) hx hy)]
  exact row_bound hd hy (hh y hy).1 (hh y hy).2

omit [NeZero m] in
theorem collect (hd : 0 < d) {F H : FunctionAt N} {f : ZMod N → ℝ}
    (h : ∀ T P, F T P ≤ H T P + ∑ y ∈ T, f y) :
    total s d C m F ≤ total s d C m H + total s d C m (fun T _ => ∑ y ∈ T, f y) := by
  unfold total send
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro e _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (h _ _) (pathWeight_nonneg hd C m e)

end Transport
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Transport
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

def bill (s : Finset (ZMod N)) (d C : ℝ) (m k : ℕ) : FunctionAt N :=
  fun T P => pathSum s d C m none k T P + pairSum s d C m k T P

def fault (s : Finset (ZMod N)) (d C : ℝ) (m k : ℕ) : FunctionAt N :=
  fun T P => if safeMask s T P then junction s d C m k T P else 1

omit [NeZero m] in
theorem bill_pos (hd : 0 < d) (T P : Finset (ZMod N)) : 0 ≤ bill s d C m k T P :=
  add_nonneg (pathSum_nonneg s hd _ _ _ _ _ _) (pairSum_nonneg s hd _ _ _ _ _)

omit [NeZero m] in
theorem recurse (hd : 0 < d) (T P : Finset (ZMod N)) :
    bill s d C m (k+1) T P ≤ fault s d C m k T P +
      ∑ y ∈ T, send s d C m (bill s d C m k) y := by
  unfold bill fault
  rw [pathSum,pairSum]
  split
  next hs =>
    have he := (of_decide_eq_true hs : SafeRows s T ∧ (slots s T P).Nodup ∧
      ∀ y ∈ slots s T P, y ∉ T ∧ y ∉ P)
    have hh := passing (s := s) hd (F := bill s d C m k) (bill_pos hd) C m (P := P) he.1
    simp only [bill,mul_add,sum_add_distrib] at hh
    simp only [immediate,zero_add]
    rw [add_left_comm]
    exact add_le_add le_rfl hh
  simpa [immediate,blockedRequest,bill] using!
    (sum_nonneg (s := T) (fun y _ => send_nonneg (x := y) (C := C) (s := s)
      (m := m) hd (F := bill s d C m k) (bill_pos hd)))

omit [NeZero m] in
theorem send_all (F : FunctionAt N) :
    (∑ x ∈ available s, send s d C m F x) = total s d C m F := by
  symm
  apply sum_subset (filter_subset _ _)
  intro x hx hn
  have he : idealHost s ∅ x = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    exact hn (mem_filter.mpr ⟨hx,(mem_filter.mp he).2.1⟩)
  simp [send,he]

def transported (s : Finset (ZMod N)) (d C A : ℝ) (m : ℕ) : ℕ → ℝ
  | 0 => 0
  | k+1 => total s d C m (fault s d C m k) + A*transported s d C A m k

theorem total_bound (hd : 0 < d) {A : ℝ} (ha : rowCap d C E D m ≤ A) (hp : 0 ≤ A)
    (hh : ∀ x ∈ ordinarySet s, graphDegree s x ≤ E ∧ 2*tripleDegree s x ≤ D) (k : ℕ) :
    total s d C m (bill s d C m k) ≤ transported s d C A m k := by
  induction k with
  | zero => simp [total,send,bill,pathSum,pairSum,transported]
  | succ k ih =>
    rw [transported]
    apply (collect hd (recurse (s := s) (C := C) (m := m) (k := k) hd)).trans
    apply add_le_add le_rfl
    have hf : ∀ y, 0 ≤ send s d C m (bill s d C m k) y := fun _ => send_nonneg hd (bill_pos hd)
    apply (move hd C hh _ hf).trans
    exact mul_le_mul ha ih (sum_nonneg (fun i _ => hf i)) hp

end Transport
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Transport
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

omit [NeZero m] in
theorem path_step (hd : 0 < d) (t : Option (ZMod N)) (k : ℕ) (T P : Finset (ZMod N)) :
    pathSum s d C m t k T P ≤ pathSum s d C m t (k+1) T P := by
  induction k generalizing T P with
  | zero =>
    rw [pathSum]
    exact pathSum_nonneg _ hd _ _ _ _ _ _
  | succ k ih =>
    conv_lhs => rw [pathSum]
    conv_rhs => rw [pathSum]
    split
    · exact add_le_add le_rfl (sum_le_sum fun e _ =>
        mul_le_mul_of_nonneg_left (ih _ _) (pathWeight_nonneg hd _ _ e))
    exact le_rfl

omit [NeZero m] in
theorem arm_positive (hd : 0 < d) (e : Event (ZMod N)) (y : ZMod N) :
    0 ≤ arm s d C m k e y :=
  mul_nonneg (by positivity) (pathSum_nonneg _ hd _ _ _ _ _ _)

omit [NeZero m] in
theorem arm_step (hd : 0 < d) (e : Event (ZMod N)) (y : ZMod N) :
    arm s d C m k e y ≤ arm s d C m (k+1) e y :=
  mul_le_mul_of_nonneg_left (path_step hd _ _ _ _) (by positivity)

omit [NeZero m] in
theorem fault_pos (hd : 0 < d) (T P : Finset (ZMod N)) : 0 ≤ fault s d C m k T P := by
  unfold fault
  split
  · exact add_nonneg (sum_nonneg fun _ _ => fork_nonneg _ _ (arm_positive hd) _)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => arm_positive hd _ _)
  norm_num

omit [NeZero m] in
theorem fault_step (hd : 0 < d) (T P : Finset (ZMod N)) :
    fault s d C m k T P ≤ fault s d C m (k+1) T P := by
  unfold fault
  split
  · apply add_le_add
    · apply sum_le_sum
      intro e _
      exact sum_le_sum fun y _ => mul_le_mul (arm_step hd e y)
        (sum_le_sum fun a _ => arm_step hd a y)
        (sum_nonneg fun a _ => arm_positive hd a y) (arm_positive hd _ _)
    exact sum_le_sum fun y _ => sum_le_sum fun a _ => arm_step hd a y
  exact le_rfl

omit [NeZero m] in
theorem total_pos (hd : 0 < d) :
    0 ≤ total s d C m (fault s d C m k) :=
  sum_nonneg (fun _ _ => send_nonneg hd (fault_pos hd))

omit [NeZero m] in
theorem total_step (hd : 0 < d) :
    total s d C m (fault s d C m k) ≤ total s d C m (fault s d C m (k+1)) :=
  sum_le_sum (fun _ _ => sum_le_sum (fun _ _ =>
    mul_le_mul_of_nonneg_left (fault_step hd _ _) (pathWeight_nonneg hd _ _ _)))

omit [NeZero m] in
theorem geometric (hd : 0 < d) {A : ℝ} (ha : 0 ≤ A) (k : ℕ) :
    transported s d C A m k ≤ (1+A)^k * total s d C m (fault s d C m k) := by
  induction k with
  | zero => simpa [transported] using (total_pos (s := s) (k := 0) (C := C) (m := m) hd)
  | succ k ih =>
    rw [transported]
    have hh := total_pos (s := s) (C := C) (m := m) (k := k) hd
    have hp := one_le_pow₀ (show 1 ≤ 1+A from le_add_of_nonneg_right ha) (n := k)
    apply le_trans _ (mul_le_mul_of_nonneg_left (total_step hd) (by positivity))
    apply (add_le_add (le_mul_of_one_le_left hh hp) (mul_le_mul_of_nonneg_left ih ha)).trans
    exact le_of_eq (by ring)

end Transport
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Transport
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

def localCost (s : Finset (ZMod N)) (d C : ℝ) (m k : ℕ) :=
  ((∑ x ∈ available s, fault s d C m k {x} ∅) + total s d C m (fault s d C m k)) +
    ∑ x ∈ available s, pathSum s d C m (some x) k {x} ∅

omit [NeZero m] in
theorem local_nonneg (hd : 0 < d) : 0 ≤ localCost s d C m k :=
  add_nonneg (add_nonneg (sum_nonneg (fun _ _ => fault_pos hd _ _)) (total_pos hd))
    (sum_nonneg (fun _ _ => pathSum_nonneg s hd _ _ _ _ _ _))

theorem roots (hd : 0 < d) {A : ℝ} (ha : rowCap d C E D m ≤ A) (hp : 0 ≤ A)
    (hh : ∀ x ∈ ordinarySet s, graphDegree s x ≤ E ∧ 2*tripleDegree s x ≤ D) (k : ℕ) :
    (∑ x ∈ available s, bill s d C m k {x} ∅) ≤
      (1+A)^k*((∑ x ∈ available s, fault s d C m k {x} ∅) + total s d C m (fault s d C m k)) := by
  cases k with
  | zero =>
    have h := add_nonneg
      (sum_nonneg (s := available s) (fun x _ => fault_pos (s := s) (m := m)
        (k := 0) (C := C) hd {x} ∅)) (total_pos (s := s) (C := C) (m := m) (k := 0) hd)
    simpa [bill,pathSum,pairSum] using h
  | succ k =>
    apply (sum_le_sum (s := available s) (fun x _ => recurse (s := s) (m := m)
      (C := C) (k := k) hd {x} ∅)).trans
    simp only [sum_singleton,sum_add_distrib,send_all]
    rw [mul_add]
    have h1 := le_add_of_nonneg_right hp (a := (1:ℝ))
    apply add_le_add
    · apply (sum_le_sum (s := available s) (fun x _ => fault_step (s := s) (C := C) (m := m) (k := k) hd {x} ∅)).trans
      exact le_mul_of_one_le_left (sum_nonneg fun _ _ => fault_pos hd _ _) (one_le_pow₀ h1)
    apply (total_bound hd ha hp hh k).trans
    apply (geometric hd hp k).trans
    exact mul_le_mul (pow_le_pow_right₀ h1 (Nat.le_succ k)) (total_step hd)
      (total_pos hd) (by positivity)

theorem reduce (hd : 0 < d) {A : ℝ} (ha : rowCap d C E D m ≤ A) (hp : 0 ≤ A)
    (hh : ∀ x ∈ ordinarySet s, graphDegree s x ≤ E ∧ 2*tripleDegree s x ≤ D) (k : ℕ) :
    (∑ x ∈ available s, graphCharge d C m k s x) ≤
      ((1+d)^3*(1+A)^k)*localCost s d C m k := by
  unfold graphCharge localCost
  change (∑ x ∈ available s, (1+d)^3*(bill s d C m k {x} ∅ +
    pathSum s d C m (some x) k {x} ∅)) ≤ _
  rw [← mul_sum,sum_add_distrib,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_add]
  exact add_le_add (roots hd ha hp hh k)
    (le_mul_of_one_le_left (sum_nonneg fun x _ => pathSum_nonneg s hd _ _ _ _ _ _)
      (one_le_pow₀ (le_add_of_nonneg_right hp)))

end Transport
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Transport
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

def multiplier (d A q : ℝ) (k : ℕ) := ((1+d)^3*(1+A)^k)/q

theorem guarded (hd : 0 < d) {A q : ℝ} (hq : 0 < q)
    (ha : rowCap d C E D m ≤ A) (hp : 0 ≤ A)
    (hh : ∀ s, G j s → q ≤ (available s).card ∧
      ∀ x ∈ ordinarySet s, graphDegree s x ≤ E ∧ 2*tripleDegree s x ≤ D) (k : ℕ) :
    restricted G (badRate (graphCharge d C m k)) j 0 ∅ ≤
      multiplier d A q k * restricted G (fun s => localCost s d C m k) j 0 ∅ := by
  rw [← restricted_scale]
  apply restricted_last
  intro t ht
  rw [zero_add] at ht
  obtain ⟨hs,he⟩ := hh t ht
  unfold badRate multiplier
  rw [div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right (reduce hd ha hp he k) (by positivity)).trans
    (div_le_div_of_nonneg_left (mul_nonneg (by positivity) (local_nonneg hd)) hq hs)

open Auxiliary Witness
variable {B h w M : ℕ} {R ρ Z δ L : ℝ}

theorem endpoint {U : Config} {p z price : ℝ}
    (S : FinalScale N j w m k U p d b δ C price z)
    (hl : multiplier d (S.power+1) (minimum N j U.a) k *
      restricted (U.guarded N) (fun s => localCost s d C m k) j 0 ∅ ≤ 1/(16*d)) :
    restricted (U.guarded N) (badRate (graphCharge d C m k)) j 0 ∅ ≤ 1/(16*d) := by
  have hd := S.F.box.positive
  apply le_trans _ hl
  have hd' := S.F.cap
  have hβ := beta_nonneg hd m
  have he : 0 ≤ S.F.E := by
    have hm := S.F.box.left
    have hu := S.F.box.lower
    have hb := S.F.boundE
    have hc := S.F.graph
    have hl := S.F.box.right
    have hn := S.nonneg
    have h1 : lowD N j U.a ≤ highD N j U.a := by
      unfold lowD highD
      have hmin : minimum N j U.a ≤ maximum N j U.a := exp_le_exp.mpr (by linarith)
      have hp : 0 ≤ U.a*(maximum N j U.a/√(N:ℝ)) := by unfold maximum;positivity
      linarith [show 3*j*minimum N j U.a/(N:ℝ) ≤ 3*j*maximum N j U.a/N by gcongr]
    have h2 : 0 ≤ gapD N j U.a d := by
      unfold gapD
      exact le_max_iff.mpr (by rcases le_total (lowD N j U.a) d with h|h
                               · left;linarith
                               · right;linarith)
    have h3 : 0 ≤ Witness.correction U.B U.h U.R := by unfold Witness.correction overlap;positivity
    linarith
  apply guarded hd (exp_pos _) (E := S.F.E) (D := S.F.D) _ (by positivity)
  · intro t ht
    have ho := open_set le_rfl S.F.box.alive ht.2.1
    exact ⟨ht.2.1.minimum_le ho le_rfl,fun x hx =>
      let h := (S.F.host ht.1 ht.2.1).degrees x hx
      ⟨h.1,h.2.1⟩⟩
  have hu : 8*C^2*(S.F.E+S.F.D*beta d m) ≤ ((S.power:ℝ)+1)*d := by simpa only [← S.cost] using S.width
  unfold rowCap
  rw [show 2*C^2*(S.F.E/d)+4*C^2/d*beta d m*S.F.D =
    (2*C^2*S.F.E+4*C^2*(S.F.D*beta d m))/d by ring]
  rw [div_le_iff₀ hd]
  nlinarith [show 0 ≤ C^2*S.F.E by positivity,show 0 ≤ C^2*(S.F.D*beta d m) by positivity]

end Transport
end
end Response.SumFree

namespace Response.SumFree
open Finset Protected Filter Paths Auxiliary.Witness
noncomputable section

theorem bennett_of_local_charges
    (r p d : ℕ → ℝ) (U : ℕ → Config)
    (depth M : ℕ → ℕ) (C b δ : ℕ → ℝ) (w : ℕ → ℕ)
    (z : ℕ → ℝ) (hz : Tendsto z atTop (nhds 0))
    (price : ℕ → ℝ) (hprice : Tendsto price atTop (nhds 0))
    (hr : ∀ᶠ k in atTop, 0 ≤ r k)
    (hsmall : Tendsto (fun k => r k / Real.log (parameter k)) atTop (nhds 0))
    (hscale : ∀ᶠ k in atTop, 0 < p k ∧ d k = 3*(cutoff r k : ℝ)*p k ∧
      Real.log (1+d k) ≤ 2*r k)
    (hsize : ∀ᶠ k in atTop, 4 * (Fintype.card (Residues k) : ℝ)^2 ≤ M k)
    (hchain : ∀ᶠ k in atTop, Auxiliary.Chain (2*(k+1))
      ((U k).guarded (2*(k+1))) (cutoff r k) (price k))
    (hfinal : ∀ᶠ k in atTop, ∃ S : FinalScale (2*(k+1)) (cutoff r k)
      (w k) (M k) (depth k) (U k) (p k) (d k) (b k) (δ k) (C k) (price k) (z k),
      Transport.multiplier (d k) (S.power+1)
        (Auxiliary.minimum (2*(k+1)) (cutoff r k) (U k).a) (depth k) *
      restricted ((U k).guarded (2*(k+1)))
        (fun s => Transport.localCost s (d k) (C k) (M k) (depth k))
        (cutoff r k) 0 ∅ ≤ 1/(16*d k)) :
    Bennett := by
  refine bennett_of_scales r p d U depth M C b δ w z hz price hprice hr hsmall hscale hsize hchain ?_ ?_
  · filter_upwards [hfinal] with k hk
    obtain ⟨S,_⟩ := hk
    exact ⟨S⟩
  filter_upwards [hfinal,hsize] with k hk hm
  obtain ⟨S,hs⟩ := hk
  have ha : 0 < (M k:ℝ) := lt_of_lt_of_le (by positivity) hm
  have : NeZero (M k) := ⟨(Nat.cast_pos.mp ha).ne'⟩
  exact Transport.endpoint S hs

end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

def through (s : Finset (ZMod N)) (x y : ZMod N) :=
  univ.filter fun F : Finset (ZMod N) =>
    x ≠ y ∧ (((x+y ∈ s ∨ x-y ∈ s ∨ y-x ∈ s) ∧ F = {x,y}) ∨
      ∃ z ∈ thirdLabels s x y, F = {x,y,z})

theorem through_comm (s : Finset (ZMod N)) (x y : ZMod N) : through s x y = through s y x := by
  ext F
  simp only [through,mem_filter,mem_univ,true_and,third_comm s y x,add_comm y x,
    insert_comm y x,ne_comm (a := y) (b := x)]
  rw [show ({y,x}:Finset _) = {x,y} by ext; simp [or_comm]]
  tauto

theorem via (he : e ∈ idealHost s ∅ x) (hy : y ∈ e.2) :
    insert x e.2 ∈ through s x y := by
  obtain ⟨hv,hn,_,ho,_⟩ := ideal_member s x he
  obtain ⟨hr,_,_,hg⟩ := mem_filter.mp he
  have hc := (mem_filter.mp (mem_filter.mp hr).1).2.2
  rw [hv] at hc
  refine mem_filter.mpr ⟨mem_univ _,fun h => hn (h.symm ▸ hy),?_⟩
  rcases hc with ⟨v,_,_,_,h⟩|⟨v,_,w,_,hv,hw,hn,ht,h⟩
  · have he' : y=v := by simpa [h] using hy
    subst v
    exact Or.inl ⟨hg _ h,by rw [h]⟩
  right
  rw [h] at hy ⊢
  rcases mem_insert.mp hy with rfl|hy
  · exact ⟨w,mem_filter.mpr ⟨ho (by rw [h];simp),hv,hw,hn,ht⟩,rfl⟩
  obtain rfl := mem_singleton.mp hy
  refine ⟨v,mem_filter.mpr ⟨ho (by rw [h];simp),hw,hv,Ne.symm hn,?_⟩,?_⟩
  · unfold Triple at *
    rw [add_comm y v]
    tauto
  rw [show ({v,y}:Finset _) = {y,v} by ext; simp [or_comm]]

theorem from_via (hx : x ∈ ordinarySet s) (hy : y ∈ ordinarySet s)
    (hf : F ∈ through s x y) :
    ∃ e ∈ idealHost s ∅ x, y ∈ e.2 ∧ insert x e.2 = F := by
  obtain ⟨_,hne,h⟩ := mem_filter.mp hf
  obtain ⟨_,ho⟩ := mem_filter.mp hx
  obtain ⟨hy',hyo⟩ := mem_filter.mp hy
  rcases h with ⟨hg,rfl⟩|⟨z,hz,rfl⟩
  · have hc : Conflict s x y := by unfold Conflict;tauto
    refine ⟨(x,{y}),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_univ _,mem_singleton_self _,Or.inl ⟨y,hy',hne,hc,rfl⟩⟩,(insert_nonempty _ _).ne_empty⟩,
      ho,?_,?_⟩,mem_singleton_self _,rfl⟩
    · simpa using hyo
    simpa using hg
  obtain ⟨hz',_,hxz,hyz,ht⟩ := mem_filter.mp hz
  obtain ⟨ha,hzo⟩ := mem_filter.mp hz'
  refine ⟨(x,{y,z}),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_univ _,mem_singleton_self _,Or.inr ⟨y,hy',z,ha,hne,hxz,hyz,ht,rfl⟩⟩,(insert_nonempty _ _).ne_empty⟩,
    ho,?_,?_⟩,mem_insert_self _ _,rfl⟩
  · simp [hyo,hzo]
  intro v he
  have hh := congrArg Finset.card (show ({y,z}:Finset _)= {v} from he)
  simp [hyz] at hh

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

theorem through_image (hx : x ∈ ordinarySet s) (hy : y ∈ ordinarySet s) :
    through s x y = ((idealHost s ∅ x).filter (fun e => y ∈ e.2)).image (fun e => insert x e.2) := by
  ext F
  constructor
  · intro hf
    obtain ⟨e,he,hv,rfl⟩ := from_via hx hy hf
    exact mem_image.mpr ⟨e,mem_filter.mpr ⟨he,hv⟩,rfl⟩
  intro hf
  obtain ⟨e,he,rfl⟩ := mem_image.mp hf
  exact via (mem_filter.mp he).1 (mem_filter.mp he).2

theorem through_sum (hx : x ∈ ordinarySet s) (f : Finset (ZMod N) → ZMod N → ℝ) :
    (∑ y ∈ ordinarySet s, ∑ F ∈ through s x y, f F y) =
      ∑ e ∈ idealHost s ∅ x, ∑ y ∈ e.2, f (insert x e.2) y := by
  have he : ∀ y ∈ ordinarySet s, (∑ F ∈ through s x y, f F y) =
      ∑ e ∈ idealHost s ∅ x, if y ∈ e.2 then f (insert x e.2) y else 0 := by
    intro y hy
    rw [through_image hx hy,← sum_filter]
    apply sum_image
    intro e he g hg hh
    have ha := (mem_filter.mp he).1
    have hb := (mem_filter.mp hg).1
    apply ideal_injective s x e g ha hb
    rw [(ideal_member _ _ ha).1,(ideal_member _ _ hb).1]
    exact hh
  rw [sum_congr rfl he,sum_comm]
  apply sum_congr rfl
  intro e he
  have hs := (ideal_member s x he).2.2.2.1
  have ht : (ordinarySet s).filter (fun y => y ∈ e.2) = e.2 :=
    by ext y;exact mem_filter.trans (and_iff_right_of_imp fun h => hs h)
  rw [← sum_filter,ht]

def mass (d C : ℝ) (m : ℕ) (F : Finset (ZMod N)) :=
  2*C^2*((F.card-1:ℕ):ℝ)/d * beta d m^(F.card-2)

omit [NeZero m] [NeZero N] in
theorem mass_pos (hd : 0 < d) (F : Finset (ZMod N)) : 0 ≤ mass d C m F := by
  have hb := beta_nonneg hd m
  unfold mass
  positivity

theorem mass_eq (he : e ∈ idealHost s ∅ x) :
    mass d C m (insert x e.2) = pathWeight d C m e := by
  have hh := ideal_member s x he
  unfold mass
  rw [pathWeight_eq,card_insert_of_notMem hh.2.1,Nat.add_sub_cancel]
  rfl

theorem through_weight (hx : x ∈ ordinarySet s) (f : Finset (ZMod N) → ZMod N → ℝ) :
    (∑ y ∈ ordinarySet s, ∑ F ∈ through s x y, mass d C m F * f F y) =
      ∑ e ∈ idealHost s ∅ x, pathWeight d C m e * ∑ y ∈ e.2, f (insert x e.2) y := by
  rw [through_sum hx (fun F y => mass d C m F * f F y)]
  apply sum_congr rfl
  intro e he
  simp only [mass_eq he,mul_sum]

theorem through_pos (hf : F ∈ through s x y) : F ≠ ∅ := by
  obtain ⟨_,_,⟨_,rfl⟩|⟨_,_,rfl⟩⟩ := mem_filter.mp hf <;> exact (insert_nonempty _ _).ne_empty

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

def foldArc (s : Finset (ZMod N)) (f : ZMod N → Finset (ZMod N) → ZMod N → ℝ) :=
  ∑ x ∈ ordinarySet s, ∑ y ∈ ordinarySet s, ∑ F ∈ through s x y, f x F y

theorem reverse (s : Finset (ZMod N)) (f : ZMod N → Finset (ZMod N) → ZMod N → ℝ) :
    foldArc s (fun y F x => f x F y) = foldArc s f := by
  unfold foldArc
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [through_comm]

theorem pull {ι : Type} (s : Finset (ZMod N)) (A : Finset ι)
    (f : ι → ZMod N → Finset (ZMod N) → ZMod N → ℝ) :
    foldArc s (fun x F y => ∑ i ∈ A, f i x F y) = ∑ i ∈ A, foldArc s (f i) := by
  unfold foldArc
  rw [sum_comm (s := A)]
  apply sum_congr rfl
  intro x _
  rw [sum_comm (s := A)]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]

theorem exchange (s : Finset (ZMod N))
    (f : ZMod N → Finset (ZMod N) → ZMod N → ZMod N → Finset (ZMod N) → ZMod N → ℝ) :
    foldArc s (fun x F y => foldArc s (fun u G v => f u G v x F y)) =
      foldArc s (fun u G v => foldArc s (f u G v)) := by
  change foldArc s (fun x F y => ∑ u ∈ ordinarySet s,
    ∑ v ∈ ordinarySet s, ∑ G ∈ through s u v, f u G v x F y) = _
  rw [pull s _ (fun u x F y => ∑ v ∈ ordinarySet s, ∑ G ∈ through s u v, f u G v x F y)]
  apply sum_congr rfl
  intro u _
  rw [pull s _ (fun v x F y => ∑ G ∈ through s u v, f u G v x F y)]
  apply sum_congr rfl
  intro v _
  rw [pull s _ (fun G x F y => f u G v x F y)]

theorem fold_mul (s : Finset (ZMod N)) (f : ZMod N → Finset (ZMod N) → ZMod N → ℝ) (a b : ℝ) :
    a * foldArc s f * b = foldArc s (fun x F y => a * f x F y * b) := by
  simp only [foldArc,mul_sum,sum_mul]

def kernel (s : Finset (ZMod N)) (d C : ℝ) (m : ℕ) :
    ℕ → ZMod N → Finset (ZMod N) → ZMod N → Finset (ZMod N) → ℝ
  | 0, x, P, y, Q => if x = y ∧ P ≠ Q then 1 else 0
  | k+1, x, P, y, Q => foldArc s (fun u F v =>
      (if x = u ∧ P ≠ F then 1 else 0)*mass d C m F*kernel s d C m k v F y Q)

omit [NeZero m] in
theorem join (s : Finset (ZMod N)) (d C : ℝ) (m i j : ℕ)
    (x : ZMod N) (P : Finset (ZMod N)) (y : ZMod N) (Q : Finset (ZMod N)) :
    kernel s d C m (i+1+j) x P y Q =
      foldArc s (fun u F v => kernel s d C m i x P u F * mass d C m F * kernel s d C m j v F y Q) := by
  induction i generalizing x P with
  | zero => rw [show 0+1+j = j+1 by omega];simp only [kernel]
  | succ i ih =>
    rw [show i+1+1+j = (i+1+j)+1 by omega]
    conv_lhs => rw [kernel]
    conv_rhs =>
      arg 2
      ext u F v
      rw [kernel]
      simp only [foldArc,sum_mul]
    have hf := exchange s (fun u F v r B t =>
      (if x = r ∧ P ≠ B then 1 else 0)*mass d C m B*
        (kernel s d C m i t B u F * mass d C m F * kernel s d C m j v F y Q))
    simp only [foldArc,mul_assoc] at hf
    simp only [ih,foldArc,mul_sum,mul_assoc]
    exact hf

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

omit [NeZero m] in
theorem flip (s : Finset (ZMod N)) (d C : ℝ) (m k : ℕ)
    (x : ZMod N) (P : Finset (ZMod N)) (y : ZMod N) (Q : Finset (ZMod N)) :
    kernel s d C m k x P y Q = kernel s d C m k y Q x P := by
  induction k generalizing x y P Q with
  | zero => simp only [kernel,eq_comm (a := x) (b := y),ne_comm (a := P) (b := Q)]
  | succ k ih =>
    have hr := join s d C m k 0 y Q x P
    rw [Nat.add_zero] at hr
    rw [hr,← reverse]
    conv_lhs => rw [kernel]
    unfold foldArc
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro F _
    dsimp only
    rw [ih]
    simp only [kernel,eq_comm (a := v) (b := x),ne_comm (a := F) (b := P)]
    ring

omit [NeZero m] in
theorem positive (hd : 0 < d) (k : ℕ) (x : ZMod N) (P : Finset (ZMod N))
    (y : ZMod N) (Q : Finset (ZMod N)) : 0 ≤ kernel s d C m k x P y Q := by
  induction k generalizing x P with
  | zero => rw [kernel];split <;> norm_num
  | succ k ih =>
    rw [kernel]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun F _ =>
      mul_nonneg (mul_nonneg (by split <;> norm_num) (mass_pos hd F)) (ih _ _)

omit [NeZero m] in
theorem advance (hx : x ∈ ordinarySet s) :
    kernel s d C m (k+1) x P y Q =
      ∑ u ∈ ordinarySet s, ∑ F ∈ through s x u,
        if P ≠ F then mass d C m F * kernel s d C m k u F y Q else 0 := by
  rw [kernel,foldArc,sum_eq_single_of_mem x hx]
  · simp [ite_mul]
  intro u _ hn
  simp [Ne.symm hn]

theorem advance_row (hx : x ∈ ordinarySet s) :
    kernel s d C m (k+1) x P y Q =
      ∑ e ∈ idealHost s ∅ x, if P ≠ insert e.1 e.2 then
        pathWeight d C m e * ∑ u ∈ e.2, kernel s d C m k u (insert e.1 e.2) y Q else 0 := by
  rw [advance hx,through_sum hx (fun F u => if P ≠ F then
      mass d C m F * kernel s d C m k u F y Q else 0)]
  apply sum_congr rfl
  intro e he
  rw [(ideal_member s x he).1]
  by_cases h : P ≠ insert x e.2
  · simp [h,mass_eq he,mul_sum]
  simp [not_not.mp h]

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

def bundle (s : Finset (ZMod N)) (d C : ℝ) (m k : ℕ) (x : ZMod N) (P : Finset (ZMod N))
    (y : ZMod N) (Q : Finset (ZMod N)) :=
  ∑ i ∈ range k, kernel s d C m (i+1) x P y Q

omit [NeZero m] in
theorem bundle_pos (hd : 0 < d) :
    0 ≤ bundle s d C m k x P y Q := sum_nonneg fun _ _ => positive hd _ _ _ _ _

omit [NeZero m] in
theorem bundle_flip (s : Finset (ZMod N)) (d C : ℝ) (m k : ℕ)
    (x : ZMod N) (P : Finset (ZMod N)) (y : ZMod N) (Q : Finset (ZMod N)) :
    bundle s d C m k x P y Q = bundle s d C m k y Q x P :=
  sum_congr rfl fun _ _ => flip _ _ _ _ _ _ _ _ _

def continuation (s : Finset (ZMod N)) (d C : ℝ) (m k : ℕ) (y : ZMod N) (e : Event (ZMod N)) :=
  ∑ u ∈ e.2, bundle s d C m k u (insert e.1 e.2) y ∅

def branch (s : Finset (ZMod N)) (d C : ℝ) (m k : ℕ) (y : ZMod N) (e : Event (ZMod N)) :=
  pathWeight d C m e * (mark (y ∈ e.2) + continuation s d C m k y e)

theorem bundle_row (hx : x ∈ ordinarySet s) :
    bundle s d C m (k+1) x P y ∅ =
      ∑ e ∈ idealHost s ∅ x, if P ≠ insert e.1 e.2 then branch s d C m k y e else 0 := by
  unfold bundle
  rw [sum_congr rfl (fun i _ => advance_row (m := m) (d := d) (C := C) (k := i)
    (P := P) (y := y) (Q := ∅) hx),sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases hh : P = insert e.1 e.2
  · simp [hh]
  simp only [ne_eq,hh,not_false_eq_true,ite_true,← mul_sum,branch]
  congr 1
  rw [sum_range_succ']
  have ht : (∑ u ∈ e.2, kernel s d C m 0 u (insert e.1 e.2) y ∅) = mark (y ∈ e.2) := by
    simp [kernel,mark]
  rw [ht,add_comm,sum_comm]
  rfl

omit [NeZero m] in
theorem branch_nonneg (hd : 0 < d) :
    0 ≤ branch s d C m k y e :=
  mul_nonneg (pathWeight_nonneg hd _ _ _)
    (add_nonneg (by unfold mark;split <;> norm_num) (sum_nonneg fun _ _ => bundle_pos hd))

theorem raw_bound (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C)
    (he : e ∈ idealHost s ∅ x) : 1 ≤ d^2*pathWeight d C m e := by
  have hp : 0 < d := by linarith
  have hc' : 1 ≤ C^2 := one_le_pow₀ hc
  rw [pathWeight_eq]
  rcases (ideal_member s x he).2.2.2.2 with hh|hh
  · norm_num [hh]
    field_simp
    nlinarith
  have hb : 1/d ≤ beta d m := div_le_div_of_nonneg_right
    (hl.trans (le_add_of_nonneg_left (by positivity))) hp.le
  norm_num [hh]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity))
  field_simp
  linarith

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

variable {T : Finset (ZMod N)}

theorem slot_immediate (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C)
    (hs : SafeRows s T) (hn : (slots s T P).Nodup) (y : ZMod N) :
    immediate (some y) (slots s T P) ≤ d^2 *
      ∑ e ∈ rows s T P, pathWeight d C m e * mark (y ∈ e.2) := by
  have hp : 0 < d := by linarith
  have hh : ∀ e ∈ rows s T P, 0 ≤ pathWeight d C m e * mark (y ∈ e.2) :=
    fun e _ => mul_nonneg (pathWeight_nonneg hp _ _ _) (by unfold mark;split <;> norm_num)
  by_cases hy : y ∈ slots s T P
  · obtain ⟨e,he,hf⟩ := List.mem_flatMap.mp hy
    have he' : e ∈ rows s T P := mem_toList.mp he
    have hf' : y ∈ e.2 := mem_toList.mp hf
    apply le_trans _ (mul_le_mul_of_nonneg_left (single_le_sum hh he') (sq_nonneg d))
    rw [show mark (y ∈ e.2) = 1 by simp [mark,hf'],mul_one]
    apply le_trans _ (raw_bound hd hl hc (row_ideal hs e he').2)
    change ((slots s T P).count y:ℝ) ≤ 1
    exact_mod_cast List.nodup_iff_count_le_one.mp hn y
  simp only [immediate,List.count_eq_zero_of_not_mem hy,Nat.cast_zero]
  exact mul_nonneg (sq_nonneg d) (sum_nonneg hh)

theorem branches (hd : 0 < d) (hs : SafeRows s T) (ht : T ⊆ ordinarySet s) :
    (∑ e ∈ rows s T P, branch s d C m k y e) ≤
      ∑ x ∈ T, bundle s d C m (k+1) x P y ∅ := by
  have hr : ∀ e ∈ rows s T P, e.1 ∈ T := fun e he => (row_ideal hs e he).1
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) hr]
  apply sum_le_sum
  intro v hv
  rw [bundle_row (ht hv),← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg _ (fun e _ _ => branch_nonneg hd)
  intro e he
  obtain ⟨ha,hb⟩ := mem_filter.mp he
  rw [← hb]
  exact mem_filter.mpr ⟨(row_ideal hs e ha).2,Ne.symm (mem_filter.mp ha).2⟩

theorem path_bound (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C)
    (k : ℕ) (ht : T ⊆ ordinarySet s) :
    pathSum s d C m (some y) k T P ≤ d^2 * ∑ x ∈ T, bundle s d C m k x P y ∅ := by
  have hp : 0 < d := by linarith
  induction k generalizing T P with
  | zero => simp [pathSum,bundle]
  | succ k ih =>
    rw [pathSum]
    split
    next hh =>
      obtain ⟨hs,hn,_⟩ := (of_decide_eq_true hh :
        SafeRows s T ∧ (slots s T P).Nodup ∧ ∀ y ∈ slots s T P, y ∉ T ∧ y ∉ P)
      apply le_trans _ (mul_le_mul_of_nonneg_left (branches hp hs ht) (sq_nonneg d))
      have he : ∀ e ∈ rows s T P, pathWeight d C m e *
          pathSum s d C m (some y) k e.2 (insert e.1 e.2) ≤
          d^2*(pathWeight d C m e * continuation s d C m k y e) := by
        intro e he
        have hv := (ideal_member _ _ (row_ideal hs e he).2).2.2.2.1
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (ih hv) (pathWeight_nonneg hp _ _ e)
      apply (add_le_add (slot_immediate (m := m) hd hl hc hs hn y) (sum_le_sum he)).trans
      simp only [branch,mul_add,sum_add_distrib,← mul_sum]
      exact le_of_eq (by ring)
    exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => bundle_pos hp)

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

def full (s : Finset (ZMod N)) (d C : ℝ) (m k : ℕ) (x : ZMod N) (P : Finset (ZMod N))
    (y : ZMod N) := ∑ i ∈ range (k+1), kernel s d C m i x P y ∅

omit [NeZero m] in
theorem full_mark (hp : P ≠ ∅) :
    full s d C m k x P y = mark (x=y) + bundle s d C m k x P y ∅ := by
  unfold full bundle
  rw [sum_range_succ',add_comm]
  simp [kernel,hp,mark]

omit [NeZero m] in
theorem full_branch (e : Event (ZMod N)) :
    branch s d C m k y e = pathWeight d C m e *
      ∑ u ∈ e.2, full s d C m k u (insert e.1 e.2) y := by
  have he : ∀ u, full s d C m k u (insert e.1 e.2) y =
      mark (u=y) + bundle s d C m k u (insert e.1 e.2) y ∅ :=
    fun _ => full_mark ((insert_nonempty _ _).ne_empty)
  simp only [he,branch,continuation,sum_add_distrib,mark]
  have hm : (∑ u ∈ e.2, mark (u=y)) = mark (y ∈ e.2) := by
    by_cases hy : y ∈ e.2
    · rw [sum_eq_single_of_mem y hy]
      · simp [mark,hy]
      exact fun u _ hn => by simp [mark,hn]
    rw [sum_eq_zero (fun u hu => by simp [mark,show u ≠ y from fun h => hy (h ▸ hu)])]
    simp [mark,hy]
  simpa only [mark,continuation] using congrArg (fun a => pathWeight d C m e * (a+continuation s d C m k y e)) hm.symm

omit [NeZero m] in
theorem join_empty (s : Finset (ZMod N)) (d C : ℝ) (m i j : ℕ) (y : ZMod N) :
    foldArc s (fun u F v =>
      mass d C m F * kernel s d C m j v F y ∅ * kernel s d C m i u F y ∅) =
      kernel s d C m (i+1+j) y ∅ y ∅ := by
  rw [join]
  unfold foldArc
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro F _
  dsimp only
  rw [flip s d C m i]
  ring

omit [NeZero m] in
theorem distribute (s : Finset (ZMod N)) (d C : ℝ) (m k r : ℕ) (y : ZMod N) :
    foldArc s (fun u F v =>
      mass d C m F * full s d C m k v F y * bundle s d C m r u F y ∅) =
      ∑ i ∈ range r, ∑ j ∈ range (k+1), kernel s d C m (i+1+1+j) y ∅ y ∅ := by
  simp only [full,bundle,mul_sum]
  rw [pull s _ (fun i u F v => (∑ j ∈ range (k+1), mass d C m F *
    kernel s d C m j v F y ∅) * kernel s d C m (i+1) u F y ∅)]
  apply sum_congr rfl
  intro i _
  simp only [sum_mul]
  rw [pull s _ (fun j u F v => mass d C m F *
    kernel s d C m j v F y ∅ * kernel s d C m (i+1) u F y ∅)]
  exact sum_congr rfl fun j _ => join_empty _ _ _ _ _ _ _

omit [NeZero m] in
theorem first_joins (hd : 0 < d) (k r : ℕ) :
    foldArc s (fun u F v =>
      mass d C m F * full s d C m k v F y * bundle s d C m r u F y ∅) ≤
      (r:ℝ)*((k+1:ℕ):ℝ)*bundle s d C m (r+k+1) y ∅ y ∅ := by
  rw [distribute]
  have he : ∀ i ∈ range r, ∀ j ∈ range (k+1),
      kernel s d C m (i+1+1+j) y ∅ y ∅ ≤ bundle s d C m (r+k+1) y ∅ y ∅ := by
    intro i hi j hj
    rw [show i+1+1+j = (i+1+j)+1 by omega]
    have h := mem_range.mp hi
    have h' := mem_range.mp hj
    exact single_le_sum (f := fun a => kernel s d C m (a+1) y ∅ y ∅)
      (fun _ _ => positive hd _ _ _ _ _) (mem_range.mpr (by omega))
  apply (sum_le_sum (s := range r) fun i hi => sum_le_sum (he i hi)).trans
  simp only [sum_const,card_range,nsmul_eq_mul,mul_assoc,le_refl]

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

def returns (s : Finset (ZMod N)) (d C : ℝ) (m k : ℕ) :=
  ∑ y, bundle s d C m k y ∅ y ∅

def localFork (s : Finset (ZMod N)) (d C : ℝ) (m k : ℕ) (x y : ZMod N) :=
  ∑ e ∈ idealHost s ∅ x,
    branch s d C m k y e * bundle s d C m (k+1) x (insert e.1 e.2) y ∅

omit [NeZero m] in
theorem localFork_nonneg (hd : 0 < d) : 0 ≤ localFork s d C m k x y :=
  sum_nonneg fun _ _ => mul_nonneg (branch_nonneg hd) (bundle_pos hd)

theorem localFork_bound (hd : 0 < d) :
    (∑ x ∈ ordinarySet s, ∑ y, localFork s d C m k x y) ≤
      ((k+1:ℕ):ℝ)*((k+1:ℕ):ℝ)*returns s d C m (k+1+k+1) := by
  rw [sum_comm,returns,mul_sum]
  apply sum_le_sum
  intro y _
  apply le_trans _ (first_joins (s := s) (C := C) (m := m) hd k (k+1))
  apply le_of_eq
  unfold foldArc localFork
  apply sum_congr rfl
  intro x hx
  rw [through_sum hx (fun F v => mass d C m F * full s d C m k v F y *
    bundle s d C m (k+1) x F y ∅)]
  apply sum_congr rfl
  intro e he
  rw [full_branch,(ideal_member s x he).1,← sum_mul]
  simp only [mass_eq he,← mul_sum]

omit [NeZero m] in
theorem bundle_mono (hd : 0 < d) (hk : k ≤ j) :
    bundle s d C m k x P y Q ≤ bundle s d C m j x P y Q :=
  sum_le_sum_of_subset_of_nonneg (range_mono hk) fun _ _ _ => positive hd _ _ _ _ _

theorem remove_parent (hd : 0 < d) (hx : x ∈ ordinarySet s) :
    bundle s d C m k x P y ∅ ≤ bundle s d C m k x ∅ y ∅ := by
  cases k with
  | zero => simp [bundle]
  | succ k =>
    rw [bundle_row hx,bundle_row hx]
    apply sum_le_sum
    intro e _
    have hh : ∅ ≠ insert e.1 e.2 := Ne.symm ((insert_nonempty _ _).ne_empty)
    simp only [ne_eq,hh,not_false_eq_true,ite_true]
    split
    · exact le_rfl
    exact branch_nonneg hd

omit [NeZero N] in
theorem pair_count (U : Finset (ZMod N)) (f : ZMod N → ZMod N → ℝ)
    :
    (∑ x ∈ U, ∑ y ∈ U.erase x, f x y) =
      ∑ y ∈ U, ∑ x ∈ U.erase y, f x y := by
  have he : ∀ x ∈ U, ∑ y ∈ U.erase x, f x y =
      ∑ y ∈ U, if y ≠ x then f x y else 0 := by
    intro x _
    rw [← sum_filter,filter_ne']
  rw [sum_congr rfl he,sum_comm]
  apply sum_congr rfl
  intro y _
  simp only [ne_comm (a:=y),← sum_filter,filter_ne']

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

def wedge (s : Finset (ZMod N)) (d C : ℝ) (m : ℕ)
    (f : Finset (ZMod N) → ZMod N → ZMod N → ℝ) :=
  ∑ x ∈ ordinarySet s, ∑ e ∈ idealHost s ∅ x, pathWeight d C m e *
    ∑ y ∈ e.2, ∑ z ∈ e.2.erase y, f (insert e.1 e.2) y z

theorem wedge_fold (f : Finset (ZMod N) → ZMod N → ZMod N → ℝ) :
    wedge s d C m f = foldArc s (fun x F y => mass d C m F *
      ∑ z ∈ (F.erase x).erase y, f F y z) := by
  unfold wedge foldArc
  apply sum_congr rfl
  intro x hx
  rw [through_weight (C := C) (m := m) (d := d) hx
    (fun F y => ∑ z ∈ (F.erase x).erase y, f F y z)]
  apply sum_congr rfl
  intro e he
  rw [(ideal_member s x he).1,erase_insert (ideal_member s x he).2.1]

omit [NeZero N] in
theorem short (U : Finset (ZMod N)) (hu : U.card ≤ 2) (f : ZMod N → ℝ)
    (hf : ∀ z, 0 ≤ f z) :
    (∑ y ∈ U, ∑ z ∈ U.erase y, f z) ≤ ∑ z ∈ U, f z := by
  rw [pair_count U (fun _ z => f z)]
  apply sum_le_sum
  intro z hz
  rw [sum_const,nsmul_eq_mul]
  have h : (U.erase z).card ≤ 1 := by rw [card_erase_of_mem hz];omega
  exact mul_le_of_le_one_left (hf z) (by exact_mod_cast h)

theorem wedge_bound (hd : 0 < d) (f : Finset (ZMod N) → ZMod N → ZMod N → ℝ)
    (hf : ∀ F x y, 0 ≤ f F x y) :
    wedge s d C m f ≤ foldArc s (fun x F y => mass d C m F * f F x y) := by
  rw [wedge_fold,← reverse]
  unfold foldArc
  apply sum_le_sum
  intro x hx
  rw [through_weight (C := C) (m := m) (d := d) hx
    (fun F y => ∑ z ∈ (F.erase y).erase x, f F x z),
    through_weight (C := C) (m := m) (d := d) hx (fun F y => f F x y)]
  apply sum_le_sum
  intro e he
  apply mul_le_mul_of_nonneg_left _ (pathWeight_nonneg hd _ _ _)
  have he' := ideal_member s x he
  have hcard := he'.2.2.2.2
  have hq (y : ZMod N) : ((insert x e.2).erase y).erase x = e.2.erase y := by
    rw [erase_right_comm,erase_insert he'.2.1]
  simp only [hq]
  exact short e.2 (by omega) _ (hf _ x)

def relative (s : Finset (ZMod N)) (d C : ℝ) (m k : ℕ) :=
  wedge s d C m (fun F y z => bundle s d C m k y F z ∅)

theorem relative_bound (hd : 0 < d) : relative s d C m k ≤ returns s d C m (k+1) := by
  apply le_trans (wedge_bound hd _ (fun _ _ _ => bundle_pos hd))
  rw [← reverse]
  unfold foldArc returns
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (ordinarySet s)) (fun _ _ _ => bundle_pos hd))
  apply sum_le_sum
  intro x hx
  rw [bundle_row hx,through_weight (C := C) (m := m) (d := d) hx
    (fun F y => bundle s d C m k y F x ∅)]
  apply sum_le_sum
  intro e he
  have hn : ∅ ≠ insert x e.2 := Ne.symm ((insert_nonempty _ _).ne_empty)
  simp only [ne_eq,hn,not_false_eq_true,ite_true,branch,continuation,(ideal_member s x he).1]
  apply mul_le_mul_of_nonneg_left _ (pathWeight_nonneg hd _ _ _)
  exact le_add_of_nonneg_left (by unfold mark;split <;> norm_num)

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

def between (s : Finset (ZMod N)) (d C : ℝ) (m k : ℕ)
    (P : Finset (ZMod N)) (x y : ZMod N) :=
  ∑ z, bundle s d C m (k+1) x P z ∅ * bundle s d C m (k+1) y P z ∅

def bridge (s : Finset (ZMod N)) (d C : ℝ) (m k : ℕ) :=
  wedge s d C m (between s d C m k)

omit [NeZero m] in
theorem between_pos (hd : 0 < d) (P : Finset (ZMod N)) (x y : ZMod N) :
    0 ≤ between s d C m k P x y :=
  sum_nonneg fun _ _ => mul_nonneg (bundle_pos hd) (bundle_pos hd)

theorem bridge_bound (hd : 0 < d) :
    bridge s d C m k ≤ ((k+1:ℕ):ℝ)*((k+1+1:ℕ):ℝ)*returns s d C m (k+1+(k+1)+1) := by
  apply le_trans (wedge_bound hd _ (between_pos hd))
  unfold between returns
  simp only [mul_sum]
  rw [pull s univ (fun z x F y => mass d C m F *
    (bundle s d C m (k+1) x F z ∅ * bundle s d C m (k+1) y F z ∅))]
  apply sum_le_sum
  intro z _
  apply le_trans _ (first_joins hd (k+1) (k+1))
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  apply sum_le_sum
  intro F hf
  dsimp only
  rw [full_mark (through_pos hf),mul_comm (bundle s d C m (k+1) x F z ∅),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (bundle_pos hd)
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (by unfold mark;split <;> norm_num)) (mass_pos hd _)

def own (s : Finset (ZMod N)) (d C : ℝ) (m k : ℕ) (x : ZMod N) :=
  ∑ e ∈ idealHost s ∅ x, pathWeight d C m e *
    ∑ y ∈ e.2, continuation s d C m k y e

omit [NeZero m] in
theorem continue_pos (hd : 0 < d) : 0 ≤ continuation s d C m k y e :=
  sum_nonneg fun _ _ => bundle_pos hd

omit [NeZero m] in
theorem own_nonneg (hd : 0 < d) : 0 ≤ own s d C m k x :=
  sum_nonneg fun _ _ => mul_nonneg (pathWeight_nonneg hd _ _ _) (sum_nonneg fun _ _ => continue_pos hd)

theorem same_row (hd : 0 < d) (he : e ∈ idealHost s ∅ x) :
    (∑ y ∈ e.2, continuation s d C m k y e) ≤
      (∑ y ∈ e.2, bundle s d C m k y ∅ y ∅) +
      ∑ y ∈ e.2, ∑ z ∈ e.2.erase y, bundle s d C m k y (insert e.1 e.2) z ∅ := by
  unfold continuation
  rw [sum_comm,← sum_add_distrib]
  apply sum_le_sum
  intro y hy
  rw [← add_sum_erase _ _ hy]
  exact add_le_add (remove_parent hd ((ideal_member s x he).2.2.2.1 hy)) le_rfl

theorem own_bound (hd : 0 < d) (hh : ∀ x ∈ ordinarySet s, graphDegree s x ≤ E ∧ 2*tripleDegree s x ≤ D)
    {A : ℝ} (ha : rowCap d C E D m ≤ A) (hp : 0 ≤ A) :
    (∑ x ∈ ordinarySet s, own s d C m k x) ≤ A*returns s d C m k + returns s d C m (k+1) := by
  have h := move (m := m) hd C hh (fun y => bundle s d C m k y ∅ y ∅) (fun _ => bundle_pos hd)
  have ht := h.trans ((mul_le_mul_of_nonneg_right ha
    (sum_nonneg fun _ _ => bundle_pos hd)).trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ (ordinarySet s))
        (fun _ _ _ => bundle_pos hd)) hp))
  apply le_trans _ (add_le_add ht (relative_bound hd))
  unfold total send relative wedge own
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro e he
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (same_row hd he) (pathWeight_nonneg hd _ _ _)

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

variable {T : Finset (ZMod N)}

theorem refined (hd : 0 < d) (hx : x ∈ ordinarySet s)
    (S : Finset (Event (ZMod N))) (hs : S ⊆ idealHost s ∅ x)
    (hex : ∀ e ∈ S, P ≠ insert e.1 e.2) :
    (∑ e ∈ S, branch s d C m k y e) ≤ bundle s d C m (k+1) x P y ∅ := by
  rw [bundle_row hx,← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun e he => mem_filter.mpr ⟨hs he,hex e he⟩)
    (fun _ _ _ => branch_nonneg hd)

theorem split_limit (hd : 0 < d) (hs : SafeRows s T) (ht : T ⊆ ordinarySet s)
    (he : e ∈ rows s T P) :
    (∑ f ∈ (rows s T P).erase e, branch s d C m k y f) ≤
      bundle s d C m (k+1) e.1 (insert e.1 e.2) y ∅ +
      ∑ z ∈ T.erase e.1, bundle s d C m (k+1) z P y ∅ := by
  let S := (rows s T P).erase e
  have hr : ∀ f ∈ S, f.1 ∈ T := fun f hf => (row_ideal hs f (mem_erase.mp hf).2).1
  have hu : ∀ z, (S.filter (fun f => f.1=z)) ⊆ idealHost s ∅ z := by
    intro z f hf
    obtain ⟨hf',heq⟩ := mem_filter.mp hf
    rw [← heq]
    exact (row_ideal hs f (mem_erase.mp hf').2).2
  obtain ⟨ha,hb⟩ := row_ideal hs _ he
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) hr,← add_sum_erase _ _ ha]
  apply add_le_add
  · apply refined hd (ht ha) _ (hu e.1)
    intro f hf h
    exact (mem_erase.mp (mem_filter.mp hf).1).1
      (ideal_injective s e.1 f e (hu e.1 hf) hb h.symm)
  apply sum_le_sum
  intro z hz
  apply refined hd (ht (mem_erase.mp hz).2) _ (hu z)
  intro f hf
  exact Ne.symm (mem_filter.mp (mem_erase.mp (mem_filter.mp hf).1).2).2

def across (s : Finset (ZMod N)) (d C : ℝ) (m k : ℕ)
    (T P : Finset (ZMod N)) (y : ZMod N) :=
  ∑ x ∈ T, bundle s d C m (k+1) x P y ∅ *
    ∑ z ∈ T.erase x, bundle s d C m (k+1) z P y ∅

theorem split_at (hd : 0 < d) (hs : SafeRows s T) (ht : T ⊆ ordinarySet s) :
    (∑ e ∈ rows s T P, branch s d C m k y e *
      ∑ f ∈ (rows s T P).erase e, branch s d C m k y f) ≤
      (∑ x ∈ T, localFork s d C m k x y) + across s d C m k T P y := by
  apply (sum_le_sum (s := rows s T P) (fun e he => mul_le_mul_of_nonneg_left
    (split_limit (m := m) (C := C) (k := k) (y := y) hd hs ht he)
    (branch_nonneg (s := s) (k := k) (y := y) (m := m) (C := C) (e := e) hd))).trans
  simp only [mul_add,sum_add_distrib]
  have hr : ∀ f ∈ rows s T P, f.1 ∈ T := fun f hf => (row_ideal hs f hf).1
  have hu : ∀ z, ((rows s T P).filter (fun f => f.1=z)) ⊆ idealHost s ∅ z := by
    intro z f hf
    obtain ⟨hf',heq⟩ := mem_filter.mp hf
    rw [← heq]
    exact (row_ideal hs f hf').2
  apply add_le_add
  · rw [← sum_fiberwise_of_maps_to (g := Prod.fst) hr]
    apply sum_le_sum
    intro x _
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (hu x)
      (f := fun e => branch s d C m k y e * bundle s d C m (k+1) x (insert e.1 e.2) y ∅)
      (fun _ _ _ => mul_nonneg (branch_nonneg hd) (bundle_pos hd)))
    apply sum_le_sum
    intro e he
    rw [(mem_filter.mp he).2]
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) hr]
  apply sum_le_sum
  intro x hx
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (refined (P := P) (k := k) (C := C) (y := y) (m := m) hd (ht hx) _ (hu x)
      (fun _ h => Ne.symm (mem_filter.mp (mem_filter.mp h).1).2))
    (sum_nonneg fun _ _ => bundle_pos hd))
  rw [sum_mul]
  apply sum_le_sum
  intro e he
  rw [(mem_filter.mp he).2]

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

variable {T : Finset (ZMod N)}

def premium (d : ℝ) := (1+d)^3*d^4

theorem premium_sq (hd : 1 ≤ d) : d^2 ≤ premium d := by
  unfold premium
  apply le_trans _ (le_mul_of_one_le_left (pow_nonneg (by linarith : 0 ≤ d) _)
    (one_le_pow₀ (by linarith)))
  exact pow_le_pow_right₀ hd (by decide)

theorem arm_bound (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C)
    (he : e ∈ idealHost s ∅ x) :
    arm s d C m k e y ≤ premium d *
      (pathWeight d C m e * continuation s d C m k y e) := by
  have hp : 0 < d := by linarith
  unfold arm
  apply (mul_le_mul_of_nonneg_left
    (path_bound (y := y) (P := insert e.1 e.2) (m := m) hd hl hc k
      (ideal_member _ _ he).2.2.2.1) (by positivity : 0 ≤ (1+d)^3)).trans
  have hm := raw_bound (m := m) hd hl hc he
  have h := le_mul_of_one_le_left (by positivity : 0 ≤ d^2) hm
  have hu := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h (continue_pos (s := s) (m := m) (C := C) (e := e)
      (k := k) (y := y) hp)) (by positivity : 0 ≤ (1+d)^3)
  unfold premium continuation at *
  exact hu.trans (le_of_eq (by ring))

theorem arm_branch (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C)
    (he : e ∈ idealHost s ∅ x) :
    arm s d C m k e y ≤ premium d * branch s d C m k y e := by
  have hp : 0 < d := by linarith
  apply (arm_bound hd hl hc he).trans
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (by unfold mark;split <;> norm_num))
    (pathWeight_nonneg hp _ _ _)) (by unfold premium;positivity)

theorem mark_branch (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C)
    (he : e ∈ idealHost s ∅ x) :
    mark (y ∈ e.2) ≤ premium d * branch s d C m k y e := by
  have hp : 0 < d := by linarith
  have hw := (raw_bound (m := m) hd hl hc he).trans
    (mul_le_mul_of_nonneg_right (premium_sq hd) (pathWeight_nonneg hp _ _ e))
  unfold branch
  rw [← mul_assoc]
  exact (le_mul_of_one_le_left (by unfold mark;split <;> norm_num) hw).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (continue_pos hp)) (by linarith))

def product (S : Finset (Event (ZMod N))) (f : Event (ZMod N) → ℝ) :=
  ∑ e ∈ S, f e * ∑ a ∈ S.erase e, f a

omit [NeZero N] in
theorem product_bound {S : Finset (Event (ZMod N))} {f g b : Event (ZMod N) → ℝ} {U : ℝ}
    (hf : ∀ e ∈ S, 0 ≤ f e) (hg : ∀ e ∈ S, 0 ≤ g e)
    (h1 : ∀ e ∈ S, f e ≤ U*b e) (h2 : ∀ e ∈ S, g e ≤ U*b e) :
    (∑ e ∈ S, f e * ∑ a ∈ S.erase e, g a) ≤ U^2*product S b := by
  unfold product
  rw [mul_sum]
  apply sum_le_sum
  intro e he
  have hm := sum_le_sum (s := S.erase e) (fun a ha => h2 a (mem_erase.mp ha).2)
  apply (mul_le_mul (h1 e he) hm (sum_nonneg (fun a ha => hg a (mem_erase.mp ha).2))
    ((hf e he).trans (h1 e he))).trans
  rw [← mul_sum]
  exact le_of_eq (by ring)

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

variable {T : Finset (ZMod N)}

def atName (s : Finset (ZMod N)) (d C : ℝ) (m k : ℕ)
    (T P : Finset (ZMod N)) (y : ZMod N) :=
  product (rows s T P) (fun e => arm s d C m k e y) +
  (if y ∈ slots s T P then ∑ e ∈ rows s T P, arm s d C m k e y else 0)

omit [NeZero m] in
theorem junction_eq : junction s d C m k T P = ∑ y, atName s d C m k T P y := by
  simp only [junction,atName,product,forkTerm]
  have he : univ.filter (fun y => y ∈ slots s T P) = (slots s T P).toFinset := by ext;simp
  rw [sum_add_distrib,← sum_filter,he,sum_comm]

omit [NeZero m] in
theorem split_slot (hd : 0 < d) :
    (if y ∈ slots s T P then ∑ e ∈ rows s T P, arm s d C m k e y else 0) ≤
    (∑ e ∈ rows s T P, arm s d C m k e y * ∑ a ∈ (rows s T P).erase e, mark (y ∈ a.2)) +
    ∑ e ∈ rows s T P, mark (y ∈ e.2)*arm s d C m k e y := by
  have hp : ∀ e : Event (ZMod N), 0 ≤ mark (y ∈ e.2) :=
    fun e => by unfold mark;split <;> norm_num
  rw [← sum_add_distrib]
  split
  next hy =>
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hy
    have hs : a ∈ rows s T P := mem_toList.mp ha
    have ht : y ∈ a.2 := mem_toList.mp h
    have hm := single_le_sum (s := rows s T P) (fun e _ => hp e) hs
    rw [show mark (y ∈ a.2) = 1 by simp [mark,ht]] at hm
    apply sum_le_sum
    intro e he
    rw [mul_comm (mark _),← mul_add,add_comm (∑ _ ∈ _, _),add_sum_erase _ (fun a : Event (ZMod N) => mark (y ∈ a.2)) he]
    exact le_mul_of_one_le_right (arm_positive hd _ _) hm
  exact sum_nonneg fun e _ => add_nonneg
    (mul_nonneg (arm_positive hd _ _) (sum_nonneg fun a _ => hp a))
    (mul_nonneg (hp e) (arm_positive hd _ _))

theorem atName_bound (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C)
    (hs : SafeRows s T) (ht : T ⊆ ordinarySet s) :
    atName s d C m k T P y ≤ 2*(premium d)^2 *
      ((∑ x ∈ T, localFork s d C m k x y) + across s d C m k T P y) +
    premium d * ∑ e ∈ rows s T P, mark (y ∈ e.2) *
      (pathWeight d C m e * continuation s d C m k y e) := by
  have hp : 0 < d := by linarith
  have hu : 0 ≤ premium d := by unfold premium;positivity
  let S := rows s T P
  let f := fun e => arm s d C m k e y
  let g := fun e : Event (ZMod N) => mark (y ∈ e.2)
  let b := branch s d C m k y
  have hf : ∀ e ∈ S, 0 ≤ f e := fun _ _ => arm_positive hp _ _
  have hg : ∀ e ∈ S, 0 ≤ g e := fun e _ => by unfold g mark;split <;> norm_num
  have h1 : ∀ e ∈ S, f e ≤ premium d*b e :=
    fun e he => arm_branch hd hl hc (row_ideal hs e he).2
  have h2 : ∀ e ∈ S, g e ≤ premium d*b e :=
    fun e he => mark_branch hd hl hc (row_ideal hs e he).2
  apply (add_le_add (product_bound hf hf h1 h1) (split_slot hp)).trans
  rw [← add_assoc]
  apply add_le_add
  · apply (add_le_add le_rfl (product_bound hf hg h1 h2)).trans
    rw [← two_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (split_at hp hs ht) (by positivity)
  rw [mul_sum]
  apply sum_le_sum
  intro e he
  rw [mul_left_comm (premium d)]
  exact mul_le_mul_of_nonneg_left (arm_bound hd hl hc (row_ideal hs e he).2) (hg e he)

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

variable {T : Finset (ZMod N)}

omit [NeZero m] in
theorem same_sum (hd : 0 < d) (hs : SafeRows s T) :
    (∑ y, ∑ e ∈ rows s T P, mark (y ∈ e.2) *
      (pathWeight d C m e * continuation s d C m k y e)) ≤ ∑ x ∈ T, own s d C m k x := by
  rw [sum_comm]
  have hr : ∀ e ∈ rows s T P, e.1 ∈ T := fun e h => (row_ideal hs e h).1
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) hr]
  apply sum_le_sum
  intro x _
  have hu : (rows s T P).filter (fun e => e.1=x) ⊆ idealHost s ∅ x := by
    intro e he
    obtain ⟨h,hx⟩ := mem_filter.mp he
    rw [← hx]
    exact (row_ideal hs e h).2
  unfold own
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hu (fun e _ _ =>
    mul_nonneg (pathWeight_nonneg hd _ _ e) (sum_nonneg fun _ _ => continue_pos hd)))
  apply sum_le_sum
  intro e _
  apply le_of_eq
  rw [mul_sum]
  symm
  apply sum_subset_zero_on_sdiff (subset_univ e.2)
  · intro y hy
    simp [mark,(mem_sdiff.mp hy).2]
  intro y hy
  simp [mark,hy]

def spread (s : Finset (ZMod N)) (d C : ℝ) (m k : ℕ) (T P : Finset (ZMod N)) :=
  ∑ x ∈ T, ∑ z ∈ T.erase x, between s d C m k P x z

omit [NeZero m] in
theorem across_sum :
    (∑ y, across s d C m k T P y) = spread s d C m k T P := by
  unfold spread across between
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp only [mul_sum]
  rw [sum_comm]

def direct (s : Finset (ZMod N)) (d C : ℝ) (m k : ℕ) (x : ZMod N) :=
  2*(premium d)^2 * (∑ y, localFork s d C m k x y) + premium d * own s d C m k x

omit [NeZero m] in
theorem direct_nonneg (hd : 0 < d) (x : ZMod N) : 0 ≤ direct s d C m k x :=
  add_nonneg (mul_nonneg (by positivity) (sum_nonneg fun _ _ => localFork_nonneg hd))
    (mul_nonneg (by unfold premium;positivity) (own_nonneg hd))

theorem junction_bound (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C)
    (hs : SafeRows s T) (ht : T ⊆ ordinarySet s) :
    junction s d C m k T P ≤ 2*(premium d)^2 * spread s d C m k T P +
      ∑ x ∈ T, direct s d C m k x := by
  have hp : 0 < d := by linarith
  rw [junction_eq]
  apply (sum_le_sum (s := univ) fun y _ => atName_bound
    (m := m) (k := k) (P := P) (y := y) hd hl hc hs ht).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,across_sum,sum_comm]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left (same_sum hp hs)
    (by unfold premium;positivity))).trans
  simp only [direct,sum_add_distrib,← mul_sum]
  exact le_of_eq (by ring)

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

variable {T : Finset (ZMod N)}

def masked (s : Finset (ZMod N)) (T P : Finset (ZMod N)) :=
  if safeMask s T P then (0:ℝ) else 1

def masks (s : Finset (ZMod N)) (d C : ℝ) (m : ℕ) :=
  (∑ x ∈ available s, masked s {x} ∅) + total s d C m (masked s)

theorem fault_all (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C)
    (ht : T ⊆ ordinarySet s) :
    fault s d C m k T P ≤ masked s T P +
      (2*(premium d)^2 * spread s d C m k T P + ∑ x ∈ T, direct s d C m k x) := by
  unfold fault masked
  have hp : 0 < d := by linarith
  split
  next hh =>
    rw [zero_add]
    exact junction_bound hd hl hc (of_decide_eq_true hh :
      SafeRows s T ∧ (slots s T P).Nodup ∧ ∀ y ∈ slots s T P, y ∉ T ∧ y ∉ P).1 ht
  exact le_add_of_nonneg_right (add_nonneg
    (mul_nonneg (by positivity) (sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => between_pos hp _ _ _))
    (sum_nonneg fun _ _ => direct_nonneg hp _))

theorem root_faults (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C) :
    (∑ x ∈ available s, fault s d C m k {x} ∅) ≤
      (∑ x ∈ available s, masked s {x} ∅) + ∑ x ∈ ordinarySet s, direct s d C m k x := by
  have he : (available s).filter (fun x => x ∈ ordinarySet s) = ordinarySet s := by
    ext u
    exact mem_filter.trans (and_iff_right_of_imp (fun h => (mem_filter.mp h).1))
  rw [← he, sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  by_cases hv : x ∈ ordinarySet s
  · simpa [spread,hv] using fault_all (P := ∅) (m := m) (k := k) hd hl hc (singleton_subset_iff.mpr hv)
  have ha : safeMask s {x} ∅ = false := by
    by_contra! hh
    have he' : safeMask s {x} ∅ = true := by cases h : safeMask s {x} ∅ <;> simp_all
    have hr := (of_decide_eq_true he' : SafeRows s {x} ∧ (slots s {x} ∅).Nodup ∧
      ∀ y ∈ slots s {x} ∅, y ∉ ({x}:Finset _) ∧ y ∉ (∅:Finset _)).1 x (mem_singleton_self x)
    exact hv (mem_filter.mpr ⟨hx,hr.1.1,hr.1.2.1⟩)
  simp [fault,masked,ha,hv]

theorem internal_faults (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C)
    (hh : ∀ x ∈ ordinarySet s, graphDegree s x ≤ E ∧ 2*tripleDegree s x ≤ D)
    {A : ℝ} (ha : rowCap d C E D m ≤ A) :
    total s d C m (fault s d C m k) ≤ total s d C m (masked s) +
      (2*(premium d)^2 * bridge s d C m k + A * ∑ x ∈ ordinarySet s, direct s d C m k x) := by
  have hp : 0 < d := by linarith
  have hf : ∀ y, 0 ≤ direct s d C m k y := direct_nonneg hp
  have he := (move hp C hh _ hf).trans (mul_le_mul_of_nonneg_right ha
    (sum_nonneg (fun i _ => hf i)))
  apply le_trans _ (add_le_add le_rfl (add_le_add le_rfl he))
  unfold total send bridge wedge
  simp only [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro e he
  have h := fault_all (P := insert e.1 e.2) (m := m) (k := k) hd hl hc
    (ideal_member _ _ he).2.2.2.1
  apply (mul_le_mul_of_nonneg_left h (pathWeight_nonneg hp _ _ _)).trans
  simp only [spread,mul_add,mul_sum]
  exact le_of_eq (by simp only [mul_left_comm,sum_add_distrib])

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

def lengthCap (k : ℕ) := k+1+(k+1)+1
def countCap (k : ℕ) := ((k+1:ℕ):ℝ)*((k+1+1:ℕ):ℝ)
def directFactor (d A : ℝ) (k : ℕ) := 2*(premium d)^2*countCap k + premium d*(A+1)
def collisionFactor (d A : ℝ) (k : ℕ) :=
  (1+A)*directFactor d A k + 2*(premium d)^2*countCap k + d^2

omit [NeZero m] in
theorem returns_nonneg (hd : 0 < d) : 0 ≤ returns s d C m k :=
  sum_nonneg fun _ _ => bundle_pos hd

omit [NeZero m] in
theorem returns_mono (hd : 0 < d) (h : k ≤ j) :
    returns s d C m k ≤ returns s d C m j := sum_le_sum fun _ _ => bundle_mono hd h

theorem direct_bound (hd : 0 < d) (hh : ∀ x ∈ ordinarySet s, graphDegree s x ≤ E ∧ 2*tripleDegree s x ≤ D)
    {A : ℝ} (ha : rowCap d C E D m ≤ A) (hp : 0 ≤ A) :
    (∑ x ∈ ordinarySet s, direct s d C m k x) ≤ directFactor d A k * returns s d C m (lengthCap k) := by
  have hu : 0 ≤ premium d := by unfold premium;positivity
  have hm := returns_nonneg (s := s) (C := C) (m := m) (k := k+1+k+1) hd
  have h : ((k+1:ℕ):ℝ)*((k+1:ℕ):ℝ) ≤ countCap k := by
    unfold countCap
    gcongr
    omega
  have h1 := (localFork_bound (s := s) (C := C) (m := m) (k := k) hd).trans
    (mul_le_mul h (returns_mono hd (show k+1+k+1 ≤ lengthCap k by unfold lengthCap;omega))
      hm (by unfold countCap;positivity))
  have h2 := (own_bound (k := k) hd hh ha hp).trans
    (add_le_add (mul_le_mul_of_nonneg_left (returns_mono hd
      (show k ≤ lengthCap k by unfold lengthCap;omega)) hp)
      (returns_mono hd (show k+1 ≤ lengthCap k by unfold lengthCap;omega)))
  unfold direct
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  apply (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2*(premium d)^2))
    (mul_le_mul_of_nonneg_left h2 hu)).trans
  unfold directFactor
  exact le_of_eq (by ring)

theorem root_paths (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C) :
    (∑ x ∈ available s, pathSum s d C m (some x) k {x} ∅) ≤
      d^2*returns s d C m (lengthCap k) := by
  have hp : 0 < d := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left (returns_mono hp
    (show k ≤ lengthCap k by unfold lengthCap;omega)) (sq_nonneg _))
  unfold returns
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (available s))
    (fun _ _ _ => mul_nonneg (sq_nonneg _) (bundle_pos hp)))
  apply sum_le_sum
  intro x hx
  by_cases hv : x ∈ ordinarySet s
  · simpa only [sum_singleton] using path_bound (P := ∅) (y := x) (m := m) hd hl hc k
      (singleton_subset_iff.mpr hv)
  have ha : safeMask s {x} ∅ = false := by
    by_contra! hh
    have he : safeMask s {x} ∅ = true := by cases h : safeMask s {x} ∅ <;> simp_all
    have hr := (of_decide_eq_true he : SafeRows s {x} ∧ (slots s {x} ∅).Nodup ∧
      ∀ y ∈ slots s {x} ∅, y ∉ ({x}:Finset _) ∧ y ∉ (∅:Finset _)).1 x (mem_singleton_self x)
    exact hv (mem_filter.mpr ⟨hx,hr.1.1,hr.1.2.1⟩)
  have he : pathSum s d C m (some x) k {x} ∅ = 0 := by cases k <;> simp [pathSum,ha,blockedRequest]
  rw [he]
  exact mul_nonneg (sq_nonneg _) (bundle_pos hp)

theorem local_bound (hd : 1 ≤ d) (hl : 1 ≤ log (1+d)) (hc : 1 ≤ C)
    (hh : ∀ x ∈ ordinarySet s, graphDegree s x ≤ E ∧ 2*tripleDegree s x ≤ D)
    {A : ℝ} (ha : rowCap d C E D m ≤ A) (hp : 0 ≤ A) :
    localCost s d C m k ≤ masks s d C m + collisionFactor d A k * returns s d C m (lengthCap k) := by
  have hd' : 0 < d := by linarith
  have hu := direct_bound (k := k) hd' hh ha hp
  have hv := (internal_faults (k := k) hd hl hc hh ha).trans
    (add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left (bridge_bound hd') (by positivity))
      (mul_le_mul_of_nonneg_left hu hp)))
  have hr := (root_faults hd hl hc).trans (add_le_add le_rfl hu)
  apply (add_le_add (add_le_add hr hv) (root_paths hd hl hc)).trans
  unfold masks collisionFactor countCap lengthCap
  exact le_of_eq (by ring)

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}

open Auxiliary Witness
variable {w : ℕ} {δ p z price : ℝ} {U : Config}

def residual (s : Finset (ZMod N)) (d C A : ℝ) (m k : ℕ) :=
  masks s d C m + collisionFactor d A k * returns s d C m (lengthCap k)

theorem certified (S : FinalScale N j w m k U p d b δ C price z) (hs : U.guarded N j s) :
    localCost s d C m k ≤ residual s d C (S.power+1) m k := by
  let F := S.F.host hs.1 hs.2.1
  have hd := F.positive
  have he : 0 ≤ S.F.E := by
    obtain ⟨v,hv⟩ := F.nonempty
    exact (Nat.cast_nonneg _).trans (F.degrees v hv).1
  have ht := S.F.cap
  have hβ := beta_nonneg hd m
  have hu : 8*C^2*(S.F.E+S.F.D*beta d m) ≤ ((S.power:ℝ)+1)*d :=
    by simpa only [← S.cost] using S.width
  have ha : rowCap d C S.F.E S.F.D m ≤ ((S.power:ℝ)+1) := by
    unfold rowCap
    rw [show 2*C^2*(S.F.E/d)+4*C^2/d*beta d m*S.F.D =
      (2*C^2*S.F.E+4*C^2*(S.F.D*beta d m))/d by ring]
    rw [div_le_iff₀ hd]
    nlinarith [show 0 ≤ C^2*S.F.E by positivity,show 0 ≤ C^2*(S.F.D*beta d m) by positivity]
  have hr : 0 ≤ S.F.rad := by
    have := S.F.error
    have := S.F.horizon
    unfold EndScale.rad
    positivity
  have hc : 1 ≤ C := by
    have h1 : 1 ≤ exp (2+S.F.rad) := one_le_exp (by linarith)
    linarith [S.cost]
  have h1 := S.horizon
  exact local_bound (by linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+d)])
    (by linarith) hc (fun x hx => ⟨(F.degrees x hx).1,(F.degrees x hx).2.1⟩) ha (by positivity)

theorem transfer_budget (S : FinalScale N j w m k U p d b δ C price z)
    (h : multiplier d (S.power+1) (minimum N j U.a) k *
      restricted (U.guarded N) (fun s => residual s d C (S.power+1) m k) j 0 ∅ ≤ 1/(16*d)) :
    multiplier d (S.power+1) (minimum N j U.a) k *
      restricted (U.guarded N) (fun s => localCost s d C m k) j 0 ∅ ≤ 1/(16*d) := by
  have hd := S.F.box.positive
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_left _ (by unfold multiplier minimum;positivity)
  apply restricted_last
  intro t ht
  rw [zero_add] at ht
  exact certified S ht

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Protected Filter Paths Auxiliary.Witness
noncomputable section

theorem bennett_of_walks
    (r p d : ℕ → ℝ) (U : ℕ → Config)
    (depth M : ℕ → ℕ) (C b δ : ℕ → ℝ) (w : ℕ → ℕ)
    (z : ℕ → ℝ) (hz : Tendsto z atTop (nhds 0))
    (price : ℕ → ℝ) (hprice : Tendsto price atTop (nhds 0))
    (hr : ∀ᶠ k in atTop, 0 ≤ r k)
    (hsmall : Tendsto (fun k => r k / Real.log (parameter k)) atTop (nhds 0))
    (hscale : ∀ᶠ k in atTop, 0 < p k ∧ d k = 3*(cutoff r k : ℝ)*p k ∧
      Real.log (1+d k) ≤ 2*r k)
    (hsize : ∀ᶠ k in atTop, 4 * (Fintype.card (Residues k) : ℝ)^2 ≤ M k)
    (hchain : ∀ᶠ k in atTop, Auxiliary.Chain (2*(k+1))
      ((U k).guarded (2*(k+1))) (cutoff r k) (price k))
    (hfinal : ∀ᶠ k in atTop, ∃ S : FinalScale (2*(k+1)) (cutoff r k)
      (w k) (M k) (depth k) (U k) (p k) (d k) (b k) (δ k) (C k) (price k) (z k),
      Transport.multiplier (d k) (S.power+1)
        (Auxiliary.minimum (2*(k+1)) (cutoff r k) (U k).a) (depth k) *
      restricted ((U k).guarded (2*(k+1)))
        (fun s => Walk.residual s (d k) (C k) (S.power+1) (M k) (depth k))
        (cutoff r k) 0 ∅ ≤ 1/(16*d k)) :
    Bennett := by
  refine bennett_of_local_charges r p d U depth M C b δ w z hz price hprice hr hsmall hscale
    hsize hchain ?_
  filter_upwards [hfinal,hsize] with k hk hm
  obtain ⟨S,hs⟩ := hk
  have ha : 0 < (M k:ℝ) := lt_of_lt_of_le (by positivity) hm
  have : NeZero (M k) := ⟨(Nat.cast_pos.mp ha).ne'⟩
  exact ⟨S,Walk.transfer_budget S hs⟩

end
end Response.SumFree
