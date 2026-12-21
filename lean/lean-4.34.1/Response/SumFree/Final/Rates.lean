module

public import Response.SumFree.Final.Generation
@[expose] public section

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Walk
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

variable {s : Finset (ZMod N)} {x y : ZMod N} {d C E D : ℝ} {m k : ℕ} [NeZero m]

open Transport
variable {P Q F : Finset (ZMod N)} {e : Event (ZMod N)}


namespace Generate
variable {U V W T : Finset (ZMod N)} {z : ZMod N} {r h : ℕ}

variable {τ err : ℕ → ℝ} {Nlog δ jump B : ℝ}

structure Guard (G : ℕ → Finset (ZMod N) → Prop) (j h : ℕ) (d B ε : ℝ) : Prop where
  positive : 0 < d
  scale : 1 ≤ B
  cost : ∀ U : Finset (ZMod N), U.card ≤ h → (∀ x ∈ U, -x ∉ U) → ∀ X, X ⊆ U →
    restricted G (ticket d U X) j 0 ∅ ≤ (2*B/√N)^U.card * exp ε

theorem guard (hg : OrbitGuard G τ err Nlog δ jump (2*h) j)
    (hd : 0 < d) (hb : 1 ≤ B) (ht : j*exp (-Nlog+δ+3*(2*h:ℕ)*jump+2*τ j) ≤ 1)
    (hx : j*exp (-Nlog+δ+3*(2*h:ℕ)*jump) ≤ B/√N)
    (hy : exp (-3*τ j)/d ≤ B/√N) :
    Guard G j h d B (∑ i ∈ range j, err i) := by
  let ν := -Nlog+δ+3*(2*h:ℕ)*jump
  let ε := ∑ i ∈ range j, err i
  refine ⟨hd,hb,?_⟩
  intro U hu hs X hX
  let Y := U \ X
  have he : X ∪ Y = U := by
    ext x;have hx' : x ∈ X → x ∈ U := fun h => hX h
    simp [Y];tauto
  have hc : X.card + Y.card = U.card := by
    rw [← card_union_of_disjoint (show Disjoint X Y from disjoint_left.mpr (fun _ h k => (mem_sdiff.mp k).2 h)),he]
  have ho : orbitCoeff X Y ∅ = 3*(U.card:ℝ) := by
    simp only [orbitCoeff,pending,sdiff_empty,he]
    calc
      _ = ∑ _x ∈ U, (3:ℝ) := sum_congr rfl (fun x hx => by simp [orbitWeight,hs x hx])
      _ = _ := by simp [mul_comm]
  have hp := hg.probability X Y (by rw [he];omega)
  dsimp only at hp
  rw [he] at hp
  have hm : (missing U).card ≤ U.card := (card_le_card sdiff_subset).trans card_image_le
  have ha : (1+j*exp (ν+2*τ j))^(missing U).card ≤ (2:ℝ)^U.card :=
    (pow_le_pow_left₀ (by positivity) (by change j*exp (ν+2*τ j) ≤ 1 at ht;linarith) _).trans
      (pow_le_pow_right₀ (by norm_num) hm)
  have hi : (1/d)^Y.card*table X Y j (τ j) ν ε =
      ((j*exp ν)^X.card * (exp (-3*τ j)/d)^Y.card)*exp ε := by
    unfold table
    rw [ho,← hc,Nat.cast_add,mul_pow,div_pow,div_pow,one_pow,← exp_natCast_mul,← exp_natCast_mul]
    rw [show ε + X.card*ν + (3*(X.card:ℝ) - 3*(X.card + (Y.card:ℝ)))*τ j =
      X.card*ν + Y.card*(-3*τ j) + ε by ring,exp_add,exp_add]
    ring
  unfold ticket
  rw [restricted_scale]
  apply (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (1/d)^Y.card)).trans
  rw [← mul_assoc,hi]
  have hh := mul_le_mul (pow_le_pow_left₀ (by positivity) hx X.card)
    (pow_le_pow_left₀ (by positivity) hy Y.card) (by positivity) (by positivity)
  rw [← pow_add,hc] at hh
  apply (mul_le_mul (mul_le_mul_of_nonneg_right hh (exp_pos ε).le)
    ha (by positivity) (by positivity)).trans
  rw [mul_comm _ ((2:ℝ)^_),← mul_assoc,← mul_pow,← mul_div_assoc]

end Generate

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


namespace Generate
variable {U V W T : Finset (ZMod N)} {z : ZMod N} {r h : ℕ}

variable {B ε : ℝ}

theorem Guard.prize (H : Guard G j h d B ε) (hu : U ∈ catalog N k) (hk : k ≤ h) :
    restricted G (Generate.prize d U) j 0 ∅ ≤ (4*B/√N)^k*exp ε := by
  have he := cat_size hu
  unfold Generate.prize
  rw [restricted_sum G U.powerset (ticket d U)]
  apply le_trans (sum_le_sum fun X hX =>
    H.cost U (he.trans_le hk) (mem_filter.mp hu).2 X (mem_powerset.mp hX))
  rw [sum_const,nsmul_eq_mul,card_powerset,he,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,← mul_pow]
  rw [show 2 * (2*B/√N) = 4*B/√N by ring]

theorem Guard.level (H : Guard G j h d B ε) (hk : k ≤ h) :
    restricted G (fun s => ∑ U ∈ catalog N k, Generate.prize d U s) j 0 ∅ ≤
      ((1+3*(h:ℝ)^2)*(4*B))^h * exp ε := by
  have hs := H.scale
  have hp : 1 ≤ √(N:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne N)))
  have ht : (N:ℝ)^(k/2) ≤ (√(N:ℝ))^k := by
    calc
      _ = (√(N:ℝ))^(2*(k/2)) := by rw [pow_mul,Real.sq_sqrt (by positivity)]
      _ ≤ _ := pow_le_pow_right₀ hp (by omega)
  rw [restricted_sum G (catalog N k) (Generate.prize d)]
  apply le_trans (sum_le_sum fun U hU => H.prize hU hk)
  rw [sum_const,nsmul_eq_mul]
  have hc : ((catalog N k).card:ℝ) ≤ (1+3*(h:ℝ)^2)^k*(√(N:ℝ))^k := by
    apply le_trans _ (mul_le_mul_of_nonneg_left ht (by positivity))
    exact_mod_cast catalog_card (N := N) hk
  apply (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (4*B/√N)^k*exp ε)).trans
  rw [← mul_assoc,mul_assoc _ ((√(N:ℝ))^k),← mul_pow _ _ k,
    mul_div_cancel₀ _ (show √(N:ℝ) ≠ 0 by linarith),← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by nlinarith [sq_nonneg (h:ℝ)]) hk)
    (exp_pos ε).le

end Generate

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


namespace Generate
variable {U V W T : Finset (ZMod N)} {z : ZMod N} {r h : ℕ}
open Arc
variable {a b c : Dart N} {u v l : List (Dart N)}

variable {B ε : ℝ}

def budget (h : ℕ) (B ε : ℝ) :=
  ((h:ℝ)+1) * (((1+3*(h:ℝ)^2)*(4*B))^h * exp ε)

def batchRate (h k m : ℕ) (d C B ε : ℝ) :=
  (1+premium d C m * (h:ℝ)^3)^(k+1) * budget h B ε

theorem Guard.total (H : Guard G j h d B ε) :
    restricted G (fun s => ∑ k ∈ range (h+1), ∑ U ∈ catalog N k, Generate.prize d U s) j 0 ∅ ≤
      budget h B ε := by
  rw [restricted_sum G _ (fun k s => ∑ U ∈ catalog N k, Generate.prize d U s)]
  apply le_trans (sum_le_sum fun _ hk => H.level (Nat.le_of_lt_succ (mem_range.mp hk)))
  simp [budget]

omit [NeZero m] in
theorem Guard.seed (H : Guard G j h d B ε) (hd : 1 ≤ d) (hn : n < k)
    (hh : 3*(k+1) ≤ h) :
    restricted G (fun s => seedCost s (n+2) d C m) j 0 ∅ ≤ batchRate h k m d C B ε := by
  have hb := beta_nonneg H.positive m
  have hp := H.positive
  have hs := H.scale
  have hu : 0 ≤ premium d C m := by unfold premium;positivity
  apply (restricted_mono G (fun s => seed_sum (s := s) (n := n) (m := m)
    (C := C) (h := h) hd (by omega)) j 0 ∅).trans
  rw [restricted_scale G (fun s => ∑ k ∈ range (h+1),
    ∑ U ∈ catalog N k, Generate.prize d U s),← mul_pow]
  apply (mul_le_mul_of_nonneg_left H.total (by positivity)).trans
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)) _).trans
      (pow_le_pow_right₀ (by simp;positivity) (by omega)))
    (by unfold budget;positivity)

omit [NeZero m] in
theorem Guard.batch (H : Guard G j h d B ε) (hd : 1 ≤ d) (hh : 3*(k+1) ≤ h) :
    restricted G (fun s => ∑ n ∈ range k, seedCost s (n+2) d C m) j 0 ∅ ≤
      k * batchRate h k m d C B ε := by
  rw [restricted_sum G _ (fun n s => seedCost s (n+2) d C m)]
  apply le_trans (sum_le_sum fun _ hn => H.seed (m := m) (C := C) hd (mem_range.mp hn) hh)
  simp

end Generate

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
variable {w : ℕ} {δ p z price B : ℝ} {U : Config}

def level (k : ℕ) := 3*(lengthCap k + 1)

def inflation (N j k : ℕ) (U : Config) :=
  -log N+U.a+3*(2*level k:ℕ)*((j:ℝ)/N)

def errorCost (N j k : ℕ) (U : Config) :=
  j*orbitError N j (2*level k) U.B U.a (overlap U.h U.R)

def allowance (N j m k : ℕ) (U : Config) (d C A B : ℝ) :=
  (lengthCap k:ℝ) * (1+2*A)^(lengthCap k) *
  (2*A*anomalyPrice N j U + lengthCap k *
    Generate.batchRate (level k) (lengthCap k) m d C B (errorCost N j k U))

structure Cylinder (N j k : ℕ) (U : Config) (d B : ℝ) : Prop where
  local_bound : affordable N j U
  scale : 1 ≤ B
  enough : j*exp (inflation N j k U + 2*time N j) ≤ 1
  selected : j*exp (inflation N j k U) ≤ B/√N
  available : exp (-3*time N j)/d ≤ B/√N

theorem effective_bound (S : FinalScale N j w m k U p d b δ C price z) (hs : U.guarded N j s) :
    Arc.Bound s d C (S.power+1) m := by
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
  exact Arc.bounded hd (fun x hx => ⟨(F.degrees x hx).1,(F.degrees x hx).2.1⟩) ha

omit [NeZero m] in
theorem cylinder (S : FinalScale N j w m k U p d b δ C price z) (H : Cylinder N j k U d B) :
    Generate.Guard (U.guarded N) j (level k) d B (errorCost N j k U) := by
  have G := guarded_status (B := U.B) (h := U.h) (R := U.R) (I := U.I) (o := U.o)
    S.nonneg S.F.box.alive
  have hg := Generate.guard (G.guard le_rfl (2*level k)) S.F.box.positive H.scale
    H.enough H.selected H.available
  simpa only [Config.guarded,errorCost,sum_const,card_range,nsmul_eq_mul] using hg

theorem return_estimate (S : FinalScale N j w m k U p d b δ C price z)
    (H : Cylinder N j k U d B) :
    restricted (U.guarded N) (fun s => returns s d C m (lengthCap k)) j 0 ∅ ≤
      allowance N j m k U d C (S.power+1) B := by
  let A : ℝ := S.power+1
  let l := lengthCap k
  have hd := S.F.box.positive
  have hd' : 1 ≤ d := by
    linarith [S.horizon,log_le_sub_one_of_pos (by positivity : 0 < 1+d)]
  have hA : 0 ≤ A := by unfold A;positivity
  let g := fun s : Finset (ZMod N) => ∑ n ∈ range l, Arc.seedCost s (n+2) d C m
  calc
    _ ≤ restricted (U.guarded N) (fun s => l*(1+2*A)^l * Arc.source s l d C A m) j 0 ∅ := by
      apply restricted_last
      intro s hs
      rw [zero_add] at hs
      exact (effective_bound S hs).total hA
    _ ≤ _ := by
      rw [restricted_scale _ (fun s => Arc.source s l d C A m)]
      unfold Arc.source
      rw [Local.add _ (fun s => 2*A*badRows s) g,restricted_scale _ badRows]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (anomaly S H.local_bound) (by positivity))
        ((cylinder S H).batch hd' le_rfl)) (by positivity)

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
variable {w : ℕ} {δ p z price B : ℝ} {U : Config}

def scalar (N j m k : ℕ) (U : Config) (d C A B : ℝ) :=
  multiplier d A (minimum N j U.a) k *
    ((1+A)*anomalyPrice N j U + rate d A k * allowance N j m k U d C A B)

theorem comparison (S : FinalScale N j w m k U p d b δ C price z)
    (H : Cylinder N j k U d B)
    (hs : scalar N j m k U d C (S.power+1) B ≤ 1/(16*d)) :
    multiplier d (S.power+1) (minimum N j U.a) k *
      bill N j U d C (S.power+1) m k ≤ 1/(16*d) := by
  have hd := S.F.box.positive
  apply le_trans _ hs
  apply mul_le_mul_of_nonneg_left _ (by unfold multiplier minimum;positivity)
  unfold bill
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_left (return_estimate S H)
    (by unfold rate collisionFactor directFactor premium countCap;positivity)

end Walk
end
end Response.SumFree

namespace Response.SumFree
open Finset Protected Filter Paths Auxiliary.Witness
noncomputable section

theorem bennett_of_numbers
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
      ∃ B, Walk.Cylinder (2*(k+1)) (cutoff r k) (depth k) (U k) (d k) B ∧
        Walk.scalar (2*(k+1)) (cutoff r k) (M k) (depth k) (U k)
          (d k) (C k) (S.power+1) B ≤ 1/(16*d k)) :
    Bennett := by
  refine bennett_of_returns r p d U depth M C b δ w z hz price hprice hr hsmall hscale
    hsize hchain ?_
  filter_upwards [hfinal,hsize] with k hk hm
  obtain ⟨S,B,H,hs⟩ := hk
  have ha : 0 < (M k:ℝ) := lt_of_lt_of_le (by positivity) hm
  have : NeZero (M k) := ⟨(Nat.cast_pos.mp ha).ne'⟩
  exact ⟨S,H.local_bound,Walk.comparison S H hs⟩

end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}

def excluded (N j h : ℕ) (R : ℝ) : ℝ := (54*target N j h 1 4 R+2:ℕ)
def defects (N j h : ℕ) (R : ℝ) : ℝ := (54*target N j h 1 7 R+12:ℕ)
def rejected (N j h : ℕ) (R : ℝ) : ℝ := (3*(3*(54*target N j h 1 6 R+10))+8:ℕ)
def upperD (N j : ℕ) (a : ℝ) := Row.r N j * maximum N j a
def upperH (N j : ℕ) (a : ℝ) := 5*(maximum N j a)^2/N

theorem doubled (hs : caps B h R j s) (x : ZMod N) :
    (witnessMask x s).card ≤ 3*(54*target N j h 1 6 R+10) := by
  have ht : witnessMask x s ⊆ found x false s ∪ (found (-x) false s ∪ found (-x) true s) := by
    intro y hy
    obtain ⟨ha,hb⟩ := mem_filter.mp hy
    rcases hb with h|h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,h⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨ha,by simpa [affine,sub_eq_add_neg] using h⟩))
    exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨ha,by
      simp only [affine,ite_true]
      rw [show -(y+y+ -x) = x-(y+y) by abel]
      exact h⟩))
  apply (card_le_card ht).trans
  have H := hs.2.2.2
  apply (card_union_le _ _).trans
  have hh := Nat.add_le_add (H x).2.2.2 ((card_union_le _ _).trans
    (Nat.add_le_add (H (-x)).2.2.2 (H (-x)).2.2.1))
  omega

omit [NeZero N] in
theorem weight (L : Row N) : 1 ≤ L.weight := by
  unfold Row.weight
  cases L.kind <;> norm_num

theorem counts (hq : available s ≠ ∅) (ht : tight j s a) (ha : a ≤ 1)
    (L : Row N) (hl : L.active s) :
    L.D s ≤ upperD N j a ∧ L.H s ≤ upperH N j a := by
  have hp : 0 < ((available s).card:ℝ) := by exact_mod_cast card_pos.mpr (ne_empty_iff_nonempty.mp hq)
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have he := ((row_below L hl j).trans ht.1).trans ha
  have hu := L.first_scale ((le_add_of_nonneg_right (abs_nonneg _)).trans he)
  have hz := L.second_scale ((le_add_of_nonneg_left (abs_nonneg _)).trans he)
  have hd : 0 ≤ L.D s := by rw [L.D_count];positivity
  have hh : 0 ≤ L.H s := by rw [L.H_count];positivity
  have hw := weight L
  have hm := (available_bounds ht hq).2
  constructor
  · exact (le_mul_of_one_le_left hd hw).trans (((div_le_iff₀ hp).mp hu).trans
      (mul_le_mul_of_nonneg_left hm (by unfold Row.r;positivity)))
  have hz' : L.weight*(N:ℝ)*L.H s ≤ 5*((available s).card:ℝ)^2 := by
    have hl' := (div_le_div_iff₀ (by positivity) (by positivity)).mp hz
    rw [show L.weight*√(N:ℝ)*L.H s*√(N:ℝ) =
      L.weight*(N:ℝ)*L.H s by rw [show L.weight*√(N:ℝ)*L.H s*√(N:ℝ) =
        L.weight*√(N:ℝ)^2*L.H s by ring,sq_sqrt hn.le]] at hl'
    exact hl'
  rw [upperH,le_div_iff₀ hn]
  apply le_trans _ (hz'.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hm _) (by norm_num)))
  rw [mul_comm L.weight,mul_right_comm]
  nlinarith [mul_le_mul_of_nonneg_right hw (mul_nonneg hn.le hh)]

end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}

structure DayData where
  N : ℕ
  B : ℕ
  q : ℝ
  Q : ℝ
  Y : ℝ
  D : ℝ
  H : ℝ
  V : ℝ
  K : ℝ
  W : ℝ
  δ : ℝ

def data (N j B h : ℕ) (a R δ : ℝ) : DayData :=
  ⟨N,B,minimum N j a,maximum N j a,excluded N j h R,upperD N j a,upperH N j a,overlap h R,
    defects N j h R,rejected N j h R,δ⟩

namespace DayData
variable (T : DayData)

def first (A : ℝ) := 3*√(T.N:ℝ)*(8*(A+T.D*T.δ)/T.q^1) + 3/√(T.N:ℝ)
def second (A : ℝ) := 3*((T.N:ℝ)/2)*(8*(A+T.H*T.δ)/T.q^2)
def expD := T.H/T.q + T.δ*T.D
def expH := (2*T.δ)*T.H
def taylor (X : ℝ) (l : ℕ) (A : ℝ) := 12*T.δ*(A/T.q^l + X/T.q^l*T.δ)
def tol := √(T.N:ℝ) * (T.V+7*((T.B:ℝ)+2)+7) / T.q
def offset := T.Y * (√(T.N:ℝ)*T.δ) / (T.q-T.Y)
def ordinary := 2*T.tol + T.offset

def priceD :=
  3*√(T.N:ℝ)*(T.taylor T.D 1 T.expD + T.W/T.q^2) +
    3*(T.D*T.ordinary + (T.V+7*((T.B:ℝ)+2)+3+3*(3*((T.B:ℝ)+2)+2))*(√(T.N:ℝ)*T.δ))/T.q +
    2*T.first (T.D+3)/T.q

def priceH :=
  3*((T.N:ℝ)/2)*(T.taylor T.H 2 T.expH +
    (T.H*((16*((T.B:ℝ)+2)+8)/T.q)+4*T.δ)/T.q^2) +
    3*√(T.N:ℝ)*(T.H*T.ordinary + (T.K+6)*(√(T.N:ℝ)*T.δ))/T.q^2 +
    2*T.second T.H/T.q

def priceLog := 2*T.δ^2+(T.tol+T.offset)/√(T.N:ℝ)+3/(2*T.N)

structure Check (j : ℕ) (J v e : ℝ) : Prop where
  room : T.Y < T.q
  scale : Row.r T.N j + 4/T.q ≤ T.δ
  half : T.δ ≤ 1/2
  jump : 0 ≤ J
  variance : 0 ≤ v
  bias : 0 ≤ e
  Dcap : T.first (3*T.V+fall T.B) ≤ J
  Hcap : T.second (6*T.δ*T.Q) ≤ J
  Lcap : logCap T.N j T.δ ≤ J
  Dvar : J*T.first T.expD ≤ v
  Hvar : J*T.second T.expH ≤ v
  Lvar : J*logCap T.N j T.δ ≤ v
  Derr : T.priceD ≤ e
  Herr : T.priceH ≤ e
  Lerr : T.priceLog ≤ e

end DayData

end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}

namespace DayData
variable {T : DayData} [NeZero T.N] {u : Finset (ZMod T.N)} {L : Row T.N}

structure Ready (T : DayData) [NeZero T.N] (s : Finset (ZMod T.N)) : Prop where
  q : 0 < T.q
  lower : T.q ≤ (available s).card
  upper : ((available s).card:ℝ) ≤ T.Q
  room : T.Y < T.q
  excluded : ((available s \ ordinarySet s).card:ℝ) ≤ T.Y
  overlap : 0 ≤ T.V
  positive : 0 ≤ T.δ
  records : ∀ L : Row T.N, L.active s → L.D s ≤ T.D ∧ L.H s ≤ T.H ∧
    ((L.rejected s).card:ℝ) ≤ T.W ∧ ((oppositePairs L.root s).card:ℝ) ≤ T.K

theorem Ready.ord (F : Ready T u) : T.q-T.Y ≤ (ordinarySet u).card := by
  have hi := F.lower
  have he := F.excluded
  have hh : ((available u \ ordinarySet u).card:ℝ)+(ordinarySet u).card = (available u).card := by
    exact_mod_cast card_sdiff_add_card_eq_card (show ordinarySet u ⊆ available u from filter_subset _ _)
  linarith

theorem Ready.tol (F : Ready T u) : tolerance u T.B T.V ≤ T.tol := by
  have hv := F.overlap
  have hq := F.q
  unfold tolerance DayData.tol
  gcongr
  exact F.lower

theorem Ready.offset (F : Ready T u) : exceptionPrice u T.δ ≤ T.offset := by
  have hd := F.positive
  have ho := sub_pos.mpr F.room
  have he := F.excluded
  have hy := le_trans (Nat.cast_nonneg _) he
  unfold exceptionPrice DayData.offset
  gcongr
  exact F.ord

theorem Ready.ordinary (F : Ready T u) : ordinaryPrice u T.B T.V T.δ ≤ T.ordinary :=
  add_le_add (mul_le_mul_of_nonneg_left F.tol (by norm_num)) F.offset

theorem Ready.logarithm (F : Ready T u) : logPrice u T.B T.V T.δ ≤ T.priceLog :=
  add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add F.tol F.offset)
    (by positivity))) le_rfl

theorem Ready.first (F : Ready T u) (hl : L.active u) {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    L.firstPrice u T.δ x ≤ T.first y := by
  have hd := F.positive
  have hm := F.lower
  have hq := F.q
  have hw := L.cap
  have hw' := L.positive
  have hu := (F.records L hl).1
  have hp : 0 ≤ L.D u := by rw [L.D_count];positivity
  have ht := hp.trans hu
  have hs := hx.trans hy
  unfold Row.firstPrice DayData.first
  gcongr

theorem Ready.second (F : Ready T u) (hl : L.active u) {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    L.secondPrice u T.δ x ≤ T.second y := by
  have hd := F.positive
  have hm := F.lower
  have hq := F.q
  have hw := L.cap
  have hw' := L.positive
  have hu := (F.records L hl).2.1
  have hp : 0 ≤ L.H u := by rw [L.H_count];positivity
  have ht := hp.trans hu
  have hs := hx.trans hy
  unfold Row.secondPrice DayData.second
  gcongr

end DayData

end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace DayData
variable {T : DayData} [NeZero T.N] {u : Finset (ZMod T.N)} {L : Row T.N}


theorem Ready.firstStep (F : Ready T u) (hl : L.active u) :
    L.firstPrice u T.δ (L.H u/(available u).card+T.δ*L.D u) ≤ T.first T.expD := by
  have hd := F.positive
  have hm := F.lower
  have hq := F.q
  have hD := (F.records L hl).1
  have hH := (F.records L hl).2.1
  have hu : 0 ≤ L.D u := by rw [L.D_count];positivity
  have hv : 0 ≤ L.H u := by rw [L.H_count];positivity
  apply F.first hl (by positivity)
  have hg := hv.trans hH
  unfold expD
  gcongr

theorem Ready.secondStep (F : Ready T u) (hl : L.active u) :
    L.secondPrice u T.δ (2*T.δ*L.H u) ≤ T.second T.expH := by
  have hd := F.positive
  have hH := (F.records L hl).2.1
  have hv : 0 ≤ L.H u := by rw [L.H_count];positivity
  apply F.second hl (by positivity)
  unfold expH
  gcongr

theorem Ready.taylor (F : Ready T u) (X : Finset (ZMod T.N) → ℝ)
    {Y x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (h₁ : 0 ≤ X u) (h₂ : X u ≤ Y) (l : ℕ) :
    taylorPrice X l u T.δ x ≤ T.taylor Y l y := by
  have hd := F.positive
  have hm := F.lower
  have hq := F.q
  have hh := hx.trans hy
  have he := h₁.trans h₂
  unfold taylorPrice DayData.taylor
  rw [abs_of_nonneg (by positivity : 0 ≤ X u/((available u).card:ℝ)^l)]
  gcongr

theorem Ready.dTaylor (F : Ready T u) (hl : L.active u) :
    taylorPrice L.D 1 u T.δ (L.H u/(available u).card+T.δ*L.D u) ≤ T.taylor T.D 1 T.expD := by
  have hd := F.positive
  have hm := F.lower
  have hq := F.q
  have hD := (F.records L hl).1
  have hH := (F.records L hl).2.1
  have hu : 0 ≤ L.D u := by rw [L.D_count];positivity
  have hv : 0 ≤ L.H u := by rw [L.H_count];positivity
  apply F.taylor L.D (by positivity) _ hu hD
  have hg := hv.trans hH
  unfold expD
  gcongr

theorem Ready.hTaylor (F : Ready T u) (hl : L.active u) :
    taylorPrice L.H 2 u T.δ (2*T.δ*L.H u) ≤ T.taylor T.H 2 T.expH := by
  have hd := F.positive
  have hH := (F.records L hl).2.1
  have hv : 0 ≤ L.H u := by rw [L.H_count];positivity
  apply F.taylor L.H (by positivity) _ hv hH
  unfold expH
  gcongr
end DayData

end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}


namespace DayData
variable {T : DayData} [NeZero T.N] {u : Finset (ZMod T.N)} {L : Row T.N}


theorem Ready.firstError (F : Ready T u) (hl : L.active u) :
    L.uPrice u T.B T.V T.δ ≤ T.priceD := by
  have hd := F.positive
  have hm := F.lower
  have hq := F.q
  have hv := F.overlap
  have hw := L.cap
  have hw' := L.positive
  obtain ⟨hD,hH,hW,hK⟩ := F.records L hl
  have hu : 0 ≤ L.D u := by rw [L.D_count];positivity
  have hz : 0 ≤ L.H u := by rw [L.H_count];positivity
  have ho : 0 ≤ ordinaryPrice u T.B T.V T.δ := by
    unfold ordinaryPrice tolerance exceptionPrice
    positivity
  have hh := F.ordinary
  have ht := ho.trans hh
  have hp := hu.trans hD
  have hg := hz.trans hH
  have hk := (Nat.cast_nonneg _).trans hK
  have hn := (Nat.cast_nonneg _).trans hW

  have h₁ := F.dTaylor hl
  have h₂ := F.first hl (show 0 ≤ L.D u + 3 by positivity) (add_le_add hD (le_refl 3))
  have h₃ : 3*(3*((T.B:ℝ)+2)+2) ≤
      T.V+7*((T.B:ℝ)+2)+3+3*(3*((T.B:ℝ)+2)+2) := by linarith
  have h₄ : 0 ≤ T.first (T.D+3) := by unfold DayData.first;positivity
  have h₅ : 0 ≤ T.taylor T.D 1 T.expD := by unfold DayData.taylor expD;positivity
  have h₆ : 0 ≤ L.firstPrice u T.δ (L.D u+3) := by unfold Row.firstPrice;positivity
  have h₇ : 0 ≤ taylorPrice L.D 1 u T.δ (L.H u/(available u).card + T.δ*L.D u) :=
    by unfold taylorPrice;positivity
  unfold Row.uPrice priceD
  gcongr

theorem Ready.secondError (F : Ready T u) (hl : L.active u) :
    L.zPrice u T.B T.V T.δ ≤ T.priceH := by
  have hd := F.positive
  have hm := F.lower
  have hq := F.q
  have hv := F.overlap
  have hw := L.cap
  have hw' := L.positive
  obtain ⟨hD,hH,hW,hK⟩ := F.records L hl
  have hu : 0 ≤ L.D u := by rw [L.D_count];positivity
  have hz : 0 ≤ L.H u := by rw [L.H_count];positivity
  have ho : 0 ≤ ordinaryPrice u T.B T.V T.δ := by
    unfold ordinaryPrice tolerance exceptionPrice
    positivity
  have hh := F.ordinary
  have ht := ho.trans hh
  have hp := hu.trans hD
  have hg := hz.trans hH
  have hk := (Nat.cast_nonneg _).trans hK
  have hn := (Nat.cast_nonneg _).trans hW

  have h₁ := F.hTaylor hl
  have h₂ := F.second hl hz hH
  have h₄ : 0 ≤ T.second T.H := by unfold DayData.second;positivity
  have h₅ : 0 ≤ T.taylor T.H 2 T.expH := by unfold DayData.taylor expH;positivity
  have h₆ : 0 ≤ L.secondPrice u T.δ (L.H u) := by unfold Row.secondPrice;positivity
  have h₇ : 0 ≤ taylorPrice L.H 2 u T.δ (2*T.δ*L.H u) := by unfold taylorPrice;positivity
  unfold Row.zPrice priceH
  gcongr

end DayData
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}


namespace DayData
variable {T : DayData} [NeZero T.N] {u : Finset (ZMod T.N)} {L : Row T.N}


def regular {x : ZMod T.N} (hx : x ∈ ordinarySet u) : Row T.N :=
  ⟨.ordinary,x,available_ne_zero (mem_filter.mp hx).1,by simp [(mem_filter.mp hx).2.1]⟩

theorem active {x : ZMod T.N} (hx : x ∈ ordinarySet u) : (regular hx).active u :=
  ⟨(mem_available.mp (mem_filter.mp hx).1).1,Or.inr (mem_filter.mp hx).2.2⟩

theorem Ready.rawD (F : Ready T u) {x : ZMod T.N} (hx : x ∈ ordinarySet u) :
    rawUCap u x ≤ T.first (T.D+3) := by
  let L := regular hx
  have hl := active hx
  have hp : 0 ≤ d2 (link x) u := by rw [d2_count];positivity
  have hh : d2 (link x) u ≤ T.D := (F.records L hl).1
  have hd := F.positive
  apply le_trans _ (F.first hl (show 0 ≤ d2 (link x) u + 3 by positivity)
    (add_le_add hh (le_refl 3)))
  simp only [Row.firstPrice,regular,Row.weight,Row.D,Row.edges,one_mul,pow_one,rawUCap]
  rw [mul_div_assoc]
  gcongr
  nlinarith [mul_nonneg hp hd]

theorem Ready.rawH (F : Ready T u) {x : ZMod T.N} (hx : x ∈ ordinarySet u) :
    rawZCap u x ≤ T.second T.H := by
  let L := regular hx
  have hl := active hx
  have hp : 0 ≤ L.H u := by rw [L.H_count];positivity
  have hh := (F.records L hl).2.1
  have hd := F.positive
  apply le_trans _ (F.second hl hp hh)
  change 5*(T.N:ℝ)/2 * L.H u/((available u).card:ℝ)^2 ≤ _
  unfold Row.secondPrice
  have he : L.weight = 1 := rfl
  rw [he,one_mul,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [mul_nonneg (Nat.cast_nonneg T.N) hp,
    mul_nonneg (Nat.cast_nonneg T.N) (mul_nonneg hp hd)]

end DayData
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace DayData
variable {T : DayData} [NeZero T.N] {u : Finset (ZMod T.N)} {L : Row T.N}


private theorem divCompare {U V q n : ℝ}
    (hq : 0 < q) (hqn : q ≤ n) (hU : 0 ≤ U) (hUV : U ≤ V) :
    U / n ≤ V / q :=
  (div_le_div_of_nonneg_right hUV (hq.le.trans hqn)).trans
    (div_le_div_of_nonneg_left (hU.trans hUV) hq hqn)

private theorem divSqCompare {U V q n : ℝ}
    (hq : 0 < q) (hqn : q ≤ n) (hU : 0 ≤ U) (hUV : U ≤ V) :
    U / n^2 ≤ V / q^2 :=
  divCompare (pow_pos hq 2) (pow_le_pow_left₀ hq.le hqn 2) hU hUV

private theorem mul3Compare {U V w : ℝ} (hw : 0 ≤ w) (hU : 0 ≤ U) (hUV : U ≤ V) :
    w * U ≤ (3*w) * V :=
  (mul_le_mul_of_nonneg_left hUV hw).trans <|
    mul_le_mul_of_nonneg_right (by linarith) (hU.trans hUV)

private theorem numOrdinaryCompare {d D u U z Z δ : ℝ}
    (hd : d ≤ D) (hu : u ≤ U) (hz : z ≤ Z)
    (hD : 0 ≤ D) (hu0 : 0 ≤ u) (hδ : 0 ≤ δ)
    : d*u+z*δ ≤ D*U+Z*δ :=
  add_le_add (mul_le_mul hd hu hu0 hD) (mul_le_mul_of_nonneg_right hz hδ)

private theorem scalarOrdinaryD
    {r q fac b B m M d D p P z Z δ c C : ℝ}
    (hq : 0 < q) (hqr : q ≤ r) (hfac : 0 ≤ fac)
    (hb0 : 0 ≤ b) (hbb : b ≤ B) (hm0 : 0 ≤ m) (hmm : m ≤ M)
    (hd0 : 0 ≤ d) (hdd : d ≤ D) (hp0 : 0 ≤ p) (hpp : p ≤ P)
    (hz0 : 0 ≤ z) (hzz : z ≤ Z) (hδ : 0 ≤ δ)
    (hc0 : 0 ≤ c) (hcc : c ≤ C) :
    fac*(b+m/r^2) + (d*p+z*δ)/r + 2*c/r ≤
      3*fac*(B+M/q^2) + 3*(D*P+Z*δ)/q + 2*C/q := by
  have hr := hq.trans_le hqr
  have hmid0 : 0 ≤ d*p+z*δ := by positivity
  have hmid := numOrdinaryCompare hdd hpp hzz (hd0.trans hdd) hp0 hδ
  have hmid' := hmid0.trans hmid
  have a := mul3Compare hfac
    (show 0 ≤ b+m/r^2 by positivity)
    (add_le_add hbb (divSqCompare hq hqr hm0 hmm))
  have e : (d*p+z*δ)/r ≤ 3*(D*P+Z*δ)/q :=
    (divCompare hq hqr hmid0 hmid).trans <|
      div_le_div_of_nonneg_right (by linarith) hq.le
  have f : 2*c/r ≤ 2*C/q :=
    divCompare hq hqr (by positivity) (mul_le_mul_of_nonneg_left hcc (by norm_num))
  exact add_le_add (add_le_add a e) f

private theorem scalarOrdinaryH
    {r q fac fac2 b B d D p P z Z δ e c C w : ℝ}
    (hq : 0 < q) (hqr : q ≤ r) (hfac : 0 ≤ fac) (hfac2 : 0 ≤ fac2)
    (hb0 : 0 ≤ b) (hbb : b ≤ B)
    (hd0 : 0 ≤ d) (hdd : d ≤ D) (hp0 : 0 ≤ p) (hpp : p ≤ P)
    (hz0 : 0 ≤ z) (hzz : z ≤ Z) (hδ : 0 ≤ δ) (he : 0 ≤ e)
    (hc0 : 0 ≤ c) (hcc : c ≤ C) (hw : 0 ≤ w) :
    fac*(b+(d*(w/r)+4*δ)/r^2) + fac2*(d*p+(z+6)*e)/r^2 + 2*c/r ≤
      3*fac*(B+(D*(w/q)+4*δ)/q^2) + 3*fac2*(D*P+(Z+6)*e)/q^2 + 2*C/q := by
  have hr := hq.trans_le hqr
  have hm : d*(w/r) ≤ D*(w/q) :=
    mul_le_mul hdd (divCompare hq hqr hw le_rfl) (by positivity) (hd0.trans hdd)
  have hv := divSqCompare hq hqr
    (show 0 ≤ d*(w/r)+4*δ by positivity) (add_le_add hm (le_refl (4*δ)))
  have a := mul3Compare hfac
    (show 0 ≤ b+(d*(w/r)+4*δ)/r^2 by positivity) (add_le_add hbb hv)
  have hmid0 : 0 ≤ d*p+(z+6)*e := by positivity
  have hmid := numOrdinaryCompare hdd hpp (add_le_add hzz (le_refl 6))
    (hd0.trans hdd) hp0 he
  have hmid' := hmid0.trans hmid
  have a' : fac2*(d*p+(z+6)*e)/r^2 ≤ 3*fac2*(D*P+(Z+6)*e)/q^2 :=
    divSqCompare hq hqr (by positivity) (mul3Compare hfac2 hmid0 hmid)
  have f : 2*c/r ≤ 2*C/q :=
    divCompare hq hqr (by positivity) (mul_le_mul_of_nonneg_left hcc (by norm_num))
  exact add_le_add (add_le_add a a') f

set_option maxHeartbeats 750000 in
theorem Ready.ordinaryD (F : Ready T u) {x : ZMod T.N} (hx : x ∈ ordinarySet u) :
    uPrice u T.B T.V T.δ x ≤ T.priceD := by
  let L := regular hx
  have hl := active hx
  have hd := F.positive
  have hm := F.lower
  have hq := F.q
  have hv := F.overlap
  have hD : d2 (link x) u ≤ T.D := (F.records L hl).1
  have hW : ((missed u x).card:ℝ) ≤ T.W := (F.records L hl).2.2.1
  have hu : 0 ≤ d2 (link x) u := by rw [d2_count];positivity
  have hz : 0 ≤ twiceD3 (link x) u := by rw [d3_count];positivity
  have ho : 0 ≤ ordinaryPrice u T.B T.V T.δ := by
    unfold ordinaryPrice tolerance exceptionPrice
    positivity
  have hh := F.ordinary

  have h₁ : uTaylor u T.δ x ≤ T.taylor T.D 1 T.expD := by
    have eqH : (regular hx).H = twiceD3 (link x) := by funext v; rfl
    have eqD : (regular hx).D = d2 (link x) := by funext v; rfl
    have hTaylor := F.dTaylor (L := regular hx) (active hx)
    rw [eqD, eqH] at hTaylor
    simpa only [uTaylor] using hTaylor
  have h₂ := F.rawD hx
  have h₃ : T.V+7*((T.B:ℝ)+2)+3 ≤
      T.V+7*((T.B:ℝ)+2)+3+3*(3*((T.B:ℝ)+2)+2) := by linarith
  have h₆ : 0 ≤ rawUCap u x := by unfold rawUCap;positivity
  have h₇ : 0 ≤ uTaylor u T.δ x := by unfold uTaylor taylorPrice;positivity
  unfold uPrice priceD
  exact scalarOrdinaryD hq hm (sqrt_nonneg _) h₇ h₁ (Nat.cast_nonneg _) hW hu hD ho hh
    (by positivity) h₃ (by positivity) h₆ h₂


set_option maxHeartbeats 750000 in
theorem Ready.ordinaryH (F : Ready T u) {x : ZMod T.N} (hx : x ∈ ordinarySet u) :
    zPrice u T.B T.V T.δ x ≤ T.priceH := by
  let L := regular hx
  have hl := active hx
  have hd := F.positive
  have hm := F.lower
  have hq := F.q
  have hH : twiceD3 (link x) u ≤ T.H := (F.records L hl).2.1
  have hK : ((oppositePairs x u).card:ℝ) ≤ T.K := (F.records L hl).2.2.2
  have hz : 0 ≤ twiceD3 (link x) u := by rw [d3_count];positivity
  have hv := F.overlap
  have ho : 0 ≤ ordinaryPrice u T.B T.V T.δ := by
    unfold ordinaryPrice tolerance exceptionPrice
    positivity
  have hh := F.ordinary

  have h₁ : zTaylor u T.δ x ≤ T.taylor T.H 2 T.expH := by
    have eqH : (regular hx).H = twiceD3 (link x) := by funext v; rfl
    have hTaylor := F.hTaylor (L := regular hx) (active hx)
    rw [eqH] at hTaylor
    simpa only [zTaylor] using hTaylor
  have h₂ := F.rawH hx
  have h₆ : 0 ≤ rawZCap u x := by unfold rawZCap;positivity
  have h₇ : 0 ≤ zTaylor u T.δ x := by unfold zTaylor taylorPrice;positivity
  unfold zPrice priceH
  exact scalarOrdinaryH hq hm (by positivity) (sqrt_nonneg _) h₇ h₁ hz hH ho hh
    (Nat.cast_nonneg _) hK hd (by positivity) h₆ h₂ (by positivity)

end DayData
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}


namespace DayData
variable {T : DayData} [NeZero T.N] {u : Finset (ZMod T.N)} {L : Row T.N}


theorem Ready.capD (F : Ready T u) (hl : L.active u) (C : T.Check j J v e) :
    L.firstPrice u T.δ (3*T.V+fall T.B) ≤ J ∧
      J * L.firstPrice u T.δ (L.H u / (available u).card + T.δ*L.D u) ≤ v := by
  have h := F.overlap
  exact ⟨(F.first hl (by unfold fall;positivity) le_rfl).trans C.Dcap,
    (mul_le_mul_of_nonneg_left (F.firstStep hl) C.jump).trans C.Dvar⟩

theorem Ready.capH (F : Ready T u) (hl : L.active u) (C : T.Check j J v e) :
    L.secondPrice u T.δ (6*T.δ*(available u).card) ≤ J ∧
      J * L.secondPrice u T.δ (2*T.δ*L.H u) ≤ v := by
  have h := F.positive
  exact ⟨(F.second hl (by positivity)
    (mul_le_mul_of_nonneg_left F.upper (by positivity))).trans C.Hcap,
    (mul_le_mul_of_nonneg_left (F.secondStep hl) C.jump).trans C.Hvar⟩

def Ready.budget (F : Ready T u) (C : T.Check j J v e)
    (hl : Paths.LocalRows u T.B T.V T.δ) (hn : (ordinarySet u).Nonempty)
    (ho : ∀ x, ((plusRow u x ∩ minusRow u x).card:ℝ) ≤ T.V) :
    Budget u J v e where
  B := T.B
  δ := T.δ
  V := T.V
  rows := hl
  nonempty := hn
  jump := C.jump
  variance := C.variance
  bias := C.bias
  overlap := fun L _ => ho L.root
  first := fun _ h => F.capD h C
  second := fun _ h => F.capH h C
  prices := fun _ h => ⟨(F.firstError h).trans C.Derr,(F.secondError h).trans C.Herr⟩

def Ready.ordinaryBudget (F : Ready T u) (C : T.Check j J v e)
    (hl : Paths.LocalRows u T.B T.V T.δ) : LocalBudget u J v e where
  B := T.B
  δ := T.δ
  V := T.V
  rows := hl
  jump := C.jump
  variance := C.variance
  bias := C.bias
  first := by
    intro x hx
    have hh := F.capD (active hx) C
    have h : 0 ≤ 3*T.V := mul_nonneg (by norm_num) F.overlap
    constructor
    · apply le_trans _ hh.1
      simp only [firstPrice,Row.firstPrice,regular,Row.weight,one_mul,Row.D,Row.edges]
      gcongr
      exact le_add_of_nonneg_left h
    simpa only [firstPrice,Row.firstPrice,regular,Row.weight,one_mul,Row.D,Row.edges,Row.H]
      using hh.2
  second := by
    intro x hx
    simpa only [secondPrice,Row.secondPrice,regular,Row.weight,one_mul,Row.H,Row.edges]
      using F.capH (active hx) C
  prices := fun _ h => ⟨(F.ordinaryD h).trans C.Derr,(F.ordinaryH h).trans C.Herr⟩
end DayData
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}

instance data_ne : NeZero (data N j B h a R δ).N := ⟨NeZero.ne N⟩

theorem ready (hs : caps B h R j s) (ht : tight j s a) (ha : a ≤ 1)
    (hq : available s ≠ ∅) (C : (data N j B h a R δ).Check j J v e) :
    (data N j B h a R δ).Ready s := by
  obtain ⟨hm,hM⟩ := available_bounds ht hq
  refine ⟨exp_pos _,hm,hM,C.room,Nat.cast_le.mpr hs.2.2.1,
    by simp only [data,overlap];positivity,?_,?_⟩
  · apply le_trans _ C.scale
    simp only [data,Row.r,minimum]
    positivity
  intro L hl
  obtain ⟨hD,hH⟩ := counts hq ht ha L hl
  refine ⟨hD,hH,?_,Nat.cast_le.mpr (hs.2.2.2 L.root).2.1⟩
  exact Nat.cast_le.mpr ((L.missed_count hl).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (doubled hs _)) _))

theorem step (hs : caps B h R j s) (ht : tight j s a) (ha : a ≤ 1)
    (hq : a < log N - 3*time N j) (C : (data N j B h a R δ).Check j J v e) :
    (ordinarySet s).Nonempty ∧ Paths.LocalRows s B (overlap h R) δ ∧ legalSize j s :=
  local_bounds hs ht le_rfl ha hq C.room C.scale C.half

structure Terms (N n B h : ℕ) (a R V J : ℝ) where
  δ : ℕ → ℝ
  jump : ℕ → ℝ
  variance : ℕ → ℝ
  bias : ℕ → ℝ
  small : a ≤ 1
  alive : a < log N - 3*time N n
  positive : 0 < J
  cap : ∀ i < n, jump i ≤ J
  nonneg : ∀ i, 0 ≤ variance i
  error : ∀ i, 0 ≤ bias i
  total : (∑ i ∈ range n, variance i) ≤ V
  check : ∀ i < n, (data N i B h a R (δ i)).Check i (jump i) (variance i) (bias i)

namespace Terms
variable (T : Terms N n B h a R V J)

omit [NeZero N] in
include T in
theorem alive_at {i : ℕ} (hi : i ≤ n) : a < log N - 3*time N i :=
  T.alive.trans_le (by linarith [time_mono N hi])

def control (o : ℕ) (I : ℝ) :
    Control (guard (N := N) B h o R I a) n V J where
  jump := T.jump
  variance := T.variance
  bias := T.bias
  positive := T.positive
  cap := T.cap
  nonneg := T.nonneg
  error := T.error
  total := T.total
  budget := fun _ hi _ hs =>
    (ready hs.1 hs.2.1 T.small (open_set hi.le T.alive hs.2.1) (T.check _ hi)).budget
      (T.check _ hi) (step hs.1 hs.2.1 T.small (T.alive_at hi.le) (T.check _ hi)).2.1
      (step hs.1 hs.2.1 T.small (T.alive_at hi.le) (T.check _ hi)).1 (overlap_at hs.1)
  size := fun _ hi _ hs => (step hs.1 hs.2.1 T.small (T.alive_at hi.le) (T.check _ hi)).2.2
end Terms
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}



namespace Terms
variable (T : Terms N n B h a R V J)

def ordinary (o : ℕ) (I : ℝ) :
    TimeBudget (guard (N := N) B h o R I a) n V J where
  jump := T.jump
  variance := T.variance
  bias := T.bias
  positive := T.positive
  cap := T.cap
  nonneg := T.nonneg
  error := T.error
  total := T.total
  budget := fun _ hi _ hs =>
    (ready hs.1 hs.2.1 T.small (open_set hi.le T.alive hs.2.1) (T.check _ hi)).ordinaryBudget
      (T.check _ hi) (step hs.1 hs.2.1 T.small (T.alive_at hi.le) (T.check _ hi)).2.1

theorem logarithm (o : ℕ) (I : ℝ) : LogControl (T.control o I) where
  jump := fun _ hi _ _ => (T.check _ hi).Lcap
  variance := fun _ hi _ _ => (T.check _ hi).Lvar
  cost := fun _ hi _ hs =>
    (ready hs.1 hs.2.1 T.small (open_set hi.le T.alive hs.2.1) (T.check _ hi)).logarithm.trans
      (T.check _ hi).Lerr

def margin (b : ℝ) := 2*b + ∑ i ∈ range n, T.bias i

theorem begin_chain (S : Scales N n B h a R) (hb : 0 < b) (o : ℕ)
    (he : extend N 0 n (60/N) (T.margin b) ≤ a) :
    Chain N (guard B h o R a a) n (exp (-37*log N)+penalty N V J b) :=
  start S T.alive (T.logarithm o a) hb (Initial.empty (by have := S.large;omega)) he

end Terms
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}

def firstPrice (N : ℕ) (V J b : ℝ) := exp (-37*log N)+penalty N V J b

def renewal {u p y : ℝ} {err : ℕ → ℝ}
    (S : RestartScale N o j B h R I u p y err) (V J : ℝ) :=
  4*N*exp (-(S.b^2)/(4*V+2*S.b*(2*J))) + ∑ i ∈ interval o j, S.ω i * S.e i

inductive Schedule (N B h o : ℕ) (R I : ℝ) : ℕ → ℝ → ℝ → Prop
| initial {n : ℕ} {V J b p : ℝ} (S : Scales N n B h I R)
    (T : Terms N n B h I R V J) (hb : 0 < b)
    (he : extend N 0 n (60/N) (T.margin b) ≤ I)
    (hp : firstPrice N V J b ≤ p) : Schedule N B h o R I n I p
| renew {n j : ℕ} {V J b p p' u y a V' J' : ℝ}
    (previous : Schedule N B h o R I (o+j) u p)
    (T : Terms N (o+j) B h u R V J)
    (S : RestartScale N o j B h R I u p y T.bias)
    (A : Scales N n B h a R) (Z : Terms N n B h a R V' J')
    (hb : 0 < b) (hj : o+j ≤ n) (hj' : 0 < j) (ha : u ≤ a) (hn : 0 ≤ y)
    (he : extend N (o+j) (n-(o+j)) (update N o j I (Z.margin b) y) (Z.margin b) ≤ a)
    (hp : p + renewal S V J + firstPrice N V' J' b ≤ p') :
    Schedule N B h o R I n a p'

theorem Schedule.build (H : Schedule N B h o R I n a p) :
    Chain N (guard B h o R I a) n p := by
  induction H with
  | initial S T hb he hp => exact (T.begin_chain S hb o he).loosen hp
  | renew previous T S A Z hb hj hj' ha hn he hp ih =>
    let F := RestartScale.build ih (T.ordinary o I) S
    exact (advance A Z.alive ih F (Z.logarithm o I) hb hj hj' ha hn he).loosen hp

def satisfies (N n : ℕ) (U : Config) (p : ℝ) :=
  Schedule N U.B U.h U.o U.R U.I n U.a p
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Protected Filter Paths Auxiliary.Witness
noncomputable section

theorem bennett_of_schedules
    (r p d : ℕ → ℝ) (U : ℕ → Config)
    (depth M : ℕ → ℕ) (C b δ : ℕ → ℝ) (w : ℕ → ℕ)
    (z : ℕ → ℝ) (hz : Tendsto z atTop (nhds 0))
    (price : ℕ → ℝ) (hprice : Tendsto price atTop (nhds 0))
    (hr : ∀ᶠ k in atTop, 0 ≤ r k)
    (hsmall : Tendsto (fun k => r k / Real.log (parameter k)) atTop (nhds 0))
    (hscale : ∀ᶠ k in atTop, 0 < p k ∧ d k = 3*(cutoff r k : ℝ)*p k ∧
      Real.log (1+d k) ≤ 2*r k)
    (hsize : ∀ᶠ k in atTop, 4 * (Fintype.card (Residues k) : ℝ)^2 ≤ M k)
    (hdays : ∀ᶠ k in atTop, Day.satisfies (2*(k+1)) (cutoff r k) (U k) (price k))
    (hfinal : ∀ᶠ k in atTop, ∃ S : FinalScale (2*(k+1)) (cutoff r k)
      (w k) (M k) (depth k) (U k) (p k) (d k) (b k) (δ k) (C k) (price k) (z k),
      ∃ B, Walk.Cylinder (2*(k+1)) (cutoff r k) (depth k) (U k) (d k) B ∧
        Walk.scalar (2*(k+1)) (cutoff r k) (M k) (depth k) (U k)
          (d k) (C k) (S.power+1) B ≤ 1/(16*d k)) :
    Bennett := by
  refine bennett_of_numbers r p d U depth M C b δ w z hz price hprice hr hsmall hscale
    hsize ?_ hfinal
  filter_upwards [hdays] with k hk
  exact Day.Schedule.build hk

end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}

structure Term (E x : ℝ) : Prop where
  nonneg : 0 ≤ x
  cap : x ≤ exp E

theorem small (h : 1000 ≤ μ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1000) : Term μ x :=
  ⟨hx,by linarith [add_one_le_exp μ]⟩

theorem natural (h : (j:ℝ) ≤ exp E) : Term E (j:ℝ) := ⟨by positivity,h⟩

theorem exponential (E : ℝ) : Term E (exp E) := ⟨(exp_pos _).le,le_rfl⟩

theorem Term.weak (h : Term E₀ x₀) (he : E₀ ≤ E) : Term E x₀ :=
  ⟨h.nonneg,h.cap.trans (exp_le_exp.mpr he)⟩

theorem Term.mul (h : Term E₀ x₀) (g : Term E₁ x₁) : Term (E₀+E₁) (x₀*x₁) := by
  refine ⟨mul_nonneg h.nonneg g.nonneg,?_⟩
  rw [exp_add]
  exact mul_le_mul h.cap g.cap g.nonneg (exp_pos _).le

theorem Term.div (h : Term E₀ x₀) (g : exp E₁ ≤ x₁) : Term (E₀-E₁) (x₀/x₁) := by
  have hp := (exp_pos _).trans_le g
  refine ⟨div_nonneg h.nonneg hp.le,?_⟩
  rw [exp_sub]
  exact (div_le_div_of_nonneg_right h.cap hp.le).trans (div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) g)

theorem Term.reduce (h : Term E₀ x₀) (g : 1 ≤ x₁) : Term E₀ (x₀/x₁) :=
  ⟨div_nonneg h.nonneg (by linarith),(div_le_self h.nonneg g).trans h.cap⟩

theorem Term.sq (h : Term E₀ x₀) : Term (2*E₀) (x₀^2) := by
  simpa only [two_mul,pow_two] using h.mul h

theorem Term.sum (h : Term E₀ x₀) (g : Term E₁ x₁)
    (ha : E₀+1 ≤ E) (hb : E₁+1 ≤ E) : Term E (x₀+x₁) := by
  have hle := (h.weak (show E₀ ≤ E-1 by linarith)).cap
  have hge := (g.weak (show E₁ ≤ E-1 by linarith)).cap
  refine ⟨add_nonneg h.nonneg g.nonneg,?_⟩
  rw [show exp E = exp (E-1)*exp 1 by rw [← exp_add];ring_nf]
  nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos (E-1)).le]

theorem lower_sq (h : exp E ≤ x₀) : exp (2*E) ≤ x₀^2 := by
  rw [two_mul,exp_add,sq]
  exact mul_self_le_mul_self (exp_pos _).le h

theorem theta {T : DayData} (h : exp (L+t-μ) ≤ T.q) (hq : Term (L+10*μ) T.Y)
    (hr : 20*μ ≤ t) (hm : 1000 ≤ μ) : exp (L+t-2*μ) ≤ T.q-T.Y := by
  have hh : Term (L+t-μ) (exp (L+t-2*μ)+T.Y) :=
    (exponential _).sum hq (by linarith) (by linarith)
  exact le_sub_iff_add_le.mpr (hh.cap.trans h)

end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}

structure Regime (T : DayData) (L t μ : ℝ) : Prop where
  large : 1000 ≤ μ
  late : 5000*μ ≤ t
  early : t ≤ L
  volume : (T.N:ℝ) = exp (2*L)
  root : √(T.N:ℝ) = exp L
  lower : exp (L+t-μ) ≤ T.q
  upper : Term (L+t+μ) T.Q
  rep : Term (10*μ) (T.B:ℝ)
  overlap : Term (10*μ) T.V
  excluded : Term (L+10*μ) T.Y
  defect : Term (t+10*μ) T.K
  rejected : Term (t+10*μ) T.W
  degree : Term (t+5*μ) T.D
  pairs : Term (2*t+5*μ) T.H
  frac : Term (-L+5*μ) T.δ

variable {T : DayData}
namespace Regime
variable (F : Regime T L t μ)

include F

theorem num : Term (2*L) (T.N:ℝ) := by rw [F.volume];exact exponential _
theorem sqr : Term L (√(T.N:ℝ)) := by rw [F.root];exact exponential _
theorem ordinary_low : exp (L+t-2*μ) ≤ T.q-T.Y :=
  theta F.lower F.excluded (by linarith only [F.large,F.late,F.early]) F.large

theorem birth : Term (t-L+12*μ) T.expD :=
  (F.pairs.div F.lower).sum (F.frac.mul F.degree) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])

theorem death : Term (2*t-L+12*μ) T.expH :=
  (((small F.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul F.frac).mul F.pairs).weak (by linarith only [F.large,F.late,F.early])

theorem repeats : Term (12*μ) ((T.B:ℝ)+2) :=
  F.rep.sum (small F.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])

theorem loss : Term (16*μ) (fall T.B) := by
  have h : Term (15*μ) (16*((T.B:ℝ)+2)+8) :=
    ((small F.large (by norm_num : (0:ℝ) ≤ 16) (by norm_num)).mul F.repeats).sum (small F.large (by norm_num : (0:ℝ) ≤ 8) (by norm_num)) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  exact ((small F.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).mul h).weak (by linarith only [F.large,F.late,F.early])

theorem deviation : Term (-t+16*μ) T.tol := by
  have h : Term (14*μ) (T.V+7*((T.B:ℝ)+2)) :=
    F.overlap.sum ((small F.large (by norm_num : (0:ℝ) ≤ 7) (by norm_num)).mul F.repeats) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  have h' : Term (15*μ) (T.V+7*((T.B:ℝ)+2)+7) := h.sum (small F.large (by norm_num : (0:ℝ) ≤ 7) (by norm_num)) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  exact ((F.sqr.mul h').div F.lower).weak (by linarith only [F.large,F.late,F.early])

theorem outside : Term (-t+17*μ) T.offset :=
  ((F.excluded.mul (F.sqr.mul F.frac)).div F.ordinary_low).weak (by linarith only [F.large,F.late,F.early])

theorem center : Term (-t+19*μ) T.ordinary :=
  ((small F.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul F.deviation).sum F.outside (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])

end Regime
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
variable {T : DayData}
namespace Regime
variable (F : Regime T L t μ)
include F

theorem first {y u : ℝ} (hy : Term u y) (hu : t-L+10*μ ≤ u) :
    Term (-t+u+6*μ) (T.first y) := by
  have ha : Term (u+μ) (y+T.D*T.δ) := hy.sum (F.degree.mul F.frac)
    (by linarith only [F.large]) (by linarith only [F.large,hu])
  unfold DayData.first
  rw [pow_one]
  exact (((small F.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).mul F.sqr).mul (((small F.large (by norm_num : (0:ℝ) ≤ 8) (by norm_num)).mul ha).div F.lower)).sum
    ((small F.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).div F.root.ge) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,hu])

theorem second {y u : ℝ} (hy : Term u y) (hu : 2*t-L+10*μ ≤ u) :
    Term (-2*t+u+6*μ) (T.second y) := by
  have ha : Term (u+μ) (y+T.H*T.δ) := hy.sum (F.pairs.mul F.frac)
    (by linarith only [F.large]) (by linarith only [F.large,hu])
  exact (((small F.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).mul (F.num.reduce (by norm_num : (1:ℝ) ≤ 2))).mul
    (((small F.large (by norm_num : (0:ℝ) ≤ 8) (by norm_num)).mul ha).div (lower_sq F.lower))).weak (by linarith only [F.large,F.late,F.early])

theorem firstCap : Term (-t+25*μ) (T.first (3*T.V+fall T.B)) := by
  have ha : Term (18*μ) (3*T.V+fall T.B) :=
    ((small F.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).mul F.overlap).sum F.loss (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  exact (F.first ha (by linarith only [F.large,F.late,F.early])).weak (by linarith only [F.large,F.late,F.early])

theorem secondCap : Term (-t+25*μ) (T.second (6*T.δ*T.Q)) := by
  have ha : Term (t+12*μ) (6*T.δ*T.Q) :=
    (((small F.large (by norm_num : (0:ℝ) ≤ 6) (by norm_num)).mul F.frac).mul F.upper).weak (by linarith only [F.large,F.late,F.early])
  exact (F.second ha (by linarith only [F.large,F.late,F.early])).weak (by linarith only [F.large,F.late,F.early])

theorem firstMean : Term (-L+18*μ) (T.first T.expD) :=
  (F.first F.birth (by linarith only [F.large,F.late,F.early])).weak (by linarith only [F.large,F.late,F.early])

theorem secondMean : Term (-L+18*μ) (T.second T.expH) :=
  (F.second F.death (by linarith only [F.large,F.late,F.early])).weak (by linarith only [F.large,F.late,F.early])

theorem firstRaw : Term (18*μ) (T.first (T.D+3)) := by
  have ha : Term (t+12*μ) (T.D+3) := F.degree.sum (small F.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  exact (F.first ha (by linarith only [F.large,F.late,F.early])).weak (by linarith only [F.large,F.late,F.early])

theorem secondRaw : Term (18*μ) (T.second T.H) := by
  have ha : Term (2*t+12*μ) T.H := F.pairs.weak (by linarith only [F.large,F.late,F.early])
  exact (F.second ha (by linarith only [F.large,F.late,F.early])).weak (by linarith only [F.large,F.late,F.early])

end Regime
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
variable {T : DayData}
namespace Regime
variable (F : Regime T L t μ)
include F

theorem taylorD : Term (-3*L+21*μ) (T.taylor T.D 1 T.expD) := by
  have ha : Term (-2*L+14*μ) (T.expD/T.q + T.D/T.q*T.δ) :=
    (F.birth.div F.lower).sum ((F.degree.div F.lower).mul F.frac) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  unfold DayData.taylor
  rw [pow_one]
  exact (((small F.large (by norm_num : (0:ℝ) ≤ 12) (by norm_num)).mul F.frac).mul ha).weak (by linarith only [F.large,F.late,F.early])

theorem taylorH : Term (-4*L+22*μ) (T.taylor T.H 2 T.expH) := by
  have ha : Term (-3*L+15*μ) (T.expH/T.q^2 + T.H/T.q^2*T.δ) :=
    (F.death.div (lower_sq F.lower)).sum ((F.pairs.div (lower_sq F.lower)).mul F.frac)
      (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  exact (((small F.large (by norm_num : (0:ℝ) ≤ 12) (by norm_num)).mul F.frac).mul ha).weak (by linarith only [F.large,F.late,F.early])

theorem uDefect : Term (17*μ) (T.V+7*((T.B:ℝ)+2)+3+3*(3*((T.B:ℝ)+2)+2)) := by
  have h : Term (14*μ) (T.V+7*((T.B:ℝ)+2)) :=
    F.overlap.sum ((small F.large (by norm_num : (0:ℝ) ≤ 7) (by norm_num)).mul F.repeats) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  have h' : Term (15*μ) (T.V+7*((T.B:ℝ)+2)+3) := h.sum (small F.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  have hl : Term (15*μ) (3*((T.B:ℝ)+2)+2) := ((small F.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).mul F.repeats).sum (small F.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  exact h'.sum ((small F.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).mul hl) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])

theorem uCost : Term (-L-t+30*μ) T.priceD := by
  have hl : Term (-2*L-t+22*μ) (T.taylor T.D 1 T.expD + T.W/T.q^2) :=
    F.taylorD.sum (F.rejected.div (lower_sq F.lower)) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  have hh : Term (25*μ) (T.D*T.ordinary +
      (T.V+7*((T.B:ℝ)+2)+3+3*(3*((T.B:ℝ)+2)+2))*(√(T.N:ℝ)*T.δ)) :=
    (F.degree.mul F.center).sum (F.uDefect.mul (F.sqr.mul F.frac)) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  have h := (((small F.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).mul F.sqr).mul hl).sum (E := -L-t+29*μ) (((small F.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).mul hh).div F.lower)
    (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  exact h.sum (((small F.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul F.firstRaw).div F.lower) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])

end Regime
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree

namespace Response.SumFree
open Finset Classical Real Protected Paths
noncomputable section
namespace Auxiliary.Witness
variable {N : ℕ} [NeZero N] {G P : ℕ → Finset (ZMod N) → Prop}
  {n j o : ℕ} {V J b a I : ℝ}

namespace Day
variable {s : Finset (ZMod N)} {x : ZMod N} {B h : ℕ} {R δ p y E v e : ℝ}
namespace Rates
variable {L t r μ x₀ x₁ x₂ E₀ E₁ E₂ : ℝ}
variable {T : DayData}
namespace Regime
variable (F : Regime T L t μ)
include F

theorem zCost : Term (-L-t+32*μ) T.priceH := by
  have ho : Term (14*μ) (16*((T.B:ℝ)+2)+8) :=
    ((small F.large (by norm_num : (0:ℝ) ≤ 16) (by norm_num)).mul F.repeats).sum (small F.large (by norm_num : (0:ℝ) ≤ 8) (by norm_num)) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  have hi := (F.pairs.mul (ho.div F.lower)).sum (E := t-L+21*μ)
    ((small F.large (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).mul F.frac) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  have hl := F.taylorH.sum (E := -3*L-t+24*μ) (hi.div (lower_sq F.lower)) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  have hk := F.defect.sum (E := t+11*μ) (small F.large (by norm_num : (0:ℝ) ≤ 6) (by norm_num)) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  have hh := (F.pairs.mul F.center).sum (E := t+25*μ) (hk.mul (F.sqr.mul F.frac))
    (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  have h := (((small F.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).mul (F.num.reduce (by norm_num : (1:ℝ) ≤ 2))).mul hl).sum
    (E := -L-t+30*μ) ((((small F.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).mul F.sqr).mul hh).div (lower_sq F.lower)) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  exact h.sum (((small F.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul F.secondRaw).div F.lower) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])

theorem correction : Term (-2*L+μ) (3/(2*T.N)) := by
  have h : exp (2*L) ≤ 2*T.N := F.volume.ge.trans (by nlinarith)
  exact ((small F.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).div h).weak (by linarith only [F.large,F.late,F.early])

theorem logCost : Term (-L-t+25*μ) T.priceLog := by
  have h := F.deviation.sum (E := -t+18*μ) F.outside (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  have h' := ((small F.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul F.frac.sq).sum (E := -L-t+21*μ) (h.div F.root.ge) (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  exact h'.sum F.correction (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])

theorem logBound (hj : Term (L+μ) (j:ℝ)) :
    Term (-L+10*μ) (logCap T.N j T.δ) := by
  have h := (((small F.large (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).mul hj).div F.volume.ge).sum (E := -L+5*μ) F.correction (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])
  exact ((small F.large (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul F.frac).sum h (by linarith only [F.large,F.late,F.early]) (by linarith only [F.large,F.late,F.early])

end Regime
end Rates
end Day
end Auxiliary.Witness
end
end Response.SumFree
