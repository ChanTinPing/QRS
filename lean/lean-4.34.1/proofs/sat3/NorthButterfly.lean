module

public import NorthBatch
public import NorthBytes
@[expose] public section
open Response.SATSign.Middle.NorthFinite.Pack
open Response.SATSign.Middle.NorthFinite.Pack.Batch
namespace NorthCert.Sym
set_option maxRecDepth 1500
set_option maxHeartbeats 180000
set_option exponentiation.threshold 2500

theorem pick_or (x y i : ℕ) : pick (x ||| y) i = (pick x i ||| pick y i) := by
  simp only [pick,←binary_read_eq_digit]
  change (((x ||| y) >>> (64*i))%(2^64)) = (((x >>> (64*i))%(2^64)) ||| ((y >>> (64*i))%(2^64)))
  rw [Nat.shiftRight_or_distrib,Nat.or_mod_two_pow]

theorem pick_and (x y i : ℕ) : pick (x &&& y) i = (pick x i &&& pick y i) :=
  digit_and 64 x y i

theorem pick_full (x i : ℕ) : (pick x i &&& (2^64-1)) = pick x i := by
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_mod _ _

theorem pick_lower (x d i : ℕ) : pick (x >>> (64*d)) i = pick x (i+d) := by
  simp only [pick,←binary_read_eq_digit]
  change (((x >>> (64*d)) >>> (64*i))%(2^64)) = (x >>> (64*(i+d)))%(2^64)
  rw [←Nat.shiftRight_add,show 64*(i+d)=64*d+64*i by omega]

theorem pick_higher (x d i : ℕ) (h : d≤i) : pick (x <<< (64*d)) i = pick x (i-d) := by
  have hh := pick_lower (x <<< (64*d)) d (i-d)
  rw [show i-d+d=i by omega,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,
    Nat.mul_div_cancel _ (Nat.pow_pos (by decide))] at hh
  simpa only [Nat.shiftLeft_eq] using hh.symm

structure Step where
  d : ℕ
  copy : ℕ
  lower : ℕ
  higher : ℕ

def Step.eval (s : Step) (x : ℕ) : ℕ :=
  (x &&& s.copy) ||| ((x >>> (64*s.d)) &&& s.lower) ||| ((x <<< (64*s.d)) &&& s.higher)

def Step.route (s : Step) (i : ℕ) : ℕ :=
  if pick s.copy i = 2^64-1 then i else if pick s.lower i = 2^64-1 then i+s.d else i-s.d

def Step.valid (s : Step) (i : ℕ) : Bool :=
  decide ((pick s.copy i=2^64-1 ∧ pick s.lower i=0 ∧ pick s.higher i=0) ∨
    (pick s.copy i=0 ∧ pick s.lower i=2^64-1 ∧ pick s.higher i=0) ∨
    (pick s.copy i=0 ∧ pick s.lower i=0 ∧ pick s.higher i=2^64-1 ∧ s.d≤i))

theorem Step.eq (s : Step) (x i : ℕ) (h : s.valid i) :
    pick (s.eval x) i = pick x (s.route i) := by
  simp only [Step.valid,decide_eq_true_eq] at h
  simp only [Step.eval,Step.route,pick_or,pick_and]
  have ne : (0:ℕ)≠2^64-1 := by decide
  rcases h with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c,d⟩
  · simp only [a,b,c,pick_full,Nat.and_zero,Nat.or_zero,ite_true]
  · simp only [a,b,c,pick_full,Nat.and_zero,Nat.zero_or,Nat.or_zero,ne,ite_false,ite_true,pick_lower]
  · simp only [a,b,c,pick_full,Nat.and_zero,Nat.zero_or,ne,ite_false,pick_higher _ _ _ d]

def applyPlan : List Step → ℕ → ℕ
  | [], x => x
  | s::ss, x => s.eval (applyPlan ss x)

def checks : List Step → ℕ → ℕ → Bool
  | [], i,j => decide (i=j)
  | s::ss, i,j => s.valid i && checks ss (s.route i) j

theorem checks_eq {ss : List Step} {i j : ℕ} (h : checks ss i j) (x : ℕ) :
    pick (applyPlan ss x) i = pick x j := by
  induction ss generalizing i with
  | nil => simp only [checks,decide_eq_true_eq] at h; rw [applyPlan,h]
  | cons s ss ih =>
    simp only [checks,Bool.and_eq_true] at h
    rw [applyPlan,s.eq _ _ h.1,ih h.2]

def tileD (d k : ℕ) : List ℕ → ℕ
  | [] => 0
  | z::zs => ((z >>> (64*(d*k))) % 2^(64*d)) + (tileD d k zs <<< (64*d))

def tile := tileD 32

theorem extract (z k i d : ℕ) (hi : i<d) :
    pick (z%2^(64*d)+(k <<< (64*d))) i = pick z i := by
  have h : ((2:ℕ)^64) ^ (i+1) ∣ (2:ℕ)^(64*d) := by
    rw [←pow_mul]
    exact pow_dvd_pow 2 (by omega)
  have hmod : (z%2^(64*d)+(k <<< (64*d)))%((2^64)^(i+1))=z%((2^64)^(i+1)) := by
    rw [Nat.shiftLeft_eq,Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h k),
      Nat.add_zero,Nat.mod_mod,Nat.mod_mod_of_dvd _ h]
  rw [pow_succ ((2:ℕ)^64) i] at hmod
  have hh := congrArg (fun t=>t/((2:ℕ)^64)^i) hmod
  exact (Nat.mod_mul_right_div_self _ (((2:ℕ)^64)^i) (2^64)).symm.trans
    (hh.trans (Nat.mod_mul_right_div_self _ (((2:ℕ)^64)^i) (2^64)))

theorem unpack (z k d : ℕ) :
    ((z%2^d+(k <<< d)) >>> d) = k := by
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,
    Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.pow_pos (by decide))),zero_add]

theorem tileD_pick (d k : ℕ) (zs : List ℕ) (i j : ℕ) (hi : i<zs.length) (hj : j<d) :
    pick (tileD d k zs) (d*i+j) = pick zs[i] (d*k+j) := by
  induction zs generalizing i with
  | nil => simp at hi
  | cons z zs ih =>
    cases i with
    | zero =>
      rw [Nat.mul_zero,zero_add,List.getElem_cons_zero,tileD]
      rw [extract _ _ _ d hj,pick_lower,add_comm j]
    | succ i =>
      have hh := ih i (Nat.lt_of_succ_lt_succ hi)
      rw [tileD,List.getElem_cons_succ,Nat.mul_succ,add_right_comm (d*i) d j,←pick_lower]
      rw [unpack]
      exact hh

theorem tile_pick (k : ℕ) (zs : List ℕ) (i j : ℕ) (hi : i<zs.length) (hj : j<32) :
    pick (tile k zs) (32*i+j) = pick zs[i] (32*k+j) :=
  tileD_pick 32 k zs i j hi hj
end NorthCert.Sym
