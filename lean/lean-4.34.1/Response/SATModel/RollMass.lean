module

public import Response.SATModel.Peg
@[expose] public section

noncomputable section
namespace Response.SATModel.Field.Mesh
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology

theorem batch_swap (u v : Table) (f : Slot → Slot → ℝ) :
    (pack u).total (fun i => (pack v).total (f i)) =
      (pack v).total (fun j => (pack u).total (fun i => f i j)) := by
  induction u with
  | nil =>
    change 0 = (pack v).total (fun _ => 0)
    rw [Batch.constants,mul_zero]
  | cons p l ih =>
    change (p.2:ℝ)*(pack v).total (f p) + (pack l).total _ =
      (pack v).total (fun j => (p.2:ℝ)*f p j + (pack l).total (fun i => f i j))
    rw [ih,Batch.add,mul_comm,←Batch.scale]
    simp only [mul_comm (f p _)]

def roll (l : Table) (v : ℕ → ℝ) (f : ℕ → ℝ) (j : ℕ) : ℝ :=
  (pack l).total (fun s => fetch f s.1 j * v s.1) / purse l

def plain (l : Table) := roll l (fun _ => 1)
def marked (l : Table) := roll l Nat.cast
def indexMark (f : ℕ → ℝ) (n : ℕ) := f n * n

theorem fetch_twice (f : ℕ → ℝ) (i j k : ℕ) :
    fetch (fetch f i) j k = fetch f (i+j) k := by
  unfold fetch
  split_ifs <;> first | rfl | omega | exact congrArg f (by omega)

theorem fetch_roll (l : Table) (v f : ℕ → ℝ) (i j : ℕ) :
    fetch (roll l v f) i j = roll l v (fetch f i) j := by
  unfold roll
  by_cases h : i ≤ j
  · simp only [fetch,h,ite_true]
    congr 2;funext u
    split_ifs <;> first | rfl | omega | congr 2;omega
  · simp only [fetch,h,ite_false]
    have hn (u : Slot) : ¬ i ≤ j-u.1 := by omega
    simp only [hn,ite_false,ite_self,mul_zero,zero_mul,Batch.constants,zero_div]

theorem roll_twice (l : Table) (v w f : ℕ → ℝ) (j : ℕ) :
    roll l v (roll l w f) j =
      (pack l).total (fun i => (pack l).total (fun k =>
        fetch f (i.1+k.1) j * w k.1 * v i.1)) / purse l / purse l := by
  rw [roll]
  simp_rw [fetch_roll,roll,fetch_twice,div_mul_eq_mul_div,←Batch.scale]
  simp only [div_eq_mul_inv,Batch.scale]


theorem mark_roll (l : Table) (f : ℕ → ℝ) (j : ℕ) :
    indexMark (plain l f) j = marked l f j + plain l (indexMark f) j := by
  simp only [indexMark,plain,marked,roll,mul_one]
  rw [div_mul_eq_mul_div,←Batch.scale,←add_div,←Batch.add]
  congr 2;funext s
  unfold fetch
  split
  next h =>
    rw [indexMark,Nat.cast_sub h]
    ring
  next => ring

theorem roll_swap (l : Table) (v w f : ℕ → ℝ) :
    roll l v (roll l w f) = roll l w (roll l v f) := by
  funext j
  rw [roll_twice,roll_twice,batch_swap]
  congr 3; funext s
  congr 1; funext t
  rw [Nat.add_comm,mul_right_comm]

theorem roll_scale (l : Table) (v f : ℕ → ℝ) (t : ℝ) :
    roll l v (fun n => f n * t) = fun n => roll l v f n * t := by
  funext j
  have hs (i : ℕ) : fetch (fun n => f n*t) i j = fetch f i j*t := by
    unfold fetch;split <;> simp
  simp_rw [roll,hs,mul_right_comm _ t, Batch.scale,div_mul_eq_mul_div]

theorem plain_word {l : Table} (h : 0 < purse l) (n : ℕ) :
    point (word (law l h) (n+1)) = plain l (point (word (law l h) n)) := by
  funext j
  rw [word,peg_product]
  simp only [plain,roll,mul_one]

theorem word_mark {l : Table} (h : 0 < purse l) (n : ℕ) :
    indexMark (point (word (law l h) (n+1))) =
      fun j => marked l (point (word (law l h) n)) j * ((n:ℝ)+1) := by
  induction n with
  | zero =>
    have hz : indexMark (point (word (law l h) 0)) = fun _ => 0 := by
      funext j
      have hv : (fullValue : UnitInterval) = position 0 := Subtype.ext (pow_zero _).symm
      simp [indexMark,word,point,hv,peg,position_inj.eq_iff]
      intro hj
      simp [hj]
    funext j
    rw [plain_word,mark_roll,hz]
    simp [plain,roll,fetch,Batch.constants]
  | succ n ih =>
    funext j
    rw [plain_word,mark_roll,ih]
    unfold plain marked
    rw [roll_scale,plain_word,plain,roll_swap]
    push_cast
    ring
#print axioms word_mark
end Response.SATModel.Field.Mesh
