module

public import Response.SATModel.RollMass
@[expose] public section

noncomputable section
namespace Response.SATModel.Field.Mesh
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology

theorem summed_batch {f : ℕ → Slot → ℝ} {F : Slot → ℝ}
    (h : ∀ i, HasSum (fun n => f n i) (F i)) (l : Table) :
    HasSum (fun n => (pack l).total (f n)) ((pack l).total F) := by
  induction l with
  | nil => exact hasSum_zero
  | cons p l ih => exact ((h p).mul_left (p.2:ℝ)).add ih

theorem marked_sum {l : Table} (h : 0 < purse l) {d : ℝ} (hd : 0 ≤ d) (j : ℕ) :
    HasSum (fun n => ER.poissonMass d n * marked l (point (word (law l h) n)) j)
      (marked l (point (arm d (law l h))) j) := by
  have hh (i : Slot) : HasSum (fun n => ER.poissonMass d n *
      (fetch (point (word (law l h) n)) i.1 j * i.1))
      (fetch (point (arm d (law l h))) i.1 j * i.1) := by
    simp only [fetch]
    split
    next =>
      simpa only [mul_assoc] using ((peg_mixed (law l h) hd (j-i.1)).mul_right (i.1:ℝ))
    next => simp
  apply ((summed_batch (f:=fun n i => ER.poissonMass d n *
    (fetch (point (word (law l h) n)) i.1 j * i.1)) hh l).div_const (purse l:ℝ)).congr_fun
  intro n
  simp_rw [mul_comm (ER.poissonMass d n),Batch.scale]
  exact (div_mul_eq_mul_div ..)

theorem zero_mark (P : Law) (j : ℕ) : indexMark (point (word P 0)) j = 0 := by
  have hv : (fullValue : UnitInterval) = position 0 := Subtype.ext (pow_zero _).symm
  simp [indexMark,word,point,hv,peg,position_inj.eq_iff]
  intro hj
  simp [hj]

theorem poisson_move (d : ℝ) (n : ℕ) :
    ER.poissonMass d (n+1) * ((n:ℝ)+1) = d * ER.poissonMass d n := by
  rw [ER.poissonMass,ER.poissonMass,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
  field_simp

theorem lattice_palm {l : Table} (h : 0 < purse l) {d : ℝ} (hd : 0 ≤ d) (j : ℕ) :
    point (arm d (law l h)) j * j = d * marked l (point (arm d (law l h))) j := by
  have hs := (hasSum_nat_add_iff' 1).mpr ((peg_mixed (law l h) hd j).mul_right (j:ℝ))
  rw [sum_range_one,mul_assoc,show point (word (law l h) 0) j * j = 0 from
    zero_mark _ _,mul_zero,sub_zero] at hs
  apply hs.unique
  apply ((marked_sum h hd j).mul_left d).congr_fun
  intro n
  rw [mul_assoc (ER.poissonMass _ _),←indexMark,word_mark,←mul_assoc d,←poisson_move]
  ring

def zeroCount (l : Table) : ℕ := (pack l).read (fun p => if p.1 = 0 then 1 else 0)

theorem word_zero {l : Table} (h : 0 < purse l) (n : ℕ) :
    point (word (law l h) n) 0 = ((zeroCount l:ℝ) / purse l)^n := by
  have hv : (fullValue : UnitInterval) = position 0 := Subtype.ext (pow_zero _).symm
  induction n with
  | zero => simp [point,word,hv,peg]
  | succ n ih =>
    rw [plain_word,pow_succ,←ih,plain,roll,zeroCount,Batch.agree]
    have he (p : Slot) : fetch (point (word (law l h) n)) p.1 0 * 1 =
        (↑(if p.1 = 0 then 1 else 0 : ℕ) : ℝ) * point (word (law l h) n) 0 := by
      by_cases hp : p.1 = 0 <;> simp [fetch,hp]
    simp_rw [he,Batch.scale]
    ring

theorem lattice_zero {l : Table} (h : 0 < purse l) {d : ℝ} (hd : 0 ≤ d) :
    point (arm d (law l h)) 0 = exp (d * ((zeroCount l:ℝ)/purse l - 1)) := by
  let c := (zeroCount l:ℝ)/purse l
  have ht := (NormedSpace.expSeries_div_hasSum_exp (d*c)).mul_left (exp (-d))
  rw [←Real.exp_eq_exp_ℝ,←Real.exp_add,show -d+d*c = d*(c-1) by ring] at ht
  apply (peg_mixed (law l h) hd 0).unique
  refine ht.congr_fun fun n => ?_
  change ER.poissonMass d n * point (word (law l h) n) 0 = exp (-d) * ((d*c)^n/(n.factorial:ℝ))
  rw [ER.poissonMass,word_zero,mul_pow]
  unfold c
  ring

#print axioms lattice_palm
#print axioms lattice_zero
end Response.SATModel.Field.Mesh
