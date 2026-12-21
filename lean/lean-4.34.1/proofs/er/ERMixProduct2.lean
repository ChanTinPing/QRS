module

public import ERMixMark
public import Response.ERLower.SocketShift
@[expose] public section

/-! Two marks on the same Poisson likelihood. Diagonal marks use
the actual second moment, even for degenerate likelihoods. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical
open Response.ER.Reverse (avg_sub avg_right)
variable {k : ℕ} (G : Chart.Grid k) (d : ℝ) (f h : G.D × G.X → ℝ)

theorem iid_two (hf : avg G.joint f = 1) {n : ℕ} (i j : Fin n) :
    avg (iid G.joint (Fin n)) (fun x => (∏ a, f (x a)) * (h (x i) * h (x j))) =
      if i = j then avg G.joint (fun z => f z * h z ^ 2)
      else avg G.joint (fun z => f z * h z) ^ 2 := by
  let F (a : Fin n) (z : G.D × G.X) :=
    f z * ((if a = i then h z else 1) * (if a = j then h z else 1))
  have e (x : Fin n → G.D × G.X) :
      (∏ a, f (x a)) * (h (x i) * h (x j)) = ∏ a, F a (x a) := by
    simp only [F,prod_mul_distrib]
    simp
  simp_rw [e]
  rw [iid_prod_expect]
  have hu (a : Fin n) (ha : a ≠ i) (hb : a ≠ j) : avg G.joint (F a) = 1 := by
    simpa [F,ha,hb] using hf
  rw [←mul_prod_erase _ _ (mem_univ i)]
  by_cases hij : i = j
  · subst j
    rw [prod_eq_one (fun a ha => hu a (mem_erase.mp ha).1 (mem_erase.mp ha).1)]
    simp [F,sq]
  · rw [←mul_prod_erase _ _ (mem_erase.mpr ⟨Ne.symm hij,mem_univ j⟩)]
    rw [prod_eq_one (fun a ha => hu a (mem_erase.mp (mem_erase.mp ha).2).1 (mem_erase.mp ha).1)]
    simp [F,hij,Ne.symm hij,sq]

theorem iid_square (hf : avg G.joint f = 1) (n : ℕ) :
    avg (iid G.joint (Fin n)) (fun x => (∏ a, f (x a)) * (∑ a, h (x a))^2) =
      (n:ℝ) * avg G.joint (fun z => f z * h z ^ 2) +
      ((n:ℝ) * ((n:ℝ)-1)) * avg G.joint (fun z => f z * h z) ^ 2 := by
  have a (x : Fin n → G.D × G.X) :
      (∏ i, f (x i)) * (∑ i, h (x i))^2 =
      ∑ i, ∑ j, (∏ a, f (x a)) * (h (x i) * h (x j)) := by
    rw [sq,sum_mul]
    simp only [mul_sum]
  let u := avg G.joint (fun z => f z * h z ^ 2)
  let v := avg G.joint (fun z => f z * h z) ^ 2
  have b (i j : Fin n) : (if i = j then u else v) = (if i = j then u-v else 0) + v := by
    split <;> ring
  simp only [a,Probe.avg_sum,iid_two G f h hf]
  change ∑ i : Fin n, ∑ j : Fin n, (if i = j then u else v) = _
  simp only [b,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  unfold u v
  ring

theorem E_mark_sq {d : ℝ} (hd : 0 ≤ d) (hf : avg G.joint f = 1) :
    E G d (fun s => product G f s * (marks G h s)^2) =
      d * avg G.joint (fun z => f z * h z ^ 2) +
      d^2 * avg G.joint (fun z => f z * h z) ^ 2 := by
  apply HasSum.tsum_eq
  apply (((mass_mean hd).mul_right _).add ((mass_factorial_two hd).mul_right _)).congr_fun
  intro n
  change poissonMass d n * avg (iid G.joint (Fin n))
    (fun x => (∏ a, f (x a)) * (∑ a, h (x a))^2) = _
  rw [iid_square G f h hf]
  ring

theorem E_mark_centered {d : ℝ} (hd : 0 ≤ d) (hf : avg G.joint f = 1) :
    E G d (fun s => product G f s *
      (marks G h s - d * avg G.joint (fun z => f z * h z))^2) =
      d * avg G.joint (fun z => f z * h z ^ 2) := by
  let m := d * avg G.joint (fun z => f z * h z)
  have e (s : Sample G) : product G f s * (marks G h s - m)^2 =
      product G f s * (marks G h s)^2 - (product G f s * marks G h s) * (2*m) +
        product G f s * m^2 := by ring
  change E G d (fun s => product G f s * (marks G h s - m)^2) = _
  simp_rw [e]
  have p := OK.prod G f
  have q := ok_marks G h
  have o := p.mul q.sq
  have l := (p.mul q).mul (OK.const G (2*m))
  rw [E_add hd (o.sub l) (p.mul (OK.const G _)),E_sub hd o l,
    E_mul_const,E_mul_const,E_prod,E_mark,E_mark_sq G f h hd hf,hf,sub_self,
    mul_zero,Real.exp_zero]
  unfold m
  ring

#print axioms E_mark_centered
#print axioms E_mark_sq
end Response.ERLower.Mixed
