module

public import Response.SATSign.FaceHighLaw
@[expose] public section

namespace Response.SATSign
open Set Finset

/-- Probability that each of n replicas has a hit dominates the
probability of a single mark hitting all replicas; binary step. -/
theorem highBlue_two {x y : ℝ} (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (n : ℕ) :
    x^n+(1-x^n)*y^n≤(x+(1-x)*y)^n := by
  let A := x+(1-x)*y
  have hA : 0≤A := add_nonneg hx.1 (mul_nonneg (sub_nonneg.2 hx.2) hy.1)
  change x^n+(1-x^n)*y^n≤A^n
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := mul_le_mul_of_nonneg_right ih hA
    rw [← pow_succ] at hstep
    apply le_trans _ hstep
    rw [pow_succ x,pow_succ y]
    have he : (x^n+(1-x^n)*y^n)*A-
        (x^n*x+(1-x^n*x)*(y^n*y)) =
         x^n*(1-x)*y*(1-y^n)+(1-x^n)*x*(1-y)*y^n := by
      unfold A
      ring
    have h1 := mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hx.1 n) (sub_nonneg.2 hx.2)) hy.1)
      (sub_nonneg.2 (pow_le_one₀ hy.1 hy.2 (n:=n)))
    have h2 := mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.2 (pow_le_one₀ hx.1 hx.2 (n:=n))) hx.1)
      (sub_nonneg.2 hy.2)) (pow_nonneg hy.1 n)
    linarith only [he,h1,h2]

/-- The literal blue-event bound holds for an arbitrary finite list of
mark probabilities, before its lengths or marks are given any law. -/
theorem highBlue_list (Z : List ℝ) (hZ : ∀ u∈Z,u∈Icc (0:ℝ) 1) (j : ℕ) :
    1-(Z.map (fun u=>1-u^j)).prod≤(1-(Z.map (fun u=>1-u)).prod)^j := by
  have H (L : List ℝ) (hL : ∀ u∈L,u∈Icc (0:ℝ) 1) :
      (L.map (fun u=>1-u)).prod∈Icc (0:ℝ) 1 := by
    induction L with
    | nil => simp
    | cons a tails ih =>
      have ha := hL a (List.mem_cons_self ..)
      have htail := ih (fun u hu=>hL u (List.mem_cons_of_mem _ hu))
      simp only [List.map_cons,List.prod_cons]
      exact ⟨mul_nonneg (sub_nonneg.2 ha.2) htail.1,
        (mul_le_of_le_one_right (sub_nonneg.2 ha.2) htail.2).trans (by linarith only [ha.1])⟩
  induction Z with
  | nil => simp
  | cons z L ih =>
    have hz := hZ z (List.mem_cons_self ..)
    have hL (u : ℝ) (hu : u∈L) := hZ u (List.mem_cons_of_mem _ hu)
    specialize ih hL
    let u := 1-(L.map (fun u=>1-u)).prod
    have hu : u∈Icc (0:ℝ) 1 := ⟨sub_nonneg.2 (H L hL).2,sub_le_self _ (H L hL).1⟩
    simp only [List.map_cons,List.prod_cons]
    have he₁ : 1-(1-z)*(L.map (fun u=>1-u)).prod=z+(1-z)*u := by dsimp [u]; ring
    have he₂ : 1-(1-z^j)*(L.map (fun u=>1-u^j)).prod=
        z^j+(1-z^j)*(1-(L.map (fun u=>1-u^j)).prod) := by ring
    rw [he₁,he₂]
    have H' := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 (pow_le_one₀ hz.1 hz.2 (n:=j)))
    have C := highBlue_two hz hu j
    dsimp [u] at C ⊢
    linarith only [H',C]

end Response.SATSign
