module

public import Response.SAT.Kernel
@[expose] public section
open Finset
noncomputable section
namespace Response.SAT.Disk

variable {ι : Type} [Fintype ι]

def join (s t : ℝ) := s+t-s*t
def std (u v x y : ℝ) := 1 / join u x / join u x / join u x / join v y
def aux (u v x y : ℝ) := 1 / (u+x) / (u+x) / (u+x) / (v+y)

def InRange (u : ι → ℝ) := ∀ i, u i ∈ Set.Ioc (0:ℝ) 1

theorem std_pos {u v : ι → ℝ} (hu : InRange u) (hv : InRange v) :
    Positive (fun i j => std (u i) (v i) (u j) (v j)) := by
  have hh {x : ι → ℝ} (h : InRange x) (i : ι) : |1-x i| < 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (h i).2)]
    exact sub_lt_self _ (h i).1
  have h := ((((positive_one.geo (fun i => 1-u i) (hh hu)).geo _ (hh hu)).geo _
    (hh hu)).geo (fun i => 1-v i) (hh hv))
  have he (s t : ℝ) : 1-(1-s)*(1-t) = join s t := by unfold join; ring
  simpa only [he,std] using h

theorem aux_pos {u v : ι → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    Positive (fun i j => aux (u i) (v i) (u j) (v j)) :=
  ((((positive_one.cauchy u hu).cauchy u hu).cauchy u hu).cauchy v hv)

def sym (K : ℝ → ℝ → ℝ → ℝ → ℝ) := ∀ u v x y, K u v x y = K x y u v

theorem std_sym : sym std := by
  intro u v x y
  unfold std join
  simp only [add_comm,mul_comm]

theorem aux_sym : sym aux := by
  intro u v x y
  unfold aux
  simp only [add_comm]

def pair (c d : ι → ℝ) (K : ι → ι → ℝ) :=
  ∑ i, ∑ j, c i*d j*K i j

theorem pair_mono {c d : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 0 ≤ d i)
    {K L : ι → ι → ℝ} (h : ∀ i j, K i j ≤ L i j) :
    pair c d K ≤ pair c d L :=
  sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (h i j) (mul_nonneg (hc i) (hd j))

theorem cross {K : ℝ → ℝ → ℝ → ℝ → ℝ} (hs : sym K)
    {u v x y : ι → ℝ}
    (h : Positive (fun i j => K (Sum.elim u x i) (Sum.elim v y i)
      (Sum.elim u x j) (Sum.elim v y j))) (c d : ι → ℝ) :
    2 * pair c d (fun i j => K (u i) (v i) (x j) (y j)) ≤
      pair c c (fun i j => K (u i) (v i) (u j) (v j)) +
      pair d d (fun i j => K (x i) (y i) (x j) (y j)) :=
  h.cross (fun _i _j => hs _ _ _ _) c d
end Response.SAT.Disk
