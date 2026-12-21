module

public import ZigzagProfileCompact
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Tilt Residue FibreRepair

def admissible (n b x k : ℕ) :=
  (9499*n ≤ 10000*x ∧ x ≤ n) ∧ k ≤ n ∧ floorPrice*n ≤ (16:ℝ)*b*k

variable {n b k x m : ℕ} {G : Graph n} {q : ℕ × ℕ} {f : ℕ → ℕ}

theorem admissible_of_batch (hd : Dimensions n b k q)
    (hm : 10000*m*(b+1) ≤ n) (hk : narrow n b k)
    (hh : (batch G b m q).Nonempty)
    (hf : Shape b (sites n b q) (colors k q) (saddle n b k q) f)
    (hr : roomy b (colors k q)) :
    admissible n b (sites n b q) (f (b-1)) := by
  have h := removal hm hk hh hd
  obtain ⟨T,hT⟩ := hh
  have hs := plenty_of_batch hm hT
  rw [plenty,sizes_of_batch hT] at hs
  refine ⟨⟨hs,h.bounds.2.1⟩,?_,?_⟩
  · have hb := hd.big
    have hu : f (b-1) ≤ colors k q := (single_le_sum (f:=f) (fun _ _ => Nat.zero_le _)
      (mem_Ico.mpr ⟨by omega,by omega⟩)).trans_eq hf.classes
    have ht : (50:ℝ) ≤ b := by exact_mod_cast hb
    have hy : k ≤ n := by exact_mod_cast (show (k:ℝ) ≤ n by nlinarith only [hk.1.low,hk.1.pos,ht])
    have := hd.fit
    omega
  have hl := MenuAnchor.last_lower hd.big hd.upper
  have ht : (colors k q:ℝ) * floorPrice ≤ 2*f (b-1) := by
    unfold roomy at hr
    linarith only [hr,hf.top.1,sq_nonneg (b:ℝ),
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (colors k q))]
  linarith only [mul_le_mul_of_nonneg_left hd.many floor_pos.le,
    mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) b)]

theorem number_order {u B K X : ℕ → ℕ} {a : ℝ} (h : Peak u B a)
    (hs : ∀ᶠ i in atTop, admissible (u i) (B i) (X i) (K i)) :
    OrderAt u (fun i => (K i:ℝ)) 1 := by
  have ht := ((OrderAt.fixed h.large floor_pos).mul (OrderAt.base h.large)).div
    ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<16)).mul h.small)
  norm_num at ht
  refine Root.sandwich_order ht (OrderAt.base h.large) h.large ?_
  filter_upwards [hs,h.small.pos] with i hi hp
  refine ⟨(div_le_iff₀ (by positivity)).mpr ?_,Nat.cast_le.mpr hi.2.1⟩
  rw [mul_comm (K i:ℝ)]
  exact hi.2.2

#print axioms admissible_of_batch
end Response.Zigzag.Replica.Profile
