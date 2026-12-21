module

public import Response.SATModel.Priced
@[expose] public section

/-!
# True probe tests at the compressed arm

These are estimates of integrals under two independent draws of the
actual 84-point law, not just inequalities between two integer tables.
-/

noncomputable section
namespace Response.SATModel.Field.Mesh
open Poles Pack
open SAT (independent)

variable {a : ℕ} {p : Probe} {v : ℕ → ℤ} {i : ℕ}

theorem tiny_fee (hp : p.val.val = (a:ℝ)/100) (ht : tiny a v i) :
    |((i:ℝ)+1) * canopy (tick i) (atom p) -
      (changeNum a (i+1):ℝ)/charge (i+1) - ((i:ℝ)+1)*(v i:ℝ)/10^17| ≤
      0.000000000001 := by
  let B := (charge (i+1):ℝ)*unitDen a i * 10^17
  have hu := den_pos a i
  have hk : (0:ℝ) < charge (i+1) := by exact_mod_cast charge_pos _
  have hb : 0 < B := by unfold B; positivity
  let L := ((i:ℝ)+1) * canopy (tick i) (atom p) -
    (changeNum a (i+1):ℝ)/charge (i+1) - ((i:ℝ)+1)*(v i:ℝ)/10^17
  have he : (defect a v i:ℝ) = B*L := by
    unfold L B defect
    rw [entryExact hp]
    push_cast
    field_simp
    ring
  have h : |(defect a v i:ℝ)| * 10^12 ≤ B := by
    unfold B
    exact_mod_cast ht
  rw [he,abs_mul,abs_of_pos hb,mul_assoc] at h
  have hh : |L| * 10^12 ≤ (1:ℝ) := (mul_le_mul_iff_right₀ hb).mp (by simpa using h)
  change |L| ≤ _
  linarith only [hh]

theorem sampled_difference (hp : p.val.val = (a:ℝ)/100) (ha : a ∈ Set.Icc 1 100)
    (h : i<62) :
    |coord (Packet.column surrogate p) i - (changeNum a (i+1):ℝ)/charge (i+1)| ≤
      0.000000000000000000004 := by
  have l := (introduce hp).1.sampled ha (i+1) (by omega)
  have r := (introduce hp).2.sampled (by decide) (i+1) (by omega)
  have b := idle.sampled (by decide) (i+1) (by omega)
  rw [Packet.column_coord surrogate_alive,slope,changeNum]
  push_cast
  rw [sub_div,add_div,mul_div_assoc]
  rw [abs_le] at l r b ⊢
  constructor <;> linarith only [l,r,b]

theorem columns (hp : p.val.val = (a:ℝ)/100) (ha : a ∈ Set.Icc 1 100)
    (ht : ∀ i<62,tiny a v i) :
    ColumnPrice surrogate p (fun i => (v i:ℝ)/10^17) := by
  intro i hi
  have hu := tiny_fee hp (ht i hi)
  have hv := sampled_difference hp ha hi
  have hk : (0:ℝ) < (i:ℝ)+1 := by positivity
  apply (mul_le_mul_iff_right₀ hk).mp
  rw [← abs_of_pos hk,←abs_mul,abs_of_pos hk,mul_sub,mul_sub,mul_div_cancel₀ _ hk.ne']
  rw [abs_le] at hu hv ⊢
  constructor <;> linarith only [hu,hv,Nat.cast_nonneg (α:=ℝ) i]

theorem fitted : actual.Fit surrogate :=
  fit (columns (a := 69) (p := p31) (by norm_num [p31,point]) (by decide)
    (fun i h => (good i h).1))
    (columns (a := 22) (p := p78) (by norm_num [p78,point]) (by decide)
    (fun i h => (good i h).2))

#print axioms fitted
end Response.SATModel.Field.Mesh
