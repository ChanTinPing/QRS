module

public import Response.SAT.GSum
@[expose] public section
noncomputable section
namespace Response.SAT.Disk.Geo
open ER (Law)
variable {ρ σ P Q : Law} {d : ℝ} {i : ℕ}

theorem pt_mem {z : Atom} (hz : z ∈ probes) : pt 100 z ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by unfold pt; positivity, (div_le_one (by norm_num : (0:ℝ)<↑(100:ℕ))).mpr
    (by exact_mod_cast probes_ok.2 z hz)⟩

theorem shift (L : List Atom) (f : Atom → ℝ) (u : ℝ) :
    avg L 10000 (fun x => f x + u) =
    avg L 10000 f + ((L.map Prod.snd).sum:ℝ)/10000*u := by
  induction L with
  | nil => simp [avg]
  | cons a L ih =>
    simp only [avg,List.map_cons,List.sum_cons,price,Nat.cast_add,Nat.cast_ofNat] at *
    rw [ih]
    ring

theorem certified (hd : 0 ≤ d) (hd' : d ≤ 6.40018) (hp : Regular P) (hq : Regular Q)
    (hρ : Live ρ) (hr : Table ρ)
    (h : Close (hits (retain P)) (hits (retain Q)) 0.00000099)
    (hs : Close (hits (armPrior d Q)) (hits ρ) 0.000000083) (i : ℕ) :
    image (armPrior d P) i ≤ (upper i:ℝ)/unit+0.000026 := by
  have hw : image (armPrior d P) i ≤
      avg probes 10000 (fun z => mean i (pt 100 z) ρ + 0.000026) :=
    avg_mono fun _ hz => compare (pt_mem hz) hd hd' hp hq hρ h hs
  rw [shift,probes_ok.1] at hw
  norm_num only [Nat.cast_ofNat,div_self (by norm_num : (10000:ℝ) ≠ 0),one_mul] at hw
  change image (armPrior d P) i ≤ image ρ i + 13/500000 at hw
  linarith only [hw,table_bound hr i]

def cap (i : ℕ) := (caps.getD i 0:ℝ)/10^10
def low (i : ℕ) := (lower i:ℝ)/(10000*100^i)

theorem row_checked (hi : i < 13) :
    12.80036 * cap i * ((upper i:ℝ)/unit+0.000026) ≤ 0.9036 * low i := by
  have h := passed ⟨i,hi⟩
  change checkRow i at h
  unfold checkRow at h
  have h' := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast at h'
  unfold cap low
  unfold unit at h' ⊢
  push_cast at h' ⊢
  field_simp
  linarith only [h']

end Response.SAT.Disk.Geo
