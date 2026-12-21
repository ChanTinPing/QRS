module

public import Response.SATSign.OrbitBuild
@[expose] public section

namespace Response.SATSign
open Finset
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048

noncomputable def harmonicReal (n : ℕ) : ℝ := ∑ i ∈ range n, 1/((i:ℝ)+1)

theorem harmonicReal_nonneg (n : ℕ) : 0≤harmonicReal n := by
  apply sum_nonneg
  intro i _
  positivity

theorem harmonicGrid_sound (n : ℕ) :
    (harmonicGrid n:ℝ) ≤ (meshScale:ℝ)*harmonicReal n ∧
    (meshScale:ℝ)*harmonicReal n ≤ (harmonicGrid n:ℝ)+n := by
  induction n with
  | zero => simp [harmonicGrid,harmonicReal]
  | succ n ih =>
    have hd : (0:ℤ)<(n:ℤ)+1 := by omega
    have hlo := floor_le_div meshScale hd
    have hhi := div_sub_one_lt_floor meshScale hd
    have he : (meshScale:ℝ)/↑((n:ℤ)+1) = (meshScale:ℝ)*(1/((n:ℝ)+1)) := by
      push_cast
      ring
    rw [he] at hlo hhi
    unfold harmonicGrid harmonicReal at ih ⊢
    rw [List.range_succ,List.map_append,List.sum_append,sum_range_succ]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    simp only [Int.cast_add,Nat.cast_succ]
    obtain ⟨h1,h2⟩ := ih
    constructor <;> linarith

theorem harmonicGrid_nonneg (n : ℕ) : 0 ≤ harmonicGrid n := by
  induction n with
  | zero => simp [harmonicGrid]
  | succ n ih =>
    unfold harmonicGrid at ih ⊢
    rw [List.range_succ,List.map_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    exact add_nonneg ih (Int.ediv_nonneg (by decide) (by omega))

/-- The simple term at the singular lattice point. The origin approximation
is directional; neither the harmonic sum nor π is treated as exact. -/
theorem interceptBox_sound (h : ℕ) :
    (interceptBox h).Holds orbitScale (1/2-harmonicReal (h-1)/(16*Real.pi)) := by
  let t := harmonicGrid (h-1)
  let u := harmonicReal (h-1)
  let F := orbitScale
  let W := meshScale
  have hF : (0:ℝ)<F := by exact_mod_cast (show (0:ℤ)<orbitScale by decide)
  have hW : (0:ℝ)<W := by exact_mod_cast (show (0:ℤ)<meshScale by decide)
  have hPL : (0:ℤ)<16*piMesh.lo := by decide +kernel
  have hPH : (0:ℤ)<16*piMesh.hi := by decide +kernel
  have hPL' : (0:ℝ)<16*(piMesh.lo:ℝ) := by exact_mod_cast hPL
  have hPH' : (0:ℝ)<16*(piMesh.hi:ℝ) := by exact_mod_cast hPH
  have hPi := piGrid_sound W (by decide)
  change (piMesh.lo:ℝ) ≤ W*Real.pi ∧ W*Real.pi ≤ (piMesh.hi:ℝ) at hPi
  have hl := hPi.1
  have hh := hPi.2
  have hD : (0:ℝ)<16*((W:ℝ)*Real.pi) := by positivity
  have huf : (0:ℝ)≤u := harmonicReal_nonneg _
  have htf : (0:ℝ)≤t := Int.cast_nonneg (harmonicGrid_nonneg _)
  have hbox := harmonicGrid_sound (h-1)
  have hcap : (W:ℝ)*u ≤ (t:ℝ)+h := by
    have hcast : ((h-1:ℕ):ℝ)≤(h:ℝ) := by exact_mod_cast (Nat.sub_le h 1)
    linarith only [hbox.2,hcast]
  have hhalf : (((F/2):ℤ):ℝ) = (F:ℝ)/2 := by
    unfold F orbitScale
    norm_num
  have h1 : (t:ℝ)*(F:ℝ)/(16*(piMesh.hi:ℝ)) ≤
      (F:ℝ)*(u/(16*Real.pi)) := by
    calc
      _ ≤ ((W:ℝ)*u)*(F:ℝ)/(16*(piMesh.hi:ℝ)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbox.1 hF.le) hPH'.le
      _ ≤ ((W:ℝ)*u)*(F:ℝ)/(16*((W:ℝ)*Real.pi)) :=
        div_le_div_of_nonneg_left (by positivity) hD (by linarith)
      _ = _ := by field_simp [hW.ne',Real.pi_ne_zero]
  have h2 : (F:ℝ)*(u/(16*Real.pi)) ≤ ((t:ℝ)+h)*F/(16*(piMesh.lo:ℝ)) := by
    calc
      _ = ((W:ℝ)*u)*(F:ℝ)/(16*((W:ℝ)*Real.pi)) := by field_simp [hW.ne',Real.pi_ne_zero]
      _ ≤ ((t:ℝ)+h)*F/(16*((W:ℝ)*Real.pi)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcap hF.le) hD.le
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hPL' (by linarith)
  have hL := div_le_ceil ((t+h)*F) hPL
  have hU := floor_le_div (t*F) hPH
  push_cast at hL hU
  change ((F/2-ceilDiv ((t+h)*F) (16*piMesh.lo):ℤ):ℝ) ≤ F*(1/2-u/(16*Real.pi)) ∧
    F*(1/2-u/(16*Real.pi)) ≤ ((F/2-(t*F)/(16*piMesh.hi):ℤ):ℝ)
  rw [Int.cast_sub,Int.cast_sub,hhalf,mul_sub,mul_one_div]
  exact ⟨by linarith only [h2,hL],by linarith only [h1,hU]⟩

end Response.SATSign
