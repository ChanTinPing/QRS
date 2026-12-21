module

public import Response.SATSign.GammaBounds
@[expose] public section

namespace Response.SATSign
set_option exponentiation.threshold 512

private theorem Box.mulGrid_lower {d w : ℤ} {I J : Box} (hd : 0 < d) (hw : 0 ≤ w)
    (hI : w ≤ I.lo) (hJ : d ≤ J.lo) (hI' : I.lo ≤ I.hi) (hJ' : J.lo ≤ J.hi) :
    w ≤ (I.mulGrid d J).lo := by
  change w ≤ (I.mul J).lo * d / (d*d)
  apply Int.le_ediv_of_mul_le (mul_pos hd hd)
  have hp : w*d ≤ (I.mul J).lo := by
    change w*d ≤ min (min (I.lo*J.lo) (I.lo*J.hi)) (min (I.hi*J.lo) (I.hi*J.hi))
    simp only [le_min_iff]
    exact ⟨⟨mul_le_mul hI hJ hd.le (hw.trans hI),
       mul_le_mul hI (hJ.trans hJ') hd.le (hw.trans hI)⟩,
       ⟨mul_le_mul (hI.trans hI') hJ hd.le (hw.trans (hI.trans hI')),
       mul_le_mul (hI.trans hI') (hJ.trans hJ') hd.le (hw.trans (hI.trans hI'))⟩⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hp hd.le

theorem meshPower_lower (j : ℕ) : meshScale ≤ (meshPower j).lo := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    have hd : 0 < meshScale := by decide
    have hbase : meshScale ≤ baseMesh.lo := by decide +kernel
    have h0 := meshPower_sound j
    have hw : (meshPower j).lo ≤ (meshPower j).hi := by exact_mod_cast h0.1.trans h0.2
    have hb : baseMesh.lo ≤ baseMesh.hi := by exact_mod_cast baseMesh_sound.1.trans baseMesh_sound.2
    exact Box.mulGrid_lower hd hd.le ih hbase hw hb

theorem meshPower_strict_lower {j : ℕ} (hj : 0 < j) : meshScale < (meshPower j).lo := by
  cases j with
  | zero => omega
  | succ k =>
    have hd : 0 < meshScale := by decide
    have hbase : meshScale+1 ≤ baseMesh.lo := by decide +kernel
    have h0 := meshPower_sound k
    have hw : (meshPower k).lo ≤ (meshPower k).hi := by exact_mod_cast h0.1.trans h0.2
    have hb : baseMesh.lo ≤ baseMesh.hi := by exact_mod_cast baseMesh_sound.1.trans baseMesh_sound.2
    have h := Box.mulGrid_lower (I:=baseMesh) (J:=meshPower k) hd
      (show 0 ≤ meshScale+1 by omega) hbase (meshPower_lower k) hb hw
    have he : (baseMesh.mulGrid meshScale (meshPower k)) =
        (meshPower k).mulGrid meshScale baseMesh := by
      unfold Box.mulGrid Box.mul
      simp only [mul_comm baseMesh.lo (meshPower k).lo, mul_comm baseMesh.lo (meshPower k).hi,
        mul_comm baseMesh.hi (meshPower k).lo,mul_comm baseMesh.hi (meshPower k).hi,
        min_left_comm,min_comm,max_left_comm,max_comm]
    rw [he] at h
    exact (show meshScale < meshScale+1 by omega).trans_le h

theorem Box.minusInv_positive {d : ℤ} {I : Box} (hd : 0 < d) (h : d < I.lo) :
    0 < (I.minusInv d).lo := by
  have hI : 0 < I.lo := hd.trans h
  have h1 : -d ≤ (-(d*d))/I.lo :=
    Int.le_ediv_of_mul_le hI (by nlinarith [mul_le_mul_of_nonneg_left h.le hd.le])
  change 0 < I.lo-ceilDiv (d*d) I.lo
  dsimp [ceilDiv]
  omega

theorem Box.plusInv_positive {d : ℤ} {I : Box} (hd : 0 < d) (h : d ≤ I.lo) :
    0 < (I.plusInv d).lo := by
  have hI : 0 < I.lo := hd.trans_le h
  have hh : 0 ≤ (d*d)/I.lo := Int.ediv_nonneg (mul_nonneg hd.le hd.le) hI.le
  change 0 < I.lo+(d*d)/I.lo
  omega

def gammaMeshZero (j : ℕ) : Box :=
  (((meshPower j).minusInv meshScale).scale j).invScale meshScale 32

def gammaMeshOne (j : ℕ) : Box := ((meshPower j).plusInv meshScale).invScale meshScale 4

theorem gammaMeshZero_sound {j : ℕ} (hj : 0 < j) :
    (gammaMeshZero j).Holds meshScale (gammaWeight 0 ((j:ℝ)/8)) := by
  let q := Real.exp ((j:ℝ)*Real.pi/8)
  have hd : 0 < meshScale := by decide
  have hq := meshPower_sound j
  have h0 := meshPower_strict_lower hj
  have hPos := Box.minusInv_positive hd h0
  have h := Box.holds_minusInv (q:=q) hd (hd.trans h0) hq
  have h₁ := Box.holds_scale (a:=(j:ℤ)) h
  have hj' : (0 : ℤ) < j := by exact_mod_cast hj
  have h₁Pos : 0 < (((meshPower j).minusInv meshScale).scale j).lo := by
    unfold Box.scale
    rw [ite_eq_left hj'.le]
    exact mul_pos hj' hPos
  have h₂ := Box.holds_invScale (c:=32) hd (by decide) h₁Pos h₁
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  rw [gammaWeight_zero (div_pos hjR (by norm_num))]
  convert h₂ using 1
  · rfl
  · push_cast
    unfold q
    rw [← Real.exp_neg,Real.sinh_eq,show Real.pi*((j:ℝ)/8) = (j:ℝ)*Real.pi/8 by ring]
    have hpos : 0 < (j:ℝ)*Real.pi/8 := by positivity
    have he : 0 < Real.exp ((j:ℝ)*Real.pi/8) - Real.exp (-((j:ℝ)*Real.pi/8)) :=
      sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
    field_simp [hjR.ne',he.ne']
    norm_num

theorem gammaMeshOne_sound (j : ℕ) :
    (gammaMeshOne j).Holds meshScale (gammaWeight 1 ((j:ℝ)/8)) := by
  let q := Real.exp ((j:ℝ)*Real.pi/8)
  have hd : 0 < meshScale := by decide
  have hh := meshPower_lower j
  have hp := Box.plusInv_positive hd hh
  have h := Box.holds_plusInv (q:=q) hd hh (meshPower_sound j)
  have h₂ := Box.holds_invScale (c:=4) hd (by decide) hp h
  rw [gammaWeight_one]
  convert h₂ using 1
  · rfl
  · unfold q
    rw [← Real.exp_neg,Real.cosh_eq,show Real.pi*((j:ℝ)/8) = (j:ℝ)*Real.pi/8 by ring]
    have he : 0 < Real.exp ((j:ℝ)*Real.pi/8) + Real.exp (-((j:ℝ)*Real.pi/8)) := by positivity
    field_simp [he.ne']
    norm_num

def gammaMesh (j : ℕ) : ℕ → Box
  | 0 => gammaMeshZero j
  | 1 => gammaMeshOne j
  | n+2 => if j=0 ∧ n=0 then piMesh.invGrid meshScale else gammaMeshStep n j (gammaMesh j n)

theorem spectralZ_mesh_ne_zero {j n : ℕ} (h : 0 < j ∨ 0 < n) :
    spectralZ n ((j:ℝ)/8) ≠ 0 := by
  intro h0
  rcases h with hj|hn
  · have h' := congrArg Complex.im h0
    simp [spectralZ] at h'
    omega
  · have h' := congrArg Complex.re h0
    simp [spectralZ] at h'
    omega

theorem gammaMesh_sound (j n : ℕ) (h : 0 < j ∨ 0 < n) :
    (gammaMesh j n).Holds meshScale (gammaWeight n ((j:ℝ)/8)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact gammaMeshZero_sound (h.resolve_right (by omega))
    | succ n =>
      cases n with
      | zero => exact gammaMeshOne_sound j
      | succ n =>
        by_cases h0 : j=0 ∧ n=0
        · obtain ⟨rfl,rfl⟩ := h0
          have hp := Box.holds_invGrid (d:=meshScale) (I:=piMesh)
            (by decide) (by decide +kernel) (piGrid_sound meshScale (by decide))
          simpa [gammaMesh,gammaWeight_two_origin] using hp
        · have h0' : 0 < j ∨ 0 < n := by omega
          simpa [gammaMesh,h0] using gammaMeshStep_sound n j (spectralZ_mesh_ne_zero h0')
            (ih n (by omega) h0')

end Response.SATSign
