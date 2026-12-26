module

public import SATDotRayPieces
public import NorthZAll
@[expose] public section

namespace Response.SATSign.Middle.NorthFinite.RayMoment
open Pack Arms Atom
set_option exponentiation.threshold 2000
set_option maxHeartbeats 600000
set_option maxRecDepth 3500

/-! Swapping the two independent arms preserves the moment. Check the
upper triangle directly. Each lower entry must match the reflected
packet exactly, including all zero padding. -/

private theorem moment_swap (i j k : ℕ) :
    moments w u v i j k = moments w u v j i k := by
  unfold moments
  rw [Nat.add_comm j i]
  apply congrArg (· + minus w v (i+j+k) k)
  unfold moment
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ ?_
  intro x
  change _ = w x.swap * u x.swap ^ j * v x.swap ^ i * ((1-u x.swap)*(1-v x.swap)) ^ k
  rw [w_flip,u_flip,v_flip, mul_comm (1-v x) (1-u x)]
  ring

private def extendRow {s t : ℕ} (f : Fin (t+1) → ℕ) (i : Fin (s+1)) : ℕ :=
  if h : i.val ≤ t then f ⟨i.val, Nat.lt_succ_of_le h⟩ else 0

private theorem extend_reverse {s t : ℕ} (ht : t < s) (f : Fin (t+1) → ℕ) :
    reverse lane (extendRow (s:=s) f) = reverse lane f <<< (640*(s-t)) := by
  rw [Nat.shiftLeft_eq, pow_mul]
  change _ = _ * lane^(s-t)
  unfold reverse
  rw [Finset.sum_mul]
  let e : Fin (t+1) → Fin (s+1) := fun i => ⟨i.val, by omega⟩
  have he : Function.Injective e := fun _ _ h => Fin.ext (congrArg (@Fin.val (s+1)) h)
  symm
  refine Fintype.sum_of_injective e he _ _ ?_ ?_
  · intro i hi
    have h : ¬ i.val ≤ t := fun h => hi ⟨⟨i.val, Nat.lt_succ_of_le h⟩, Fin.ext rfl⟩
    simp [extendRow,h]
  · intro i
    have h : i.val ≤ t := Nat.le_of_lt_succ i.isLt
    change f i * lane^(t-i.val) * lane^(s-t) = extendRow (s:=s) f (e i) * lane^(s-i.val)
    rw [mul_assoc,← pow_add,show t-i.val+(s-t) = s-i.val by omega]
    simp [extendRow,e,h]

def valid (P : ℕ → ℕ → ℕ → ℕ) (N : ℕ → ℕ → ℤ) (s t z : ℕ) : Bool :=
  if t < s then z == (NorthCert.Kernel.zView t s <<< (640*(s-t)))
  else directValid P N s t z

def rowTests (V : ℕ → ℕ → ℕ) (W : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (S : ℕ) :=
  (List.range 121).all fun T => valid (pm V) (nm W) S T (Z S T)

theorem data_spec {V : ℕ → ℕ → ℕ} {W : ℕ → ℕ}
    (h : Enclosure (pm V) (nm W)) (ht : ∀ S, S < 121 → rowTests V W RayMom.z S) :
    ∀ S T : ℕ, S ≤ 120 → T ≤ 120 →
    ∃ F : Fin (S+1) → ℕ, RayMom.z S T = reverse lane F ∧ (∀ k, F k ≤ 2^372) ∧
      ∀ k : Fin (S+1), k.val ≤ T →
        moments w u v (S-k.val) (T-k.val) (k.val+2) * (grid:ℝ) + bias ≤ (F k:ℝ) := by
  have checked (i j : ℕ) (hi : i ≤ 120) (hj : j ≤ 120) :
      valid (pm V) (nm W) i j (RayMom.z i j) = true :=
    List.all_eq_true.mp (ht i (by omega)) j (List.mem_range.mpr (by omega))
  intro S T hs ht'
  have hz := checked S T hs ht'
  by_cases hlt : T < S
  · have hr := checked T S ht' hs
    rw [valid, ite_eq_right (Nat.not_lt.mpr hlt.le)] at hr
    rw [valid, ite_eq_left hlt, NorthCert.Kernel.zProof T (Nat.zero_le _) (by omega) S (by omega)] at hz
    obtain ⟨f,hf,hb,hu⟩ := valid_spec h ht' hs hr
    refine ⟨extendRow (s:=S) f, ?_, ?_, ?_⟩
    · rw [extend_reverse hlt, ←hf]
      exact eq_of_beq hz
    · intro i
      unfold extendRow
      split
      · exact hb _
      · exact Nat.zero_le _
    · intro i hi
      rw [extendRow, dite_eq_left hi, moment_swap]
      exact hu ⟨i.val, Nat.lt_succ_of_le hi⟩ (by change i.val ≤ S; omega)
  · rw [valid, ite_eq_right hlt] at hz
    exact valid_spec h hs ht' hz

#print axioms data_spec
end Response.SATSign.Middle.NorthFinite.RayMoment
