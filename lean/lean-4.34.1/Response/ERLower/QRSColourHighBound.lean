module

public import Response.ERLower.QRSColourHighWitness
@[expose] public section

/-! Exact coefficient before asymptotics in the high-information branch.
The rare physical witness pays one site; the other sites stay under the
true iid law and retain their product. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Channel Response.ER.Probe
noncomputable section
namespace Response.ERLower.QRSColour

variable {k : ℕ} {X : Type} [Fintype X]

def starR (k : ℕ) : ℝ := 1-1/(k:ℝ)

theorem starR_pos (hk : 2≤k) : 0<starR k := by
  have h : (2:ℝ)≤k := by exact_mod_cast hk
  unfold starR
  exact sub_pos.mpr ((div_lt_iff₀ (by linarith : (0:ℝ)<k)).mpr (by linarith))

theorem prior_inverse_high {n : ℕ} (hk : 2≤k) (p : Fin n → Letter k) (u : Fin n → ℝ)
    (h : ∀ i a,(p i).p a=u i) (hu : ∀i,u i≤1/k) :
    (Channel.Z (List.ofFn p))⁻¹≤1+1/((k:ℝ)*(starR k)^n) := by
  have hr := starR_pos hk
  have hK : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hA (a : Fin k) : Channel.A (List.ofFn p) a = ∏ i : Fin n,(1-u i) := by
    simp only [A_prod,List.map_ofFn,List.prod_ofFn,Function.comp_def,h]
  have hS : missingSum (List.ofFn p) = (k:ℝ)*(∏ i : Fin n,(1-u i)) := by
    simp only [missingSum,hA,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hLo : (k:ℝ)*(starR k)^n≤missingSum (List.ofFn p) := by
    rw [hS,←show (∏ _ : Fin n,starR k)=(starR k)^n by simp]
    exact mul_le_mul_of_nonneg_left
      (prod_le_prod₀ (fun _ _ => hr.le) (fun i _ => sub_le_sub_left (hu i) _)) hK.le
  have hB : 0<missingSum (List.ofFn p) := (mul_pos hK (pow_pos hr n)).trans_le hLo
  have hZ := Z_missing_lower (List.ofFn p)
  have hnew : 0<missingSum (List.ofFn p)/(1+missingSum (List.ofFn p)) :=
    div_pos hB (by positivity)
  calc
    _ ≤ (missingSum (List.ofFn p)/(1+missingSum (List.ofFn p)))⁻¹ := inv_anti₀ hnew hZ
    _ = 1+(missingSum (List.ofFn p))⁻¹ := by field_simp; ring
    _ ≤ _ := by
      rw [one_div]
      exact add_le_add_right (inv_anti₀ (mul_pos hK (pow_pos hr n)) hLo) _

def highSignal (p : Letter k) :=
  ∑ a,highMark p a

def rawHighCharge (ps qs : List (Letter k)) (a : Fin k) :=
  √(rawLetter ps (some a)*(Channel.Z ps-rawLetter ps (some a)))/Channel.Z qs

theorem weighted_high_signal (ps qs : List (Letter k)) (a : Fin k) :
    Channel.Z ps/Channel.Z qs*√(normalizedLetter ps (some a)*(1-normalizedLetter ps (some a))) =
      rawHighCharge ps qs a := by
  have hZ := (channel_z_mem ps).1
  have hY : rawLetter ps (some a)≤Channel.Z ps := by
    rw [←raw_letter_sum]
    exact single_le_sum (f:=rawLetter ps) (fun t _ => raw_letter_nn ps t) (mem_univ _)
  by_cases hz : Channel.Z ps=0
  · have hy : rawLetter ps (some a)=0 := le_antisymm (hY.trans hz.le) (raw_letter_nn ps _)
    simp [hz,hy,normalizedLetter,rawHighCharge]
  · have hP : 0<Channel.Z ps := lt_of_le_of_ne hZ (Ne.symm hz)
    have ht :
      normalizedLetter ps (some a)*(1-normalizedLetter ps (some a)) =
        (rawLetter ps (some a)*(Channel.Z ps-rawLetter ps (some a)))/(Channel.Z ps)^2 := by
      unfold normalizedLetter
      field_simp
    rw [ht,sqrt_div (mul_nonneg (raw_letter_nn _ _) (sub_nonneg.mpr hY)),
      sqrt_sq hZ]
    unfold rawHighCharge
    calc
      Channel.Z ps/Channel.Z qs*
          (√(rawLetter ps (some a)*(Channel.Z ps-rawLetter ps (some a)))/Channel.Z ps) =
          ((Channel.Z ps/Channel.Z ps)*√(rawLetter ps (some a)*(Channel.Z ps-rawLetter ps (some a))))/Channel.Z qs := by ring
      _ = _ := by rw [div_self hz,one_mul]

theorem true_high_degree (hk : 2≤k) (n : ℕ) (μ : Probe.Law X) (P Q : X → Letter k)
    (u : X → ℝ) (hu : ∀ x a,(Q x).p a=u x) (hU : ∀ x,u x≤1/k) (a : Fin k) :
    avg (iid μ (Fin (n+1))) (fun x => rawHighCharge (List.ofFn (P ∘ x)) (List.ofFn (Q ∘ x)) a) ≤
      ((n:ℝ)+1)*(1+1/((k:ℝ)*(starR k)^(n+1)))*
        ∑ b∈(univ : Finset (Fin k)).erase a,
           avg μ (fun x => highMark (P x) b)*(avg μ (fun x => highOutside (P x) a b))^n := by
  let B := 1+1/((k:ℝ)*(starR k)^(n+1))
  have hB : 0≤B := by
    unfold B
    have h := (starR_pos hk).le
    positivity
  have hh (x : Fin (n+1)→X) : rawHighCharge (List.ofFn (P ∘ x)) (List.ofFn (Q ∘ x)) a ≤
      B*(∑ b∈(univ : Finset (Fin k)).erase a,∑ i : Fin (n+1),
        highMark (P (x i)) b*(∏ j∈(univ : Finset (Fin (n+1))).erase i,highOutside (P (x j)) a b)) := by
    have hz := (channel_z_mem (List.ofFn (Q ∘ x))).1
    have hh := high_marked_vertex (fun i => P (x i)) a
    unfold rawHighCharge
    refine (div_le_div_of_nonneg_right hh hz).trans ?_
    rw [div_eq_mul_inv,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun b _ => sum_nonneg (fun i _ => by
      unfold highMark highOutside
      positivity)))
    exact prior_inverse_high hk (fun i => Q (x i)) (fun i => u (x i))
      (fun i => hu (x i)) (fun i => hU (x i))
  refine (Probe.mono _ hh).trans_eq ?_
  rw [Probe.scale]
  simp_rw [Probe.avg_sum]
  have ht (b : Fin k) (i : Fin (n+1)) :
      avg (iid μ (Fin (n+1))) (fun x => highMark (P (x i)) b*
        (∏ j∈(univ : Finset (Fin (n+1))).erase i,highOutside (P (x j)) a b)) =
      avg μ (fun x => highMark (P x) b)*(avg μ (fun x => highOutside (P x) a b))^n :=
    iid_mark_expect μ (fun x => highMark (P x) b) (fun x => highOutside (P x) a b) i
  simp_rw [ht,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [Finset.mul_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro b _
  push_cast
  unfold B
  ring

end Response.ERLower.QRSColour

#print axioms Response.ERLower.QRSColour.weighted_high_signal
#print axioms Response.ERLower.QRSColour.true_high_degree