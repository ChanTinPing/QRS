module

public import SATDotRaySample
public import SATDotRayTest
public import Response.ER.Compact
@[expose] public section
open Finset MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Response.SAT.Reflection.Ray
open ER (Law poissonMass)
open Observation
set_option maxHeartbeats 1800000
variable {ρ : Law} {M N A B C : ChannelLaw}

theorem off_mul (A B : ChannelLaw) (hc : Live C) (M N : ChannelLaw) (s t : ℕ) :
    off M N (merge C A) (merge C B) s t =
    ∫ z, shift z.1.val (off M N A B) s t ∂C.toMeasure := by
  obtain ⟨_,_,_,h⟩ := hc
  have he (A : ChannelLaw) : propagated M N (merge C A) s t =
      ∫ z, shift z.1.val (propagated M N A) s t ∂C.toMeasure := by
    rw [show propagated M N (merge C A) = propagated (merge A M) (merge A N) C by
      rw [propagated,merge_assoc,merge_assoc];rfl,merge_delta _ _ _ h]
    rfl
  rw [off,he,he,←integral_sub (compact_int (shiftCont _ _ _)) (compact_int (shiftCont _ _ _))]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => (shiftSub _ _ _ _ _).symm)

theorem off_move (hm : calibrated ρ M) (hn : calibrated ρ N)
    (ha : Live A) (hb : Live B) (hc : Live C) (n : ℕ) :
    charge n (off M N (merge C A) (merge C B)) ≤ charge n (off M N A B) := by
  have hf (A : ChannelLaw) (a : Live A) (t : ℕ) :
      propagated M N A 0 t = 0 ∧ propagated M N A 1 t = 0 := by
    obtain ⟨_,_,h,-⟩ := a
    exact two_zero (h.push hm mult_cont mult_affine) (h.push hn mult_cont mult_affine) t
  rw [show off M N (merge C A) (merge C B) = _ from
    funext (fun s => funext (off_mul A B hc M N s))]
  apply move_near hc
  · intro i; rw [off,(hf A ha i).1,(hf B hb i).1,sub_zero]
  · intro i; rw [off,(hf A ha i).2,(hf B hb i).2,sub_zero]

theorem step_live (hr : Regular ρ) (hm : calibrated ρ M) (ha : Live A) (n : ℕ) : Live (stepLaw A n) := by
  induction n with
  | zero => simpa only [pureArm,stepLaw] using pure_live hr hm
  | succ n ih => exact ih.prod ha

theorem off_pair (M N A B C : ChannelLaw)
    (n : ℕ) {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (hf : charge n (off M N A B) ≤ d^2) (hg : charge n (off M N B C) ≤ e^2) :
    charge n (off M N A C) ≤ (d+e)^2 := by
  rw [show off M N A C = fun i j => off M N A B i j + off M N B C i j by
    funext i j;unfold off;ring]
  exact charge_triangle n _ _ hd he hf hg

theorem off_word (hr : Regular ρ) (hm : calibrated ρ M) (hn : calibrated ρ N)
    (ha : Live A) (hb : Live B) (n : ℕ) {d : ℝ} (hd : 0 ≤ d)
    (hf : charge n (off M N A B) ≤ d^2) (r : ℕ) :
    charge n (off M N (stepLaw A r) (stepLaw B r)) ≤ ((r:ℝ)*d)^2 := by
  induction r with
  | zero => simp [stepLaw,off,charge]
  | succ r ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    change charge n (off M N (merge (stepLaw A r) A) (merge (stepLaw B r) B)) ≤ _
    refine off_pair M N _ (merge (stepLaw B r) A) _ n (by positivity) hd ?_
      ((off_move hm hn ha hb (step_live hr hm hb r) n).trans hf)
    rw [merge_comm _ A,merge_comm (stepLaw B r) A]
    exact (off_move hm hn (step_live hr hm ha r) (step_live hr hm hb r) ha n).trans ih

theorem diff_lim (hr : Regular ρ) (hm : calibrated ρ M) (hn : calibrated ρ N)
    (ha : Live A) (hb : Live B) :
    Tendsto (fun n => charge n (off M N A B)) atTop (𝓝 (diff M N A B)) := by
  obtain ⟨_,hs,h,-⟩ := ha
  obtain ⟨_,ht,g,-⟩ := hb
  have x := P_series hr hm hn hs h
  have y := P_series hr hm hn ht g
  have hx : HasSum (fun i : Index => Observation.coeff i.1 * (off M N A B (i.1+2) i.2)^2)
      (diff M N A B) := by
    rw [diff]
    apply (((x A).add (y B)).sub ((x B).mul_left 2)).congr_fun
    intro i
    unfold off
    ring
  simpa only [Function.comp_def,sum_product,charge] using hx.comp square_top

#print axioms off_word
end Response.SAT.Reflection.Ray
