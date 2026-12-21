module

public import Response.Regular.SelfTilt
@[expose] public section

open Finset Equiv
open scoped Classical
noncomputable section
namespace Response.Regular.SelfClass

variable {W Ω : Type} [DecidableEq W] {U : Finset W} {t : Finset Ω} {r : Ω → W → W}

def rest (U : Finset W) (i j : W) := (U.erase i).erase j

def pinned (t : Finset Ω) (r : Ω → W → W) (i j : W) := t.filter fun ω => r ω i = j

def pin (D : SelfClass U t r) (i j : W) : SelfClass (rest U i j) (pinned t r i j) r where
  turn ω hw := D.turn ω (mem_filter.mp hw).1
  free ω hw a ha := D.free ω (mem_filter.mp hw).1 a (mem_of_mem_erase (mem_of_mem_erase ha))
  stays ω hw a ha := by
    obtain ⟨tω,e⟩ := mem_filter.mp hw
    obtain ⟨aj,h⟩ := mem_erase.mp ha
    obtain ⟨ai,m⟩ := mem_erase.mp h
    have z := (D.turn ω tω).injective
    have g : r ω j = i := by rw [← e,D.turn ω tω i]
    exact mem_erase.mpr ⟨fun q => ai (z (q.trans e.symm)),mem_erase.mpr
      ⟨fun q => aj (z (q.trans g.symm)),D.stays ω tω a m⟩⟩
  sw := D.sw
  twice a ha b hb := D.twice a (mem_of_mem_erase (mem_of_mem_erase ha)) b
    (mem_of_mem_erase (mem_of_mem_erase hb))
  into a ha b hb ω hw := by
    obtain ⟨tω,e⟩ := mem_filter.mp hw
    simp only [rest,mem_erase] at ha hb
    refine mem_filter.mpr ⟨D.into a ha.2.2 b hb.2.2 ω tω,?_⟩
    rw [D.action a ha.2.2 b hb.2.2 ω tω,Function.comp_apply,Function.comp_apply,
      swap_apply_of_ne_of_ne ha.2.1.symm hb.2.1.symm,e,swap_apply_of_ne_of_ne ha.1.symm hb.1.symm]
  action a ha b hb ω hw := D.action a (mem_of_mem_erase (mem_of_mem_erase ha))
    b (mem_of_mem_erase (mem_of_mem_erase hb)) ω (mem_filter.mp hw).1

theorem pin_bound (D : SelfClass U t r) {i j : W} (hi : i ∈ U) (hj : j ∈ U.erase i) :
    ((U.card:ℝ)-1) * (pinned t r i j).card ≤ (t.card:ℝ) := by
  have e := D.point (F:=fun _ => 1) (c:=0) (fun _ _ _ _ _ _ =>
    le_add_of_nonneg_right le_rfl) hi hj
  simpa only [← sum_filter,sum_const,nsmul_eq_mul,add_zero,mul_one,pinned] using e

end Response.Regular.SelfClass
