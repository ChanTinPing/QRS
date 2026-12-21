module

public import Response.Regular.SelfPin
@[expose] public section

open Finset Equiv Response.Regular.SelfClass
open scoped Classical
noncomputable section
namespace Response.Regular

structure Coloured {W A Ω : Type} [DecidableEq W] (c : W → A)
    (U : Finset W) (t : Finset Ω) (r : Ω → W → W) where
  turn : ∀ ω ∈ t, Function.Involutive (r ω)
  free : ∀ ω ∈ t, ∀ i ∈ U, r ω i ≠ i
  stays : ∀ ω ∈ t, ∀ i ∈ U, r ω i ∈ U
  sw : W → W → Ω → Ω
  twice : ∀ a ∈ U, ∀ b ∈ U, Function.Involutive (sw a b)
  into : ∀ a ∈ U, ∀ b ∈ U, c a = c b → ∀ ω ∈ t, sw a b ω ∈ t
  action : ∀ a ∈ U, ∀ b ∈ U, ∀ ω ∈ t, r (sw a b ω) = swap a b ∘ r ω ∘ swap a b

namespace Coloured

variable {W A Ω : Type} [DecidableEq W] {U : Finset W} {t : Finset Ω} {r : Ω → W → W} {c : W → A}
def pin (D : Coloured c U t r) (i j : W) : Coloured c (rest U i j) (pinned t r i j) r where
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
  into a ha b hb e0 ω hw := by
    obtain ⟨tω,e⟩ := mem_filter.mp hw
    simp only [rest,mem_erase] at ha hb
    refine mem_filter.mpr ⟨D.into a ha.2.2 b hb.2.2 e0 ω tω,?_⟩
    rw [D.action a ha.2.2 b hb.2.2 ω tω,Function.comp_apply,Function.comp_apply,
      swap_apply_of_ne_of_ne ha.2.1.symm hb.2.1.symm,e,swap_apply_of_ne_of_ne ha.1.symm hb.1.symm]
  action a ha b hb ω hw := D.action a (mem_of_mem_erase (mem_of_mem_erase ha))
    b (mem_of_mem_erase (mem_of_mem_erase hb)) ω (mem_filter.mp hw).1

theorem equal (D : Coloured c U t r) {i j b : W}
    (hj : j ∈ U.erase i) (hb : b ∈ U.erase i) (same : c j = c b) :
    (pinned t r i j).card = (pinned t r i b).card := by
  obtain ⟨nj,mj⟩ := mem_erase.mp hj
  obtain ⟨nb,mb⟩ := mem_erase.mp hb
  have inv := D.twice j mj b mb
  have g (ω) (h : ω ∈ t) : r (D.sw j b ω) i = swap j b (r ω i) := by
    rw [D.action j mj b mb ω h,Function.comp_apply,Function.comp_apply,
      swap_apply_of_ne_of_ne nj.symm nb.symm]
  refine card_bij (fun ω _ => D.sw j b ω) ?_ (fun _ _ _ _ e => inv.injective e) ?_
  · intro ω hw
    obtain ⟨a,e⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨D.into j mj b mb same ω a,by rw [g ω a,e,swap_apply_left]⟩
  · intro ω hw
    obtain ⟨a,e⟩ := mem_filter.mp hw
    exact ⟨_,mem_filter.mpr ⟨D.into j mj b mb same ω a,by rw [g ω a,e,swap_apply_right]⟩,inv ω⟩

end Coloured
end Response.Regular
