module

public import Response.ER.Pointed
@[expose] public section
open Finset Equiv
noncomputable section
namespace Response.ER.Info
open Probe
variable {Ω A B C D I : Type} [Fintype Ω] (μ : Probe.Law Ω)
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  [Fintype I] [Nonempty I] [DecidableEq I]

theorem pointed_drop (X : I → Ω → A) (Y : Ω → B) (P : I → Ω → D) :
    drop (pointed μ I) (pick P) (indexed (fun _ => Y)) (pick X) =
      (∑ i, drop μ (P i) Y (X i)) / Fintype.card I := by
  have hc := cond_partition (pointed μ I) (pick P)
    (both (indexed (fun _ => Y)) (pick X)) (indexed (fun i => both Y (X i)))
    (by intros; simp [indexed,both,pick,and_assoc])
  simp only [drop,hc,cond_pick,sum_sub_distrib,sub_div]

/-- A bounded number of slots. Unused slots may be padded by a constant
port. The old information at the root and socket index must be recoverable
from the pair of old half-trees and one extra outgoing layer. -/
theorem decreasing [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    {T : Type} [Fintype T] [DecidableEq T]
    (W : Ω → C) (Y : Ω → B) (X : I → Ω → A)
    (P : I → B → C → D) (U : I × Ω → T) (Z : I × Ω → A)
    (e : Perm (I × Ω))
    (h : Independent μ X Y)
    (he : ∀ i, (pointed μ I).w (e i) = (pointed μ I).w i)
    (data : let M := pick (fun i w => P i (Y w) (W w))
     let L := pointed μ I
     let V := pick X
     Same M (M ∘ e) ∧ Same (both U Z) (both U V ∘ e) ∧ Same V (Z ∘ e) ∧
       Same (both U Z) (indexed (fun _ : I => Y)) ∧
       cond L V (both U Z) = cond L V U) :
    let M := pick (fun i w => P i (Y w) (W w))
    let L := pointed μ I
    cond μ W (both Y (joint X)) - (Fintype.card I : ℝ) / 2 * cond L M (both U (both (pick X) Z)) ≤
      cond μ W Y - (Fintype.card I : ℝ) / 2 * cond L M U := by
  let M := pick (fun i w => P i (Y w) (W w))
  let L := pointed μ I
  let V := pick X
  let J := indexed (fun _ : I => Y)
  obtain ⟨hp,hr,hv,hj,hi⟩ := data
  have ha := at_edge L M U V Z hi
  have hb := reverse_drop L M (both U Z) V M (both U V) Z e he hp hr hv
  have hc : drop L M (both U Z) V = drop L M J V := by
    rw [drop,drop,cond_partition L M _ J hj,cond_partition L M (both (both U Z) V) (both J V)]
    intro i j
    have ha := hj i j
    simp only [both,Prod.mk.injEq] at ha ⊢
    exact and_congr ha Iff.rfl
  rw [← hb,hc] at ha
  have hd : drop L M J V = _ := pointed_drop μ X Y (fun i w => P i (Y w) (W w))
  rw [hd,← add_div] at ha
  have ht := (le_div_iff₀ (by positivity : (0:ℝ)<Fintype.card I)).mp ha
  have hs := at_root μ W Y X P h
  unfold drop at hs ht
  change cond μ W (both Y (joint X)) - (Fintype.card I : ℝ) / 2 * cond L M (both U (both V Z)) ≤
      cond μ W Y - (Fintype.card I : ℝ) / 2 * cond L M U
  linarith
end Response.ER.Info
