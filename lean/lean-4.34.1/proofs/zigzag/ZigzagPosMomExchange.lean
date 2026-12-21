module

public import ZigzagPosMomPairRow
public import ZigzagPosMomTrade
@[expose] public section

/-! The high exchange phase. Uniformly over admissible partition
profiles and arbitrary tests in the unit interval, transfer from
the ordinary graph on the count event to the uncut placement law. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
open Slots

theorem perm_mean {x : ℕ} (f : Perm x → ℝ) :
    finiteMean f = (∑ σ, f σ)/x.factorial := by
  unfold finiteMean Perm
  rw [Fintype.card_perm,Fintype.card_coe,card_univ,Fintype.card_fin]

set_option maxHeartbeats 2400000 in
theorem exchange_window {x b k g : ℕ → ℕ} {δ ε κ η : ℝ}
    (h : Peak x b (1+δ)) (hk : OrderAt x (fun i => (k i:ℝ)) 1)
    (hg : Tendsto (fun i => (g i:ℝ)/b i) atTop (𝓝 0))
    (lo : 1/3 < δ) (hi : δ ≤ 1/2) (z : ℝ) (kp : 0 < κ) (gap : 0 < η) (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ {P : Finset (Block (x i))} {f : ℕ} {upper : Bool},
      Witness.Shape P (b i) (g i) → Witness.Profile P (b i) upper →
      Witness.points P = x i → (topBlocks P (b i)).card = k i → (internal P).card = f →
      Enough P (b i) (k i) z κ →
      ∀ test : Graph (x i) → ℝ, (∀ G, 0 ≤ test G ∧ test G ≤ 1) →
      finiteMean (fun G => step (z+η) (Y (b i) G)*test G) ≤
        ε+(∑ σ : Perm (x i), finiteMean (fun G =>
          uncut (b i) (k i) f (rename σ.symm P) G*test G))/(x i).factorial := by
  obtain ⟨d,dp,ds,budget⟩ := choose_error ep
  have ht : δ < 1 := by linarith
  have sh := mix_sparse (L:=fun i => (x i)/(4*b i)) h hk lo ht dp
    (Eventually.of_forall fun _ => Nat.mul_div_le _ _)
  have ready := Witness.ready_window h (by norm_num : (1:ℝ)/8 < 3/4) (by norm_num)
    (by norm_num : (0:ℝ) < 3/4) (show 0 < d/2 by positivity)
  have guard := Witness.geometry_window h (by linarith) hg
  have choice := choice_window h hk (fBound_order h) lo ht z gap dp
  filter_upwards [peak_geometry h,choice,absent_window h hk lo dp ds,sh,clip_lower h hk lo ht dp kp,
    long_window h hk lo hi z kp dp,guard,ready,Witness.slot_window h,room_window h] with
    i geom ci ab short low high ge wide slot room P f upper p pr size top pf enough test unit
  obtain ⟨r,⟨zr,rz⟩,cut⟩ := ci
  let D := Witness.charge (x i)
  let m := b i/1000
  let R (σ : Perm (x i)) := rename σ.symm P
  have hb : 3 ≤ b i := by omega
  have bp : 0 < b i := by omega
  have v : (univ : Block (x i)).card = x i := by rw [card_univ,Fintype.card_fin]
  have origin : Shape P (b i) (k i) := ⟨p.dis,p.cap,top⟩
  have shape (σ : Perm (x i)) : Shape (R σ) (b i) (k i) := by
    have ps := p.moved σ.symm
    exact ⟨ps.dis,ps.cap,by unfold R;rw [topBlocks_rename,rename_card,top]⟩
  have card (σ : Perm (x i)) : (internal (R σ)).card = f :=
    (internal_rename_card P σ.symm p.dis).trans pf
  have law (σ : Perm (x i)) := ab v (shape σ) (card σ)
  have first (σ : Perm (x i)) : tail (x i) (b i) r-5*d ≤
      finiteMean (screened (b i) (k i) f (g i) m D z κ r (R σ)) := by
    have u := screened_lower (law σ) bp ge (p.moved σ.symm) (low cut zr (shape σ) (card σ))
    refine le_trans ?_ u
    have t : 4/D ≤ d/2 := wide.loss
    change _ ≤ tail (x i) (b i) r-4*d-8/D
    rw [show 8/D = 2*(4/D) by ring]
    linarith only [t]
  have w := wide.wide (x:=x i) (by linarith only [Nat.cast_nonneg (α:=ℝ) (x i)]) le_rfl
  have second (σ : Perm (x i)) :
      finiteMean (fun τ => innerCost (b i) (k i) f (g i) m D z κ r (R σ) (R τ)) ≤
        sparseTotal (x i) (b i) r d+d := by
    have si : Witness.points (R σ) = x i := (Witness.points_moved σ.symm P).trans size
    have eq (j : ℕ) : (Witness.classes (R σ) j).card = (Witness.classes P j).card := by
      unfold R
      rw [Witness.classes_moved,rename_card]
    have en : Enough (R σ) (b i) (k i) z κ := by
      unfold Enough R
      rw [Witness.expected_moved]
      exact enough
    have cost := high (shape σ) (card σ) (p.moved σ.symm).size si en
    have sp : Short (b i) (k i) f (R σ) P r d := short cut _ _ _ (shape σ) origin (card σ) pf
    rw [perm_mean]
    exact pair_row (p.moved σ.symm) p pf (pr.moved σ.symm) si eq slot w room (law σ) sp cost
  rw [← perm_mean]
  exact trade R hb (ab v origin pf).positive dp ep budget first second rz test unit

#print axioms exchange_window
end CountGate

end Response.Zigzag.Replica.FibreRepair
