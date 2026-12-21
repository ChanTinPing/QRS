module

public import ERNoiseActual
public import ERNoiseRole
@[expose] public section

/-! Average over actual iid macro words. The graph test can depend on
the full list of words but does not see the role of the added macro. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

variable {d : ℝ} {k n l m : ℕ} {A : Type} [Fintype A]
    (hd : 0 < d) (π : Stars l A k) (rev : A → A)

theorem noise_buffer {r : ℝ} {w : Input l A k n × (Fin m → A)} (hw : bands hd π rev r w)
    (room : ∀ s, 2*r + 4*B l ≤ (2*(n*B l:ℝ)-2*m) * (marginal hd π).w s) (s : A) :
    Pairing.demand rev (Pairing.asks rev w.2) s + 2*(2*B l) ≤
      (Pairing.blank rev (labels w.1)).stock s := by
  have h1 := (abs_le.mp (hw.1 s)).1
  have h2 := (abs_le.mp (hw.2 s)).2
  push_cast at h1 h2
  have bound : (Pairing.demand rev (Pairing.asks rev w.2) s:ℝ) + 2*(2*B l) ≤
      ((Pairing.blank rev (labels w.1)).stock s:ℝ) := by
    linarith only [h1,h2,room s]
  exact_mod_cast bound

theorem noise_stage (hr : Function.Involutive rev)
    (sym : ∀ a, supply hd π (rev a) = supply hd π a)
    (pos : ∀ a, 0 < supply hd π a) {c ε r : ℝ}
    (hm : 0 < m) (hc : 0 ≤ c) (he : 0 ≤ ε) (hr₀ : 0 ≤ r)
    (ht : ∀ a, 4*c / Real.sqrt (((m:ℝ)+1) * (marginal hd π).w a) ≤ ε)
    (room : ∀ s, 2*r + 4*B l ≤ (2*(((n+1:ℕ):ℝ)*B l)-2*m) * (marginal hd π).w s)
    (F : Input l A k (n+1) → Graph (Slots ((n+1)*B l)) → ℝ)
    (short : ∀ x, ShortGraph c (F x)) :
    avg (inventory hd π (n+1)) (fun x => avg (Probe.uniform (Fin (n+1))) (fun j =>
      avg (iid (marginal hd π) (Fin m)) (fun r =>
        orderRead hr (labels x) (Sum.elim r (starTags (x j).2)) (F x)))) ≤
      avg (inventory hd π (n+1)) (fun x =>
        avg (iid (marginal hd π) (Fin m ⊕ Fin (2*B l))) (fun r =>
          orderRead hr (labels x) r (F x))) +
        (4*c*((Fintype.card A:ℝ)*(r/((n:ℝ)+1))) + 4*((2*B l:ℕ):ℝ)^2*ε +
          2 * exposure A l (n+1) m r * ((Fintype.card (Slots ((n+1)*B l)):ℝ)^2*c)) := by
  let G (x : Input l A k (n+1)) (t : Fin m → A) := bands hd π rev r (x,t)
  have bound (x : Input l A k (n+1)) := Noise.finite hr (labels x) (marginal hd π)
    (Probe.uniform (Fin (n+1))) (fun j => starTags (x j).2) (stockOK hd π rev r x)
    (G x) (fun _ hg => ⟨hg.1,noise_buffer hd π rev hg room⟩) hc (short x) pos he ht
    (D:=(Fintype.card A:ℝ)*(r/((n:ℝ)+1))) (by positivity)
    (fun hx => role_drift hd π rev hx)
  have low := bands_bad hd π rev hr sym (Nat.succ_pos n) hm hr₀
  simp only [prefixLaw,bad_avg,avg_mix,avg_push] at low
  refine (Probe.mono (inventory hd π (n+1)) bound).trans ?_
  rw [Probe.add,Probe.add,avg_const,scale_right,Probe.scale]
  simp only [bad_avg,G]
  exact add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left low (by norm_num)) (by positivity)))

#print axioms noise_stage
end Response.ERLower.Macro
