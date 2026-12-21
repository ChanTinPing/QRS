module

public import ERReverseChild
public import ERReverseIncidence
@[expose] public section

/-! Move the continuation charge to the next depth. Taking the
transpose of ordered pairs in each individual star is enough. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe Macro ReportFixed
open scoped Classical

variable {l k n : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)
    (Γ : Channel (Letters hd hk H))

theorem site_compare (f g : Price H.J k l)
    (h : ∀ j, ∀ w, (baseStars hk H j).w w ≠ 0 →
      ∑ i, f ⟨j,i⟩ (fun u => (w u).tag) ≤ ∑ i, g ⟨j,i⟩ (fun u => (w u).tag)) :
    siteMean hd hk H f ≤ siteMean hd hk H g := by
  rw [siteMean,siteMean,sockets_by_type,sockets_by_type]
  refine Probe.mono _ fun j => div_le_div_of_nonneg_right ?_ (by positivity)
  have e (q : Price H.J k l) := avg_finset_sum' (univ : Finset (Fin (j.val+1)))
    (baseStars hk H j) (fun w i => q ⟨j,i⟩ (fun u => (w u).tag))
  refine le_trans (e f).symm.le (le_trans ?_ (e g).le)
  rw [avg,avg]
  refine sum_le_sum fun w _ => ?_
  by_cases hw : (baseStars hk H j).w w = 0
  · rw [hw,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (h _ _ hw) (Probe.Law.nonneg _ _)

theorem tail_change {J : Type} (i : Fin (n+1)) (a : Fin n) (u : Fin (n+1) → J) (v : J) :
    tail i (Function.update u (i.succAbove a) v) = Function.update (tail i u) a v := by
  funext b
  by_cases h : b = a
  · simp [tail,h]
  have ne : i.succAbove b ≠ i.succAbove a := fun e => h (Fin.succAbove_right_injective e)
  simp [tail,Function.update_of_ne h,Function.update_of_ne ne]

def Through (G G' : Gauge H.J) :=
  ∀ (j : Z l) (u : Fin j.val → H.J) (f : H.J → ℝ),
    (∑ a, G.read (u a) (fun z => f (H.build j (Function.update u a z)))) ≤
      G'.read (H.build j u) f

def shellCharge (G : Gauge H.J) (a : Tag H.J k) :=
  G.read a.2.1 (bareCharge hd hk H Γ a)

def future (G : Gauge H.J) : Price H.J k l := fun t w =>
  G.read (w t.2).2.1 (fun z => nextPrice hd hk H Γ z t w)

theorem flip_word (G G' : Gauge H.J) (step : Through H G G')
    (j : Z l) (w : PhysicalWord H.J k j.val)
    (built : ∀ i, (w i).1.1 = H.build j (tail i (fun b => (w b).2.1))) :
    (∑ i, future hd hk H Γ G ⟨j,i⟩ w) ≤ ∑ i, shellCharge hd hk H Γ G' (w i).swap := by
  let u := fun i => (w i).2.1
  let F (i b : Fin (j.val+1)) := G.read (u i) (fun z =>
    bareCharge hd hk H Γ (w b).swap (H.build j (tail b (Function.update u i z))))
  refine le_trans (b:=∑ i, ∑ b : OtherPorts i, F i b.val) ?_ ?_
  · refine sum_le_sum fun i _ => ?_
    exact G.sum (u i) univ (fun b : OtherPorts i => fun z =>
      bareCharge hd hk H Γ (w b.val).swap (bumped H ⟨j,i⟩ w z b))
  rw [flip_sum]
  refine sum_le_sum fun b _ => ?_
  rw [other_sum]
  change _ ≤ G'.read (w b).1.1 (bareCharge hd hk H Γ (w b).swap)
  rw [built]
  refine le_trans ?_ (step j (tail b u) (bareCharge hd hk H Γ (w b).swap))
  exact sum_le_sum fun i _ => G.mono _ fun z => by
    change bareCharge hd hk H Γ _ (H.build j (tail b (Function.update u (b.succAbove i) z))) ≤ _
    rw [tail_change]

theorem flip_mean (hs : Stationary hk H.ν H.U hd H.build)
    (G G' : Gauge H.J) (step : Through H G G') :
    siteMean hd hk H (future hd hk H Γ G) ≤
      ∑ a, supply hd (baseStars hk H) a * shellCharge hd hk H Γ G' a := by
  rw [← site_symm hd hk H hs]
  apply site_compare
  intro j w hw
  exact flip_word hd hk H Γ G G' step j _ (built_sample hk H j w hw)

#print axioms flip_mean
end Response.ERLower.WordKernel
