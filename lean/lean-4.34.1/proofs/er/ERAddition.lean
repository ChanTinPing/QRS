module

public import ERFreshCompare
public import ERTargetRead
@[expose] public section

/-! The fresh increment is negligible uniformly over the entire late
window, including its earliest stage and all pin depths. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

private theorem combine {x a b c d y u v w z q ε : ℝ} (gap : x ≤ a-y+q)
    (openCost : a ≤ b+u+v) (move : b ≤ c+w) (noise : c ≤ d+ε)
    (target : d ≤ y+z) (hu : u ≤ ε) (hv : v ≤ ε) (hw : w ≤ ε) (hz : z ≤ ε) (hq : q ≤ ε) :
    x ≤ 6*ε := by linarith

variable {d : ℝ} {k l : ℕ} {C : ℕ → Type} [∀ l, Fintype (C l)]
    (hd : 0 < d) (rev : ∀ l, C l → C l) (P : ∀ l, Stars l (C l) k)

theorem fresh_uniform (hr : Function.Involutive (rev l))
    (sym : ∀ a, supply hd (P l) (rev l a) = supply hd (P l) a)
    (pos : ∀ a, 0 < supply hd (P l) a) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ n : ℕ, ∀ lo : start (B l) (earlyPairs l i) ≤ n, n < N d l i →
      ∀ b : LateRow hd (P l) (rev l) i n, ∀ t ∈ range (depths i),
        freshGap hd rev P l i n b lo t ≤ 6*ε := by
  filter_upwards [reserve_cost hd (P l) (rev l) pos ε he,addition_fees hd l (C l) ε he,
    noise_compare hd (P l) (rev l) hr sym pos ε he,
    clip_top.eventually (eventually_ge_atTop (1:ℝ))] with i rate fees noise large
  intro n lo hi b t ht
  let := b.letters
  let := b.coordinates
  let : Nonempty (Slots ((n+1)*B l)) := ⟨⟨⟨0,Nat.mul_pos (Nat.succ_pos _) (B_pos l)⟩,false⟩⟩
  let c := Real.sqrt (clipScale i)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have small : c ≤ clipScale i := Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
  obtain ⟨r₀,h₀,fit,pay⟩ := rate n lo hi b
  obtain ⟨pin,old,big,tail⟩ := fees n lo hi t ht
  obtain ⟨F,hf,gap⟩ := gap_witness hd rev P b lo t hc
  have hh := (b.shorter (suffix_size lo)).unname h₀ fit hc hf
  have moved := replace_pins hd (P l) hr (n*B l-hiddenPairs l i-B l) hc hf
  have cmp := noise n lo hi (publicRead F) (fun x => short_mono small (public_short hf x))
  have goal := target_read hd (P l) (rev l) lo b hc F hf
  exact combine gap hh moved cmp goal old pay pin big tail

theorem addition_of_stock (hr : ∀ l, Function.Involutive (rev l))
    (sym : ∀ᶠ l in atTop, ∀ a, supply hd (P l) (rev l a) = supply hd (P l) a)
    (pos : ∀ l a, 0 < supply hd (P l) a) : Addition hd rev P := by
  intro ε he
  filter_upwards [sym] with l sy
  have hb : 0 < (B l:ℝ) := by exact_mod_cast B_pos l
  have small : 0 < ε * B l / 6 := by positivity
  filter_upwards [fresh_uniform hd rev P (hr l) sy (pos l) small] with i bound
  intro n lo hi b
  exact (sum_le_sum (bound n lo hi b)).trans_eq (by
    rw [sum_const,card_range,nsmul_eq_mul]; ring)

#print axioms addition_of_stock
end Response.ERLower.Macro
