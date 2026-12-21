module

public import ZigzagProfileRoom
public import ZigzagPositiveWindow
@[expose] public section

/-! A retained type has a common saddle and realizable integer profile,
regardless of the underlying vertex sets. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Tilt Residue
variable {n b k m : ℕ} {q : ℕ × ℕ} {G : Graph n} {P : Selection n b}

def sites (n b : ℕ) (q : ℕ × ℕ) := remnant n b q.2 - q.1*b
def colors (k : ℕ) (q : ℕ × ℕ) := k - q.2 - q.1
def saddle (n b k : ℕ) (q : ℕ × ℕ) := yStar b (sites n b q) (colors k q)

theorem sizes_of_batch (hp : P ∈ batch G b m q) :
    (left P.1 P.2).card = sites n b q := by
  have h := (mem_menu (mem_batch.mp hp).1).2.2
  rw [← (mem_batch.mp hp).2,Residue.left,card_compl,Fintype.card_fin,
    card_union_of_disjoint h.2.2.2.2,covered h.1,covered h.2.2.1]
  simp only [sites,counts,remnant]
  omega

structure Dimensions (n b k : ℕ) (q : ℕ × ℕ) : Prop where
  big : 50 ≤ b
  nonempty : 1 ≤ sites n b q
  positive : 1 ≤ colors k q
  fit : colors k q + q.1 + q.2 = k
  many : (n:ℝ) ≤ 8*(b:ℝ)*colors k q
  optimum : critical b (sites n b q) (colors k q) (saddle n b k q)
  lower : 2 ≤ gap b (saddle n b k q)
  upper : gap b (saddle n b k q) ≤ 12
  mass : baseMass n b k q = exp (logWeight b (sites n b q) (colors k q) (saddle n b k q))

theorem dimensions (hm : 20*m*(b+1) ≤ n) (hk : narrow n b k)
    (hq : (batch G b m q).Nonempty) : Dimensions n b k q := by
  obtain ⟨P,hp⟩ := hq
  have hw := (mem_menu (mem_batch.mp hp).1).2.2
  have ht := (Nat.mul_le_mul_right (b+1) (Nat.mul_le_mul_left 20 hw.2.2.2.1)).trans hm
  have hh : n ≤ 2*remnant n b P.2.card := by
    unfold remnant
    rw [mul_assoc] at ht
    omega
  have hs : 20*P.1.card*b ≤ 2*remnant n b P.2.card := hw.2.1.trans hh
  have hr := residual hk ht
  obtain ⟨hx,hj,hX,hJ⟩ := sizes hk hm hw
  have he := sizes_of_batch hp
  rw [he] at hx hX
  rw [← (mem_batch.mp hp).2] at hx hX ⊢
  have hg := residual_gap hr hs
  have hy := stationary hr hs
  have hn := (hr.room hs).2.1
  rw [← hJ] at hn
  rw [← hX,← hJ] at hg hy
  refine ⟨hk.1.size,hx,hj,?_,?_,hy,hg.1,hg.2,?_⟩
  · simp only [colors,counts]; omega
  · have ha := hk.1.size
    rw [div_le_iff₀ (by positivity)] at hn
    simp only [colors,counts]
    linarith only [hn,show (n:ℝ) ≤ 2*remnant n b P.2.card by exact_mod_cast hh]
  unfold baseMass termWeight saddle
  simp only [counts,colors] at hX ⊢
  rw [← hX,← hJ]

theorem templates (h : Dimensions n b k q) (hr : roomy b (colors k q))
    (G : Graph n) (m : ℕ) :
    ∃ f, Shape b (sites n b q) (colors k q) (saddle n b k q) f ∧
      ∀ P ∈ batch G b m q, ∃ D ∈ parts (left P.1 P.2) b (colors k q),
        ∀ i ∈ Ico 1 b, multiplicity D i = f i := by
  obtain ⟨f,hf⟩ := round h.big h.positive h.optimum (ready h.big h.lower h.upper hr).2
  exact ⟨f,hf,fun _ hp => realize f hf.classes (hf.sites.trans (sizes_of_batch hp).symm)⟩

#print axioms dimensions
#print axioms templates
end Response.Zigzag.Replica.Profile
