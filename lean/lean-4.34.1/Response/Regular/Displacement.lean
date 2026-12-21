module

public import Response.Regular.GoodWord
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C Ω : Type*} [Fintype Ω] [DecidableEq C] [Fintype C] {d : ℕ}

theorem displacement (p : Ω → ℝ) (c : Ω → Labels C) (J : Ω → Fin d → Bool × Bool)
    (ports : Ω → Fin d → Labels C × Labels C) (H : Labels C → Labels C → ℝ)
    (law : PortLaw p ports H) (masking : ∀ x i, (ports x i).1 = mask (c x) (J x i))
    (hd : 0 < (d:ℝ)) (a : Labels C) :
    (∑ x, p x * move (c x) a (J x)) = (∑ b, H a b) - fiber c p a := by
  let f := fun b : Labels C => if b = a then (1:ℝ) else 0
  have e := law (fun b _ => f b)
  have t : (∑ i, ∑ j, H i j * f i) = ∑ j, H a j := by
    rw [Finset.sum_comm]
    simp [f]
  rw [t] at e
  have step (x) : d * (p x * move (c x) a (J x)) =
      p x*(∑ i, f (ports x i).1) - d*(if c x = a then p x else 0) := by
    unfold move
    rw [mul_left_comm,mul_div_cancel₀ _ hd.ne',Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    simp_rw [masking]
    unfold f
    by_cases g : c x = a <;> simp only [g,↓reduceIte] <;> ring
  apply mul_left_cancel₀ hd.ne'
  rw [Finset.mul_sum]
  simp_rw [step]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,e,mul_sub]
  rfl

abbrev TwoWords (C : Type*) [Fintype C] [DecidableEq C] (d : ℕ) :=
  GoodWord C (d+1) × GoodWord C (d+1)

def centres (x : TwoWords C d) := (signal x.1.val,signal x.2.val)

def wordMasks (x : TwoWords C d) (i : Fin (d+1)) := (changed x.1.val i,changed x.2.val i)

def wordPorts (x : TwoWords C d) := doublePort (x.1.val,x.2.val)

theorem displacement_difference {p : ℝ}
    (fp : (1-Fintype.card C*p)*Z p (Fintype.card C) d = Y p (Fintype.card C) d)
    (hz : 0 < Z p (Fintype.card C) d)
    (hp : 1-p ≠ 0) (hq : q p (Fintype.card C) ≠ 0)
    (ν : TwoWords C d → ℝ) (H : Labels C → Labels C → ℝ)
    (law : PortLaw ν wordPorts H) (a : Labels C) :
    (∑ b, H a b) - pairPort p a -
      (fiber centres ν a - fiber (centres (d:=d)) (pairedLaw p) a) =
      ∑ x, (ν x - pairedLaw p x) * move (centres x) a (wordMasks x) := by
  have hd : 0 < ((d+1:ℕ):ℝ) := by positivity
  have mk (x : TwoWords C d) (i : Fin (d+1)) : (wordPorts x i).1 = mask (centres x) (wordMasks x i) :=
    paired_mask (x.1.val,x.2.val) i x.1.property x.2.property
  have actual := displacement ν centres wordMasks wordPorts H law mk hd a
  have base := displacement (pairedLaw p) centres wordMasks wordPorts _
    (valid_ports fp hz hp hq) mk hd a
  have row : (∑ b, tensor (q p (Fintype.card C)) p a b * (pairPort p a * pairPort p b)) =
      pairPort p a := by
    simp_rw [mul_left_comm (tensor _ _ a _) (pairPort p a)]
    rw [← Finset.mul_sum,tensor_unit hp hq,mul_one]
  rw [row] at base
  simp only [sub_mul,Finset.sum_sub_distrib]
  linarith only [base,actual]

end Response.Regular
