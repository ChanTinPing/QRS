module

public import RegularSockets
public import Response.Regular.Factorial
@[expose] public section

/-!
# The two short counts in a socket pairing

A loop is counted at its smaller socket. For a pair of parallel edges
use the smaller vertex and the two incident sockets in increasing order.
Thus a class of three parallel edges contributes three pairs. No loop
is included among the pairs.
-/

noncomputable section
namespace Response.Regular.PairingLimit
open Finset Filter Real
open scoped Classical Topology

section FixedSize
variable {n d : ℕ}

def loopSet (f : socket n d → socket n d) : Finset (socket n d) :=
  univ.filter fun a => (f a).1 = a.1 ∧ a.2 < (f a).2

def doubleSet (f : socket n d → socket n d) : Finset (Fin n × Fin d × Fin d) :=
  univ.filter fun z => z.2.1 < z.2.2 ∧ z.1 < (f (z.1,z.2.1)).1 ∧
    (f (z.1,z.2.1)).1 = (f (z.1,z.2.2)).1

def short (f : socket n d → socket n d) (i : Fin 2) : ℕ :=
  if i = 0 then (loopSet f).card else (doubleSet f).card

variable {f : socket n d → socket n d}

private theorem no_loop (hi : Function.Involutive f) (hf : ∀ i, f i ≠ i)
    (hl : loopSet f = ∅) (a : socket n d) : (f a).1 ≠ a.1 := by
  intro he
  have hn : (f a).2 ≠ a.2 := fun h => hf a (Prod.ext he h)
  have hnone (b : socket n d) (hb : b ∈ loopSet f) : False := by
    rw [hl] at hb
    exact notMem_empty _ hb
  obtain h | h := lt_or_gt_of_ne hn
  · exact hnone (f a) (mem_filter.mpr ⟨mem_univ _, by rw [hi]; exact ⟨he.symm,h⟩⟩)
  · exact hnone a (mem_filter.mpr ⟨mem_univ _,he,h⟩)

private theorem inject_small (hd : doubleSet f = ∅) (v : Fin n) (i j : Fin d)
    (hv : v < (f (v,i)).1) (he : (f (v,i)).1 = (f (v,j)).1) : i = j := by
  have hnone (a b : Fin d) (hab : a < b) (h : v < (f (v,a)).1)
      (e : (f (v,a)).1 = (f (v,b)).1) : False := by
    have hm : (v,a,b) ∈ doubleSet f := mem_filter.mpr ⟨mem_univ _,hab,h,e⟩
    rw [hd] at hm
    exact notMem_empty _ hm
  obtain h | rfl | h := lt_trichotomy i j
  · exact (hnone _ _ h hv he).elim
  · rfl
  · exact (hnone _ _ h (hv.trans_eq he) he.symm).elim

private theorem inject_all (hi : Function.Involutive f)
    (hl : ∀ a, (f a).1 ≠ a.1) (hd : doubleSet f = ∅) (v : Fin n) :
    Function.Injective fun i => (f (v,i)).1 := by
  intro i j he
  change (f (v,i)).1 = (f (v,j)).1 at he
  obtain hv | hv := lt_or_gt_of_ne (hl (v,i))
  · let w := (f (v,i)).1
    let a := (f (v,i)).2
    let b := (f (v,j)).2
    have ha : f (w,a) = (v,i) := hi _
    have hb : f (w,b) = (v,j) := by
      unfold w b
      rw [he, Prod.mk.eta, hi]
    have hab := inject_small hd w a b (by rw [ha]; exact hv) (by rw [ha,hb])
    rw [hab,hb] at ha
    exact (Prod.mk.inj ha).2.symm
  · exact inject_small hd v i j hv he

/-- The criterion is exact even when there are more than two edges in
a parallel class. -/
theorem simple_iff (hi : Function.Involutive f) (hf : ∀ i, f i ≠ i) :
    (∃ G, realizes G f) ↔ short f = 0 := by
  constructor
  · rintro ⟨G,_,hinj,hadj⟩
    have hl : loopSet f = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun a ha => ?_
      exact (G.loopless.irrefl a.1) ((hadj _ _).mpr ⟨a.2,(mem_filter.mp ha).2.1⟩)
    have hd : doubleSet f = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun z hz => ?_
      obtain ⟨h,_,e⟩ := (mem_filter.mp hz).2
      exact h.ne (hinj z.1 e)
    funext i
    simp [short,hl,hd]
  · intro hs
    have hl : loopSet f = ∅ := card_eq_zero.mp (by simpa [short] using congrFun hs 0)
    have hd : doubleSet f = ∅ := card_eq_zero.mp (by simpa [short] using congrFun hs 1)
    have hn := no_loop hi hf hl
    let G : SimpleGraph (Fin n) :=
      { Adj := fun v w => ∃ i, (f (v,i)).1 = w
        symm := by
          constructor
          rintro v w ⟨i,rfl⟩
          exact ⟨(f (v,i)).2, congrArg Prod.fst (hi (v,i))⟩
        loopless := ⟨fun v ⟨i,h⟩ => hn (v,i) h⟩ }
    exact ⟨G,hi,inject_all hi hn hd,fun _ _ => Iff.rfl⟩

end FixedSize

/-- Unnormalized mass of a fixed vector of longer counts on the simple
event. The simple event has limiting mass given by the zero atom of the
two actual short counts. -/
theorem short_limit {d m : ℕ} (τ : (n : ℕ) → socket n d → socket n d)
    (X : (n : ℕ) → Config d n → Fin m → ℕ)
    (pairs : ∀ᶠ n in admissible d, Function.Involutive (τ n) ∧ ∀ i, τ n i ≠ i)
    (mom : FactorialLimits (fun n (_ : Config d n) => (Fintype.card (Config d n) : ℝ)⁻¹)
      (fun n σ => Sum.elim (short (mate (τ n) σ)) (X n σ))
      (Sum.elim (fun i : Fin 2 => cycleRate ((d:ℝ)-1) i.val)
        (fun i : Fin m => cycleRate ((d:ℝ)-1) (i.val+2))) (admissible d))
    (x : Fin m → ℕ) :
    Tendsto (fun n => cell (restricted τ n) (X n) x) (admissible d)
      (𝓝 (exp (-(∑ j ∈ range 2, cycleRate ((d:ℝ)-1) j)) *
        atom (fun i : Fin m => cycleRate ((d:ℝ)-1) (i.val+2)) x)) := by
  have h := joint_points _ _ (fun n σ => by positivity) _ mom (Sum.elim 0 x)
  let r := cycleRate ((d:ℝ)-1)
  have he : atom (Sum.elim (fun i : Fin 2 => r i.val) (fun i : Fin m => r (i.val+2)))
      (Sum.elim 0 x) =
      exp (-(∑ j ∈ range 2, r j)) * atom (fun i : Fin m => r (i.val+2)) x := by
    unfold atom
    rw [Fintype.prod_sum_type, ← Fin.sum_univ_eq_sum_range, ← sum_neg_distrib, exp_sum]
    simp [poissonAtom]
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [pairs] with n hn
  refine sum_congr rfl fun σ _ => ?_
  have hi : Function.Involutive (mate (τ n) σ) := by
    intro i
    simp [mate, hn.1 _]
  have hf (i) : mate (τ n) σ i ≠ i := by
    intro e
    exact hn.2 (σ.symm i) (by simpa [mate] using congrArg σ.symm e)
  have heq : Sum.elim (short (mate (τ n) σ)) (X n σ) = Sum.elim (0 : Fin 2 → ℕ) x ↔
      X n σ = x ∧ short (mate (τ n) σ) = 0 := by
    constructor
    · intro e
      exact ⟨funext fun i => congrFun e (.inr i), funext fun i => congrFun e (.inl i)⟩
    · rintro ⟨a,b⟩
      rw [a,b]
  simp only [restricted, simpleWeight, simple_iff hi hf, heq, ite_and]

#print axioms simple_iff
#print axioms short_limit
end Response.Regular.PairingLimit
