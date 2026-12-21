module

public import CriticalQueryFixedSampleOrderedKL
public import CriticalQueryHellingerProjection
@[expose] public section

/-!
# Monotone adaptive Bernoulli domination
Each actual query may depend on its full private past. A common upper
rate can still be emitted as an exactly iid tape. This is the finite
coupling behind a bounded-depth positive genealogy majorant; no likelihood
comparison, no ceiling or window rounding, and no iid truth assumption.
-/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

instance pathDecidableEq : (n : ℕ) → DecidableEq (Path Y n)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | n+1 => by
    letI : DecidableEq (Path Y n) := pathDecidableEq n
    exact inferInstanceAs (DecidableEq (Y × Path Y n))

def mapPath (f : X → Y) : (n : ℕ) → Path X n → Path Y n
  | 0,_ => PUnit.unit
  | n+1,p => (f p.1,mapPath f n p.2)

def constantTape (q : FiniteLaw Y) : (n : ℕ) → FiniteLaw (Path Y n)
  | 0 => nilLaw
  | n+1 => join q (fun _ => constantTape q n)

/-- Exact whole independent tape, even if the hidden branch alters every
future kernel on the fine state. Only the one-step mapped marginal is fixed. -/
theorem constant_marginal_tape (K : List X → FiniteLaw X) (f : X → Y) (q : FiniteLaw Y)
    (hk : ∀ h, (mapLaw (K h) f).mass = q.mass) (h : List X) (n : ℕ) :
    pushMass (mapPath f n) (pathLaw K h n).mass = (constantTape q n).mass := by
  classical
  induction n generalizing h with
  | zero =>
    funext y
    have he (x : Path X 0) : mapPath f 0 x = y := by cases y; rfl
    change (∑ x : Path X 0, if mapPath f 0 x = y then (pathLaw K h 0).mass x else 0) = 1
    simp only [he,if_true,(pathLaw K h 0).total]
  | succ n ih =>
    funext w
    change (∑ z : X×Path X n, if mapPath f (n+1) z = w then
      (join (K h) (fun i => pathLaw K (i::h) n)).mass z else 0) =
      q.mass w.1*(constantTape q n).mass w.2
    rw [Fintype.sum_prod_type]
    have hp x z : mapPath f (n+1) (x,z) = w ↔ f x = w.1 ∧ mapPath f n z = w.2 :=
      ⟨fun e => ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩,
        fun e => Prod.ext e.1 e.2⟩
    have he (x : X) : (∑ z : Path X n, if mapPath f (n+1) (x,z) = w then
        (join (K h) (fun i => pathLaw K (i::h) n)).mass (x,z) else 0) =
          (if f x = w.1 then (K h).mass x else 0)*(constantTape q n).mass w.2 := by
      by_cases hf : f x = w.1
      · rw [if_pos hf, ← congrFun (ih (x::h)) w.2, pushMass,mul_sum]
        exact sum_congr rfl (fun z _ => by by_cases hh : mapPath f n z=w.2 <;>
          simp [join,hp,hf,hh])
      · simp only [hp,hf,false_and,if_false,sum_const_zero,zero_mul]
    simp only [he,← sum_mul]
    have hm : (∑ x, if f x=w.1 then (K h).mass x else 0) = q.mass w.1 :=
      congrFun (hk h) w.1
    rw [hm]

end

namespace BernoulliCoupling
variable {X : Type*}

/-- Flags (actual, proposed). Genuine accepted bits only occupy (1,1). -/
def monoMass (a b : ℝ) : Bool×Bool → ℝ
  | (false,false) => 1-b
  | (false,true) => b-a
  | (true,false) => 0
  | (true,true) => a

def monoLaw (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : FiniteLaw (Bool×Bool) where
  mass := monoMass a b
  nonneg z := by
    rcases z with ⟨x,y⟩
    cases x <;> cases y <;> simp only [monoMass] <;> linarith
  total := by simp [Fintype.sum_prod_type,Fintype.sum_bool,monoMass]

theorem mono_left_mass (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (mapLaw (monoLaw a b ha hab hb) Prod.fst).mass =
      (bern a ha (hab.trans hb)).mass := by
  funext z
  cases z <;> simp [mapLaw,pushMass,Fintype.sum_prod_type,Fintype.sum_bool,monoLaw,monoMass,bern]

theorem mono_right_mass (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (mapLaw (monoLaw a b ha hab hb) Prod.snd).mass =
      (bern b (ha.trans hab) hb).mass := by
  funext z
  cases z <;> simp [mapLaw,pushMass,Fintype.sum_prod_type,Fintype.sum_bool,monoLaw,monoMass,bern]

theorem proposal_tape_iid (a : List (Bool×Bool) → ℝ) (b : ℝ)
    (ha : ∀ h, 0 ≤ a h) (hab : ∀ h, a h≤b) (hb : b≤1)
    (h : List (Bool×Bool)) (n : ℕ) :
    pushMass (mapPath Prod.snd n)
      (pathLaw (fun h => monoLaw (a h) b (ha h) (hab h) hb) h n).mass =
        (constantTape (bern b ((ha []).trans (hab [])) hb) n).mass :=
  constant_marginal_tape _ _ _ (fun h => mono_right_mass (a h) b (ha h) (hab h) hb) h n

#print axioms constant_marginal_tape

def allDominated : (n : ℕ) → Path (Bool×Bool) n → Prop
  | 0,_ => True
  | n+1,w => (w.1.1 = true → w.1.2 = true) ∧ allDominated n w.2

theorem proposal_dominates_on_support (a : List (Bool×Bool) → ℝ) (b : ℝ)
    (ha : ∀ h, 0 ≤ a h) (hab : ∀ h, a h≤b) (hb : b≤1)
    (h : List (Bool×Bool)) (n : ℕ) (w : Path (Bool×Bool) n)
    (hw : 0 < (pathLaw (fun h => monoLaw (a h) b (ha h) (hab h) hb) h n).mass w) :
    allDominated n w := by
  induction n generalizing h with
  | zero => trivial
  | succ n ih =>
    have hM : 0 < monoMass (a h) b w.1 *
          (pathLaw (fun h => monoLaw (a h) b (ha h) (hab h) hb) (w.1::h) n).mass w.2 := hw
    have hP0 := (monoLaw (a h) b (ha h) (hab h) hb).nonneg w.1
    have hT0 := (pathLaw (fun h => monoLaw (a h) b (ha h) (hab h) hb) (w.1::h) n).nonneg w.2
    change 0 ≤ monoMass (a h) b w.1 at hP0
    have hPos : 0 < monoMass (a h) b w.1 := by
      by_contra! hn
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn hT0)) hM
    have hT : 0 < (pathLaw (fun h => monoLaw (a h) b (ha h) (hab h) hb) (w.1::h) n).mass w.2 := by
      by_contra! hn
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hP0 hn)) hM
    refine ⟨?_, ih (w.1::h) w.2 hT⟩
    intro hs
    cases ht : w.1.2 with
    | true => rfl
    | false =>
      have he : w.1 = (true,false) := Prod.ext hs ht
      rw [he] at hPos
      exact (lt_irrefl (0:ℝ) hPos).elim

#print axioms proposal_dominates_on_support

#print axioms proposal_tape_iid
end BernoulliCoupling
end JSP960.CriticalQuery.Predictable

