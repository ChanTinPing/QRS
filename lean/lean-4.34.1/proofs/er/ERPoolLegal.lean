module

public import ERPoolGeometry
@[expose] public section

/-! Legal star words and a single decoding function on the alphabet
suffice for legal glued marks on every successful shuffle. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe Response.SATGraph PortPool
open scoped Classical

variable {d : ℝ} {k l i : ℕ} {A : Type} [Fintype A]
    (rev : A → A) (send : A → Option (Fin k))

def decoded (u : PortPool.Letter A k) : Prop :=
  u.incoming = send (rev u.tag) ∧ u.outgoing = send u.tag

def honest (κ : Z l → Probe.Law (Tape l A k)) :=
  ∀ j t, (κ j).w t ≠ 0 →
    (∀ x, decoded rev send (t x)) ∧ ∀ a : Fin (count j),
      legal (fun b => (t ((positions j).symm (a,b))).incoming)
        (fun b => (t ((positions j).symm (a,b))).outgoing)

def starRules (π : ∀ j : Z l, Probe.Law (Fin (j.val+1) → PortPool.Letter A k)) :=
  ∀ j w, (π j).w w ≠ 0 → (∀ b, decoded rev send (w b)) ∧
    legal (fun b => (w b).incoming) (fun b => (w b).outgoing)

theorem tensor_supported {J X : Type} [Fintype X] [Fintype J] [DecidableEq J]
    {p : J → Probe.Law X} {x : J → X} (h : (tensor p).w x ≠ 0) (j : J) :
    (p j).w (x j) ≠ 0 := by
  intro eq
  exact h (prod_eq_zero (mem_univ j) eq)

theorem honest_star {π : ∀ j : Z l, Probe.Law (Fin (j.val+1) → PortPool.Letter A k)}
    (ok : starRules rev send π) : honest rev send (fun j => starDraw j (π j)) := by
  intro j t ht
  change (∑ words, (tensor (fun _ : Fin (count j) => π j)).w words *
    (Response.SATGraph.atom (starTape j words)).w t) ≠ 0 at ht
  obtain ⟨words,_,hw⟩ := exists_ne_zero_of_sum_ne_zero ht
  obtain ⟨hw',eq⟩ := mul_ne_zero_iff.mp hw
  have e : starTape j words = t := by
    by_contra hn
    simp [Response.SATGraph.atom,hn] at eq
  subst t
  have one (a) := ok j (words a) (tensor_supported hw' a)
  exact ⟨fun x => (one (positions j x).1).1 _,fun a => by
    simpa only [starTape,Equiv.apply_symm_apply] using (one a).2⟩

variable {R : Type} [Fintype R]
    (κ : Z l → Probe.Law (Tape l A k)) (req : Probe.Law R)
    (shuffle : (Slots (M d l i) → A) → R → Probe.Law (Shuffle (M d l i)))

theorem ready_of_feasible (hon : honest rev send κ) (z : I d l i → Z l)
    (p : (I d l i → Tape l A k) × R) (hp : (draws κ req z).w p ≠ 0)
    (h : ℕ) (fits : feasible h rev (tapeTag p.1) (shuffle (tapeTag p.1) p.2)) :
    ready (d:=d) (i:=i) (K:=fun _ => l) z (tapeSheet shuffle p.1 p.2) rev h := by
  have ht : (tensor (fun j => κ (z j))).w p.1 ≠ 0 := (mul_ne_zero_iff.mp hp).1
  have one (j) := hon (z j) (p.1 j) (tensor_supported ht j)
  have read (x) : decoded rev send (tapeRead p.1 x) := (one _).1 _
  refine ⟨?_,fits.1,fits.2,?_⟩
  · intro j a
    have e : (1 : Shuffle (M d l i)).symm = 1 := rfl
    simpa only [Function.comp_def,port,display,tapeSheet,e,Equiv.Perm.one_apply,read_slot]
      using (one j).2 a
  intro e he n hn
  have ok (b : Bool) : (tapeRead p.1 (e (n,b))).incoming =
      (tapeRead p.1 (e (n,!b))).outgoing := by
    have h' := fits.2 e he (e (n,b)) (by simp [old,hn])
    rw [partner,Equiv.symm_apply_apply] at h'
    rw [(read _).1,(read _).2]
    exact congrArg send h'.symm
  exact ⟨ok false,ok true⟩

#print axioms honest_star
#print axioms ready_of_feasible
end Response.ERLower.Macro
