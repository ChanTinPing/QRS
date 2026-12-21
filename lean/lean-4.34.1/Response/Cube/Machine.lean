module

public import Response.Cube.Recovery
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube
variable {d : ℕ}

/-- Required observations at termination. For early comparison BOTH
decisions have semantic content. In the star search only a positive
decision certifies the two roots, and negative leaves preserve a record. -/
structure Objective (d : ℕ) where
  yes : Region d
  no : Region d
  recover : Region d → Prop
  paid : ℝ → Prop

def sound (G : Objective d) (T A : Region d) : Prop :=
  (∀ ω, T ω → A ω → G.yes ω) ∧ (∀ ω, T ω → ¬A ω → G.no ω) ∧
    Refinement G.recover (fun ω => T ω ∧ ¬A ω)

theorem sound_split {G : Objective d} {T A U V : Region d}
    (l : sound G (fun ω => T ω ∧ A ω) U) (r : sound G (fun ω => T ω ∧ ¬A ω) V) :
    sound G T (chooseEvent A U V) := by
  refine ⟨?_,?_,refine_failed l.2.2 r.2.2⟩
  · rintro ω h (⟨ha,hu⟩|⟨ha,hv⟩)
    · exact l.1 ω ⟨h,ha⟩ hu
    · exact r.1 ω ⟨h,ha⟩ hv
  · intro ω h no
    by_cases a : A ω
    · exact l.2.1 ω ⟨h,a⟩ (fun u => no (.inl ⟨a,u⟩))
    · exact r.2.1 ω ⟨h,a⟩ (fun v => no (.inr ⟨a,v⟩))

/-- Finite operational semantics for a scan. The last three arguments
are the accumulated cost, ideal acceptance mass and ideal overrun mass.
A rank reveal is a uniform finite average. Test and discard are binary
queries of a physical set of labels. -/
inductive Program (S : Sampling d) (G : Objective d) : Region d → ℝ → ℝ → ℝ → Prop where
  | answer {T c} (b : Bool) (ok : sound G T (fun _ => b = true)) (paid : G.paid c) :
      Program S G T c (if b then 1 else 0) 0
  | stop {T c} (R : Region d) (y : ℝ) (lo : 0 ≤ y) (hi : y ≤ 1)
      (ok : sound G T R) (paid : G.paid c) : Program S G T c y 1
  | test {T c u v s t} (W : Finset (Edge d)) (p : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1)
      (yes : Program S G (fun ω => T ω ∧ query W ω)
        (c + |probability S T (query W) p-p|) u s)
      (no : Program S G (fun ω => T ω ∧ ¬query W ω)
        (c + |probability S T (query W) p-p|) v t) :
      Program S G T c (blend p u v) (blend p s t)
  | discard {T c v t} (W : Finset (Edge d)) (R : Region d) (p y : ℝ)
      (lo : 0 ≤ p) (hi : p ≤ 1) (ly : 0 ≤ y) (hy : y ≤ 1)
      (ok : sound G (fun ω => T ω ∧ query W ω) R)
      (no : Program S G (fun ω => T ω ∧ ¬query W ω)
        (c + (probability S T (query W) p+p)) v t) :
      Program S G T c (blend p y v) ((1-p)*t)
  | reveal {c} (J : Finset (Edge d)) (C : Finset (Finset (Edge d))) (L : Finset (Ranking J))
      (hn : L.Nonempty) (y z : Ranking J → ℝ)
      (next : ∀ σ ∈ L, Program S G (transcript J σ C) c (y σ) (z σ)) :
      Program S G (rankCell J C L) c ((∑ σ ∈ L, y σ)/L.card) ((∑ σ ∈ L, z σ)/L.card)

def compiled (S : Sampling d) (G : Objective d) (T : Region d) (c y z : ℝ) (t : QueryTree d) :=
  admissible t ∧ t.ideal = y ∧ t.overflow = z ∧ sound G T t.real ∧
    ∀ r, Path S T t r → G.paid (c+r)

theorem compile_program {τ : ℝ} (ht : 0 ≤ τ) (hu : τ ≤ 1) {G : Objective d}
    {T : Region d} {c y z : ℝ} (h : Program (clockSampling d τ ht hu) G T c y z) :
    ∃ t, compiled (clockSampling d τ ht hu) G T c y z t := by
  let S := clockSampling d τ ht hu
  induction h with
  | answer b ok paid =>
    refine ⟨.answer b,trivial,rfl,rfl,ok,?_⟩
    intro r h
    cases h
    simpa using paid
  | stop R y lo hi ok paid =>
    refine ⟨.cap R y,⟨lo,hi⟩,rfl,rfl,ok,?_⟩
    intro r h
    cases h
    simpa using paid
  | test W p lo hi _ _ il ir =>
    obtain ⟨l,vl,rfl,rfl,sl,pl⟩ := il
    obtain ⟨r,vr,rfl,rfl,sr,pr⟩ := ir
    refine ⟨.split (query W) p l r,⟨lo,hi,vl,vr⟩,rfl,rfl,sound_split sl sr,?_⟩
    intro a ha
    cases ha with
    | left h => rw [← add_assoc]; exact pl _ h
    | right h => rw [← add_assoc]; exact pr _ h
  | discard W R p y lo hi ly hy ok _ ir =>
    obtain ⟨r,vr,rfl,rfl,sr,pr⟩ := ir
    refine ⟨.bad (query W) R p y r,⟨lo,hi,ly,hy,vr⟩,rfl,rfl,sound_split ok sr,?_⟩
    intro a ha
    cases ha with
    | discard h => rw [← add_assoc]; exact pr _ h
  | @reveal c J C L hn y z _ ih =>
    have ex : ∀ σ, ∃ t : QueryTree d, σ ∈ L →
        compiled S G (transcript J σ C) c (y σ) (z σ) t := by
      intro σ
      by_cases a : σ ∈ L
      · obtain ⟨t,h⟩ := ih σ a
        exact ⟨t,fun _ => h⟩
      · exact ⟨.answer false,fun e => False.elim (a e)⟩
    choose f F using ex
    obtain ⟨t,v,id,ov,real,paths⟩ := merge_ranks ht hu C L hn f (fun σ h => (F σ h).1)
    have n : (0:ℝ) < L.card := by exact_mod_cast card_pos.mpr hn
    refine ⟨t,v,?_,?_,⟨?_,?_,?_⟩,?_⟩
    · rw [eq_div_iff n.ne',mul_comm,id]
      exact sum_congr rfl fun σ h => (F σ h).2.1
    · rw [eq_div_iff n.ne',mul_comm,ov]
      exact sum_congr rfl fun σ h => (F σ h).2.2.1
    · intro ω h a
      exact (F _ h.2).2.2.2.1.1 ω ⟨h.1,rfl⟩ ((real ω h).mp a)
    · intro ω h a
      exact (F _ h.2).2.2.2.1.2.1 ω ⟨h.1,rfl⟩ (fun p => a ((real ω h).mpr p))
    · exact failed_ranks C L hn f t real (fun σ h => (F σ h).2.2.2.1.2.2)
    · intro r hr
      obtain ⟨σ,hσ,p⟩ := paths r hr
      exact (F σ hσ).2.2.2.2 r p

end Response.Cube
