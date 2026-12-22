module

public import CriticalQueryTrueResidualForestNativeEarChart
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*}

theorem forest_cycle_both_neighbors_distinct (m : ℕ) [NeZero m] (hm : 3≤m) (j : Fin m) :
    j+1≠j-1 := by
  intro h
  have hh : (1:Fin m)+1=0 := by
    have h' := congrArg (fun x : Fin m=>x+1-j) h
    simpa only [show (j+1)+1-j=(1:Fin m)+1 by abel,
      show (j-1)+1-j=0 by abel] using h'
  have hval := congrArg Fin.val hh
  have hOne := Fin.val_natCast 1 m
  change (1:Fin m).val=1%m at hOne
  rw [Nat.mod_eq_of_lt (show 1<m by omega)] at hOne
  change (((1:Fin m).val + (1:Fin m).val)%m)=0 at hval
  rw [hOne,Nat.mod_eq_of_lt (show 1+1<m by omega)] at hval
  omega

theorem forest_inside_chordless_support_equal (G : SimpleGraph V) (n m : ℕ) [NeZero n] [NeZero m]
    (hm : 3≤m) (e : Fin n↪V) (g : Fin m→V) (hg : Function.Injective g)
    (hAdj : ∀ i,G.Adj (g i) (g (i+1)))
    (hE : ∀ x y,G.Adj (e x) (e y)→y=x+1 ∨ y=x-1)
    (hIn : ∀ i,∃ j,e j=g i) :
    ∀ x,(∃ i,g i=x)↔(∃ j,e j=x) := by
  classical
  let S := (univ : Finset (Fin n)).filter (fun x=>∃ j,g j=e x)
  have hs : S.Nonempty := by
    obtain ⟨x,hx⟩ := hIn 0
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,⟨0,hx.symm⟩⟩⟩
  have hStep : ∀ x∈S,x+1∈S := by
    intro x hx
    obtain ⟨i,hi⟩ := (mem_filter.mp hx).2
    obtain ⟨p,hp⟩ := hIn (i+1)
    obtain ⟨r,hr⟩ := hIn (i-1)
    have hP : G.Adj (e x) (e p) := by rw [←hi,hp]; exact hAdj i
    have hR : G.Adj (e x) (e r) := by
      rw [←hi,hr]
      exact G.symm.symm _ _ (by simpa only [sub_add_cancel] using hAdj (i-1))
    have hNe : p≠r := by
      intro h
      exact forest_cycle_both_neighbors_distinct m hm i (hg (hp.symm.trans (h ▸ hr)))
    rcases hE x p hP with h|h
    · exact mem_filter.mpr ⟨mem_univ _,⟨i+1,hp.symm.trans (congrArg e h)⟩⟩
    · rcases hE x r hR with h'|h'
      · exact mem_filter.mpr ⟨mem_univ _,⟨i-1,hr.symm.trans (congrArg e h')⟩⟩
      · exact False.elim (hNe (h.trans h'.symm))
  have hU := forest_fin_cycle_nonempty_closed n S hs hStep
  intro x
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨j,hj⟩ := hIn i
    exact ⟨j,hj.trans hi⟩
  · rintro ⟨j,rfl⟩
    have h : j∈S := by rw [hU]; exact mem_univ _
    exact (mem_filter.mp h).2

#print axioms forest_inside_chordless_support_equal
end
end JSP960.CriticalQuery.FixedSample
