module

public import TerminalDegreePhysicalGrid
public import BookPrivateCavitySameMStaticPositiveRootTemplateUniformFuel
@[expose] public section

/-! Exact geometry of physical prefix/terminal degree rows. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset CriticalQuery CriticalQuery.FixedSample
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookSingleSurvival Catalog Visits PriorCompetition SeedAndAncestors PrefixMixture
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {os : List Offer} {L N : ℕ}

theorem degree_grid_call_regular {u v : Fin N}
    (h : (degreePhysicalGraph N g).Adj u v) (fuel : ℕ) (hf : fuel≤L+1) :
    Regular (physicalCall (degreeGridCall g os L u v)) ∧
      fuel+(degreeGridCall g os L u v).history.back.length≤L+1 := by
  have hm := degree_grid_focus_physical h.2
  constructor
  · left
    change none=none ∧ (physicalFocus (degreeGridFocus g (edge u.val v.val))).card=1
    simp [hm]
  · exact hf

theorem degree_physical_row_exact (g : Graph) (hg : g.Nodup) (hSort : Canonical g)
    (hV : ∀ e∈g,e.2<N) (u : Fin N) :
    (degreeSite (degreePhysicalGraph N g) u).card=degree g u.val := by
  classical
  let S := degreeSite (degreePhysicalGraph N g) u
  let M := g.toFinset.filter (fun e=>incident u.val e=true)
  have hM : M.card=degree g u.val := by
    rw [degree,List.countP_eq_length_filter]
    have hh : (g.filter (incident u.val)).toFinset=M := by
      ext e
      simp [M,List.mem_filter]
    rw [←hh,List.toFinset_card_of_nodup (hg.filter _)]
  change S.card=_
  rw [←hM]
  refine Finset.card_bij (fun v _=>edge u.val v.val) ?_ ?_ ?_
  · intro v hv
    obtain ⟨_,ht⟩ := (degree_physical_site_iff g u v).mp hv
    refine mem_filter.mpr ⟨ht,?_⟩
    rcases le_total u.val v.val with h|h
    · simp [incident,edge,min_eq_left h,max_eq_right h]
    · simp [incident,edge,min_eq_right h,max_eq_left h]
  · intro v hv w hw he
    apply Fin.ext
    have hh := congrArg (fun e : Edge=>e.1+e.2) he
    have hs (x : ℕ) : min u.val x+max u.val x=u.val+x := by
      rcases le_total u.val x with h|h
      · simp [min_eq_left h,max_eq_right h]
      · simp [min_eq_right h,max_eq_left h,Nat.add_comm]
    change min u.val v.val+max u.val v.val=min u.val w.val+max u.val w.val at hh
    rw [hs,hs] at hh
    omega
  · intro a ha
    obtain ⟨ha,hi⟩ := mem_filter.mp ha
    have hc := hSort a (List.mem_toFinset.mp ha)
    have hv := hV a (List.mem_toFinset.mp ha)
    have hi' : u.val=a.1 ∨ u.val=a.2 := by simpa [incident] using hi
    rcases hi' with h|h
    · let v : Fin N := ⟨a.2,hv⟩
      have hp : edge u.val v.val=a := by
        change edge u.val a.2=a
        rw [h]
        simp [edge,min_eq_left hc.le,max_eq_right hc.le]
      refine ⟨v,(degree_physical_site_iff g u v).mpr ⟨?_,by rwa [hp]⟩,hp⟩
      intro he
      have hx := congrArg Fin.val he
      change u.val=a.2 at hx
      omega
    · let v : Fin N := ⟨a.1,hc.trans hv⟩
      have hp : edge u.val v.val=a := by
        change edge u.val a.1=a
        rw [h]
        simp [edge,min_eq_right hc.le,max_eq_left hc.le]
      refine ⟨v,(degree_physical_site_iff g u v).mpr ⟨?_,by rwa [hp]⟩,hp⟩
      intro he
      have hx := congrArg Fin.val he
      change u.val=a.1 at hx
      omega

theorem degree_grid_site_nonempty (g : Graph) (u : Fin N) (p : ℝ)
    (hN : 0<(N:ℝ)) (hp : 0<p)
    (hDen : (N:ℝ)*p/2≤((degreeSite (degreePhysicalGraph N g) u).card:ℝ)) :
    (degreeSite (degreePhysicalGraph N g) u).Nonempty := by
  have h := (show 0<(N:ℝ)*p/2 by positivity).trans_le hDen
  exact card_pos.mp (by exact_mod_cast h)

#print axioms degree_grid_call_regular
#print axioms degree_physical_row_exact
end
end JSP960.TerminalDegreeAdaptive
