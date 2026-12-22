module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkMarkOmission
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

theorem off_native_clean_path_edge_vertices (L : List ℕ) (x y : ℕ)
    (h : edge x y∈offShortAliasRimPathEdges L) : x∈L ∧ y∈L := by
  induction L with
  | nil => simp [offShortAliasRimPathEdges] at h
  | cons s L ih =>
    cases L with
    | nil => simp [offShortAliasRimPathEdges] at h
    | cons t R =>
      have h' : edge x y∈insert (edge s t) (offShortAliasRimPathEdges (t::R)) := h
      rcases mem_insert.mp h' with he|he
      · rcases edge_eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
      · exact ⟨List.mem_cons_of_mem _ (ih he).1,List.mem_cons_of_mem _ (ih he).2⟩

private theorem off_native_clean_arm_closing_edge_absent
    (s : ℕ) (A : List ℕ) (y : ℕ) (hND : (s::A).Nodup)
    (hA : (s::A).getLast?=some y) (hLong : 2≤A.length) :
    edge y s∉offShortAliasRimPathEdges (s::A) := by
  intro he
  cases A with
  | nil => simp at hLong
  | cons t R =>
    have he' : edge y s∈insert (edge s t) (offShortAliasRimPathEdges (t::R)) := he
    have hNo := (List.nodup_cons.mp hND).1
    rcases mem_insert.mp he' with h0|h1
    · have hY : y=t := by
        rcases edge_eq_iff.mp h0 with ⟨_,hst⟩|⟨hyt,_⟩
        · exact False.elim (hNo (hst ▸ List.mem_cons_self))
        · exact hyt
      subst y
      cases R with
      | nil => simp at hLong
      | cons v Z =>
        have hr : (v::Z).getLast?=some t := by simpa using hA
        obtain ⟨hR,hEq⟩ := List.mem_getLast?_eq_getLast (show t∈(v::Z).getLast? by simp [hr])
        have ht : t∈v::Z := by rw [hEq]; exact List.getLast_mem _
        exact (List.nodup_cons.mp (List.nodup_cons.mp hND).2).1 ht
    · exact hNo (off_native_clean_path_edge_vertices (t::R) y s h1).2

/-- A clean joined root rim has no seam read on either arm.
If an arm is empty, the only potentially problematic mate
has length at least two and its first and last rim labels are
not consecutive. -/
theorem off_native_true_root_clean_seam_absent
    (s y z : ℕ) (A B : List ℕ)
    (hND : (s::A++B).Nodup) (hMin : 2≤A.length+B.length)
    (hy : (s::A).getLast?=some y) (hz : (s::B).getLast?=some z) :
    edge y z∉offShortAliasRimPathEdges (s::A) ∧
    edge y z∉offShortAliasRimPathEdges (s::B) := by
  have hLeft : (s::A).Nodup := by
    exact (List.nodup_append'.mp (show ((s::A)++B).Nodup from hND)).1
  have hTail := List.nodup_append'.mp (List.nodup_cons.mp hND).2
  have hs := (List.nodup_cons.mp hND).1
  have hRight : (s::B).Nodup :=
    List.nodup_cons.mpr ⟨fun h=>hs (List.mem_append_right _ h),hTail.2.1⟩
  have hY : y∈s::A := by
    obtain ⟨hNe,hEq⟩ := List.mem_getLast?_eq_getLast (show y∈(s::A).getLast? by simp [hy])
    rw [hEq]; exact List.getLast_mem _
  have hZ : z∈s::B := by
    obtain ⟨hNe,hEq⟩ := List.mem_getLast?_eq_getLast (show z∈(s::B).getLast? by simp [hz])
    rw [hEq]; exact List.getLast_mem _
  constructor
  · cases B with
    | nil =>
      have hz' : s=z := by simpa using hz
      exact hz' ▸ off_native_clean_arm_closing_edge_absent s A y hLeft hy (by simpa using hMin)
    | cons v B =>
      have hz' : z∈v::B := by
        have H : (v::B).getLast?=some z := by simpa using hz
        obtain ⟨hNe,hEq⟩ := List.mem_getLast?_eq_getLast (show z∈(v::B).getLast? by simp [H])
        rw [hEq]; exact List.getLast_mem _
      intro he
      rcases List.mem_cons.mp (off_native_clean_path_edge_vertices (s::A) y z he).2 with rfl|hm
      · exact hs (List.mem_append_right _ hz')
      · exact hTail.2.2 hm hz'
  · cases A with
    | nil =>
      have hy' : s=y := by simpa using hy
      rw [←hy',edge_comm]
      exact off_native_clean_arm_closing_edge_absent s B z hRight hz (by simpa using hMin)
    | cons v A =>
      have hy' : y∈v::A := by
        have H : (v::A).getLast?=some y := by simpa using hy
        obtain ⟨hNe,hEq⟩ := List.mem_getLast?_eq_getLast (show y∈(v::A).getLast? by simp [H])
        rw [hEq]; exact List.getLast_mem _
      intro he
      rcases List.mem_cons.mp (off_native_clean_path_edge_vertices (s::B) y z he).1 with rfl|hm
      · exact hs (List.mem_append_left _ hy')
      · exact hTail.2.2 hy' hm

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
