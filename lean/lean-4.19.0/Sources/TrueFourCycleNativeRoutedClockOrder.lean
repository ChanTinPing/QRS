module

public import TrueFourCycleNativeActualNamedPortfolio
public import TrueFourCycleNativeInitialRowWeight
@[expose] public section

/-! In a hybrid brace each visited compulsory gate is recorded
at its literal decreasing clock. Away from the pivot that clock
is common to the leg's two versions. For the lone pivot record
one actual variant; no equality between the two legs' pivot
values, or between their whole hybrid banks, is used. -/
namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
variable {O T V : Type*} [LinearOrder V]

def markedRouteClocks (l r : O→V) : List O→List (O×V)
  | [] => []
  | a::rest => (a,r a)::markedRouteClocks r l rest

omit [LinearOrder V] in
theorem marked_route_clocks_project (l r : O→V) (path : List O) :
    (markedRouteClocks l r path).map Prod.fst=path := by
  induction path generalizing l r with
  | nil => rfl
  | cons a path ih => simp [markedRouteClocks,ih]

theorem marked_route_clocks_decrease (child : O→List O) (key : O→T) (pivot : T)
    (k : ℕ) (l r : O→V) (t : V) (root path : List O)
    (h : PairedPivotPath child key pivot k l r t root path) :
    (∀ x∈markedRouteClocks l r path,x.2<t) ∧
    (markedRouteClocks l r path).Pairwise (fun a b=>b.2<a.2) ∧
    (∀ x∈markedRouteClocks l r path,x.2=l x.1 ∨ x.2=r x.1) ∧
    (∀ x∈markedRouteClocks l r path,key x.1≠pivot→x.2=l x.1 ∧ x.2=r x.1) := by
  induction k generalizing l r t root path with
  | zero => exact h.elim
  | succ k ih =>
    cases path with
    | nil => exact h.elim
    | cons a rest =>
      obtain ⟨_,hA,_,_,_,_,hMore⟩ := h
      rcases hMore with ⟨hP,rfl⟩|⟨hN,hEq,_,hRest⟩
      · simp [markedRouteClocks,hA,hP]
      · have hTail := ih r l (r a) (child a) rest hRest
        simp only [markedRouteClocks,List.mem_cons,List.pairwise_cons]
        refine ⟨?_,⟨hTail.1,hTail.2.1⟩,?_,?_⟩
        · intro x hx
          rcases hx with rfl|hx
          · exact hA
          · exact (hTail.1 _ hx).trans hA
        · intro x hx
          rcases hx with rfl|hx
          · exact .inr rfl
          · exact (hTail.2.2.1 _ hx).symm
        · intro x hx hNo
          rcases hx with rfl|hx
          · exact ⟨hEq.symm,rfl⟩
          · exact (hTail.2.2.2 _ hx hNo).symm

theorem marked_route_gate_keys_distinct
    (child : O→List O) (key : O→T) (pivot : T)
    (k : ℕ) (x y : T→V) (t : V) (root path : List O)
    (h : PairedPivotPath child key pivot k (x∘key) (y∘key) t root path) :
    (path.map key).Nodup := by
  induction k generalizing x y t root path with
  | zero => exact h.elim
  | succ k ih =>
    cases path with
    | nil => exact h.elim
    | cons o rest =>
      obtain ⟨_,_,_,_,_,_,hMore⟩ := h
      rcases hMore with ⟨_,rfl⟩|⟨hN,hEq,_,hRest⟩
      · simp
      · simp only [List.map_cons,List.nodup_cons]
        refine ⟨?_,ih y x _ _ _ hRest⟩
        intro hMem
        obtain ⟨a,ha,hKey⟩ := List.mem_map.mp hMem
        have hM : a∈(markedRouteClocks (y∘key) (x∘key) rest).map Prod.fst := by
          rwa [marked_route_clocks_project]
        obtain ⟨b,hb,hB⟩ := List.mem_map.mp hM
        have hFact := marked_route_clocks_decrease child key pivot k (y∘key) (x∘key)
          ((y∘key) o) (child o) rest hRest
        have hRate := hFact.1 b hb
        have hClock := (hFact.2.2.2 b hb (fun hP=>hN (hKey.symm.trans ((congrArg key hB).symm.trans hP)))).1
        change b.2=y (key b.1) at hClock
        rw [hClock,hB,hKey] at hRate
        exact (lt_irrefl _ hRate).elim

end
end JSP960.TrueFourCycle

