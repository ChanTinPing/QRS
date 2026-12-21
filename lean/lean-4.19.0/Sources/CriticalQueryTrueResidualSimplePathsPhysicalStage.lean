module

public import CriticalQueryTrueResidualSimplePathsPhysicalReach
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset Relation
open scoped Classical
noncomputable section

def p3PhysicalStage (U : Finset ℕ) (ts : List (ℕ×ℕ×ℕ)) (x : ℕ) : ℕ :=
  if x∈U then 0 else (ts.map Prod.fst).idxOf x+1

theorem p3PhysicalStage_lt (U : Finset ℕ) (ts : List (ℕ×ℕ×ℕ))
    (h : degreeDagTriples U ts) {x y : ℕ} (hxy : p3PhysicalParent ts x y) :
    p3PhysicalStage U ts y < p3PhysicalStage U ts x := by
  obtain ⟨w,hw,he,hp⟩:=hxy
  subst x
  obtain ⟨i,hi,hw⟩:=List.getElem_of_mem hw
  subst w
  let zs := ts.map Prod.fst
  obtain ⟨hN,hDis⟩:=degree_fresh_labels U zs (degree_dag_fresh U ts h)
  have hj : i<zs.length := by simpa [zs] using hi
  have hz : zs[i]=(ts[i]).1 := List.getElem_map _
  have hI : zs.idxOf (ts[i]).1=i := by rw [←hz]; exact List.idxOf_getElem hN i hj
  have hX : (ts[i]).1∉U := hDis _ (hz ▸ List.getElem_mem (l:=zs) hj)
  have hP := degree_dag_indexed U ts h ⟨i,hi⟩
  have hY : y∈U∪(zs.take i).toFinset := by
    rcases hp with hp | hp
    · simpa [zs,←List.map_take,←hp] using hP.1
    · simpa [zs,←List.map_take,←hp] using hP.2.1
  simp only [p3PhysicalStage,hX,if_false,←show zs=ts.map Prod.fst from rfl,hI]
  by_cases hy : y∈U
  · simp [hy]
  · simp only [hy,if_false]
    obtain ⟨j,hj',he⟩:=List.mem_take_iff_getElem.mp (List.mem_toFinset.mp ((Finset.mem_union.mp hY).resolve_left hy))
    have hJ : zs.idxOf y=j := by rw [←he]; exact List.idxOf_getElem hN j _
    omega

theorem p3_physical_suffix_reach (U : Finset ℕ) (ts : List (ℕ×ℕ×ℕ))
    (h : degreeDagTriples U ts) (k : ℕ) {x y : ℕ}
    (hy : k ≤ p3PhysicalStage U ts y)
    (hr : ReflTransGen (p3PhysicalParent ts) x y) :
    ReflTransGen (fun a b => p3PhysicalParent ts a b ∧
      k ≤ p3PhysicalStage U ts a ∧ k ≤ p3PhysicalStage U ts b) x y := by
  induction hr with
  | refl => exact .refl
  | tail _ he ih =>
    have hmid := le_trans hy (le_of_lt (p3PhysicalStage_lt U ts h he))
    exact (ih hmid).tail ⟨he,hmid,hy⟩

end
end JSP960.TerminalDegreeAdaptive.ManySpines

