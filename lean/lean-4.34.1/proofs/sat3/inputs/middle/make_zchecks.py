"""Generate integer comparisons joining the shared 121-row Z table to the physical moments."""
from make_condition_packets import hdr, tail, out

def ztest(s,b):
    ls=['import SATDotRayValidate','import SATDotRayV','import SATDotRayN','import RayMomPackedAll',
        'set_option Elab.async false']+hdr+['namespace Row'+str(s),
        'def g (t : ℕ) : Bool := valid (pm V) (nm W) '+str(s)+' t (RayMom.z '+str(s)+' t)']
    for a in range(0,121,b):
        ls += [f'theorem t{a} : (List.range ({min(121,a+b)}-{a})).all fun i => g ({a}+i) := by decide +kernel']
    ls += [f'theorem all : ∀ k, 0 ≤ k → k < 121 → g k := by']
    for a in range(0,121,b):
        ls += [f'  refine joinChecks (a:={a}) (b:={min(121,a+b)}) (g:=g) t{a} ?_']
    ls += ['  intro n hn hu', '  omega',
       f'theorem held : rowTests V W RayMom.z {s} :=',
       '  List.all_eq_true.mpr (fun t ht => all t (Nat.zero_le t) (List.mem_range.mp ht))',
       '#print axioms held','end Row'+str(s)]
    out('ZTest'+str(s),ls+tail)

def zfinish():
    ls=['import SATDotRayEnclosure', 'import NorthKernelRows']+['import SATDotRayZTest'+str(k) for k in range(121)]
    ls+=hdr+['theorem zspec : NorthCert.Kernel.ZSpec (Atom.moments Arms.w Arms.u Arms.v) RayMom.z := by',
       '  refine data_spec actual ?_','  intro S hs',
       '  suffices h : ∀ i : Fin 121, rowTests V W RayMom.z i.val from h ⟨S,hs⟩',
       '  intro i','  fin_cases i']
    ls+=[f'  · exact Row{k}.held' for k in range(121)]
    ls+=['#print axioms zspec']
    out('ZAll',ls+tail)
if __name__=='__main__':
    for s in range(121):
        ztest(s, 24 if s<40 else 12)
    zfinish()
