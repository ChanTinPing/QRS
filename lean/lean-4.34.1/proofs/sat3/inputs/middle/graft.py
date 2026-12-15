"""Bridge the independent row verifiers to the actual support and packed moment rows."""
from make_condition_packets import hdr,tail,out

def pieces():
    ls=['import SATDotRayPieces','import SATDotNorthMinusActual','import SATDotRayP0',
        'import SATDotRayN']+['import SATDotRayBase'+str(x) for x in range(0,62,2)]
    ls+=hdr+['open Arms',
      'def groups : Parts := ['+', '.join(f'(Base{x}.inputs, Base{x}.table)' for x in range(0,62,2))+']',
      'theorem verified : ValidParts groups :=',
      '  '+''.join(f'ValidParts.more Base{x}.held (' for x in range(0,62,2))+'ValidParts.empty'+')'*31,
      'theorem actualSeed : List.ofFn (fun x => (coeffL x, initial x)) = seeds groups := by',
      '  have he : ∀ i : Fin 62, (coeffL i, initial i) = (seeds groups).get i := by',
      '    intro i; fin_cases i <;> decide +kernel',
      '  exact (congrArg List.ofFn (funext he)).trans (List.ofFn_get (seeds groups))',
      'theorem base_pos : (List.range 125).all fun i => agrees (p0[i]?.getD 0) (packetSum groups i) 125 := by',
      '  decide +kernel',
      'theorem base_neg : agrees (W 0) (packetSum groups 0) 249 := by decide +kernel',
      '#print axioms base_pos','#print axioms base_neg','#print axioms actualSeed']
    out('Ledger',ls+tail)

def partial():
    for k in range(0,124,12):
        ls=['import SATDotRayV','import SATDotRayPieces']+hdr
        for i in range(k,min(k+12,124),2):
            ls += [f'theorem partP{i} : testFrom {i} {i+2} := by decide +kernel']
        ls += [f'theorem goodP{k} : ∀ n, {k} ≤ n → n < {min(k+12,124)} → ptestRow V n := by']
        for i in range(k,min(k+12,124),2):
            ls += [f'  refine joinChecks (g:=ptestRow V) (a:={i}) (b:={i+2}) partP{i} ?_']
        ls += ['  intro n hu hl','  omega',f'#print axioms goodP{k}']
        out('PTest'+str(k),ls+tail)

def complete():
    ls=['import SATDotRayLedger']+['import SATDotRayPTest'+str(k) for k in range(0,124,12)]
    ls+=hdr+['theorem allP : ∀ k, k < 124 → ptestRow V k := by',
       '  have h : ∀ k, 0 ≤ k → k < 124 → ptestRow V k := by','    intro n hn hu']
    ls+=[f'    by_cases h{k} : n < {min(k+12,124)}\n    · exact goodP{k} n (by omega) h{k}' for k in range(0,124,12)]
    ls+=['    omega',
      '  exact fun k => h k (Nat.zero_le k)',
      'theorem actual : Enclosure (pm V) (nm W) := by',
      '  apply assemblyOfChecks verified Arms.minusRow_initial actualSeed _ base_neg allP goodN',
      '  exact base_pos',
      '#print axioms actual']
    out('Enclosure',ls+tail)

if __name__=='__main__':
    pieces()
    partial()
    complete()