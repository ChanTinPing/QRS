"""Generate block-decided comparisons for IQ diagonal. Run after make_cash_finish.py."""
from pathlib import Path
def lit(s):
    return next(x for x in Path('SATDotRay'+s+'CashAll.lean').read_text().splitlines() if 'raw64 "' in x)
Path('SATDotRayProposed.lean').write_text("""import NorthBytes
import SATDotRayBill
namespace NorthCert.Proposed
"""+lit('')+'\n'+lit('High')+'\nend NorthCert.Proposed\n')

ls=['import SATDotRayDiagonal','import SATDotRayProposed','import NorthAllProducts',
    'import RayMomPackedAll','namespace NorthCert.Diag','open Kernel',
    'set_option maxHeartbeats 0','set_option maxRecDepth 26000','set_option Elab.async false',
    'def check := diagCell RayMom.z Proposed.cash',
    'theorem r78 : allRows check 2496 xs78 := by rfl']
for i in reversed(range(78)):
    ls.append(f'theorem b{i} : allRows check {32*i} Block{i}.rows := by decide +kernel')
    ls.append(f'theorem r{i} : allRows check {32*i} xs{i} := allRows_append b{i} r{i+1} rfl')
ls+=['#print axioms r0','end NorthCert.Diag']
Path('SATDotRayDiagAll.lean').write_text('\n'.join(ls)+'\n')