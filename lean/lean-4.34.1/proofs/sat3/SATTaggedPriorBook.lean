module

public import SATTaggedCertified0
public import SATTaggedCertified1
public import SATTaggedCertified4
public import SATTaggedCertified5
public import SATTaggedCertified6
public import SATTaggedDual
@[expose] public section

namespace Response.SATSign.Tagged.Packing.Book
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

theorem prior0 : priorCheck Profile0.fixture (23535914917) = true := by
  decide +kernel
#print axioms prior0

theorem prior1 : priorCheck Profile1.fixture (18219475192) = true := by
  decide +kernel
#print axioms prior1

theorem prior4 : priorCheck Profile4.fixture (18173812117) = true := by
  decide +kernel
#print axioms prior4

theorem prior5 : priorCheck Profile5.fixture (18060742225) = true := by
  decide +kernel
#print axioms prior5

theorem prior6 : priorCheck Profile6.fixture (17891359655) = true := by
  decide +kernel
#print axioms prior6

end Response.SATSign.Tagged.Packing.Book