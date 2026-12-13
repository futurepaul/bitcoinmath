module

public import RhoFloor.Push8CertPair3Base

@[expose] public section

set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

namespace RhoFloor.Push8CertPair3W0

open RhoFloor.Push8CertPair3Base

theorem chk_pair3_0 : checkBaseSat3P8 (bases12P8.getD 0 0) = true := by decide +kernel
theorem chk_pair3_1 : checkBaseSat3P8 (bases12P8.getD 1 0) = true := by decide +kernel
theorem chk_pair3_2 : checkBaseSat3P8 (bases12P8.getD 2 0) = true := by decide +kernel

end RhoFloor.Push8CertPair3W0
