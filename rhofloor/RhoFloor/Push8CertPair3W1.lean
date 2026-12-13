module

public import RhoFloor.Push8CertPair3Base

@[expose] public section

set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

namespace RhoFloor.Push8CertPair3W1

open RhoFloor.Push8CertPair3Base

theorem chk_pair3_3 : checkBaseSat3P8 (bases12P8.getD 3 0) = true := by decide +kernel
theorem chk_pair3_4 : checkBaseSat3P8 (bases12P8.getD 4 0) = true := by decide +kernel
theorem chk_pair3_5 : checkBaseSat3P8 (bases12P8.getD 5 0) = true := by decide +kernel

end RhoFloor.Push8CertPair3W1
