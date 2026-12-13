module

public import RhoFloor.Push8CertPair3Base

@[expose] public section

set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

namespace RhoFloor.Push8CertPair3W3

open RhoFloor.Push8CertPair3Base

theorem chk_pair3_9 : checkBaseSat3P8 (bases12P8.getD 9 0) = true := by decide +kernel
theorem chk_pair3_10 : checkBaseSat3P8 (bases12P8.getD 10 0) = true := by decide +kernel
theorem chk_pair3_11 : checkBaseSat3P8 (bases12P8.getD 11 0) = true := by decide +kernel

end RhoFloor.Push8CertPair3W3
