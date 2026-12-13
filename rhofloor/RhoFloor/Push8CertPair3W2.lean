module

public import RhoFloor.Push8CertPair3Base

@[expose] public section

set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

namespace RhoFloor.Push8CertPair3W2

open RhoFloor.Push8CertPair3Base

theorem chk_pair3_6 : checkBaseSat3P8 (bases12P8.getD 6 0) = true := by decide +kernel
theorem chk_pair3_7 : checkBaseSat3P8 (bases12P8.getD 7 0) = true := by decide +kernel
theorem chk_pair3_8 : checkBaseSat3P8 (bases12P8.getD 8 0) = true := by decide +kernel

end RhoFloor.Push8CertPair3W2
