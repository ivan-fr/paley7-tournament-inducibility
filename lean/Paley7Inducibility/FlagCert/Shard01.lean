import Paley7Inducibility.FlagCert.Params

namespace Paley7Inducibility.FlagCert

/-- Pure-kernel verification of hosts `0..37` (38 hosts). -/
theorem shard01_ok : checkHostRange 0 38 = true := by decide

end Paley7Inducibility.FlagCert
