import Paley7Inducibility.FlagCert.Params

namespace Paley7Inducibility.FlagCert

/-- Pure-kernel verification of hosts `342..379` (38 hosts). -/
theorem shard10_ok : checkHostRange 342 38 = true := by decide +kernel

end Paley7Inducibility.FlagCert
