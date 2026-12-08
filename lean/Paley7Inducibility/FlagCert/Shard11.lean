import Paley7Inducibility.FlagCert.Params

namespace Paley7Inducibility.FlagCert

/-- Pure-kernel verification of hosts `380..417` (38 hosts). -/
theorem shard11_ok : checkHostRange 380 38 = true := by decide +kernel

end Paley7Inducibility.FlagCert
