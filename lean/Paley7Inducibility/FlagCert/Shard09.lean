import Paley7Inducibility.FlagCert.Params

namespace Paley7Inducibility.FlagCert

/-- Pure-kernel verification of hosts `304..341` (38 hosts). -/
theorem shard09_ok : checkHostRange 304 38 = true := by decide +kernel

end Paley7Inducibility.FlagCert
