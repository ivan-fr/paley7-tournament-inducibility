import Paley7Inducibility.FlagCert.Params

namespace Paley7Inducibility.FlagCert

/-- Pure-kernel verification of hosts `418..455` (38 hosts). -/
theorem shard12_ok : checkHostRange 418 38 = true := by decide +kernel

end Paley7Inducibility.FlagCert
