import Paley7Inducibility.FlagCert.Params

namespace Paley7Inducibility.FlagCert

/-- Pure-kernel verification of hosts `190..227` (38 hosts). -/
theorem shard06_ok : checkHostRange 190 38 = true := by decide +kernel

end Paley7Inducibility.FlagCert
