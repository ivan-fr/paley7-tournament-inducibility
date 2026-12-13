"""Reject tampering even when Python optimization is enabled."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


class CertificateTests(unittest.TestCase):
    def test_invalid_certificates(self):
        root = Path(__file__).resolve().parent
        with tempfile.TemporaryDirectory() as tmp:
            script = Path(tmp, "verifier", "verify_cert.py")
            script.parent.mkdir()
            shutil.copy(root / script.name, script)
            cert = Path(tmp, "certs", "t11_stability_cert.json")
            cert.parent.mkdir()
            original = (root.parent / "certs" / cert.name).read_bytes()
            for key, value, message in [
                ("mu_num", -1, "mu_num must be a nonnegative integer"),
                ("mu_num", 0.5, "Expected an integer"),
                ("scale", 0, "bound_den"),
            ]:
                obj = json.loads(original)
                obj[key] = value
                cert.write_text(json.dumps(obj), encoding="utf-8")
                for flags in ([], ["-O"]):
                    with self.subTest(key=key, value=value, flags=flags):
                        result = subprocess.run([sys.executable, *flags, script], cwd=tmp,
                                                capture_output=True, text=True)
                        self.assertNotEqual(result.returncode, 0)
                        self.assertIn(message, result.stderr)
                        self.assertNotIn("ALL CHECKS PASSED", result.stdout)


if __name__ == "__main__":
    unittest.main()
