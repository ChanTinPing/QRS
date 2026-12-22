"""Check axioms of all declarations in the standalone Response library."""

import os
import subprocess
import tempfile
from pathlib import Path


IMPORT_RESPONSE = "public import Response\n"


def private_audit_source(project: Path) -> str:
    sources = sorted((project / "Response").rglob("*.lean"))
    if not sources:
        raise RuntimeError("No Response source modules found")
    sources.insert(0, project / "Response.lean")

    artifacts = project / ".lake/build/lib/lean"
    imports = []
    for source in sources:
        relative = source.relative_to(project)
        artifact = artifacts / relative.with_suffix(".olean")
        if not artifact.is_file():
            raise RuntimeError(
                f"Build the standalone Response modules before auditing. Missing {artifact}"
            )
        name = ".".join(relative.with_suffix("").parts)
        imports.append(f"import all {name}\n")

    audit = (project / "Audit.lean").read_text(encoding="utf-8")
    if audit.count(IMPORT_RESPONSE) != 1:
        raise RuntimeError("Expected exactly one public import of Response in Audit.lean")

    coverage = f"""
open Lean in
run_cmd do
  let env ← getEnv
  let modules := env.header.importAllModules.filter (fun m => (`Response).isPrefixOf m.module)
  unless modules.size == {len(sources)} do
    throwError "Expected every one of the {len(sources)} private Response imports, found {{modules.size}}"
"""
    return audit.replace(IMPORT_RESPONSE, "".join(sorted(imports))) + coverage


def main() -> int:
    project = Path(__file__).resolve().parent
    audit = private_audit_source(project)
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env.pop("LEAN_SRC_PATH", None)

    with tempfile.NamedTemporaryFile(
        prefix="ResponsePrivateAudit", suffix=".lean", dir=project / ".lake", delete=False
    ) as file:
        source = Path(file.name)

    try:
        source.write_text(audit, encoding="utf-8")
        result = subprocess.run(
            ["lake", "env", "lean", "--threads=1", "-DwarningAsError=true", str(source)],
            cwd=project,
            env=env,
            check=False,
        )
        return result.returncode
    finally:
        source.unlink()


if __name__ == "__main__":
    raise SystemExit(main())
