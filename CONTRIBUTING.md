# Contributing

This project welcomes corrections, counterexamples and reproducibility reports.

For a mathematical issue, give the section or theorem, alphabet size, horizon and proposed array or interval data. Use zero-based half-open intervals. For a counterexample to rigidity, include two words and an equality or inequality of positions that distinguishes their partitions.

For a software issue, give the command, minimal example, observed behaviour and relevant tool versions. Remove personal paths and unrelated information from excerpts. A public issue is unsuitable for credentials or sensitive data.

## Changes

1. Keep the proof index, paper and examples consistent. Distinguish statements checked in Lean, written arguments and finite computations. A finite test alone cannot settle a general claim.
2. Use UTF-8 with LF endings. Record Lean modules in import order in [lean/modules.txt](lean/modules.txt). Every theorem needs a matching `#print axioms` directive. Keep the replay self-contained and use the standard Lean axioms only.
3. When a Lean input changes, rebuild [lean/source-sha256.txt](lean/source-sha256.txt) in a Bash shell with GNU utilities.

   ```sh
   (cd lean && export LC_ALL=C && sha256sum -- *.lean modules.txt replay.ps1 replay.sh | sort -k2,2 > source-sha256.txt)
   ```

4. Run the [documented checks](README.md#reproduce-the-results) relevant to the change. For a paper change, inspect the final PDF and review all references. Include only the source and finished PDF as paper files.
5. State the scope of the change, prior sources and any substantial use of AI tools. Submit only work you are entitled to contribute under the [applicable licence](LICENSING.md). Keep external material under its original terms.

For release maintainers, regenerate the root file checksums from a reviewed, explicit list of files after all changes are complete. Keep build logs and temporary directories out of the distributable tree.
