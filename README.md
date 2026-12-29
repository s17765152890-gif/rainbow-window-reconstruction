# Reconstructing words from windows that contain every letter

**Le Shen · Version 1.0.0 · 29 December 2026**

Open research note. This work has not been peer reviewed.

[Read the paper](paper/manuscript.pdf) · [LaTeX source](paper/manuscript.tex) · [Proof index](docs/PROOFS.md) · [Citation](CITATION.cff) · [Licences](LICENSING.md)

Given a word on a fixed alphabet of $k\ge 2$ letters, start at each position and stop as soon as every letter has appeared. **Which arrays of stopping points are possible? How many words give the same array?** We identify words that differ by one global permutation of the alphabet. Unused letters are allowed.

For the word **0112** over three letters the only positive interval is the whole word. Neither length-three window succeeds. The letters at all four positions are determined up to renaming because the two end symbols must be distinct and occur nowhere else.

## Try it

Use Python 3.10 or newer from the project root. The programs use only the standard library.

```sh
python3 -B algorithms/reconstruct.py 3 4 inf inf inf inf --count
python3 -B algorithms/reconstruct.py 3 4 5 inf inf inf inf --count
python3 -B algorithms/reconstruct.py 4 5 inf inf inf inf inf --count
```

Positions start at 0. An input of length $n+1$ gives the exclusive right endpoint at every cut $0,\ldots,n$. Use `inf` when the suffix never covers the alphabet. The last entry is always `inf`.

| Alphabet size | First-cover array | Number of classes | What the output shows |
| --- | --- | ---: | --- |
| 3 | `4 inf inf inf inf` | 1 | The representative `0112`. The array also works on four letters. |
| 3 | `4 5 inf inf inf inf` | 0 | Three maximal failures meet at position 2. Only size four is possible. |
| 4 | `5 inf inf inf inf inf` | 3 | Two inequivalent witnesses. The full list is `01123`, `01213` and `01223`. |

Omit `--count` to get feasibility, the range of alphabet sizes, rigidity and up to two witnesses without running the counting sweep. The JSON field `alphabet_range` gives inclusive endpoints. An empty list means no size works, and a `null` upper bound means there is no maximum.

For partial data, use [the interval solver](algorithms/partial.py). Supply two lists of half-open intervals, first the required successes and then the required failures. It returns a witness or `None`.

```python
from algorithms.partial import solve

word = solve(4, 3, [(0, 4)], [(0, 3), (1, 4)])
print(word)
```

## Results

A candidate first-cover array $\alpha$ must be nondecreasing. A finite entry must satisfy $i<\alpha(i)\le n$. Call $[i,j)$ negative when $j<\alpha(i)$. Let $d$ be the largest number of inclusion-maximal nonempty negative intervals through a common position, and let $L$ be the shortest positive length. Use $d=0$ for an empty family and $L=\infty$ if every test fails.

- **Exact alphabet range.** For every array passing the initial checks, the possible sizes are precisely $k\ge 2$ with $d<k\le L$. A scan finds the range. A queue of available letters gives a word in $O(n+k)$ time.
- **Counting and rigidity.** If the whole word covers the alphabet, successive occurrences of letters give a matrix $M$ of admissible gaps. The number of classes is $\operatorname{per}(M)/((k-1)!)^2$. A diagonal test and adjacent exchanges decide uniqueness in linear time. The counting sweep uses at most $2^{k-1}$ states per step. If every interval fails, count the set partitions into at most $k-1$ blocks.
- **Partial observations.** Integer difference constraints give an exact feasibility test. For a fixed width $m\ge k$, every block of at most $m$ consecutive test starts must meet at most $k-1$ runs of failures. This local condition is also sufficient.

The [proof index](docs/PROOFS.md) connects each statement to its hypotheses in Lean. The sweep, running-time bounds and sparse implementation of the constraints are written arguments. The Python programs provide executable examples and finite checks. They are not extracted from Lean.

## Reproduce the results

Start with a checkout that preserves LF line endings. An unpacked source archive also works.

```sh
git -c core.autocrlf=false clone https://github.com/s17765152890-gif/rainbow-window-reconstruction.git
cd rainbow-window-reconstruction
```

With Lean **4.19.0** on `PATH`, run the cold build in Bash 4 or newer with GNU utilities. No Lake project, package download or Mathlib checkout is required.

```sh
sha256sum --check --strict --quiet SHA256SUMS
bash lean/replay.sh
```

The PowerShell alternative uses the same module order and source checksums. Use `-Lean` for an explicit compiler path if necessary.

```powershell
.\lean\replay.ps1 -Lean lean
```

The expected final line is `PASS 61 modules, 447 audited theorems.` The scripts compile into a new empty import directory, turn warnings into errors and compare each theorem with its `#print axioms` output. Nineteen declarations use no axioms. All remaining audit results are subsets of `propext`, `Classical.choice` and `Quot.sound`.

```sh
python3 -B algorithms/verify.py
python3 -B scripts/build_paper.py ../rainbow-paper-build
```

The [finite checks](algorithms/verify.py) enumerate all 142,418 position partitions across lengths 0 through 10 and read coverage from substrings. They test 82,499 proposed arrays, 791,387 array and alphabet-size pairs, 33,549 independent permanents, 36,758 fixed-width profiles and 239,237 partial records. See [verification details](docs/PROOFS.md#finite-checks) for the exact bounds.

The [paper builder](scripts/build_paper.py) requires a working pdfLaTeX installation with the packages listed in the TeX preamble, including Latin Modern, AMS, microtype and hyperref. It expects a new output directory. It compiles twice with shell escape disabled, checks the final log and prints the page count and SHA-256. Different TeX distributions can produce different bytes.

## Context and attribution

The forward array is the **minArch** array of [Kosche, Koß, Manea and Siemer](https://doi.org/10.3233/FI-222159) and the forward jump of [Schnoebelen and Veron](https://doi.org/10.1007/978-3-031-33180-0_21) when the alphabets agree. [Bujtás and Tuza](https://doi.org/10.1016/j.disc.2008.10.023) study colour bounds on interval hypergraphs. [Dwyer and Elizalde](https://doi.org/10.1016/j.aam.2018.04.007) distinguish exact and required occurrence sets for consecutive patterns. [Dyer, Jerrum and Müller](https://doi.org/10.1145/2822322) give the diagonal matching test for monotone graphs.

This project gives an independent inverse treatment, with explicit witnesses, exact fibre counts and formal proofs. No claim of historical priority is made. The [paper](paper/manuscript.pdf) discusses the connections and lists the sources. OpenAI's ChatGPT and Codex (Astra) contributed substantial assistance in mathematical exploration, proof development, Lean formalization, programming, literature research and writing.

## Cite, reuse and contribute

**Le Shen.** *Reconstructing words from windows that contain every letter*. Open research note, version 1.0.0, 29 December 2026. For computations include the Git revision used. See [CITATION.cff](CITATION.cff).

- Original software and Lean sources in `lean/`, `algorithms/` and `scripts/` are under [Apache-2.0](LICENSE).
- The original paper and research documentation are under [CC BY 4.0](LICENSES/CC-BY-4.0.txt).

See [licence boundaries and third-party notices](LICENSING.md) and [how to contribute](CONTRIBUTING.md).
