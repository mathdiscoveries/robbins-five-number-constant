# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic pure-stdlib checks for `robbins-five-number-constant`. | Sections 2, 3 | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
The timed runs used Python 3.11.2.
The Python import scan found no third-party imports.

These files belong to the edition 2026-12-30-v9 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `70e226a47fcb91e311032351b65669fc5995a96d2247eac689974148f15a8dd4`; of this copy: `8d3c1cc6556a709f720bb9014554ac0ad1d94b45a30d2397939c7741af19cfc6`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `bae2c341393768b59474de8e32ac127921b3a5d4421754eb60f7bbde0d880354`; of this copy: `8875621f1dd87a701af23dd56aaf122a2966a10b0d1c9255a41d8c6b1ee31d0f`.
- `compute.py`: the descriptions are those of the corrected paper; the code is the same. SHA-256 of the original: `da9971ef7d5b1beec8e8fc21bf918e5c13b4602ef87539be9bcf8b092519edf9`; of this copy: `7ef92a2cfc7da2111e5b3946c0ab8b7a75afabf899d092eae78a2e3305534e37`.
