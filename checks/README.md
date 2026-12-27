# Replaying the proof

Use Lean 4.33.1 with its matching Lake and leanchecker, Python 3.10 or newer, and Git. Start from a fresh checkout. From the repository root run the following commands.

```sh
(cd lean && lake exe cache get)
python3 -IB checks/verify.py
(cd examples && sha256sum -c reproduction.sha256 && python3 -IB replay.py)
```

The first command prepares external dependencies. An existing complete dependency cache matching all nine Git revisions in lean/lake-manifest.json can instead be supplied as lean/.lake/packages. Start with no lean/.lake/build/lib/lean directory. The verifier checks all dependency heads and tracked changes, builds the thirteen local modules in dependency order, checks the signatures and transitive axioms, and runs leanchecker separately on each module. It writes types.log and kernel.log under evidence. Use a disposable working copy to retain the archived evidence unchanged. The default Lean trust base here is propext, Classical.choice and Quot.sound. The proof uses no external certificate.

The independent executable examples require Python 3.10 or newer with assertions enabled. The original run used Python 3.12.3. In examples, certificate.py accepts a JSON object with integer n, a list edges of unordered endpoint pairs numbered from 0 to n−1, and optional positive integer k. Run python3 -E -s -B certificate.py with that object on standard input. Inputs and outputs must fit available resources and interpreter limits, including decimal integer conversion. The software is illustrative. Lean verifies the mathematical elimination rule and its recovery map. It does not certify the Python implementation. Only the three six-cycle examples at demands 1 and 2 were tested exhaustively.
