# The LLM Einstein Test

[Working paper on SSRN](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=6751920) · [Versioned paper and code](https://doi.org/10.5281/zenodo.20126582)

## Reproduction

Use the toolchain and dependency revisions recorded here. From the folder with lean-toolchain run

```
lake exe cache get
lake build
lake env lean --trust=0 EinsteinTest/AxiomAudit.lean
```

The default target imports the actual results and an inventory of declarations. The audit shows the logical dependencies of the statements. The earlier observation-symbol assumptions and complexity postulates have been removed from the proof source. The 2026 revision checks an explicit program family.

## Correspondence

- SubmissionCore.lean uses an independent elapsed-time budget with a record-specific cost bound. It proves the strict empirical floor, its dynamic counterpart for a given completion cost, and the obstruction from incumbent-compatible data.
- Undecidable.lean gives the natural arithmetic model with exactly the enumerated marks. Indexed.lean constructs programs for both reductions. Its tests on programs use the atomic observation language. The manuscript explains why the reduction continues to work in a specified wider language. It also distinguishes a fixed incumbent with a single fresh atom from the two-program input problem.
- Repetition.lean proves the finite tail product, its geometric bound and a sequence with no positive uniform floor that attains every positive error tolerance. Its first replicate has index zero.
- Emission.lean proves the finite strict-threshold counting bound in the prefix code construction. The decoder, the probabilistic interpretation, the sequential information inequality and the real closed field statement are written arguments.

Historical declarations with a different resource convention retain their own hypotheses. In particular Floor.lean uses a cost functional on experiments. For the elapsed-time statements in the paper use SubmissionCore.lean. The code demonstrates no experimental performance of a particular model.

Code licensed under MIT.