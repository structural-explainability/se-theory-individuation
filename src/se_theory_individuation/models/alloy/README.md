# Alloy Models

Executable models for exploring the formal theory of individuation,
using the [Alloy Analyzer](https://alloytools.org/).

The models are run and checked by
[se-formal-model-kit-java](https://github.com/structural-explainability/se-formal-model-kit-java).
This folder holds only models, scenarios, and expected outcomes;
it contains no runner or fetch code.
For a general introduction to Alloy,
see the [SE Alloy guide](https://github.com/structural-explainability/.github/blob/main/docs/en/tools/models/alloy.md).

## Getting Started

From the repository root, with Java 21 or later:

```shell
curl -fsSL -o se-formal-model-kit-java.jar https://github.com/structural-explainability/se-formal-model-kit-java/releases/latest/download/se-formal-model-kit-java.jar
java -jar se-formal-model-kit-java.jar check
```

The jar is git-ignored.

## Models

| File | Purpose |
| ---- | ------- |
| [domain_change.als](domain_change.als) | Commitment statuses when the eligible domain of atoms grows or shrinks. |

| Scenario | Model | Expected |
| -------- | ----- | -------- |
| [domain_change.toml](scenarios/domain_change.toml) | `domain_change.als` | Required and Forbidden carry to larger domains, Consistent and Undetermined to smaller ones; each other direction fails on a stated smallest carrier. |

## Domain Change

`SE.Individuation.Structural.BoundaryCompatibility` notes that
comparisons across eligible domains need an explicit common carrier or transport,
and that inclusion of atoms alone does not establish
preservation or reflection of connectivity.
The model makes that remark precise.
Bonds and boundaries are fixed on a common carrier of atoms;
each domain sees only those among its own atoms.

Results (expected outcomes predicted before the model was written;
one degenerate prediction was corrected after the first run, as its scenario note records):

| Status | Domain grows | Domain shrinks |
| ------ | ------------ | -------------- |
| Required | carries; proved in Lean | fails on 3 atoms, not fewer |
| Forbidden | carries; proved in Lean | fails on 3 atoms, not fewer |
| Undetermined | can become required or forbidden on 3 atoms, not fewer | carries; proved in Lean |
| Consistent | fails, even with no new commitment among the original atoms, on 3 atoms, not fewer | carries; proved in Lean |

So inclusion of atoms preserves connectivity and boundaries,
and reflects neither.
The three-atom failure:
bonds join a with b and b with c, and a boundary separates a and c.
In the domain {a, c} the commitments are consistent and a ~ c is not required.
Adding b makes a ~ c required and crosses the boundary.
`SETest/Individuation/DomainChange.lean` proves this example in Lean.

A whole judged in a smaller domain can therefore merge with another,
or a boundary judged respected can be crossed,
once more atoms become eligible.
Consistency and undetermined are the statuses that stay stable
when atoms are removed.

## Limitations

- Results hold for the stated carrier sizes; they are bounded evidence, not proof.
  Lean remains authoritative; the carrying results are proved in
  `SE.Individuation.Structural.DomainChange`.
- Domains are compared by inclusion on a common carrier.
  Comparisons through a transport between different carriers
  are the subject of `SE.Individuation.Structural.Transport`.
- The model writes the Persistence definitions directly;
  it does not open the Persistence models.
  A misreading shared by this model and the Persistence models
  would not appear as a disagreement.
