# Refinery Models

Partial models for exploring the structural theory of individuation
using [Refinery](https://refinery.tools/).

The models are run and checked by
[se-formal-model-kit-java](https://github.com/structural-explainability/se-formal-model-kit-java)
(0.2.0 or later). This folder holds only problems, scenarios, and expected outcomes;
it contains no runner or fetch code.

## Purpose

`SE.Individuation.Structural.DomainChange` relates statuses on an eligible domain `S`
to statuses on a larger domain, with bonds and boundaries fixed on a common carrier
and seen only within the domain (`IND.DEF.WITHIN`).
The Alloy model compares two fixed domains.

Refinery can leave a domain **partly decided**.
An atom whose eligibility is open is a node whose existence is unknown,
and Refinery ignores relation facts on atoms that do not exist,
which is how `Within` restricts bonds and boundaries.
So Refinery can ask which statuses are already decided while eligibility is open,
and what a requirement on eligible atoms implies about which candidates may become eligible.

## Getting Started

From the repository root, with Java 25 or later (the Alloy model needs only Java 21):

```shell
curl -fsSL -o se-formal-model-kit-java.jar https://github.com/structural-explainability/se-formal-model-kit-java/releases/latest/download/se-formal-model-kit-java.jar
java -jar se-formal-model-kit-java.jar check
```

## Files

| File | Purpose |
| ---- | ------- |
| [bonds.refinery](bonds.refinery) | Shared module: bonds, boundaries, whole co-membership `E`; admissibility as error predicates; the equivalence laws as propagation rules. |
| [candidate_atom.problem](candidate_atom.problem) | Atoms a, c eligible; b a candidate; bonds a-b and b-c. |
| [bounded_candidate.problem](bounded_candidate.problem) | The same, with a warranted boundary between a and c. |

## Interpretation

| Class or relation | Meaning |
| ----------------- | ------- |
| `Atom` | An atom of the common carrier. |
| `exists(x)` | `x` is in the eligible domain `S`. |
| `bond` | Bonds `P`. |
| `boundary` | Boundaries `D`: warranted separations. |
| `E` | Whole co-membership, completed by Refinery. |
| `multi b`, `?exists(b)` | A candidate atom: eligibility open, at most one node. |

## Results

Expected outcomes were written into the scenario files before the first run;
every task was observed as predicted.

**Candidate atom, no boundary** (`candidate_atom`).

| Domain | a~c | Lean |
| ------ | --- | ---- |
| b's eligibility open | `unknown` by propagation (a~b `true` if b is eligible) | |
| b eligible (domain observed) | `true` by propagation: required | grows: undetermined can become required |
| b not eligible | identified and separated both `success`: undetermined | `IND.THM.UNDETERMINED_WITHIN_ANTI` |
| require a and c apart | propagates `exists(b) = false` | |

**Candidate atom, with a boundary** (`bounded_candidate`).
Propagation gives a~c `false` and already `exists(b) = false`.
Making b eligible is `unsatisfiable`: the bonds would cross the boundary,
the upward failure of `IND.THM.CONSISTENT_WITHIN_ANTI`.
Exactly one realization exists, with b outside the domain.

## Findings

Three different kinds of result, kept apart.

**Theoretical finding.**
Statuses that depend on which atoms exist are expressible in the existing theory,
through `IND.DEF.WITHIN`: existence is eligibility, and a status is a status within a domain.
The exclusion inference ("a requirement among eligible atoms excludes a candidate")
is not a separate theorem, but it follows from the existing definitions and theorems:
with b eligible, a~c is required within {a, b, c} (bonds a-b and b-c),
and with a boundary between a and c the commitments within {a, b, c} are inconsistent,
so b cannot be eligible while the boundary holds.
This is an argument from the Lean definitions; it is not itself a Lean theorem (see Open Questions).

**Computational evidence.**
All ten tasks in the two scenarios were observed as predicted.
This is bounded evidence on one three-atom carrier with one candidate atom, not proof.
It shows Refinery's existence-aware propagation and generation behaving as the
`Within` reading says they should.

**Consequence.**
The Persistence Refinery models recorded, as an open question, that Persistence
has no status relative to which states exist (its carrier `C` is a fixed type).
That question is resolved through `IND.DEF.WITHIN`.
Domain eligibility remains the responsibility of Individuation;
Persistence retains its fixed-carrier semantics.

| Theory | Responsibility |
| ------ | -------------- |
| Individuation | Determines which entities are eligible to participate in the domain. |
| Persistence | Determines what identity commitments are warranted within a given domain. |

Persistence does not need to determine its own carrier, and keeping the two
responsibilities separate preserves the generality and composability of both theories.
No demonstrated need calls for an additional Lean definition in Persistence.

## Retrospective and Prospective Readings

Retrospectively, the eligible domain is observed and the `Within` statuses apply on it.
Prospectively, which candidates to admit is a choice, and the same statuses,
read over the choices, decide which choices are compatible with the boundaries.
The judgments transfer unchanged.

## Limitations

- One candidate atom on a three-atom carrier; results are the generator's report, not proofs.
  Lean remains authoritative; the carrying results are proved in `SE.Individuation.Structural.DomainChange`.
- Eligibility as Refinery existence matches `Within` for bonds and boundaries;
  presentations, supports, and admissibility of presentations are not modeled.
- The admissibility errors and propagation rules are written from the Persistence definitions,
  as in the Persistence Refinery module. A misreading shared by both would not appear as a disagreement.
- Boundaries are taken as warranted. The theory does not say how a boundary is warranted,
  and neither do these models.

## Open Questions

1. **A named statement for exclusion.** The exclusion inference above combines
   `Within`, `Required`, and `Consistent`. Whether it deserves its own statement
   (for example, "a candidate whose bonds connect two separated atoms is not admissible")
   is for review.
