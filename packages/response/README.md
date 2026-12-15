# Response

To fit a semantic theory to judgment data, the theory must say what a
participant's response answers and how the response scale is used.
`response` provides both for [QVR](https://quivers.dev/reference/qvr/)
programs: the law of the answer to the question under discussion, read from
the common ground of a
[`discourse`](https://github.com/quivers-dev/semantics/tree/main/packages/discourse)
state, and laws over the positions of bounded response scales.

Each module is a [literate
program](https://quivers.dev/reference/qvr/literate-modules/) whose examples
`qvr test` checks.

## Add to a QVR project

Install Quivers with the `layers` extra using Python 3.14 or later, and run
`qvr add` from the directory containing your project's `qvr.toml`.

```sh
python -m pip install 'quivers[layers]>=0.90'
qvr add response
```

## What the package provides

| Module | Provides | Mathematical content |
|---|---|---|
| [`response`](response.qvr.md) | `DegreeQuestion`, `respond`, `response_log_density`, `sample_response`, `world_report_log_density`, `sample_world_report`, `log_add` | finite mixtures over worlds; joint densities of a world and a report |
| [`response.slider`](response/slider.qvr.md) | `bin_mass`, `polar_rating_log_probability`, `Bounds`, `Link` | censored and truncated normal laws discretized to a slider |
| [`response.ordered_beta`](response/ordered_beta.qvr.md) | `ordered_beta_components`, `ordered_beta_log_mass` | the ordered beta law of Kubinec (2023) |

## Scoring a response

Build the discourse state a stimulus leaves, with the experimental question
on top of its stack. For a degree question over finitely many worlds, call
`response.respond` and score an observation with
`response.response_log_density`, passing any function from a degree to a
law as the measurement model. For a common ground given by a law, call
`response.world_report_log_density`. The [root module](response.qvr.md#a-worked-example)
checks a density against direct integration.

[MIT license](LICENSE) · [References](REFERENCES.md) · [Changelog](CHANGELOG.md)
