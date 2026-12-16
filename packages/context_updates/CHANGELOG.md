# Changelog

## 0.1.0

- Add `discourse`: discourse states with a common ground, a typed question stack, and a context, and the moves `initial`, `assert`, `assert_mask`, `ask`, `push_question`, and `pop_question`.
- Add `discourse.ground`: conditioning of unnormalized world log masses, conditional probabilities that distinguish an impossible context, and the `Ground` effect with the handlers `update` and `audit`.
- Add `discourse.qud`: a stack of questions under discussion whose type records the type of every question on it.
- Add `response`: degree questions, the law of the answer to the question on top of a discourse state, report densities that marginalize worlds, report generation at named sites, joint world and report densities over a continuous common ground, and `log_add`.
- Add `response.slider`: censored and truncated normal laws over the positions of a slider with any number of levels, and the answer-mixture and probability-centred links for polar answers.
- Add `response.ordered_beta`: the components of the ordered beta law and the log probability of a recorded slider position under it.
- Compose state updates with typed intermediate contexts. A continuation can use the previous result while preserving the predecessor and successor state distinctions.
