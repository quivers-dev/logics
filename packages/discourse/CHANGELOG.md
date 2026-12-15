# Changelog

## 0.1.0

- Add `discourse`: discourse states with a common ground, a typed question stack, and a context, and the moves `initial`, `assert`, `assert_mask`, `ask`, `push_question`, and `pop_question`.
- Add `discourse.ground`: conditioning of unnormalized world log masses, conditional probabilities that distinguish an impossible context, and the `Ground` effect with the handlers `update` and `audit`.
- Add `discourse.qud`: a stack of questions under discussion whose type records the type of every question on it.
