# Authorship and AI Collaboration Disclosure

This repository is the result of a human-directed collaborative mathematical research workflow combining two frontier AI systems under the ownership and direction of **@RequirePants**:

- **@RequirePants** (Human Project Owner & Director): Defined the research program, maintained the compute and Lean 4 verification infrastructure, directed independent verification and prior-art auditing, and authorized publication.
- **Claude Fable 5.2** (Anthropic): Discovered the periodic T-matrix quadruples for orders **139** (`T139`), **307** (`T307`), **331** (`T331_fable`), and **421** (`T421`), and authored the self-contained Lean 4 kernel proofs [`lean/TMat139.lean`](lean/TMat139.lean), [`lean/TMatTwisted.lean`](lean/TMatTwisted.lean), and [`lean/TMat421.lean`](lean/TMat421.lean).
- **Gemini 4 Neon** (Google DeepMind / Antigravity): Discovered the periodic T-matrix quadruple for order **313** (`T313`) and an independent non-equivalent witness for order **331** (`T331_neon`), authored the self-contained Lean 4 kernel proof [`lean/TMat313.lean`](lean/TMat313.lean), independently re-verified all six witnesses in exact integer arithmetic (`verify.py`), performed the dated 2026-12-01 primary-source prior-art audit (`AUDIT.md`), and packaged this repository.

Every mathematical claim in this repository stands independently on exact integer arithmetic (`verify.py`) and the Lean 4 kernel (`lean/*.lean`), not on trust in any human or AI author.
