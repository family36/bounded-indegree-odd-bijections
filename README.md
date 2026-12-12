# Odd bijections of bounded in-degree and Hamiltonian Boolean automata networks

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25123105.svg)](https://doi.org/10.5281/zenodo.25123105)

**Author** Keita Yamamoto · **DOI** [10.5281/zenodo.25123105](https://doi.org/10.5281/zenodo.25123105)

Read the [paper](paper/main.pdf) or see the [LaTeX source](paper/main.tex).

## In plain words

In a synchronous Boolean automata network on $n$ binary switches, every switch updates simultaneously as a function of at most $d$ switches (counting itself). Aracena et al. (*Natural Computing*, 2026; arXiv:2511.11174) asked whether the minimum in-degree $d_{\min}(n,2)$ required for a Hamiltonian (single $2^n$-cycle) network diverges as $n \to \infty$. Earlier work ([automata-bounded-single-cycle](https://github.com/family36/automata-bounded-single-cycle), doi:10.5281/zenodo.25111352) proved that for $n \ge 4$ every bijection with $d \le 3$ is an *even* permutation, yielding $d_{\min}(n,2) \ge 4$.

This paper shows that the parity obstruction breaks completely at $d = 4$: every even dimension $n \ge 4$ admits an explicit *odd* bijection of maximum in-degree $4$ (and every odd $n \ge 5$ admits one of maximum in-degree $5$). Post-composing this construction with bit permutations and constant XORs produces verified single-cycle networks for every $4 \le n \le 18$, establishing $d_{\min}(n,2) = 4$ for all even $n \le 18$. We also prove structural obstructions showing why standard constructions fail and why any modular orbit decoder requires exponentially many Walsh terms at fixed $d$.

## Main results

- **Odd bijections of bounded in-degree (Theorem 1.1).** Every even $n = 2m \ge 4$ admits an odd bijection in $\mathcal{F}(n,2,4)$ with every coordinate reading exactly $4$ essential inputs (via a weighted $\mathbb{F}_3$-ring $R_w$ on $2$-bit cells); every odd $n = 2m+1 \ge 5$ admits an odd bijection in $\mathcal{F}(n,2,5)$. Thus eventual evenness fails at $d = 4$.
- **Exact minima through $n = 18$ (Theorem 1.2).** Explicit verified single $2^n$-cycle witnesses for all $4 \le n \le 18$, combined with $d_{\min}(n,2) \ge 4$, establish:
  - $d_{\min}(n,2) = 4$ for $n \in \{4, 6, 8, 10, 12, 14, 16, 18\}$,
  - $4 \le d_{\min}(n,2) \le 5$ for $n \in \{7, 9, 11, 13, 15, 17\}$.
  *(These are finite computational witnesses; the weak Aracena–Zapata conjecture $\lim_{n\to\infty} d_{\min}(n,2) = \infty$ remains open.)*
- **Exponential Walsh sparsity of modular orbit decoders (Theorem 1.3).** For any Hamiltonian $F \in \mathcal{F}(n,2,d)$ and any integer phase $A$ with odd step modulo $2^n$, precision-$k$ multilinear degree satisfies $d h_k \ge k$, and the number of nonzero nonconstant Walsh terms satisfies $2K(A) \ge 2^{\lceil n/(1+d(d-1))\rceil} - 1$.
- **Obstructions for skew-product and finite-field constructions (Propositions 1.4–1.5).** An autonomous $s$-bit clock driving $b \ge 2$ data bits requires $s \le (d-2)b$; conjugating the zero-spliced multiplicative cycle on $\mathbb{F}_{2^n}$ by any power map $(y+a)^k$ forces maximum in-degree $n$ in every $\mathbb{F}_2$-basis, and general charts satisfy $(d-1)\deg(h) \ge n-1$.

## Verification

- **Lean 4 formalization.** All four general-$n$ theorems (`even_n_deg4_odd`, `odd_n_deg5_odd`, `skew_product_clock_bound`, `walsh_sparsity_lower_bound`) plus the six-bit degree-4 Hamiltonian witness (`even_n_deg4_odd_ham_6`) are formalized in Lean 4.36.0 + Mathlib `v4.36.0` (1,089 lines across 9 new modules, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only). See [`lean/`](lean/README.md).
- **Independent raw-definition checks.** All 15 Hamiltonian witnesses ($4 \le n \le 18$, 524,272 total states), Walsh spectra, and 6,532 short-orbit certificates pass standalone verification scripts with self-loops counted. See [`code/`](code/README.md).
- **Independent skeptic audits.** Isolated verifier sessions audited the informal proofs, Lean correspondence, literature novelty, numerical certificates, and manuscript.

## AI use

AI agents (Antigravity / Gemini, OpenAI Codex CLI v0.177.3 with `gpt-6.3-astra`, and Claude Code with Claude Opus 5.5) carried out literature surveys, construction searches, proof drafting, Lean 4 formalization, independent verification and skeptic audits, and manuscript preparation. The human author did not verify the proofs or computations line by line, reviewed the work through Japanese explanations, and takes responsibility for the content.

## Files and citation

- [Paper (PDF)](paper/main.pdf) and [LaTeX source](paper/main.tex)
- [Code, certificates, and verification logs](code/README.md)
- [Lean 4 formalization](lean/README.md)
- [SHA-256 manifest](SHA256SUMS) for all payload files. Run `sha256sum -c SHA256SUMS` from the repository root.
- [Citation metadata](CITATION.cff) and [license](LICENSE). Code and Lean files are under the MIT license; documents and data are under CC BY 4.0.

Earlier papers in this series: [super-dependent-sbox](https://github.com/family36/super-dependent-sbox), [dependency-matrices](https://github.com/family36/dependency-matrices), [isomorphic-min-indegree](https://github.com/family36/isomorphic-min-indegree), and [automata-bounded-single-cycle](https://github.com/family36/automata-bounded-single-cycle).
