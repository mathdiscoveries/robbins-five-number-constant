# Checked References (`RobbinsV5`)

All 13 references verified live via Crossref, arXiv, or Zenodo APIs (2026-12-14). Reconciled identically with `papers/robbins-five-number-constant/draft1/references-checked.md`.

## Directly Verified Upstream Formalization (Full Paper & Pinned Lean Sources Read)

- **mt0-svg (2026)**, *The value of Robbins' problem is larger than 2* (v1.1.0), Apache 2.0,
  commit `01b5ac243000d1ba4a772628383f1d1ec03839b1`,
  `https://github.com/mt0-svg/robbins-problem`,
  concept DOI `https://doi.org/10.5281/zenodo.23124501` (v1.1.0 version DOI
  `https://doi.org/10.5281/zenodo.24184136`).
  **Read depth:** Full paper (Sections 1–4, Theorem 2.2, Theorem 4.3) and pinned Lean 4 /
  Rust sources (`EvalKMain.lean` `le_v_of_chainSO`, `EvalKDefs.lean`, `RunMain.lean`,
  `Sound.lean` `le_v_of_tables`, `Spec.lean`, `Grid.lean`, `Relax/Defs.lean`,
  `Relax/TheoremB.lean`, `code/soq/src/common.rs`). Vendored and pinned under `Robbins/`
  (minimal reachable modules ported to Lean 4.35 `module` syntax, rather than a direct
  Lake dependency), providing `Robbins/Statement.lean`, `Robbins/Mono/TheoremC.lean`
  (`Robbins.v_monotone`), and the `Robbins/Cert/SO` second-order relaxation soundness
  framework.

## Primary Literature Read in Full or at Author / Open Preprint Copy

- **F. T. Bruss and T. S. Ferguson (1993)**, *Minimizing the expected rank with full
  information*, *J. Appl. Probab.* **30**(3), 616–626,
  `https://doi.org/10.2307/3214770`.
  **Read depth:** Full text of author's copy (`exprank.pdf`, Sections 1–4, eqs. (4.2),
  (4.4)–(4.5), Tables 1–3) read; Crossref DOI verified. Confirms monotonicity
  $V(n) \le V(n+1)$, optimal memoryless upper bound $v_{\mathrm{ml}}(5) \approx 1.586131$,
  truncated-loss lower bounds $W_5^{(1)}, W_5^{(2)}, W_5^{(3)} \le V(5)$ with floating-point
  values $1.3803$, $1.4991$, $1.5509$ reported without an error bound, and the numerical
  estimate $V_5 = W_5^{(4)} \approx 1.5710$ (a floating-point estimate, not an exact
  published value).
- **F. T. Bruss and T. S. Ferguson (1996)**, *Half-prophets and Robbins' problem of
  minimizing the expected rank*, in *Athens Conference on Applied Probability and Time
  Series Analysis*, Vol. I, *Lecture Notes in Statist.* **114**, Springer, 1–17,
  `https://doi.org/10.1007/978-1-4612-0749-8_1`.
  **Read depth:** Full text of author's copy (`halfprophet.pdf`, Sections 1–5,
  Definition 3.1, Lemma 3.2, Remark 3.3, Lemma 4.1, Section 4.2, Theorem 5.2,
  Tables 1a–1b) read; Crossref DOI verified. Establishes stepwise monotonicity, full
  history-dependence, and half-prophet upper-bound improvements (no numerical $V(5)$
  lower-bound table).
- **R. Dendievel and Y. Swan (2016)**, *One step further: an explicit solution to Robbins'
  problem when $n = 4$*, *Mathematica Applicanda* **44**(1), 135–148,
  `https://doi.org/10.14708/ma.v44i1.1138`, `https://arxiv.org/abs/1601.07949`.
  **Read depth:** Full text (`arXiv:1601.07949`, Sections 1–3) read; Crossref DOI verified.
- **L. Brice, F. T. Bruss, A. Majumdar, and J.-F. Raskin (2026)**, *Algorithms for Robbins'
  problem using Markov decision processes*, `https://arxiv.org/abs/2608.27419`.
  **Read depth:** Full text of arXiv PDF read: Abstract, Section 1 (including item (iv)
  eq. (5) on truncated-loss lower bounds), and Table 1 (PDF p. 21; $1.57128$ uncertified
  floating-point MDP upper bound for $V(5)$).
- **A. Goldenshluger and Y. Malinovsky (2026)**, *On optimal stopping problems with full
  information and rank-dependent reward*, `https://arxiv.org/abs/2610.33701`.
  **Read depth:** Full text of arXiv PDF read: Abstract, Sections 1–3, and Table 2 (PDF
  p. 16; $1.5707$ uncertified grid approximation at $K = 600$ for $V(5)$).
- **C. Mazzella (2026)**, *New bounds for Robbins' problem via exact policy improvement and
  martingale duality* (v2), Zenodo, `https://doi.org/10.5281/zenodo.23899928`.
  **Read depth:** Full text of Zenodo v2 PDF read (14 pp.; PDF checksum matched): Abstract
  and Table 3 (p. 10; Monte Carlo dual bracket $[1.57056 \pm 0.00002, 1.57117 \pm 0.00011]$
  for $V(5)$, each $\pm$ one standard error; a statistical estimate, not a certified bound).

## Paywalled Primary Literature (Crossref Metadata & Secondary Citations Verified; Full Text Not Read)

- **H. Robbins (1991)**, *Remarks on the secretary problem*, *Amer. J. Math. Management
  Sci.* **11**(1–2), 25–37, `https://doi.org/10.1080/01966324.1991.10737295`.
  **Read depth:** Crossref metadata verified; paywalled full text not read (origin of the
  problem confirmed via `brussferguson1993`, `brice2026`, `mt0svg2026`).
- **D. Assaf and E. Samuel-Cahn (1996)**, *The secretary problem: minimizing the expected
  rank with I.I.D. random variables*, *Advances in Applied Probability* **28**(3), 828–852,
  `https://doi.org/10.2307/1428183`.
  **Read depth:** Crossref metadata verified; paywalled full text not read (value of
  $V(3)$ cited via `dendievelswan2016` and `mt0svg2026`; monotonicity
  $V(n) \le V(n+1)$ cited via `mt0svg2026`, Theorem 2.3, quoted below).
- **F. T. Bruss (2005)**, *What is known about Robbins' problem?*, *J. Appl. Probab.*
  **42**(1), 108–120, `https://doi.org/10.1239/jap/1110381374`.
  **Read depth:** Crossref metadata and zbMATH review verified; paywalled full text not read
  (survey context confirmed via `dendievelswan2016`, `gm2026`, `mt0svg2026`).
- **F. T. Bruss and Y. C. Swan (2009)**, *A continuous-time approach to Robbins' problem of
  minimizing the expected rank*, *J. Appl. Probab.* **46**(1), 1–18,
  `https://doi.org/10.1239/jap/1238592113`.
  **Read depth:** Crossref metadata verified; paywalled full text not read (asymptotic
  context confirmed via `dendievelswan2016`, `gm2026`).
- **A. Gnedin and A. Iksanov (2011)**, *Moments of random sums and Robbins' problem of
  optimal stopping*, *J. Appl. Probab.* **48**(4), 1197–1199,
  `https://doi.org/10.1239/jap/1324046028`.
  **Read depth:** Crossref metadata verified; paywalled full text not read (asymptotic
  context confirmed via `dendievelswan2016`).
- **M. Meier and L. Sögner (2017)**, *A new strategy for Robbins' problem of optimal
  stopping*, *J. Appl. Probab.* **54**(1), 331–336,
  `https://doi.org/10.1017/jpr.2016.103`.
  **Read depth:** Crossref metadata verified; paywalled full text not read (asymptotic
  context confirmed via `gm2026`, `mt0svg2026`).

## Cited Places

Added on 2027-01-01, together with the note on monotonicity in the entry of Assaf and Samuel-Cahn
(1996). Reference [2] in the quoted words is that work, and [8] is Bruss and Ferguson (1993).

```json
{
  "standard": "cited-places v1",
  "places": [
    {
      "key": "mt0svg2026",
      "place": "Theorem 2.3",
      "opened": "https://doi.org/10.5281/zenodo.24184136",
      "edition": "v1.1.0 (Zenodo, 2026), Section 2.2, p. 4",
      "words": "The second result is the monotonicity of V(n), due to Bruss and Ferguson [8, Theorem 2] and to Assaf and Samuel-Cahn [2, Theorem 3.1]. Appendix A gives a proof by insertion of a maximum at a random position, which uses no conditional expectation. Theorem 2.3. For every n ≥ 1, V(n) ≤ V(n + 1)."
    }
  ]
}
```
