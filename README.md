# The Inducibility of the 5-Vertex Paley Subtournament $T_{11}$ Is $3/20$

[![CI](https://github.com/ivan-fr/paley7-tournament-inducibility/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/paley7-tournament-inducibility/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25002157.svg)](https://doi.org/10.5281/zenodo.25002157)
[![HexagonMath](https://img.shields.io/badge/HexagonMath-2612.00910-purple.svg)](https://hexagonmath.org/2612.00910)
[![Preprint PDF](https://img.shields.io/badge/Preprint-PDF-blue.svg)](paper/main.pdf)

**Author:** Ivan Besevic (Independent Researcher, ORCID: [0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465)), with formalization assistance from **Google Gemini Neon**.  
**Archive & Preprint:** Zenodo [`10.5281/zenodo.25002157`](https://zenodo.org/records/25002157) (Concept DOI [`10.5281/zenodo.25002156`](https://doi.org/10.5281/zenodo.25002156)) | HexagonMath [`hexagon:2612.00910`](https://hexagonmath.org/2612.00910) | [paper/main.pdf](paper/main.pdf)

## Main Result

Let $T_{11}$ denote the unique 5-vertex subtournament of the 7-vertex Paley tournament $P_7$ (the unique strongly connected, prime, 5-vertex tournament with score sequence $(1,2,2,2,3)$ and trivial automorphism group). Its inducibility is defined by
$$I(T_{11}) = \lim_{n \to \infty} \frac{\max_{|V(T)| = n} \#\{S \in \binom{V(T)}{5} : T[S] \cong T_{11}\}}{\binom{n}{5}}.$$

Coregliano, Parente, and Sato (*Electron. J. Combin.* 26(1) P1.44, 2019; [arXiv:1505.05200](https://arxiv.org/abs/1505.05200)) conjectured that iterated balanced blow-ups of $P_7$ maximize the induced density of $T_{11}$, yielding $I(T_{11}) = 3/20$ — the last remaining open strongly connected 5-vertex tournament inducibility problem (cf. Burke, Lidicky, Pfender, and Phillips, [arXiv:2602.18625](https://arxiv.org/abs/2602.18625)).

This repository contains a **complete, unconditional, pure-kernel Lean 4.36.0 formalization** proving both an explicit finite-order upper bound and the exact inducibility:

1. **Finite-Order Quantitative Upper Bound (`Paley7Inducibility.finite_upper_bound`)**:
   For every $n \in \mathbb{N}$ and every tournament $T$ on $n$ vertices,
   $$800 \cdot \mathrm{count}_{T_{11}}(T) \le n^5 + 7 \cdot 10^{15} \cdot n^4.$$
2. **Exact Inducibility (`Paley7Inducibility.paley7_inducibility_exact`)**:
   $$\lim_{n \to \infty} \frac{\mathrm{maxCount}_{T_{11}}(n)}{\binom{n}{5}} = \frac{3}{20}.$$

All theorems compile cleanly in **Lean 4.36.0** with **zero `sorry`**, **zero custom axioms**, **zero `native_decide`**, and depend strictly on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`.

## Proof Architecture

The formal proof completely avoids Szemeredi's Regularity Lemma, graphons, and compactness arguments, operating purely via finite double counting, exact integer algebra, and strong induction on $n$:

1. **Exact Blow-Up Counting & 6-Simplex Inequality (`LowerBound.lean`, `SimplexIneq.lean`)**:
   Since $T_{11}$ is prime (`T11_prime`) and every 5-subset of $P_7$ induces $T_{11}$ (`P7_subset5_induces_T11`), any clean $P_7$ blow-up with part sizes $a_0, \dots, a_6$ satisfies
   $$\mathrm{count}_{T_{11}}(T) = e_5(a_0,\dots,a_6) + \sum_{i=0}^6 \mathrm{count}_{T_{11}}(T[A_i]).$$
   An exact rational sum-of-squares certificate proves $800\, e_5(a) + \sum_{i=0}^6 a_i^5 \le (\sum_{i=0}^6 a_i)^5$, closing the strong induction step once extremal tournaments above $N_0 = 10^{15}$ are proved to be clean $P_7$ blow-ups.
2. **Order-7 Flag-Algebra Stability (`FlagCert/Params.lean`, `Shard01..12.lean`, `CanonBridge.lean`, `FiniteAvg.lean`)**:
   A rank-65 exact integer sum-of-squares flag-algebra certificate across all 456 unlabeled 7-vertex tournaments proves that every $n$-vertex tournament with $n \ge 10^{15}$ and $\mathrm{count}_{T_{11}}(T) \ge \frac{3}{20}\binom{n}{5}$ admits a 7-partition $V_0 \sqcup \dots \sqcup V_6 \sqcup B$ (induced by a $T_{11}$-seed) satisfying
   $$8\,\varepsilon_B + 50\,\varepsilon_E + 140 \sum_{i=0}^6 \left(\frac{|V_i|}{n} - \frac{1}{7}\right)^2 \le \frac{1}{30}.$$
3. **25-Box 7D Degree-2 Bernstein Stability-to-Exact Cleaning (`Bernstein/*.lean`, `Cleaning.lean`)**:
   Using the exact 42-element algebraic symmetry group $G = \mathrm{Aut}(P_7) \times \{\mathrm{id}, \mathrm{negFlip}\}$ of the 5-type vertex-degree and reorientation polynomials, 25 pure-integer 7D degree-2 Bernstein boxes rule out every non-$P_7$ vertex signature (Pass 1 via vertex deletion) and every large-deviation $P_7$-corner vertex (Shells on $V$ and on the cleaned partition $A$ via single-vertex reorientation), contracting every vertex's bad crossing degree to $d_{\max}$ inside $[0, 1/10]^6$.
4. **Simultaneous-Flip Closure (`Bernstein/SimFlip.lean`, `Cleaning.lean`)**:
   A certified pure-kernel $32 \times 24$ integer grid drives two-step contraction on $[0, 1/8]^6$ and $[0, 1/10]^6$, verifying that the simultaneous reorientation of all remaining bad crossing arcs strictly increases $\mathrm{count}_{T_{11}}$ whenever any bad arc remains. Hence every minimal counterexample on $n \ge 10^{15}$ vertices is a clean $P_7$ blow-up with all 7 parts strictly smaller than $n$.

## Repository Layout

- `paper/main.tex` and `paper/main.pdf`: Self-contained research paper (pure 7-bit ASCII LaTeX, compiled with Tectonic).
- `lean/`: Complete Lean 4.36.0 formalization (`Paley7Inducibility/` and `CheckAxioms.lean`).
- `certs/t11_stability_cert.json` and `certs/SHA256SUMS`: Exact integer order-7 flag-algebra stability certificate and SHA-256 digest.
- `verifier/verify_cert.py`: Independent zero-float Python stdlib (`fractions.Fraction`) certificate verifier.
- `.github/workflows/ci.yml`: Full parallel GitHub Actions CI verifying Lean 4.36.0 compilation, strict axiom audit, forbidden-keyword audit, SHA-256 & Python exact verification, and Tectonic PDF build.

## Independent Verification

### Exact Python Certificate Check (zero external dependencies)
```bash
sha256sum -c certs/SHA256SUMS
python3 verifier/verify_cert.py
# All certificate checks remain active under optimization.
python3 -O verifier/verify_cert.py
# Test rejection of altered certificates in both modes.
python3 verifier/test_certificate.py
```

### Lean 4.36.0 Kernel Verification
```bash
cd lean
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```
