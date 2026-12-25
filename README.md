# Second-layer width of exact two-hidden-layer ReLU networks for the maximum

**Status:** working draft, not peer reviewed. Write-up: [`paper/main.pdf`](paper/main.pdf), source in [`paper/main.tex`](paper/main.tex).

**New (2026-12-24): global antipodal bound.** μ(max_d) ≥ ⌈d/2⌉ − 1, and w₂ ≥ ⌈d/2⌉ for every network exact on ℝ^d. It is formalized as `Net.width_lower_half` in [`lean/ReluMax/Antipodal.lean`](lean/ReluMax/Antipodal.lean); see [`notes/sharper.md`](notes/sharper.md) §0.
- Proof in brief: the odd parts ℓ_k of the inner functions are linear, so their common kernel V has codimension ≤ μ. On V every |g_k| is even, so max + min is linear on V.
- That forces dim V ≤ ⌊d/2⌋ + 1, because the projection of the simplex to V must be centrally symmetric.
- This supersedes Theorems B and C below. The paper still states the older bounds.

**Lean:** Theorems A, B and C(a) are formalized in Lean 4/Mathlib in [`lean/`](lean/README.md), with no `sorry` and only the standard axioms. In particular `Net.width_lower` proves w₂ ≥ ⌊(d+4)/3⌋ for every two-hidden-layer network that computes max_d exactly on ℝ^d (d ≥ 3), whatever w₁ is. Only Theorem C(b) (exactness near a diagonal point, skip connections) is not formalized.

## Question

A two-hidden-layer ReLU network computes

N(x) = c₀ + Σ_{k=1}^{w₂} c_k σ(g_k(x)), where each g_k is a one-hidden-layer function and the g_k share w₁ first-layer neurons.

Two hidden layers suffice to compute max_d(x) = max{x₁,…,x_d} exactly:
- Brunck–Hertrich–Rueß–Stade–Yehudayoff 2026 show this.
- The explicit caterpillar net of Zimmermann 2026 has w₁ = O(d²) and w₂ = 2^{O(d log d)}.

How large must the second hidden width w₂ be?
- The known lower bounds of Safran (COLT 2026) and Lu (2026) constrain the first width, or the largest width.
- Zimmermann (2026, §5) states that no growing lower bound on w₂ is known.

## Results

Let R₁ be the one-hidden-layer functions. Let μ(f) be the least m such that f = h + Σ_{k≤m} c_k |g_k| with h, g_k ∈ R₁.

| | Statement |
|---|---|
| **Theorem A** | μ(max_d) = 1 for d ∈ {3, 4}, and μ(max_d) ≥ 2 for d ≥ 5. |
| **Theorem B** | μ(max_d) ≥ ⌊(d+1)/3⌋ for every d ≥ 3. |
| **Theorem C** | If a network is exact on ℝ^d, then w₂ ≥ μ(max_d) + 1 ≥ ⌊(d+4)/3⌋, whatever w₁ is. If it is exact only on a neighbourhood of a diagonal point (e.g. on [0,1]^d), or the output has affine skip connections, then w₂ ≥ ⌊(d+1)/3⌋. |

**Main lemma (antipodal strata).** If μ(max_D) ≥ m, then μ(max_d) ≥ m + 1 for all d ≥ D + 3.

Proof idea. Suppose max_d = h + Σ_{k≤m} c_k |g_k|; by homogenization the biases are zero. Let L_T be the set where the top tie is exactly T, with |T| = D.
1. **Germs.** Near a point of L_T, max_d looks like max_T. So if some g_k were nonzero there, max_D would need only m − 1 terms. Hence every g_k vanishes on L_T.
2. **Parity.** The odd part of a homogeneous one-hidden-layer function is linear. On the antipodal set B_T = −L_T, each g_k therefore equals twice its odd part, which is linear. So max_d is a one-hidden-layer function on B_T.
3. **Contradiction.** On B_T, max_d is the maximum of the d − D ≥ 3 free coordinates. Near a triple tie this is not a one-hidden-layer function, again by parity: max + min of three coordinates is not additive (it equals 1 at e_a, at e_b and at e_a + e_b).

**Theorem A for d = 5 (paper, Proposition 3.1).** In fact max₅ is not pointwise selected from two homogeneous one-hidden-layer functions A, B. Parity gives A(z) − A(−z) = ⟨w_A, z⟩ and similarly for B. Some index e is "free": w_A, w_B ≠ e_t + e_e for all t. Near a point whose unique minimum is at e and whose top tie is a triple, the points where max agrees with A at both x and −x lie on proper hyperplanes; elsewhere max x − min x ∈ {A(x) + B(−x), B(x) + A(−x)}, two branches differing by a linear function. Density and connectedness then make max − min a one-hidden-layer function near that point, which contradicts Lemma Y′ on the triple tie. For d = 4 no free index need exist, which is exactly the identity max₄ = max(max(x₀,x₁), max(x₂,x₃)).

Each step of the induction costs three coordinates per extra term. The global argument above costs two, and the symmetric-subspace lemma it rests on is sharp. Going further needs more than parity: every finitely supported linear test for one-hidden-layer functions only checks that the odd part is linear (notes §0). We do not expect ⌈d/2⌉ to be sharp.

## Comparison

| Source | Quantity | Setting | Bound |
|---|---|---|---|
| Safran, COLT 2026 (arXiv:2601.01417, Thm 2.1) | max(w₁, w₂) | exact on [0,1]^d | ≥ (1/8 − o(1)) d² |
| Lu 2026 (doi:10.5281/zenodo.22728502, Thm 2.13) | w₁ | exact on [0,1]^d | ≥ C(d,2) − ⌊4d/3⌋ |
| **this repo** | **w₂** | exact on ℝ^d | **≥ ⌈d/2⌉** (notes §0; paper: ⌊(d+4)/3⌋) |
| **this repo** | **w₂** | exact on [0,1]^d | **≥ ⌈d/2⌉ − 1** (paper's Theorem C(b) argument with the new μ bound; not formalized) |
| Zimmermann 2026 (arXiv:2610.26795) | construction | all d | (O(d²), 2^{O(d log d)}) |
| Myrisiotis 2026 (arXiv:2610.04256) | construction | d ≤ 6 | (17, 41) |
| this repo, computer search | construction | d = 4, 5, 6 | (6, 3), (16, 8), w₂ = 41 |

Known values:
- d = 4: 2 ≤ w₂ ≤ 3
- d = 5: 3 ≤ w₂ ≤ 8
- d = 6: 3 ≤ w₂ ≤ 41

Is w₂(max_d) superlinear in d? Is it Ω(d²)? Two hidden layers of width d² suffice for arbitrarily good L²-approximation (Safran–Reichman–Valiant, SODA 2024). So Ω(d²) is the largest bound that an approximation-robust argument could give.

## Layout

| Path | Contents |
|---|---|
| `paper/` | LaTeX write-up (`main.tex`) and compiled `main.pdf` |
| `notes/w2_linear_bound.md` | Markdown version of the main argument, with literature comparison |
| `notes/w2_theorem1.md` | First proof of Theorem A, via gradient jumps (superseded by the shorter proof in the paper, §3) |
| `notes/w2_lower_bound.md` | Exploration log: structural lemmas, a Strassen-style flattening attempt and why it fails |
| `code/` | Exact constructions, exact verification, sanity checks of the theory; see [`code/README.md`](code/README.md) |
| `lean/` | Lean 4 formalization; see [`lean/README.md`](lean/README.md) |

## Reproduce

```bash
cd paper && latexmk -pdf main.tex          # build the write-up
cd ../code
python3 verify.py 5 triv_24                # exact check of the d=5 identity on all 120 chambers
python3 verify.py 6 dih_24                 # exact check of the d=6 identity on all 720 chambers
python3 stratacheck.py                     # germ/strata predictions on the explicit (16,8) network
python3 comb.py                            # the counting step in the first (jump-based) proof of Theorem A
cd ../lean && lake exe cache get && lake build && lake env lean AxiomAudit.lean   # Lean proofs
```

Python requirements are in `requirements.txt`. `torch` is needed only by `code/absfit.py`.
