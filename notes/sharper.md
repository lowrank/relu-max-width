# Toward a sharper bound — working notes (2026-12-24)

Status: exploratory. Nothing here is a theorem yet unless marked **proved**.

Current bound: μ(max_d) ≥ ⌊(d+1)/3⌋, w₂ ≥ ⌊(d+4)/3⌋ (formalized). The rate 1/3 comes from the
Main Lemma μ_{D+3} ≥ μ_D + 1 (write μ_D = μ(max_D)).

## 1. Even/odd identities (**proved**, elementary)

Let max_d = h + Σ_k c_k |g_k| with h, g_k ∈ R1h, and split g_k = ℓ_k + E_k (odd part linear, even part).
From |a+b| + |a−b| = 2 max(|a|,|b|) and |a+b| − |a−b| = 2 sgn(ab) min(|a|,|b|):

- W := max − min = 2E_h + 2 Σ_k c_k max(|ℓ_k|, |E_k|),
- max + min = 2ℓ_h + 2 Σ_k c_k sgn(ℓ_k E_k) min(|ℓ_k|, |E_k|).

Say k is in *E-mode* at x if |E_k(x)| > |ℓ_k(x)| (g_k(x), g_k(−x) have the same strict sign) and in
*ℓ-mode* if |ℓ_k(x)| > |E_k(x)|. For m = 1 the proof of Proposition 3.1 reads: with a free index,
E-mode is nowhere dense near q, so W = 2E_h + 2c|ℓ| ∈ R1 near q, contradicting the triple tie at q.

## 2. Route A: a "D+2" step (rate 1/2)

Proposition 3.1 is a D+2 step (D = 3, m = 1). A general step μ_{D+2} ≥ μ_D + 1 would give
μ(max_d) ≥ ⌊(d−1)/2⌋ and w₂ ≥ ⌊(d+1)/2⌋. First new case: **μ(max₇) ≥ 3** (now known: ≥ 2).

Reduction for d = 7, m = 2 (max₇ = h + c₁|g₁| + c₂|g₂|):
1. The four branches A_ε = h + ε₁c₁g₁ + ε₂c₂g₂ have odd parts w_ε with
   w₊₊ + w₋₋ = w₊₋ + w₋₊. If all four are pair vectors e_t + e_s, their supports have union ≤ 4;
   otherwise at most three are pair vectors. So at most 6 indices are blocked: **a free index e exists
   for d ≥ 7** (proved).
2. Take q with top tie T (|T| = 5 or 6) and unique minimum e. Since μ₅ ≥ 2, g₁(q) = g₂(q) = 0.
3. If ℓ₁(q), ℓ₂(q) ≠ 0: near q, E-mode of k means s_k g_k > 0 (s_k = −sgn ℓ_k(q)), and the all-E region
   is self-antipodal for a branch, hence empty near q by the free index. So near q
   max = R1 + 2c₁σ(s₁g₁) + 2c₂σ(s₂g₂) with disjoint positivity sets. Taking the germ at q:
   **(SQ)** max₅ = φ + aσ(P) + bσ(Q) with φ, P, Q ∈ R1h(ℝ⁵) and {P > 0} ∩ {Q > 0} = ∅.
4. If ℓ_k(q) = 0 for every admissible q (varying T inside the six non-free indices), then w_k = 0,
   i.e. g_k is even; the same argument gives variants of SQ with three or four pairwise disjoint
   σ-terms.

So μ(max₇) ≥ 3 follows if SQ (and its variants) are impossible. **Open.** Notes:
- Counting branches alone cannot decide SQ: max₅ ∈ {m₀₁, m₂₃, x₄} is a three-branch selection.
- Germs at ±1 let us assume P, Q are invariant under x ↦ x + t·1.
- A free-index argument inside ℝ⁵ needs a free index for three branches, which can fail (6 > 5).

## 3. Route B: w₂ ≥ μ + 2 (would give w₂(max₄) = 3 exactly)

Both diagonal points help: some k₀ has c_{k₀} > 0, G_{k₀}(1) > 0, and some k₁ has c_{k₁} < 0,
G_{k₁}(−1) > 0. If w₂ = μ + 1 for d ∈ {3, 4}, the germ at 1 forces a representation
max_d = φ − c|P| with c > 0 (negative coefficient).

**Such representations exist for d = 3** (checked numerically, measure-symmetry criterion in the plane 1^⊥):
max₃ = F − |G|/12 with F ∈ R1h, where G = 3|x₀−x₁| − 3|x₀−x₂| − 3|x₁−x₂| − 4x₀ − 4x₁ + 8x₂.
So this route cannot work through "no negative coefficients" alone; it would need the finer
structure G_{k₀}(−1) = 0, G_{k₁}(1) = 0.
Check: `python3 code/negc3.py` (the asymmetry vanishes at c = 1/12; the atoms are printed).

## 4. Why the rate is stuck at 1/3

Main Lemma step (iii) needs three free coordinates (Lemma Y). Improving it requires vanishing of
g_k on L_T that is *uniform* on L_T. Uniformity is automatic only when all m terms are needed
(μ_D ≥ m). With μ_D = m − 1, the set of vanishing terms may change between chambers of L_T, and
the deep points (ties among free coordinates) lie on chamber boundaries.
