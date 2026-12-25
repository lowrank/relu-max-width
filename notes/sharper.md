# Toward a sharper bound — working notes (2026-12-24)

Status: §0 is **proved** and formalized. The rest is exploratory; nothing there is a theorem
unless marked **proved**.

Current bound: **μ(max_d) ≥ ⌈d/2⌉ − 1 and w₂ ≥ ⌈d/2⌉** (§0, formalized in
`lean/ReluMax/Antipodal.lean`). The paper now states this bound as Theorems 1.1–1.3. It supersedes
the earlier ⌊(d+1)/3⌋ and ⌊(d+4)/3⌋, which came from the antipodal-strata lemma
μ_{D+3} ≥ μ_D + 1 (write μ_D = μ(max_D); paper §7).

Paper numbering used below (after the rewrite): Lemma 2.2 homogenization, Lemma 2.3 germs,
Theorem 1.3 symmetric subspaces, Remark 5.1 w₂ ≥ μ + 1, Proposition 6.1 annihilators,
Proposition 6.3 extremal shape, Lemma 7.1 triple ties (old Lemma Y), Proposition 7.2 two-branch
selection (old Proposition 3.1), Lemma 7.3 antipodal strata (old Main Lemma 4.1).

## 0. Global antipodal bound (**proved**, formalized)

**Theorem.** μ(max_d) ≥ ⌈d/2⌉ − 1 for all d ≥ 1. Every two-hidden-layer network that computes
max_d exactly on ℝ^d has w₂ ≥ ⌈d/2⌉, whatever w₁ is.

The strata argument compares L_T with B_T = −L_T one stratum at a time. Here x is compared with
−x everywhere at once.

*Proof.*
1. Homogenize: max_d = h + Σ_{k≤m} c_k |g_k| with h, g_k ∈ R1h (paper, Lemma 2.2). By parity,
   g_k(x) − g_k(−x) = 2ℓ_k(x) and h(x) − h(−x) = 2ℓ_h(x) with ℓ_k, ℓ_h linear.
2. Let V = ∩_k ker ℓ_k, so dim V ≥ d − m. For x ∈ V we have g_k(−x) = g_k(x), hence
   |g_k(−x)| = |g_k(x)| and max(x) − max(−x) = h(x) − h(−x). That is, max(x) + min(x) = 2ℓ_h(x)
   on V.
3. Key lemma (below): if max + min is linear on a subspace V, then dim V ≤ ⌊d/2⌋ + 1. Hence
   d − m ≤ ⌊d/2⌋ + 1, i.e. m ≥ ⌈d/2⌉ − 1.
4. Networks: w₂ ≥ μ + 1 (paper, Remark 5.1). Directly: after homogenization
   max_d = Σ_k c_k σ(G_k) has no separate h, so max + min = 0 on V, dim V ≤ ⌊d/2⌋ and w₂ ≥ ⌈d/2⌉.

**Key lemma.** Let V ≤ ℝ^d be a subspace.
- If max(x) + min(x) = 0 for all x ∈ V, then 2 dim V ≤ d.
- If max(x) + min(x) = λ(x) on V for a linear λ, then dim V ≤ ⌊d/2⌋ + 1. (Apply the first
  statement to V ∩ ker λ.)

*Geometric proof.* On V, max is the support function of P = conv{e_i|_V} ⊂ V*, and
max + min = h_P − h_{−P}. This vanishes iff P = −P. The vertices of a centrally symmetric polytope
come in pairs ±v and span V*, so there are at least 2 dim V of them. They are among the d points
e_i|_V.

*Elementary proof (the Lean proof, `two_mul_finrank_le`).*
- Let V ≠ 0. Each x ∈ V satisfies x_a + x_b = 0 for its argmax a and argmin b.
- A real vector space is not a finite union of proper subspaces. So for one pair (a, b),
  possibly a = b, we have x_a + x_b = 0 identically on V.
- Cut V by x_a = 0. The dimension drops by at most 1, and then x_b = 0 as well.
- Delete the coordinates a and b. The symmetry survives on the remaining coordinates: if a
  partner j was deleted, then x_j = 0, and i is its own partner.
- Induction on the number of coordinates gives 2 dim V ≤ d.

**The key lemma is sharp.** V = {x : x_{2i} + x_{2i+1} = 0 ∀ i}, with also x_{d−1} = 0 for odd d,
has dimension ⌊d/2⌋ and max + min = 0 on it. Adding ℝ·1 gives dimension ⌊d/2⌋ + 1 in the linear
case. So steps 1–3 alone can never give more than ⌈d/2⌉ − 1.

| d | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|
| new μ ≥ ⌈d/2⌉−1 | 1 | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 |
| old μ ≥ ⌊(d+1)/3⌋ | 1 | 1 | 2 | 2 | 2 | 3 | 3 | 3 | 4 | 4 |
| new w₂ ≥ ⌈d/2⌉ | 2 | 2 | 3 | 3 | 4 | 4 | 5 | 5 | 6 | 6 |
| old w₂ ≥ ⌊(d+4)/3⌋ | 2 | 2 | 3 | 3 | 3 | 4 | 4 | 4 | 5 | 5 |

Special cases with three-line proofs:
- Lemma Y / paper Lemma 7.1 (d = 3, m = 0): max₃ + min₃ is not linear on ℝ³.
- μ(max₅) ≥ 2, old Theorem A (d = 5, m = 1): dim ker ℓ ≥ 4 > 3 = ⌊5/2⌋ + 1.

Proposition 7.2 (old 3.1), the free-index argument and the strata induction are no longer
needed for the bounds.

**Sanity check** (exact data in `code/`):
- The (16,8) network for max₅ has second-layer odd parts of rank 5 ≥ 3.
- The 6-term MILP representation for d = 5 has odd parts of rank 4 ≥ 2.
- The 39-term MILP representation for d = 6 has rank 5 ≥ 2.

**Extremal shape.** Suppose μ(max_d) = ⌈d/2⌉ − 1 with d even. Then dim V = d/2 + 1, which forces P
to be a cross-polytope:
- V = {x : x_a + x_{a'} takes the same value for all pairs {a, a'} of a perfect matching}.
- The odd parts ℓ_k span V^⊥ = span{s_i − s_j}, where s_i = e_a + e_{a'}.
- On V, max = (common pair sum)/2 + ‖y‖_∞, where y_i = (x_a − x_{a'})/2.

The identity max₄ = ½(m₀₁+m₂₃) + ½|m₀₁−m₂₃| has exactly this shape, with ℓ ∝ e₀+e₁−e₂−e₃.
Whether the bound is attained is open from d = 5 on (2 ≤ μ(max₅) ≤ 6, the upper bound from the
6-term identity in `code/`). First even case: **is μ(max₆) = 2?** It would need ℓ₁, ℓ₂ spanning span{s₀−s₁, s₁−s₂} for some
perfect matching.

**Parity is the only linear obstruction** (proved). Let ν = Σ_i w_i δ_{x_i} be a finitely
supported signed measure that annihilates R1h.
- Test σ(u·x) and σ(−u·x). This gives Σ w_i x_i = 0 and Σ w_i |u·x_i| = 0 for all u.
- For distinct lines L through 0 with directions v_L, the functions u ↦ |u·v_L| are linearly
  independent: each has its own kink hyperplane v_L^⊥. So Σ_{x_i = t_i v_L ∈ L} w_i |t_i| = 0 for
  every line L.
- Hence on positively homogeneous f, ν(f) = Σ_L α_L (f(v_L) − f(−v_L)) with Σ α_L v_L = 0.

So every finitely supported linear test for membership in R1h only checks that the odd part is
linear. §0 uses exactly this, plus a rank count. Going beyond ⌈d/2⌉ needs nonlinear information:
- germs at points q ≠ 0;
- the even parts E_k;
- the zero sets of the g_k.

**Germs (local parity).** At q, the germ of g_k has odd part λ_k^q, the symmetrized gradient
a_k + Σ_j β_kj θ(u_j·q) u_j with θ = 1, ½, 0 on t > 0, t = 0, t < 0. Applying §0 to the germ at a
point with top tie T gives at least ⌈|T|/2⌉ − 1 terms vanishing at q. This is weaker than §0,
since |T| < d. The only parity link between base points is λ_k^q + λ_k^{−q} = 2ℓ_k. A superlinear
bound has to show that the local odd parts needed at many base points cannot come from few g_k.

## 1. Even/odd identities (**proved**, elementary)

Let max_d = h + Σ_k c_k |g_k| with h, g_k ∈ R1h, and split g_k = ℓ_k + E_k (odd part linear, even part).
From |a+b| + |a−b| = 2 max(|a|,|b|) and |a+b| − |a−b| = 2 sgn(ab) min(|a|,|b|):

- W := max − min = 2E_h + 2 Σ_k c_k max(|ℓ_k|, |E_k|),
- max + min = 2ℓ_h + 2 Σ_k c_k sgn(ℓ_k E_k) min(|ℓ_k|, |E_k|).

Say k is in *E-mode* at x if |E_k(x)| > |ℓ_k(x)| (g_k(x), g_k(−x) have the same strict sign) and in
*ℓ-mode* if |ℓ_k(x)| > |E_k(x)|. For m = 1 the proof of Proposition 7.2 reads: with a free index,
E-mode is nowhere dense near q, so W = 2E_h + 2c|ℓ| ∈ R1 near q, contradicting the triple tie at q.

## 2. Route A: a "D+2" step (rate 1/2) — superseded by §0

§0 gives rate 1/2 directly, including μ(max₇) ≥ 3. The reduction below is kept for its
structural information only.

Proposition 7.2 is a D+2 step (D = 3, m = 1). A general step μ_{D+2} ≥ μ_D + 1 would give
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

## 4. Why the strata argument was stuck at 1/3 (historical)

Lemma 7.3 step (iii) needs three free coordinates (Lemma 7.1). Improving it requires vanishing of
g_k on L_T that is *uniform* on L_T. Uniformity is automatic only when all m terms are needed
(μ_D ≥ m). With μ_D = m − 1, the set of vanishing terms may change between chambers of L_T, and
the deep points (ties among free coordinates) lie on chamber boundaries.
