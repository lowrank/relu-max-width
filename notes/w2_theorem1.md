# max_d needs w2 ≥ 3 for d ≥ 5 (careful version, 2026-12-24)

## Setting
σ(t) = max(t, 0). **R1** is the class of functions R^d → R computed by one hidden ReLU layer of any
width: affine + Σ_j β_j σ(<u_j, x> + b_j). A two-hidden-layer network computes
b + Σ_{k=1}^{w2} c_k σ(g_k) with g_k ∈ R1.

Facts about R1 that we use.
- (R1a) *Germs.* At any point p, the germ of f ∈ R1 equals f(p) + F(x − p), where F is a
  homogeneous R1 function: linear + Σ_j β_j' |<u_j, ·>|, keeping only the hinges whose hyperplane
  passes through p.
- (R1b) *Parity.* A homogeneous R1 function splits as F = ℓ + E, with ℓ linear (its odd part) and
  E = Σ β_j |<u_j, x>| (its even part).
- (R1c) *Jump criterion.* For a hyperplane H with unit normal n, the jump of ∇f across H,
  [∂_n f]_H(x) = ∂_n f(x+) − ∂_n f(x−), is the same at almost every x ∈ H. (Only the hinges
  supported exactly on H contribute.)

Notation for max:
- W(x) = max x − min x, Mid(x) = (max x + min x)/2, H_ab = {x_a = x_b}, n_ab = (e_a − e_b)/√2.
- C_pq is the closed cone of x for which x_p is a maximum and x_q a minimum.
- A generic point of H_ab is a *max-tie* if x_a = x_b > all other coordinates, a *min-tie* if
  x_a = x_b < all others, and a *middle tie* otherwise.

Jumps of W (immediate):
- (J) [∂_n W]_{H_ab} = √2 at generic max-ties and min-ties, and 0 at generic middle ties.
  This needs d ≥ 3.
- In particular W ∉ R1, and the same holds for max_d.

## Theorem 1
Let d ≥ 5. There are no h, g ∈ R1 and c ∈ R with max_d = h + c|g| on R^d.
(For d = 3, 4 such h, g, c exist; for example max_4 = max(m01, m23) with m_ij = max(x_i, x_j).)

### Proof
**Step 0 (reduction to homogeneous functions).**
- If g(0) ≠ 0, then near 0 the function max_d agrees with an R1 function. By homogeneity of max_d and
  (R1a), max_d itself is then homogeneous R1, which (J) forbids.
- So g(0) = 0. Taking germs at 0 with (R1a) gives a global identity max_d = h + c|g| with h, g
  homogeneous R1. Here c ≠ 0 and g ≢ 0, by (J).
- Put A = h + cg and B = h − cg. Then max_d(x) ∈ {A(x), B(x)} for every x.
- Let U_A = {A = max_d} and U_B = {B = max_d}. These are closed sets with U_A ∪ U_B = R^d.
- Write A = ℓ_A + E_A and B = ℓ_B + E_B as in (R1b).

**Step 1 (self-antipodal confinement).**
- Suppose x and −x both lie in U_A. Then A(x) − A(−x) = 2ℓ_A(x) and
  max_d(x) − max_d(−x) = max x + min x. So 2ℓ_A(x) = max x + min x.
- On int C_pq the right-hand side is the linear function x_p + x_q. So U_A ∩ (−U_A) ∩ int C_pq lies in
  a hyperplane, unless 2ℓ_A = x_p + x_q identically.
- That identity holds for at most one unordered pair {i, j}, because the x_p + x_q are distinct.
- The same holds for B with a pair {k, l}. Pairs that do not occur are simply omitted below.
- Let G = R^d \ (C_ij ∪ C_ji ∪ C_kl ∪ C_lk). Then G is open, G = −G, and both U_A ∩ (−U_A) ∩ G
  and U_B ∩ (−U_B) ∩ G are null sets.

**Step 2 (pairing).**
- For almost every x ∈ G ∩ U_A we have −x ∉ U_A, hence −x ∈ U_B.
- Then A(x) = max x and B(−x) = −ℓ_B(x) + E_B(x) = −min x. Adding:
      ψ(x) := E_A(x) + E_B(x) = W(x) + λ(x),   where λ := ℓ_B − ℓ_A (linear).
- Symmetrically, for almost every x ∈ G ∩ U_B we get ψ = W − λ.
- Hence the two closed sets F± = {ψ − W = ±λ} together contain almost every point of G, so they
  contain all of G.
- F+ ∩ F− ⊆ Λ := {λ = 0}. (If λ ≡ 0, then simply ψ = W on G.)
- Therefore on each connected component of the open set G \ Λ, W equals ψ − λ or ψ + λ.
- Both of these lie in R1 and have the same jump [∂_n ψ]_H across every hyperplane H, because λ is
  linear.

**Step 3 (contradiction).**
- Fix {a, b} with H_ab ≠ Λ. By Step 2 and (R1c), [∂_n W]_{H_ab} equals the constant [∂_n ψ]_{H_ab}
  at almost every point of H_ab ∩ (G \ Λ). Note that Λ ∩ H_ab is null in H_ab.
- By (J), we get a contradiction as soon as H_ab ∩ G contains relatively open sets of both a
  max-tie (or min-tie) type and a middle-tie type.

Step 4 shows this holds for every {a, b} when d ≥ 5. Since Λ is a single hyperplane, some
H_ab ≠ Λ exists.

**Step 4 (counting, d ≥ 5).** A point of H_ab lies outside the four excluded cones exactly when its
(argmax, argmin) pair avoids {i, j} and {k, l}. Call {i, j} and {k, l} the excluded pairs.
- *Middle tie.* Choose argmax p and argmin q among the d − 2 ≥ 3 indices outside {a, b}. These give
  at least 3 unordered pairs {p, q}, and at most 2 are excluded.
- *Max tie.* x_a = x_b is the maximum, with argmin q ∉ {a, b}. The point is outside the excluded
  cones iff neither {a, q} nor {b, q} is excluded.
  - An excluded pair rules out at most one value of q: if it meets {a, b} in a single index, it
    rules out its other element; otherwise it rules out nothing.
  - So at most 2 of the at least 3 values of q are ruled out.

In both cases the admissible points form relatively open subsets of H_ab. ∎

For d = 4 the counting fails exactly when the excluded pairs are {0,1} and {2,3}, the shape of
max_4 = max(m01, m23). This is consistent with the theorem being false at d = 4.

## Corollary
For d ≥ 5, every two-hidden-layer ReLU network computing max_d exactly has w2 ≥ 3, for any w1.

### Proof
- *w2 = 1:* b + cσ(g) is bounded on one side (≥ b or ≤ b), but max_d is unbounded in both
  directions.
- *w2 = 2:* max_d = b + c1 σ(g1) + c2 σ(g2). Take the germ at 0.
  - If some g_k(0) ≠ 0, that term is R1 near 0. Using σ(t) = (t + |t|)/2, the germ then has the form
    R1 + c|G|, which Theorem 1 (applied to germs, Step 0) excludes.
  - Otherwise max_d = c1 σ(G1) + c2 σ(G2) with G_k homogeneous.
  - If c1 and c2 had the same sign, max_d would have constant sign. So rescale to
    max_d = σ(G1) − σ(G2).
  - On Q = {min x < 0 < max x}, which is open with Q = −Q, we have max_d > 0, so G1 > 0 and
    max_d = min(A, B) with A = G1 and B = G1 − G2.
  - Steps 1–4 apply verbatim with R^d replaced by Q:
    - Steps 1 and 2 only use x ∈ Q ⇒ −x ∈ Q.
    - Step 4 needs tie points with max > 0 > min, which exist.

  ∎

## Toward w2 ≥ 4 (superseded: see w2_linear_bound.md, which gives w2 ≥ ⌊(d+4)/3⌋, in particular w2 ≥ 4 for d ≥ 8)
Take the germ at 0 of a network with w2 = 3. The terms with g_k(0) ≠ 0 become R1, so there are
three cases:
- (c) one homogeneous term: excluded by Theorem 1;
- (b) R1 + c1|G1| + c2|G2| (the "C_2 case");
- (a) c1σ(G1) + c2σ(G2) + c3σ(G3), with no R1 part.

Lemmas for case (b), with h, g_k homogeneous, g_k = ℓ_k + E_k, and L_S = {top tie exactly S}:
- (L1) W = 2E_h + 2Σ_k c_k max(|E_k|, |ℓ_k|) and Mid = ℓ_h + Σ_k c_k sgn(E_k ℓ_k) min(|E_k|, |ℓ_k|).
  These are exact, from |a+b| ± |a−b|.
- (L2) The regions R_{ij} = {|E_1| ≷ |ℓ_1|, |E_2| ≷ |ℓ_2|} are symmetric under x ↦ −x, and W is R1 on
  each of them.
  - On R_11 the function Mid is linear on each component, so R_11 lies in at most 4 cone classes
    C_pq ∪ C_qp.
  - At a generic point of H_ab inside a single region, the jump of W is
    α, α ± 2c_1 a_1^{ab}, or α ± 2c_2 a_2^{ab}, depending on the region.
- (L3) If |S| ≥ 5, then g_1 and g_2 both vanish on all of L_S.
  - Proof: at a generic p ∈ L_S where some g_k(p) ≠ 0, the germ of max_d is max_{|S|}, and it would lie
    in R1 + c|γ|, contradicting Theorem 1. Vanishing then extends to all of L_S by closedness.
- (L4) Every triple-tie stratum L_abc lies in the union of the switching surfaces {|E_k| = |ℓ_k|}.
  - Otherwise W would be a single R1 function near a point of L_abc, contradicting (J) on H_ab.

Still open: turning (L2)–(L4) into a contradiction for some d. Case (a) needs the analogue of the
set Q used in the w2 = 2 proof.
