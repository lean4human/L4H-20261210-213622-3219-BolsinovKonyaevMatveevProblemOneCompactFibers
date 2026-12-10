# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Compact fibers of the companion-matrix geodesic system

## Original statement

    Do the quadratic integrals of the geodesic system in Proposition 3.1 have any compact fibers? Prove that for every integer $N\ge 1$ and every $a\in\mathbb R^N$, every connected component of the joint level $\Phi^{-1}(a)$ is noncompact. In particular, the system has no compact regular Liouville tori.

## Source or original work

    Alexey V. Bolsinov, Andrey Yu. Konyaev, Vladimir S. Matveev. Research problems on relations of Integrable Systems, Liouville Foliations, and Nijenhuis Geometry. arXiv:2611.39065v1, 2026. Section 3, Problem 1, compact-fiber question, page 19. Construction on page 18 and Proposition 3.1 on page 19.

## Definitions and assumptions

    Work on the entire real cotangent bundle $T^*\mathbb R^N=\mathbb R^N_w\times\mathbb R^N_p$ with its canonical symplectic form. Let $M(w)$ be the companion matrix and $G(w)$ the contravariant metric, with $1\le i,j\le N$.
    
    $$
    M_{ij}(w)=\begin{cases}
    -w_i & j=1,\\
    1 & j=i+1,\\
    0 & \text{otherwise},
    \end{cases}
    \qquad
    G_{ij}(w)=\begin{cases}
    0 & i+j\le N,\\
    1 & i+j=N+1,\\
    w_{i+j-N-1} & i+j>N+1.
    \end{cases}
    $$
    
    For the real parameter $\lambda$, define the matrices $A_k(w)$ by the coefficients of the classical adjugate polynomial.
    
    $$
    \operatorname{adj}\!\bigl(\lambda\operatorname{Id}-M(w)\bigr)
    =\sum_{k=0}^{N-1}\lambda^{N-1-k}A_k(w).
    $$
    
    With $p$ written as a column covector, take the quadratic integrals and their momentum map to be
    
    $$
    I_k(w,p)=\frac12\bigl(A_k(w)^{\mathsf T}p\bigr)^{\mathsf T}G(w)p
    \quad(0\le k<N),\qquad
    \Phi=(I_0,\ldots,I_{N-1}).
    $$
    
    Use the topology of the full real phase space on each level. The Hamiltonian is $I_0$, and the system has zero potential. The base coordinates range over all of $\mathbb R^N$, including points where $M$ has repeated or nonreal eigenvalues.
