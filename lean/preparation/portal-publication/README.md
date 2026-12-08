# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    OEIS A396798, eighth compositional iterate modulo 8

## Original statement

    Let $A(x)\in\mathbb Z[[x]]$ be the unique series with $A(0)=0$ satisfying
    $$A(x)=x+A^{\circ4}(x)\,A^{\circ5}(x).$$
    Write $A^{\circ0}(x)=x$ and $A^{\circ(k+1)}(x)=A^{\circ k}(A(x))$ for $k\ge0$. The two iterates on the right are multiplied as ordinary formal power series. Prove the coefficient congruence in Hanna’s eighth conjecture.
    $$[x^n]A^{\circ8}(x)\equiv 0\pmod{8}\qquad(n>1).$$

## Source or original work

    Paul D. Hanna, OEIS A396798 (2026), eighth conjecture in the %C field. The %F preamble defines the iterates and equation (1.a) defines the series.

## Definitions and assumptions

    The series have integer coefficients. The index $n$ is a natural number with $n\ge2$, and $[x^n]$ extracts the ordinary coefficient of degree $n$.
