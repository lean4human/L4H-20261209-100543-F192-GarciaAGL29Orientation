# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Can Garcia’s AGL(1,29) orientations avoid 64-cycles in the H₁₅ replacement?

## Original statement

    Let $V=\operatorname{AGL}(1,29)$ be the group of pairs $(x,y)$ with $x\in(\mathbb Z/29\mathbb Z)^\times$ and $y\in\mathbb Z/29\mathbb Z$, with multiplication $(x,y)(z,w)=(xz,xw+y)$. For each $a\in\{3,8,10,11\}$, set $t=(-1,0)$, $g=(a,1)$ and $r=g^{-1}$. The cubic base graph on $V$ has edges $\{x,xs\}$ for $s\in\{t,g,r\}$.
    
    Does there exist a multiplier $a$ in this set, together with a choice of incident edge type $\sigma(x)\in\{t,g,r\}$ at every base vertex $x$ and a bijection $\tau_x:\{t,g,r\}\to\{u,v,w\}$ at every $x$ satisfying $\tau_x(\sigma(x))=u$, such that the $H_{15}$ replacement described below contains no simple cycle of length $64$?

## Source or original work

    Daniel Garcia, arXiv:2609.04686v1, leaves the order-812 orientation instance open at the end of §5 (p. 7). The four normalized multipliers are specified in the fixed TrureTuring dossier. Definition 3.1 and the description in §3 (p. 4) specify the replacement and gadget.

## Definitions and assumptions

    All graphs are finite, simple and undirected. In $H_7$ the vertices are $u,v,w,a,b,c,d$ and the edges are $va,ab,bw,cv,wd,ac,cu,ud,db$. Build $H_{15}$ from two copies $A,B$ of $H_7$ and a new vertex $z$, adding exactly $v_Av_B$, $w_Az$ and $zw_B$. Its attachment vertices are $u=z$, $v=u_B$ and $w=u_A$.
    
    Replace each base vertex $x$ by a separate copy of $H_{15}$ with all its internal edges. For a base edge $\{x,xs\}$, join port $\tau_x(s)$ in the copy at $x$ to port $\tau_{xs}(s^{-1})$ in the copy at $xs$. The assignments of the other two incident edge types to $v$ and $w$ are independent at each vertex.
