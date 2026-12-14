# The d-degree Erdős–Ko–Rado conjecture fails at n = 2k + 1, d = k - 2

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/huang-zhang-2407-14091-c41>
- **Source problem:** arXiv:2407.14091
- **Zenodo DOI:** <https://doi.org/10.5281/zenodo.24962960>
- **Canonical files:** [`NOTE.pdf`](NOTE.pdf) · [`NOTE.tex`](NOTE.tex) · [`CITATION.cff`](CITATION.cff)

---
## Abstract

Huang and Zhang (*J.\ Combin.\ Theory Ser.\ A* **221** (2026), 106163; arXiv:2407.14091) conjectured (Conjecture~4.1) that for all $k>d\ge 0$ and $n\ge 2k+1$, every intersecting family $\cF\subset\ch{[n]}{k}$ has minimum $d$-degree $\delta_d(\cF)\le\ch{n-d-1}{k-d-1}$. We disprove this for $(n,k,d)=(4003,2001,1999)$, i.e.\ for $n=2k+1$ and $d=k-2$. Namely, there is an intersecting family $\cF\subset\ch{[4003]}{2001}$ with $\delta_{1999}(\cF)\ge 2004>2003=\ch{2003}{1}$. The family is not explicit, as it is constructed using two auxiliary set systems which are shown to exist via two applications of the Lov\'asz Local Lemma. In addition to the self-contained proof below, the main theorem is machine-checked in Lean~4 using only standard axioms.

## Statement and overview

Following the notation of Huang and Zhang~\cite{HZ}, for $\cF\subset\ch{[n]}{k}$ and $S\subset[n]$ we define the *$S$-degree* $d_S(\cF)=|\{T\in\cF: S\subset T\}|$ and the minimum $d$-degree $\delta_d(\cF)=\min_{|S|=d} d_S(\cF)$. A family $\cF$ is *intersecting* if $A\cap B\neq\emptyset$ for all $A,B\in\cF$. The conjecture states that for every intersecting $\cF\subset\ch{[n]}{k}$ with $k>d\ge0$ and $n\ge 2k+1$, we have $\delta_d(\cF)\le\ch{n-d-1}{k-d-1}$, which is achieved by every $1$-star.

**Theorem.** 
Let $(n,k,d)=(4003,2001,1999)$, so that $d<k$ and $n=2k+1$. There is an intersecting family $\cF\subset\ch{[n]}{k}$ with $d_S(\cF)\ge 2004$ for every $S\in\ch{[n]}{d}$. Since $\ch{n-d-1}{k-d-1}=\ch{2003}{1}=2003$, Conjecture~4.1 of~\cite{HZ} is false.

\noindent**Proof overview.** Write $k=m+1$, $d=m-1$, $n=2m+3$, so that $d=k-2$, $n=2k+1$ and the conjectured bound is $\ch{m+3}{1}=m+3$. Split $[n]=Y\sqcup X$ with $|Y|=3$, $|X|=2m$. For $\cD\subset\ch{X}{m}$ and $\cG\subset\ch{X}{m-1}$, let $\cF(\cD,\cG)$ consist of three layers according to $|A\cap Y|\in\{1,2,3\}$:
\[
\{y\}\cup D\ \ (y\in Y,\ D\in\cD),\qquad \{y,y'\}\cup G\ \ (\{y,y'\}\in\ch{Y}{2},\ G\in\cG),\qquad Y\cup R\ \ (R\in\ch{X}{m-2}).
\]
Two members meet inside $Y$ unless one is in layer~$1$ and the other is in layer~$1$ or~$2$ with disjoint trace on $Y$; for these pairs we need the conditions (C1) and (C2) below. For the degrees, a $d$-set $S$ with two points in $Y$ lies, via the full third layer alone, in exactly $m+3$ members, which ties with the star. One member of the sparse layer $\cG$ breaks the tie. The other $d$-sets have much larger degree provided $\cD$ is ``a third of every up-neighbourhood'' (condition (D0)). Such $\cD,\cG$ exist for $m=2000$ by the Local Lemma: $\cG$ is a sparse random family, and $\cD$ is a random choice of one set from each complementary pair of $m$-subsets of $X$, avoiding those $m$-sets that miss a member of $\cG$.

## The composite family

Fix $m\ge 4$, put $k=m+1$, $n=2m+3$, $d=m-1$, and $[n]=Y\sqcup X$ with $|Y|=3$, $|X|=2m$. For $\cD\subset\ch{X}{m}$ and $\cG\subset\ch{X}{m-1}$ define $\cF=\cF(\cD,\cG)=\cF_1\cup\cF_2\cup\cF_3$ with
\begin{align*}
\cF_1&=\{\{y\}\cup D: y\in Y,\ D\in\cD\},\\
\cF_2&=\{\{y,y'\}\cup G:\{y,y'\}\in\ch{Y}{2},\ G\in\cG\},\\
\cF_3&=\{Y\cup R:R\in\ch{X}{m-2}\}.
\end{align*}
Every member has $1+m=2+(m-1)=3+(m-2)=k$ elements, so $\cF\subset\ch{[n]}{k}$, and $\cF_i$ consists of the members $A$ with $|A\cap Y|=i$. Consider the conditions

- [(C1)] $G\cap D\ne\emptyset$ for all $G\in\cG$, $D\in\cD$;

- [(C2)] $\cD$ contains no complementary pair: $D\in\cD\Rightarrow X\setminus D\notin\cD$;

- [(D0)] $d_E(\cD)\ge t_0:=\lceil (m+4)/3\rceil$ for every $E\in\ch{X}{m-1}$;

- [(D2)] every $E\in\ch{X}{m-3}$ is contained in some $G\in\cG$.

**Lemma.** 
If (C1) and (C2) hold, then $\cF(\cD,\cG)$ is intersecting.

**Proof.** 
Let $A,A'\in\cF$. If one of them lies in $\cF_3$, it contains $Y$ and the other meets $Y$. If both lie in $\cF_2$, their traces on $Y$ are two $2$-subsets of a $3$-set, which meet. If $A=\{y,y'\}\cup G\in\cF_2$ and $A'=\{y''\}\cup D\in\cF_1$, then either $y''\in\{y,y'\}$ or $G\cap D\neq\emptyset$ by (C1). If $A=\{y\}\cup D$ and $A'=\{y'\}\cup D'$ both lie in $\cF_1$, then either $y=y'$, or $D\cap D'\ne\emptyset$: two $m$-subsets of the $2m$-set $X$ are disjoint only if they are complementary, which (C2) excludes for $D\neq D'$ (and $D\cap D=D\neq\emptyset$).

**Lemma.** 
Let $S\in\ch{[n]}{d}$, $j=|S\cap Y|$ and $E=S\cap X$, so that $|E|=m-1-j$. Then $d_S(\cF(\cD,\cG))$ equals
\[
\begin{array}{c|c|c|c|c}
j & 0 & 1 & 2 & 3\\\hline
d_S(\cF) & 3\,d_E(\cD)+3\cdot\mathbf 1[E\in\cG] & d_E(\cD)+2\,d_E(\cG)+1 & d_E(\cG)+(m+3) & \ch{m+4}{2}
\end{array}
\]

**Proof.** 
We count the members $A\supset S$ layer by layer. In $\cF_1$, $A=\{y\}\cup D\supset S$ forces $S\cap Y\subset\{y\}$ and $D\supset E$; this gives $3\,d_E(\cD)$ sets for $j=0$, $d_E(\cD)$ sets for $j=1$, and none for $j\ge2$. In $\cF_2$, $A=\{y,y'\}\cup G\supset S$ forces $S\cap Y\subset\{y,y'\}$ and $G\supset E$; the number of admissible pairs $\{y,y'\}$ is $3,2,1,0$ for $j=0,1,2,3$, and for $j=0$ we have $|E|=m-1=|G|$, so $d_E(\cG)=\mathbf 1[E\in\cG]$. In $\cF_3$, $A=Y\cup R\supset S$ means $R\supset E$ with $R\in\ch{X}{m-2}$; there are $\ch{2m-|E|}{m-2-|E|}$ such $R$, which is $0,\,1,\,m+3,\,\ch{m+4}{2}$ for $|E|=m-1,\,m-2,\,m-3,\,m-4$.

**Proposition.** 
Let $m\ge4$ and suppose (C1), (C2), (D0), (D2) hold. Then $\cF=\cF(\cD,\cG)\subset\ch{[2m+3]}{m+1}$ is intersecting and $\delta_{m-1}(\cF)\ge m+4>m+3=\ch{n-d-1}{k-d-1}$.

**Proof.** 
$\cF$ is intersecting by Lemma~(lem:intersecting), and $\ch{n-d-1}{k-d-1}=\ch{m+3}{1}=m+3$. Let $S$ be a $d$-set, with $j,E$ as in Lemma~(lem:degrees).

- $j=0$: $d_S\ge 3\,d_E(\cD)\ge 3t_0\ge m+4$ by (D0).

- $j=1$: $|E|=m-2$. Each $D\in\cD$ with $D\supset E$ contains exactly two $(m-1)$-sets $E'$ with $E\subset E'\subset D$, and $E$ lies in exactly $m+2$ sets $E'\in\ch{X}{m-1}$. Double counting the pairs $(E',D)$ with $E\subset E'\subset D\in\cD$ and using (D0) gives $2\,d_E(\cD)=\sum_{E'\supset E}d_{E'}(\cD)\ge(m+2)\,t_0\ge (m+2)(m+4)/3$. Since $(m+2)(m+4)\ge 6(m+3)$ for $m\ge4$, we get $d_E(\cD)\ge m+3$, hence $d_S\ge d_E(\cD)+1\ge m+4$.

- $j=2$: $d_S=d_E(\cG)+(m+3)\ge m+4$ by (D2), since $|E|=m-3$.

- $j=3$: $d_S=\ch{m+4}{2}\ge m+4$.\qedhere

It remains to show that, for $m=2000$, there are $\cD,\cG$ satisfying (C1), (C2), (D0), (D2). Then Proposition~(prop:family) gives Theorem~(thm:main): $(n,k,d)=(4003,2001,1999)$ and $\delta_d(\cF)\ge 2004>2003$.

## Existence of $\cD$ and $\cG$ for $m=2000$

We use the symmetric Lov\'asz Local Lemma~\cite{EL,AS}: *let $A_1,\dots,A_N$ be events with $\Pr[A_i]\le p$, each mutually independent of all other events except at most $D$ of them. If $e\,p\,(D+1)\le1$, then $\Pr[\bigcap_i\overline{A_i*]>0$.} All our events are determined by finitely many independent random variables, and an event determined by a set $V_i$ of variables is mutually independent of all events whose variable sets are disjoint from $V_i$.

Throughout, $m=2000$, $L=150$, $t_0=668$, $|X|=4000$.

**Lemma.** 
There is $\cG\subset\ch{X}{m-1}$ such that \textup{(a)} every $E_0\in\ch{X}{m-3}$ lies in a member of $\cG$ (this is (D2)), and \textup{(b)} every $P\in\ch{X}{m+1}$ contains at most $L$ members of $\cG$.

**Proof.** 
Include each $G\in\ch{X}{m-1}$ in $\cG$ independently with probability $p=1/60000$. For $E_0\in\ch{X}{m-3}$ let $A_{E_0}$ be the event that no member of $\cG$ contains $E_0$; for $P\in\ch{X}{m+1}$ let $B_P$ be the event that more than $L$ members of $\cG$ lie inside $P$. We need to avoid all of these events.

*Probabilities.* The event $A_{E_0}$ depends on the $N_A=\ch{m+3}{2}=2\,005\,003$ indicators of the sets $G\supset E_0$, so $\Pr[A_{E_0}]=(1-p)^{N_A}\le e^{-N_Ap}<e^{-33.4}<2^{-48}$. The event $B_P$ depends on the $N_B=\ch{m+1}{2}=2\,001\,000$ indicators of the sets $G\subset P$, so by a union bound over $(L+1)$-subsets of them and $\ch{N}{r}\le(eN/r)^r$,
\[
\Pr[B_P]\le\ch{N_B}{L+1}p^{L+1}\le\Bigl(\frac{e\,N_Bp}{L+1}\Bigr)^{L+1}=\Bigl(\frac{e\cdot 33.35}{151}\Bigr)^{151}<0.61^{151}<2^{-100}.
\]

*Dependencies.* A fixed indicator $\xi_G$ enters $\ch{m-1}{2}$ events of type $A$ (one for each $(m-3)$-subset of $G$) and $\ch{m+1}{2}$ events of type $B$ (one for each $(m+1)$-superset of $G$ in $X$). Every event has at most $N_A$ variables, so the number of events sharing a variable with a given event, itself included, is at most
\[
D_1=N_A\Bigl(\ch{m-1}{2}+\ch{m+1}{2}\Bigr)=2\,005\,003\cdot 3\,998\,001<2^{43}.
\]
Hence each event is independent of all but at most $D_1-1$ others, and $e\cdot2^{-48}\cdot2^{43}=e/32<1$. The Local Lemma gives an outcome in which no event occurs.

Call $D\in\ch{X}{m}$ *forbidden* (with respect to $\cG$) if $D\cap G=\emptyset$ for some $G\in\cG$. For $E\in\ch{X}{m-1}$ put $P_E=X\setminus E$, of size $m+1$; the supersets of $E$ in $\ch{X}{m}$ are the $m+1$ sets $E\cup\{x\}$, $x\in P_E$.

\begin{observation}
If $\cG$ satisfies Lemma~(lem:G)(b), then every $E\in\ch{X}{m-1}$ has at most $2L$ forbidden supersets.
\end{observation}

**Proof.** 
$E\cup\{x\}$ is disjoint from $G$ iff $G\subset X\setminus(E\cup\{x\})=P_E\setminus\{x\}$. So only the members $G\in\cG$ with $G\subset P_E$ forbid supersets of $E$, and since $|P_E\setminus G|=2$, each such $G$ forbids exactly two of them. By Lemma~(lem:G)(b) there are at most $L$ such $G$.

**Lemma.** 
For $\cG$ as in Lemma~(lem:G) there is $\cD\subset\ch{X}{m}$ with no forbidden member, no complementary pair, and $d_E(\cD)\ge t_0=668$ for all $E\in\ch{X}{m-1}$.

**Proof.** 
Partition $\ch{X}{m}$ into complementary pairs $\{D,X\setminus D\}$. Put into $\cD$: from a pair with both sets forbidden, neither; with exactly one forbidden, the other one; with none forbidden, exactly one chosen by an independent fair coin. Then $\cD$ has no forbidden member and no complementary pair.

Fix $E\in\ch{X}{m-1}$. Its $m+1$ supersets contain $E\neq\emptyset$, so no two are complementary and they lie in $m+1$ distinct pairs. By Observation~(obs:forb), at least $M=m+1-2L=1701$ of them are not forbidden; each of these lies in $\cD$ with probability $1$ (if its complement is forbidden) or by its own independent fair coin. Hence $d_E(\cD)$ is at least a $\mathrm{Bin}(M,\tfrac12)$ variable, and by Hoeffding's inequality, with $t_0-1=667=M/2-183.5$, the event $C_E=\{d_E(\cD)\le 667\}$ satisfies
\[
\Pr[C_E]\le\exp\Bigl(-\frac{2\cdot183.5^2}{1701}\Bigr)<e^{-39.58}<2^{-57}.
\]
The event $C_E$ is determined by the coins of at most $m+1$ pairs, and a fixed pair $\{D,X\setminus D\}$ influences $C_{E'}$ only if $E'\subset D$ or $E'\subset X\setminus D$, that is for at most $2m$ sets $E'$. So $C_E$ is independent of all but at most $D_2=2m(m+1)=8\,004\,000<2^{23}$ other events $C_{E'}$, and $e\cdot2^{-57}\cdot2^{23}<1$. The Local Lemma gives an outcome in which no $C_E$ occurs.

**Proof (Proof of Theorem~(thm:main)).** 
Take $\cG$ from Lemma~(lem:G) and $\cD$ from Lemma~(lem:D). Then (D2) holds by Lemma~(lem:G)(a); (C1) holds because no member of $\cD$ is forbidden; (C2) and (D0) hold by Lemma~(lem:D). Proposition~(prop:family) with $m=2000$ gives an intersecting $\cF\subset\ch{[4003]}{2001}$ with $\delta_{1999}(\cF)\ge 2004>2003=\ch{4003-1999-1}{2001-1999-1}$.

## Verification and Acknowledgments

The large language models Google Gemini 4 (Carbon, Neon) and Anthropic Claude (Fable 5.2, Opus 5.5), computational search scripts, and the Lean 4 proof assistant were used in developing, formally verifying, and preparing this note. The main theorem (Theorem~(thm:main): the failure of Conjecture~4.1 of~\cite{HZ}, in the form stated there for all $k>d\ge0$ and $n\ge2k+1$, at $(n,k,d)=(4003,2001,1999)$) is machine-checked in Lean~4 using only standard axioms; the formalization and verification scripts are publicly archived at <https://github.com/linh-math-proofs/huang-zhang-2407-14091-c41>.

## References

- **[AS]** N.~Alon and J.~H.~Spencer, *The Probabilistic Method*, 4th ed., Wiley, 2016 (Corollary~5.1.2).

- **[EL]** P.~Erd\H{o}s and L.~Lov\'asz, Problems and results on $3$-chromatic hypergraphs and some related questions, in *Infinite and Finite Sets*, Colloq.\ Math.\ Soc.\ J\'anos Bolyai **10**, North-Holland, 1975, 609--627.

- **[HZ]** H.~Huang and Y.~Zhang, On a $d$-degree Erd\H{o}s--Ko--Rado theorem, *J.\ Combin.\ Theory Ser.\ A* **221** (2026), 106163; arXiv:2407.14091.
