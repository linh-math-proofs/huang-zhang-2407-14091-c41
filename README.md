# The $d$-degree Erdős–Ko–Rado conjecture fails at $n=2k+1$, $d=k-2$

**Author:** Linh V. H. Le · [1-Page Proof Overview (PDF)](proof-overview.pdf) · [Full Note (PDF)](NOTE.pdf) ([`NOTE.tex`](NOTE.tex))

Huang and Zhang (J.\ Combin.\ Theory Ser.\ A 221 (2026), 106163; arXiv:2407.14091) conjectured (Conjecture 4.1) that for all $k>d\ge 0$ and $n\ge 2k+1$, every intersecting family $\cF\subset\ch{[n]}{k}$ has minimum $d$-degree $\delta_d(\cF)\le\ch{n-d-1}{k-d-1}$. We disprove this for $(n,k,d)=(4003,2001,1999)$, i.e.\ for $n=2k+1$ and $d=k-2$. Namely, there is an intersecting family $\cF\subset\ch{[4003]}{2001}$ with $\delta_{1999}(\cF)\ge 2004>2003=\ch{2003}{1}$. The family is not explicit, as it is constructed using two auxiliary set systems which are shown to exist via two applications of the Lov'asz Local Lemma. In addition to the self-contained proof below, the main theorem is machine-checked in Lean 4 using only standard axioms.

## Verification

Requires [`elan`](https://github.com/leanprover/elan) (`leanprover/lean4:v4.35.0`):

```bash
lake exe cache get
lake build
```

`Challenge.lean` states the problem; `Solution.lean` proves it with zero `sorry` using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Contact & License

Contact: `vhlinhle@gmail.com` · Licensed under [Apache-2.0](LICENSE).
