# The sharp SU(2) three-cube inequality

**Proved in Lean 4.36.0.** For every six unit quaternions, $R\le 4N_0N_1N_2$. Both 4 and the resulting coefficient $2/(3\sqrt3)$ are optimal. The proof covers arbitrary twelve-link cubes, the five-variable presentation, and equality at every face action in $[0,3]$.

## P1 and conventions

Lean uses the real unit quaternion group `ThreeCube.G = ↥(unitary ℍ)`. Under the usual SU(2) identification $a+bi+cj+dk\mapsto\left(\begin{smallmatrix}a+bi&c+di\\-c+di&a-bi\end{smallmatrix}\right)$, real part equals half the trace. Write $[x,y]=\operatorname{Re}(x\bar y)$ and $|x|^2=[x,x]$.

Take $h=(a,b,c,d,e,f)=(y_0,\ldots,y_5)$ to be the products on paths 0137, 0237, 0267, 0467, 0457, 0157. Cancellation and cyclicity give the costs in `opus3c/geom.py` exactly (`Cube.faces`, `Cube.equators`). In the five-variable notation of `opus3c/q.py` the tuple is $(bx,x,c,1,d,ad)$ (`Five.faces`, `Five.equators`). All theorem names below have prefix `ThreeCube.`.

With indices modulo six, put $s_i=1-[y_i,y_{i+1}]$, $N_i=\sqrt{s_i+s_{i+3}}$, $S_f=\sum s_i$, $W=a\bar b c\bar d e\bar f$, $S_h=\sum_{i<3}(1-[y_i,y_{i+3}])+1-\operatorname{Re}W$. Set $z=a-b+c-d+e-f$ and let $Q$ sum the three squared pairwise differences of $a+d,b+e,c+f$. Then
$$
2\sum_{i<6}|y_i-y_{i+1}|^2-\sum_{i<3}|y_i-y_{i+3}|^2=|z|^2+Q.
$$
This is `p1_star` for any real inner-product space. **Correction to §2 of OPUS_3CUBE_PROOF.md** — with $R=2-2\operatorname{Re}W-|z|^2$, the result is $4S_f-2S_h=Q-R$ (`Hex.p1`). The displayed decomposition there double-counts $|z|^2$. Its next line uses the correct cancellation.

## Key Lemma

Use $\sigma h=(c,d,e,f,a,b)$, which preserves $R$ and $N_0N_1N_2$. Define
$$
\begin{aligned}
p&=a-b,&t&=c-b,&v&=c-d,\\
\ell&=e-d,&w&=e-f,&m&=a-f,\\
D&=p\bar b t-w\bar e\ell,& E&=b\bar p w+t\bar\ell e,\\
A&=v+m,& B&=v-m,\\
S&=c\bar d e-e+b\bar a f-b,&
\delta(h)&=(|S|^2-|B|^2)/2.
\end{aligned}
$$
In particular $D=a\bar b c-f\bar e d-z$ and $R=2[z,D]+|D|^2$ (`Hex.R_cubic`).

**Norm identity.** The cross terms cancel because $[p\bar b t,w\bar e\ell]=[b\bar p w,t\bar\ell e]$ by conjugation and cyclicity. Multiplicativity and the parallelogram law give
$$
|D|^2+|E|^2=(|p|^2+|\ell|^2)(|t|^2+|w|^2)=4N_0^2N_1^2,
\qquad |A|^2+|B|^2=4N_2^2.
$$
See `cross`, `composition`, `Hex.DE_norm`, `Hex.AB_norm`.

**Cyclic identities.** Put $J=\delta(\sigma h)+\delta(\sigma^2h)$. The exact cancellations are
$$
[D,A]=R+J,\qquad [E,S]=-J.
$$
For a direct expansion, $\delta(h)=\operatorname{Re}W-[c\bar d e,b]-[b\bar a f,e]+[b,e]+[v,m]$. Expanding both rotated terms, $[D,A]-R$, and $-[E,S]$ gives the same expression for each of the three quantities,
$$
2\operatorname{Re}W+[a,e]+[b,d]-2[b,e]+[b,f]+[c,e]
-[a\bar b c,d+f]-[f\bar e d,a+c].
$$
Only bilinearity, unit cancellations, conjugation and cyclicity are needed. See `Hex.delta_expand`, `Hex.D_dot`, `Hex.E_dot` in [Identities.lean](m4-3cube-lean/ThreeCube/Identities.lean).

**Sign split.** Whenever $|T|^2\le |B|^2$, Cauchy–Schwarz on the two quaternion components bounds $[D,A]+[E,T]$ by $4N_0N_1N_2$. If either rotated error is nonpositive, work in that rotation and take $T=S$. The two dot products sum to $R$. Otherwise $J>0$ in the original tuple and $R<[D,A]$, so take $T=0$. This proves [`Hex.key_lemma`](m4-3cube-lean/ThreeCube/Key.lean) with no division by a chord and no sign restriction on $R$.

## P2 and P3

Since $Q\ge0$ and $\sum_{i<3}N_i^2=S_f$, AM–GM gives
$$
S_h\le 2S_f+2N_0N_1N_2\le 2S_f+\frac{2}{3\sqrt3}S_f\sqrt{S_f}.
$$
Equivalently $(S_h-2S_f)_+^2\le4S_f^3/27$. Below $S_f=3$ this implies both $S_h\le8S_f/3$ and $S_h\le2S_f+2$. Above it use $S_h\le8$. See `Cube.p2`, `Cube.p2_polynomial`, `Cube.p2_global` and their `Five` counterparts. Equality forces $Q=0$, Key Lemma equality and equal $N_i$ (`Hex.equality`, `Hex.equality_pairs`).

For $0\le u\le1$ let $r=\sqrt{(1-u)/12}$, $g=(2+u)\sqrt3\,r$, $k=u\sqrt{(2+u)/12}$, $l=\sqrt3\,k$, $t=ur$. In scalar-first coordinates use
$$
a=(g,2k,0,t),\quad b=(g,k,-l,-t),\quad c=(g,-k,-l,t),\quad
(d,e,f)=(\bar a,\bar b,\bar c).
$$
These are unit quaternions with $6klt=gu^3/2$, $\operatorname{Re}(a\bar b c)=g$ and $W=(a\bar b c)^2$. The six costs are $u^2/2$ and the four equator costs are $u^2(3+u)/2$ (`Frame.uniform`). Thus $(S_f,S_h)=(3u^2,6u^2+2u^3)$. See `p3_zero`, `p3_continuous`, `p3_endpoint`, `p3_saturates`, `Five.p3`, `Cube.p3`, `Cube.p3_attains`, `key_optimal`, `Cube.optimal`. The two stars have identity links in `Cube.extremizer`.

## Verification

The standalone [Lake project](m4-3cube-lean/lakefile.toml) pins Lean and Mathlib v4.36.0. Mathlib is at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. No other workspace project is required. From `m4-3cube-lean/` run `lake build` then `lake env lean Audit.lean`. Both exited 0. No warnings, errors, proof holes, native decisions, custom axioms or floating-point certificates occurred.

```text
Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
✔ [5030/5050] Built ThreeCube.Basic (2.3s)
✔ [5032/5050] Built ThreeCube.Identities (1.5s)
✔ [5034/5050] Built ThreeCube.Angles (2.1s)
✔ [5036/5050] Built ThreeCube.Key (1.2s)
✔ [5038/5050] Built ThreeCube.Bounds (1.2s)
✔ [5040/5050] Built ThreeCube.Family (2.2s)
✔ [5042/5050] Built ThreeCube.Cube (2.1s)
✔ [5044/5050] Built ThreeCube.Five (1.4s)
✔ [5046/5050] Built ThreeCube.Sharpness (1.4s)
✔ [5048/5050] Built ThreeCube (910ms)
Build completed successfully (5050 jobs).
```

Selected verbatim `#print axioms` output follows. All 110 named theorems have the same three dependencies. See [Audit.lean](m4-3cube-lean/Audit.lean) and [full output](m4-3cube-lean/axioms.log).

```text
'ThreeCube.p1_star' depends on axioms: [propext, Classical.choice, Quot.sound]
'ThreeCube.Hex.p1' depends on axioms: [propext, Classical.choice, Quot.sound]
'ThreeCube.Hex.key_lemma' depends on axioms: [propext, Classical.choice, Quot.sound]
'ThreeCube.Frame.uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'ThreeCube.p3' depends on axioms: [propext, Classical.choice, Quot.sound]
'ThreeCube.p3_attains' depends on axioms: [propext, Classical.choice, Quot.sound]
'ThreeCube.p3_saturates' depends on axioms: [propext, Classical.choice, Quot.sound]
'ThreeCube.Cube.p2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ThreeCube.Cube.p2_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound]
'ThreeCube.Cube.p2_global' depends on axioms: [propext, Classical.choice, Quot.sound]
'ThreeCube.Cube.p3' depends on axioms: [propext, Classical.choice, Quot.sound]
'ThreeCube.Cube.p3_attains' depends on axioms: [propext, Classical.choice, Quot.sound]
'ThreeCube.Angles.counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## P4 and P5

**P4. Zero charge alone is insufficient.** In the opposite-pair order of `prompt_opus_3cube.md`, take $\theta=(11,-7,-1,-1,-1,-1)\pi/12$. All angles lie strictly inside $(-\pi,\pi)$ and sum to zero. They are realizable by taking successive phase differences on the hexagon in index order $0,2,4,1,3,5$. All four equators have cosine $-\sqrt2/2$, and $S_h-2S_f=\sqrt6+4\sqrt2-8>0$. Lean checks the angle statement in `Angles.example_gap` and `Angles.counterexample`. The strict $|\theta_i|<\pi/3$ result survives (`Angles.below_threshold`). At the closed threshold, charge zero still satisfies `Angles.small_zero` since the three half-difference cosines are nonnegative. Nonzero charge forces all six angles equal to $\pi/3$ or all to $-\pi/3$, giving excess 2 (`Angles.threshold_point` checks the positive case).

**P5. The following extensions are paper arguments only.** Use normalized real Hilbert–Schmidt inner product. The three cyclic identities and the cross-term cancellation still hold by trace cyclicity and adjoints. Write $c_*=2/(3\sqrt3)$. If each unitary difference $p$ satisfies $\|p\|_{op}\le K\|p\|_{HS}$, the four squared norms left after cross cancellation give $\|D\|^2+\|E\|^2\le4K^2N_0^2N_1^2$. The proof gives coefficient $Kc_*$.

* For U($n$), $K=\sqrt n$ is sufficient and the resulting coefficient is sharp. Embed $y_j=\exp(ij\pi/3)$ in one diagonal entry with identities elsewhere. Its actions are $3/n,8/n$.
* For SU($n$), $n\ge2$, embedding the SU(2) endpoint gives $C_n\ge\sqrt{n/2}\,c_*$. Also $C_n\le\sqrt{n-1}\,c_*$. Indeed the singular values of a difference are $|1-\lambda_i|$ for relative eigenvalues with product one. Each is at most the sum of the others by telescoping. Squaring and using Cauchy–Schwarz gives the stated operator norm factor. **The exact SU($n$) coefficient for $n>2$ remains unresolved here.**
* The linear bound $S_h\le8S_f/3$ is universal. For each of the four antipodal pole pairs, ★ bounds the three straight equators together by $2S_f$. Each equator is straight in three choices, so $3S_h\le8S_f$. Together with $S_h\le8$ this also gives $S_h\le2S_f+2$.
