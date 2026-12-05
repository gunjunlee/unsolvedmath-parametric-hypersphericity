# A capped cylinder and parametric hypersphericity

**Problem.** For a complete oriented Riemannian $n$-manifold $X$, let $\Psi(X)$ consist of degree-one $1$-Lipschitz maps $X\to S^n(1)$ that are constant on each component outside some compact set. Equip this space with the length distance induced by the sup metric. Gromov's question [?75] asks whether $\operatorname{Sc}(X)\ge(n-1)(n-2)$ and $\operatorname{macr.dim}\Psi(X)\ge1$ force $X$ to be the round cylinder $S^{n-1}(1)\times\mathbb R$. This is UnsolvedMath AMR-066-0071. [Gromov, pp. 70–73](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/101-problemsOct1-2017.pdf#page=70)

**Theorem.** There is a complete metric on $\mathbb R^3$ with scalar curvature at least $2$ for which one path component of $\Psi(\mathbb R^3)$ has unbounded diameter. In particular, the implication fails for $n=3$.

**Proof.** Choose a smooth nonincreasing function $h'\colon[0,\infty)\to[0,1]$ that equals $1$ near zero, vanishes on $[T,\infty)$ and has integral $\pi/2$. To obtain it, rescale the argument of any smooth nonincreasing cutoff with the first two properties. Take $h(0)=0$ and $r=\sin h$. The metric

$$g=dt^2+r(t)^2g_{S^2(1)}$$

extends over a pole at $t=0$ because $r(t)=\sin t$ near zero. It is the unit round cylinder for $t\ge T$. Distance from the pole is $t$, so its closed balls are compact and the metric is complete. The warped product curvature formula gives

$$\operatorname{Sc}(g)=2\frac{1-(r')^2}{r^2}-4\frac{r''}{r}\ge2,$$

since $(r')^2=\cos^2(h)(h')^2\le1-r^2$ and $r''=\cos(h)h''-\sin(h)(h')^2\le0$. At the pole the metric is round. This manifold has one end, while the round cylinder has two.

Write $z=t-T$ on the cylindrical end. For $k\ge0$, put $A_k=(2k+1)\pi$ and define

$$\theta_k(z)=\min\{\max(0,z-1),\max(\pi,2A_k+1-z)\}.$$

It starts at zero, climbs with slope $1$ to $A_k$ at $z_k=1+A_k$, descends with slope $-1$ to $\pi$, and stays there. Set $F_k(u,z)=(\sin\theta_k(z)\,u,\cos\theta_k(z))\in S^3$ and extend it by the north pole over the cap. In angular and axial directions the differential has orthogonal images and operator norms $|\sin\theta_k|$ and $|\theta_k'|$. These are at most one, so the piecewise smooth maps are globally $1$-Lipschitz by the path length characterization of distance. Linear interpolation of the angle profiles gives a path of maps with the same Lipschitz bound and a common constant tail. The path has finite sup-metric length because target distance along a meridian is bounded by angle difference.

Orient $X$ so the increasing suspension from $0$ to $\pi$ has degree one. The volume swept by the angular map is $4\pi\sin^2\theta\,d\theta$. Thus every interpolating map has degree one, since its angles start at zero and end at $\pi$ and $4\pi\int_0^\pi\sin^2\alpha\,d\alpha=2\pi^2=\operatorname{vol}(S^3)$. The degree here is the degree on the one-point compactification. On the compact submanifold $W_k$ cut off at $z=z_k$, both $F_0$ and $F_k$ are the south pole on the boundary. Their degrees on $W_k/\partial W_k$ are $1$ and $2k+1$, respectively, by the same volume calculation with terminal angles $\pi$ and $(2k+1)\pi$.

Fix $k\ge1$ and let $G_s$, $0\le s\le L$, be any rectifiable path from $F_0$ to $F_k$, parametrized by sup-metric arclength. The evaluation map on $W_k\times[0,L]$ sends the oriented boundary fundamental class to zero in $H_3(S^3;\mathbb Z)$. In $H_3(S^3,\{\mathrm{south}\};\mathbb Z)$, the two end faces contribute the difference of the restricted degrees and the sides contribute its negative. Thus the side evaluation on $\partial W_k\times[0,L]$ has relative degree of absolute value $2k$. This uses only the pointwise Lipschitz bound and the endpoint maps.

The side evaluation is jointly Lipschitz. The two angular unit directions have differential norms at most one, as does the time direction by arclength parametrization. Rademacher's theorem and the determinant bound by the product of the column norms give an absolute Jacobian at most one almost everywhere. The signed area formula yields

$$2k\,(2\pi^2)\le\operatorname{vol}(\partial W_k\times[0,L])=4\pi L.$$

Hence $d_\Psi(F_0,F_k)\ge k\pi$. The interpolations put all $F_k$ in one path component. Any continuous map from this component to a zero-dimensional polyhedron is constant. Consequently, no continuous map from $\Psi(X)$ to such a polyhedron can have uniformly bounded fibers. $\square$

**Lean.** The formalization proves the angle profile and interpolation bounds, both signed volume integrals, and the scalar-curvature inequality after substituting the derivatives of $r=\sin h$. The manifold construction and relative degree argument are given above. [ParametricHypersphericity.lean](ParametricHypersphericity.lean)

Run `lake exe cache get` and `lake build` with Lean 4.19.0.
