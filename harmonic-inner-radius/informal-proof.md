# A numerical threshold and a sharp limit

Names below are in `Harmonic` unless qualified. The statements are in [Challenge.lean](Challenge.lean) and the two conclusions in [Solution.lean](Solution.lean).

## Disk definitions

`Disk.norm_eq` writes the two Wirtinger derivatives using the real derivative on $1$ and $i$. Their squared moduli differ by the Jacobian. Its logarithmic derivative gives the pre-Schwarzian wherever the Jacobian is nonzero. Both definitions use the same division convention at zero. Substituting the disk density $(1-|z|^2)^{-1}$ gives the library norm, hence the same admissible thresholds and speed sets by `Disk.radius_eq` and `Disk.R_eq`.

## Common estimates

**Coordinates.** Write $D=\{|z|<1\}$ and $f=h+\bar g$ with $h,g$ analytic, $h'\ne0$ and $|w|<1$ for $w=g'/h'$. These are the hypotheses of `Good`. Set

$$B=h''/h',\qquad P=B-\frac{\bar w w'}{1-|w|^2},\qquad A=\tfrac12(1-|z|^2)P-\bar z.$$

Use $L\ge0$ for an upper bound on $\|S_f\|$ and $M$ for the supremum of $s(z)=(1-|z|^2)|w'|/(1-|w|^2)$. The definitions are `B`, `ord`, `bounded`, `speed` and `speedNorm`. PaperLib's `Complex.harmonicSchwarzianNorm_ball_le_iff` gives the pointwise weight $(1-|z|^2)^2$.

**Moving a point.** Precompose by a disk automorphism taking zero to the selected point. Then subtract a constant multiple of the conjugate map to make the dilatation zero there. The dilatation changes by a disk automorphism. These operations preserve the norm bound and transport $s$ and $|A|$. The weighted modulus of each analytic shear Schwarzian at the selected point becomes the modulus at zero for another unimodular parameter. See `Pre.bound`, `cSpeed`, `cOrder`, `aff_bound`, `aff_speed`, `aff_ord`, `aff_shear` and `center`.

**A variable circle.** Assume $w(0)=0$, $|w'(0)|=M$ and $|w|\ge\rho$ on $|z|=r$, where $0<r,\rho<1$. Write $S_h=B'-B^2/2$. The harmonic Schwarzian is

$$S_f=S_h+\frac{\bar w}{1-|w|^2}(Bw'-w'')-\frac32\left(\frac{\bar w w'}{1-|w|^2}\right)^2.$$

On $|w|=\rho$ substitute $w\bar w=\rho^2$ after multiplying by $w^2$. This gives a holomorphic expression throughout the disk,

$$Q=w^2 S_h+w(Bw'-w'')\frac{\rho^2}{1-\rho^2}
 -\frac32(w')^2\frac{\rho^4}{(1-\rho^2)^2}.$$

Every frontier point of $\{|z|<r,\ |w|<\rho\}$ has $|w|=\rho$ by continuity and the outer circle assumption. There $|Q|\le\rho^2 L/(1-r^2)^2$. The maximum principle at zero and cancellation give

$$L\ge\frac32 M^2\rho^2\frac{(1-r^2)^2}{(1-\rho^2)^2}.\tag{1}$$

This is `level_max`, `level_quadratic`, `weighted_bound`, `cancel_level` and `frontier_estimate`. The argument requires no smoothness of the level set.

**Finding a circle.** For pairs regular with positive Jacobian across the closed disk, the continuous speed vanishes on the boundary. A positive maximum is interior. Center at this maximum. Then $(1-|z|^2)|w'|\le M$ by `Good.simple`. Rotate the values of $w$ so $w'(0)=M$. Stationarity implies $w''(0)=0$ (`stationary`). With $p=w'$, the function $2(p-M)/(4M-p)$ maps the disk of radius $1/\sqrt2$ into the unit disk and has a double zero. The Schwarz estimate gives $|p-M|\le M(3|z|^2+4|z|^4)$ for $|z|\le1/2$ (`derivative_error`). Along rays the integrated lower bound is $M(t-t^3-4t^5/5)$ at $t=1/2$, giving $|w|\ge7M/20$ (`radial`, `half_circle`, `half_circle_norm`).

Insert $r=1/2$, $\rho=7M/20$ into (1) and discard the denominator improvement. The result, also immediate for $M=0$, is

$$\frac{1323}{12800}M^4\le L.$$

See `quartic`, `normalized_quartic` and `Extended.maximum`. For general pairs use $f(rz)$ with $r\uparrow1$. The weight factor $r(1-|z|^2)/(1-r^2|z|^2)$ is at most one, and tends to one at fixed points. The bound passes to individual speeds and then their supremum (`shrink_pre`, `Good.extended`, `Good.speed_shrink`, `Good.pointwise_quartic`, `Good.global_quartic`).

**A separate maximum.** On the boundary of a regular pair $|A|=1$. Center at an interior maximum if the maximum exceeds one. Write $a=A(0)=B(0)/2$, $m=|w'(0)|$. Differentiating $|A(t\bar a)|^2$ at zero yields

$$(|a|^2-1-m^2/2)|a|^2=-\tfrac12\operatorname{Re}(S_h(0)\bar a^2).$$

Since $S_h(0)=S_f(0)$, we obtain $|A|^2\le1+(L+M^2)/2$, including $a=0$. See `order_deriv`, `stationary_order`, `order_at_max`, `at_zero` and `Extended.order`. The points maximizing order and speed may differ.

## The radius

For $L\le1/1000$, the two estimates give $M<63/200$ and $|A|\le103/100$ (`small_M`, `small_A`). Center afresh at any evaluation point. On $|z|=1/2$, $|w'|\le4M/3$, so Cauchy's derivative estimate gives $|w''(0)|\le8M/3$ (`second_bound`). For $|v|=1$ the Schwarzian of $h+vg$ at zero is

$$S_h+v(w''-2Aw')-\tfrac32v^2(w')^2.$$

Its modulus is at most $L+8M/3+2|A|M+3M^2/2<33/20$ (`shear_jet`, `shear_identity`, `shear_bound`, `normalized_shear`). Transporting back and passing through dilations gives a weighted bound at most two. Nehari's criterion applies because the shear derivative never vanishes (`Extended.boundary`, `Good.boundary`, `Good.stable`).

For an arbitrary locally injective harmonic map, use harmonic decomposition and Lewy's theorem. The strict inequality between $|h'|$ and $|g'|$ has constant direction on the connected disk. Interchanging the pair when necessary conjugates the map and preserves the norm. This gives `orient` and `boundary_estimate`. A collision would satisfy $\Delta h=-\overline{\Delta g}$, hence $\Delta h+v\Delta g=0$ for some unit $v$, also when both increments vanish (`collision`). Nehari excludes this at distinct points. Thus $1/1000$ belongs to the defining family of thresholds (`radius_of_boundaryEstimate`, `one_thousandth_le_harmonicInnerRadius`).

## The leading equivalent

**Lower estimate.** In the quadratic family of Chuaqui, Hernández and Martín, take $h=z$, $g=tz^2/2$, $0\le t<1$. The speed at zero is $t$. At $x=|z|^2$ the weighted Schwarzian modulus is

$$\frac32 t^4\frac{x(1-x)^2}{(1-t^2x)^2}\le\frac{2t^4}{9(1-t^2)^2}.$$

The numerator profile peaks at $x=1/3$ (`quadratic_map`, `quadratic_speed`, `quadratic_value`, `profile`, `example_bound`, `quadratic_norm`). Set $q=\sqrt{9L/2}$ and $t=\sqrt{q/(1+q)}$. The bound equals $L$ and $t^4/L\to9/2$. Thus $R(L)^4/L$ eventually exceeds each $a<9/2$ (`parameter_lt`, `cost`, `parameter_le_R`, `parameter_limit`, `sharp_lower`).

**Upper estimate.** Fix $b>9/2$ and choose $0<c<1$ with $(2/9)c^4b>1$. If arbitrarily small positive $L$ admit speeds $s$ with $s^4>bL$, take such a sequence with $L\to0$. Shrink each map just enough to preserve a speed at least $cs$, then center at the new maximum $M$. We have $M\ge cs$, $M\to0$, $L=O(M^4)$ and the order bound above (`normalize`, `normal_small`, `normal_error`). This uses actual admissible speeds, so no extremizer for $R$ is required.

Put $u=w/w'(0)$, retaining the complex phase in the divisor. Then $(u(0),u'(0),u''(0))=(0,1,0)$. On $|z|<2/3$, the speed and order bounds give $|u|\le2$ and $|B|\le20$ (`Normal.jet`, `Normal.db`, `Normal.ub`, `Normal.bb`). Montel gives a common subsequence with locally uniform limits $U,V$ of $u,B$, including convergence of the required derivatives (`normal_family`, `subseq`). The exact rescaling is

$$-\frac{B'-B^2/2}{M^2}
=\frac{\bar u(Bu'-u'')}{1-M^2|u|^2}
-\frac32 M^2\left(\frac{u'\bar u}{1-M^2|u|^2}\right)^2-\frac{S_f}{M^2}.$$

The last term tends to zero locally uniformly. Consequently the holomorphic left side tends to $\bar U(VU'-U'')$, which is holomorphic. Multiplication by $M^2$ also gives $V'=V^2/2$ (`Normal.expansion`, `Normal.error`, `correction_limit`, `scaled_limit`, `identity_limit`).

Where $U'\ne0$, a nonzero second factor would make $\bar U$ holomorphic locally by division. Thus $VU'-U''=0$ near zero and hence throughout by analytic continuation. The jet gives $V(0)=0$. The differential equation forces $V=0$, whence $U(z)=z$ (`vanish_factor`, `riccati`, `rigid`).

On the compact circle $r=1/\sqrt3<2/3$, uniform convergence gives $|w|\ge kM$ eventually for each $0<k<r$. By (1), $L/M^4\ge(2/3)k^2$, eventually exceeding any fixed number below $2/9$ by taking $k$ close enough to $r$ (`circle_compactness`, `critical_estimate`, `sharp_of_circle_limit`). But $L/M^4<1/(c^4b)<2/9$. This contradiction proves the eventual upper estimate for every admissible speed (`eventual_speeds`). Taking the supremum and combining with the lower estimate gives $R(L)^4/L\to9/2$. Taking positive fourth roots concludes `fourth_limit`, `asymptotic_of_circleCompactness` and `sharp_asymptotic`.
