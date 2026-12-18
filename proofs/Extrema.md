# 五项族前三名的全参数证明

## 目标与版本

对 $n\ge2$，取 $F_n(X)=X^{2n}-X^{n+1}-X^n-X^{n-1}+1$。使用 Mathlib 的复多项式乘法 Mahler 测度。对本族首一多项式，
$$
 M(F_n)=\prod_{F_n(z)=0}\max(1,|z|),\qquad
 \log M(F_n)=\sum_{|z|>1}\log|z|.
$$
两式按重数计。第二式是  [MeasureLT.log_cost](../lean/Measure.lean)，直接对根的 Multiset 归纳。这里的 log 是自然对数，最大根模一般不能代替乘积。

[LTThree.explicit、order、exactly_three、stronger_cut](../lean/FirstThree.lean) 共同给出
$$
 M(F_6)<M(F_5)<M(F_{12})<5/4<12501/10000<M(F_n)
 \quad(n\notin\{5,6,12\}).
$$
三项各自唯一。用 $5/4$ 或 $12501/10000$ 作非严格上限，参数集合相同。所有入口都只需自然数参数与 $n\ge2$。

## 有限段的整数判据

设 $p(X)=E(X^2)+XO(X^2)$，$q(X)=E(X)^2-XO(X)^2$，则 $p(X)p(-X)=q(X^2)$。由复根分解与乘性，替换 $X\mapsto-X$、$X\mapsto X^2$ 保持测度。后者对每个线性因子由两平方根模之积给出，重根和零根也适用。故 $M(q)=M(p)^2$。对应代码见 [GList](../lean/GList.lean)、[GHorner](../lean/GHorner.lean)、[GMeasure](../lean/GMeasure.lean)。

令 $p_k$ 为第 $k$ 次迭代，$H$ 为系数绝对值之和，$\ell$ 为存储的系数表长。由 Mahler 测度的系数和上界及逐项二项式系数界，
$$
 M(F_n)^{2^k}\le H(p_k)\le 2^\ell M(F_n)^{2^k}.
$$
[高度比较](../lean/GHeight.lean) 允许高位补零，使用 $\deg p_k\le\ell$。故有理下界 $a/b$ 只需检查 $2^\ell a^{2^k}<H(p_k)b^{2^k}$，上界只需检查 $H(p_k)b^{2^k}<a^{2^k}$。数值证书中列明迭代次数，GCases 四个模块用 decide +kernel 算整数关系，[GProof](../lean/GProof.lean) 证明其语义，[GFinite](../lean/GFinite.lean) 按 $2\le n<44$ 分情况。没有使用外部原生判定或把计算值设成公理。

因此 $1.21<M(F_5)<1.22$，$1.24<M(F_{12})<1.25$，$n=6$ 由  LiftLT.six 直接给出 $1<M(F_6)<1.18$，有限段其余全部严格大于 $1.2501$。

## 统一尾部

令 $m=n-1$，$d=m-1/2$，$s=\sqrt{m^2-1}$，$v_r=\sqrt{2\cos(r\pi/m)-1}$。负谱给出
$$
 \log M(F_{m+1})\ge\sum_{3r<m,\ r\ge1} \frac{\operatorname{arsinh}(d v_r/s)}{d}.
$$
矩阵来自所有根上函数 $z^j(1-z^n)$ 的互反配对。由 Newton 幂和，带状矩阵对角为 $2n$，邻对角为 $-2n$，远处为零。负特征值绝对值为 $2n(2\cos(r\pi/m)-1)$。投影及径向界把负谱转成上述对数代价。检查所依赖的实际引理见 [Gram](../lean/Gram.lean)、[Basis](../lean/Basis.lean)、[Compress](../lean/Compress.lean)、[Radial](../lean/Radial.lean)。本轮没有把 最小值结论当作更强谱界使用。

对 $m\ge2$ 有 $d\le s\le m$。以 $\sinh$ 的凸性缩放 $\operatorname{arsinh}v$，得到 $\sinh((d/m)\operatorname{arsinh}v)\le dv/m\le dv/s$。所以每个谱代价至少为 $f(r/m)/m$，其中 $f(x)=\operatorname{arsinh}\sqrt{2\cos(\pi x)-1}$ 对 $0\le x<1/3$ 定义，其余非负自变量取零。令 $T_m=\sum_{3r<m,\ r\ge1}f(r/m)$。

* [Doubles](../lean/Doubles.lean) 和 [DScalar](../lean/DScalar.lean) 对 $a/10^6\le f(r/m)$ 提供正整数判据。它等价于控制 $\sinh^2(a/10^6)+2(1-\cos(\pi r/m))\le1$。从角度、双曲参数各除以 32 开始。初界用 $2(1-\cos z)\le z^2$ 与 $\sinh^2 z\le z^2/(1-z^2)$，后一式来自 $\sinh z\le z\cosh z$。圆周率取经证明的上界 $3927/1250$。五次倍角分别使用 $c\mapsto4c-c^2$ 和 $s\mapsto4s(1+s)$。若余弦缺陷上界超过 2 则改用 4，避免越过单调区。
* [DGrid](../lean/DGrid.lean) 逐点检查 1,438 个整数见证，覆盖 $43\le m<100$ 以及 $m=384$。前者给 $T_m/m>0.22325$，后者给 $T_{384}/384>0.2333$。证书写入顺序从最大下标递减到 1，row 引理保证没有遗漏。
* [GridSum](../lean/GridSum.lean) 不交换两个极限。把分母 $b$ 的右端点和与分母 $m$ 的左端点和同时扩到 $bm$ 个子格，逐格用单调性，得 $mT_b\le b(T_m+1)$，其中 $f(0)\le1$。取 $b=384$，当 $m\ge100$ 时，$T_m/m>0.2333-1/m\ge0.2233$。
* [UniformLT](../lean/UniformLT.lean) 合并成 $n\ge44$ 的严格对数下界 $0.22325$。指数级数前六项已超过 $1.2501$，故足够排除全尾部。

## 复根与排序的边界

[Minimum](../lean/Minimum.lean) 给出负号族的精确最小值，即 Lehmer 十次多项式的乘性测度，且仅 $N=6$ 取等。[Distribution](../lean/Distribution.lean) 对两种符号证明无重根、单位圆内外各 $\ell_\chi$ 个，圆上 $2(N-\ell_\chi)$ 个。$\ell_0=2\lfloor(N-1)/6\rfloor+1$，$\ell_1=2\lfloor(N+2)/6\rfloor$。证明见英文稿第 2 节。加号族 $N=2,3$ 的乘性测度都等于 1。

[DiskBridge](../lean/DiskBridge.lean) 将有见证的内含小圆盘、外盘互斥性、根数与模长端点合成唯一性和实际 Mahler 测度夹逼。[OrderLink](../lean/OrderLink.lean) 把相邻区间分离和有符号尾界接到交替三步比较，另给出临界比较、由负极限推出最终反序、由六个锚点排除尾部的条件引理。大整数值到复数求值的逐行同一性、每个圆盘的具体见证、所有有限排序及解析界尚未全部在 Lean 中实例化。英文稿第 7 节把这些输入用整数计算与数学证明补全。
