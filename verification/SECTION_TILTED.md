## A stronger three-use certificate with integer entries

The two equal-weight rays above admit a small improvement by adding the remaining basis vector of each parity. We give an integer verification at total Pauli error probability
$$
 p_{\rm err}=\frac{11069611}{50000000}=0.22139222,\qquad
 t=1-\frac43 p_{\rm err}=\frac{26430389}{37500000}.
$$
In increasing binary order from $000$ to $111$ use the unnormalized column vectors
$$
 U=(0,52,52,0,52,0,0,5)^T,\qquad
 V=(-5,0,0,72,0,72,72,0)^T .
$$
They are orthogonal by parity. Use $Z=W^T$, where
$$
 W=\begin{pmatrix}
 0&-596&-596&0&-596&0&0&-42\\
 2727&0&0&-182&0&-182&-355&0\\
 2727&0&0&-182&0&-355&-182&0\\
 0&11241&11241&0&-1731&0&0&1147\\
 2727&0&0&-355&0&-182&-182&0\\
 0&11241&-1731&0&11241&0&0&1147\\
 0&-1731&11241&0&11241&0&0&1147\\
 -1510&0&0&11601&0&11601&11601&0
 \end{pmatrix}.
$$
The matrix commutes with permutations of the three sites and switches parity. For $a=26430389$, $b=37500000$, set $s=(2b)^3$ and $\mathcal L=sD_t^{\otimes3}$. To compute $\mathcal L(M)$ by integers, successively apply the following update to every entry for masks $h=1,2,4$, reading the old matrix throughout each update. Indices start at zero and $\oplus$ denotes bitwise exclusive or.
$$
 M'_{ij}=2aM_{ij}+(b-a)\,\mathbf 1_{\text{bits of }i,j\text{ at }h\text{ agree}}
                 (M_{ij}+M_{i\oplus h,j\oplus h}).
$$
The rule is the single-site depolarizing map multiplied by $2b$. Direct substitution gives
$$
 \begin{aligned}
 G&=V^T\mathcal L(W)U=65714275273068378695787947399544,\\
 H&=\operatorname{Tr}\bigl[\mathcal L(UU^T)(W^TW+WW^T)\bigr]\\
  &=1314261630644522284192395078794005920.
 \end{aligned}
$$
In particular $V^TV=15577$ and
$$
 2G^2-15577sH=37534797622256885176675062671705427571469216303942815872>0 .
$$
For $u=U/\|U\|$ and $v=V/\|V\|$, self-adjointness of depolarization gives the lower bound $R(u,v)\ge G^2/(15577sH)>1/2$. The norm of $U$ cancels. This proves positive unassisted capacity at the displayed error probability by the quadratic criterion. For larger visibility $t'$ one obtains $D_t$ by following $D_{t'}$ with $D_{t/t'}$, so the claim holds throughout $0\le p_{\rm err}\le0.22139222$. This is a lower bound on the first error probability where capacity vanishes. It implies no optimality of the two rays, the observable, or the block length.

The normalized Choi state of $D_t$ is locally equivalent to the two-qubit Werner state of visibility $t$. Its nontrivial qubit reflections have CHSH maximum $2\sqrt2\,t$, by orthogonality of the sum and difference of two unit Bloch vectors. A trivial reflection commutes with the other one and cannot give a violation. Thus for $26430389/37500000\le t\le1/\sqrt2$ these states have no single-copy CHSH violation, yet admit positive one-way distillation rates in each direction by the channel-to-state argument and symmetry.
