# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Van Herstraeten–Guha–Cerf Conjecture One on coherent minimizers for Fock attenuators

## Original statement

    For every transmittance $\eta\in[0,1]$ and every photon number $n\in\mathbb{N}_0$, does there exist a coherent amplitude $\alpha\in\mathbb{C}$ such that the coherent input $|\alpha\rangle\langle\alpha|$ attains the minimum output von Neumann entropy of the Fock attenuator $\mathcal{M}_{\eta,n}$? The same amplitude must satisfy the inequality below for every density operator $\rho$ on the full single-mode Fock space.
    
    $$S\!\left(\mathcal{M}_{\eta,n}(|\alpha\rangle\langle\alpha|)\right)\le S\!\left(\mathcal{M}_{\eta,n}(\rho)\right).$$

## Source or original work

    Zacharie Van Herstraeten, Saikat Guha, and Nicolas J. Cerf. Classical capacity of quantum non-Gaussian attenuator and amplifier channels. arXiv preprint, version two, January 2026. Section Four, subsection B, Conjecture One, page eleven. Equation Forty-Five defines the channel.

## Definitions and assumptions

    The single-mode Fock space is $\mathcal{H}=\ell^2(\mathbb{N}_0;\mathbb{C})$, with number basis $\{|k\rangle\}_{k\ge 0}$. Let $U_\eta$ be the two-mode beam splitter with signal transmittance $\eta$. The environment input is the pure number state $|n\rangle\langle n|$. The partial trace $\operatorname{Tr}_2$ discards the second output mode.
    
    $$\mathcal{M}_{\eta,n}(\rho)=\operatorname{Tr}_2\!\left[U_\eta\bigl(\rho\otimes |n\rangle\langle n|\bigr)U_\eta^{\dagger}\right].$$
    
    The coherent vector is given by the following series.
    
    $$|\alpha\rangle=e^{-|\alpha|^2/2}\sum_{k=0}^{\infty}\frac{\alpha^k}{\sqrt{k!}}|k\rangle.$$
    
    A density operator is a positive trace-class operator of trace one. The input ranges over all such operators, with arbitrary photon-number support and no energy constraint. $S(\sigma)=-\operatorname{Tr}(\sigma\log\sigma)$ is the von Neumann entropy, with $0\log 0=0$ and with $+\infty$ allowed.
