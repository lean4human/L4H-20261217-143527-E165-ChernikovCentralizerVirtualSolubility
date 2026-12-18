# Lifting a centralizer through an abelian kernel

Let f be a surjective homomorphism with abelian kernel. Suppose x raised to the power n is the identity, and the nth-power map on the kernel is bijective. Every element centralizing f(x) then lifts to an element centralizing x. Virtual solubility likewise lifts through an abelian kernel, independently of the power-map hypothesis.

For the centralizer equality, take any lift g and set y = gxg⁻¹. The elements yⁱx⁻ⁱ lie in the kernel. Conjugation T by x and multiplication by d = yx⁻¹ give the recurrence for successive terms. The first and last terms coincide, so the product A of the first n terms satisfies A = dⁿT(A). Take b with bⁿ = A. Injectivity of the power map gives bT(b)⁻¹ = d, hence y = bxb⁻¹. The adjusted lift b⁻¹g centralizes x.

In the symmetric group on three letters, the sign quotient has kernel of order three. Squaring on the kernel is bijective. A three-cycle can fail to commute with a transposition, and its identity image in the sign quotient lifts to the identity in the transposition centralizer. The general Chernikov-centralizer question remains open. [Related finite-kernel argument](https://github.com/lean4human/L4H-20261217-143527-E165-ChernikovCentralizerVirtualSolubility/issues/2#issuecomment-7830704129) · [Frozen target](https://github.com/lean4human/L4H-20261217-143527-E165-ChernikovCentralizerVirtualSolubility/blob/73bfb961bf9185e3dfb6cca9c2114bf9418d81cb/lean/targets/proposition/Target.lean)

With the pinned environment built, run from the repository root.

~~~sh
topic_root="$PWD"
proof_dir="$topic_root/research/centralizer-power-lifting"
cd "$topic_root/lean/environment"
lake env sh -c 'export LEAN_PATH="$2:$LEAN_PATH"
  lean --trust=0 --root="$1" -o "$2/Target.olean" "$1/lean/targets/proposition/Target.lean" &&
  lean --trust=0 -DwarningAsError=true --root="$2" "$2/CoprimeCentralizer.lean"' sh "$topic_root" "$proof_dir"
~~~

Lean 4.35.0 reported propext, Classical.choice and Quot.sound for both declarations. The original code and explanation are licensed under CC BY 4.0.
