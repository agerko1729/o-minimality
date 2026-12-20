# Canonical vanishing-cycle weights

For two arrows f and g with composite N on the nearby space, `SharpPeriods.KashiwaraGlue.verified` constructs the unique weights on the vanishing space that have strict support on every grade and the prescribed relative filtration P. The inputs are the original weights W on the punctured curve, the relative filtration M for N, and the two shift conditions f(Mⱼ) ⊆ Pⱼ and g(Pⱼ) ⊆ Mⱼ₋₂. The nearby module uses W shifted up by one. The vanishing module has step

\[
f(W_{k-1}) + P_k \cap g^{-1}W_{k-2}.
\]

The formula is natural over arbitrary commutative rings. The relative filtration of the composite fg is P. The proof gives the direct decomposition into the image and punctual kernel on the original weight grades.

For the open direct image take f = N, g = id and P = M shifted up by two. This recovers [Kashiwara’s star operation, §3.4](https://content.ems.press/assets/public/full-texts/serials/prims/22/5/3317/online/10.2977-prims-1195177264.pdf#page=14). The extension by zero uses f = id, g = N and P = M. Restricting the direct-image filtration to im N gives the intermediate weights. The map from shriek to star is strict whenever N is strict into the shifted relative filtration. These are statements on the gluing spaces.
