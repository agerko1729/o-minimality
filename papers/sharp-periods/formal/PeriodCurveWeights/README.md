# Relative and absolute weight steps

For any separated complex scheme of finite type with a closed marking,
all nonnegative steps of the intrinsic weight filtration on relative H¹
are the inverse images of the absolute steps. In particular the kernel
of forgetting the marking has weight zero. Generation modulo this
weight by known mixed structures suffices for the numerical equality in
[CurvePullbacks](../PeriodCurvePullbacks). This includes every pair with
vanishing absolute H¹.

`products` proves the equality for the scheme product with the product
marking when both factors have path-connected complex points and satisfy
the equality for their relative and absolute H¹. Neither marking needs
to be connected. The proof uses the product splitting on absolute H¹ and
puts the remaining relative classes in weight zero. The result iterates.
In particular, all finite products of path-connected curve schemes
with arbitrary product markings have the unique compatible mixed H¹.
The full homological splitting and family theorem in
[CurveProducts](../PeriodCurveProducts) have extra hypotheses on the
markings.
