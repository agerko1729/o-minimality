# Analytic evaluation of Kähler forms

`SharpPeriods.PureTangent.verified` evaluates algebraic functions and differential one-forms on any open affine chart of a scheme with an algebraic conformal atlas. The functions are holomorphic. The value of a form at a complex point is its coefficient in that point's centered coordinate. Local expressions for this field, using the derivative of the coordinate change, are holomorphic.

Evaluation sends \(df\) to the derivative of the evaluated function. Multiplication by functions and restriction to a smaller affine chart commute with this operation. The proof uses the universal property of Kähler differentials at each character, then expands forms as finite sums of symbols. The evaluation outside a chart is extended by zero for convenience. All statements on forms use only points inside the specified domains.
