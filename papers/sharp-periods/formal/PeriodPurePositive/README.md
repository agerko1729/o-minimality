# The area obstruction for holomorphic primitives

`SharpPeriods.PurePositive.verified` handles holomorphic local primitives on a compact Hausdorff complex curve. Their differences are locally constant on overlaps. Suppose there are real functions $p_i$ in the charts, with no regularity assumed, such that the germs in $y$ of
$$p_i(y)-p_i(x)+\operatorname{Im}\bigl(\overline{f_i(x)}f_i(y)\bigr)$$
agree near each common point $x$. Then the derivatives of all the primitives $f_i$ vanish and the primitives are locally constant.

`Branches` subtracts the same weighted average of the $p_i$ in every chart. The resulting functions are smooth, because each chart difference is smooth on its overlap. The entry module differentiates the common germs to obtain a globally compatible real one-form. Its exterior derivative has density $2|f_i'|^2$. Stokes' theorem and the change of coordinates force each derivative to vanish.

The compatibility equation is a local criterion. To use it for a singular cup product, one must construct the functions $p_i$ from a cochain primitive.
