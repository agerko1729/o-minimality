# Normalization and relative Betti comparison

`SharpPeriods.DeligneNormalization.verified` uses a finite injective algebra map f from R to S and a fraction expression over R for every element of S. When S is a normal domain, `closure` proves that S is the integral closure of R in their common fraction field. The universal lifting property applies to injective maps from R to any normal domain.

`nonzero` gives one denominator clearing all of S. The conductor consists of the elements of R whose multiples of S lie in R. If S is of finite type over ℂ and the marking contains the zero locus of the conductor, `integral_iso` identifies the actual integral relative homology of Spec R and Spec S, with the scheme-theoretic inverse marking on Spec S. Inclusion of the marking ideal in the radical of the conductor suffices. Artin–Tate supplies finite type on R. `point` proves unique lifting outside the conductor by an explicit evaluation formula.
