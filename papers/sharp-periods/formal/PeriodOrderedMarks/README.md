# Ordering the sheets of a finite étale scheme

For a finite étale morphism over a complex scheme locally of finite type, [Theorem](Theorem.lean) constructs a family of finite étale maps covering every scheme point. Each carries precisely the labelled lifts of every complex point of the marking. A constant fiber size gives one surjective finite étale map.

[Tuple](Tuple.lean) constructs the fiber powers. [Sections](Sections.lean) removes collisions and extra sheets by open and closed conditions. [Values](Values.lean) uses closed points to identify the valid locus, including the case of an empty fiber. [Cover](Cover.lean) proves the lifts are algebraic and exhaust each complex fiber exactly once.
