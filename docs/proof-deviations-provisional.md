# Provisional proof comparisons

[Reading guide](proof-deviations.md) · [Proof deviations register](proof-deviations.csv)

These **117 items** are leads for review. A theorem can be proved in Lean
while the description of how its proof differs from the book still needs
checking. No entry on this page establishes a source error, a review
decision or a change to the ledger.

The initial comparison covered 119 distinct items marked `proved` in the
[Book ledger at 06c75c53](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv).
The register now covers 2.2.5.8 and 7.3.3.5 from that set. A.3.1.10 was
outside the historical comparison. The remaining 123 observations overlap
because a single item can appear in more than one section.

| Question to check | Observations |
| --- | ---: |
| [Did Lean use another proof?](#alternative-arguments) | 88 |
| [Did Lean supply an omitted step?](#omitted-or-abbreviated-steps) | 14 |
| [Was a source correction needed?](#possible-source-corrections) | 21 |

Each item number links to its ledger entry. Compare the cited printed
passage in the [April 2017 edition](https://www.math.ias.edu/~lurie/papers/HTT.pdf)
with the Lean declaration and its application. Check the original review,
including any limits on its scope. Move a confirmed aspect into the
[register](proof-deviations.csv) with its evidence and remove that aspect
from this list. Drop a candidate if the comparison does not hold.

## Alternative arguments

| Ledger item | Printed page | Comparison to check |
| --- | ---: | --- |
| [1.2.7.3](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L73) | 39 | Shared internal-hom invariance replaces the appeal to 2.4.6.1. [Cross-reference](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L193) |
| [1.2.13.8](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L103) | 48 | The overcategory projection is a trivial Kan fibration, replacing the reassociated join lift. |
| [2.1.4.6](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L146) | 69 | The cone comparison uses 2.1.2.3 in place of the generating-horn argument. |
| [2.2.4.1](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L184) | 88 | The mapping-space comparison uses necklaces in place of straightening. |
| [2.2.5.7](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L191) | 93 | The converse uses the mapping-cylinder retraction bijection of 2.2.5.8 in place of paths in the largest Kan complex. |
| [2.3.2.1](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L201) | 99 | A pullback-hom boundary test replaces the cellular argument. |
| [2.3.3.8](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L213) | 103 | A cylinder lift replaces the transfinite homotopy construction. |
| [2.3.4.9](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L222) | 109 | Relative homotopy replaces the use of a categorical equivalence of horns. |
| [2.4.2.7](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L252) | 123 | The fibre test uses vertices of X in place of the target of η. |
| [2.4.2.11](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L256) | 125 | A local lift and a 2-simplex replace the uniqueness step. |
| [2.4.3.1](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L260) | 127 | Relative right fibration lifting replaces Zorn’s lemma. |
| [2.4.3.2](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L261) | 128 | Relative undercategory lifting replaces Zorn’s lemma. |
| [3.1.1.6](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L301) | 149 | Cartesian lifts replace the reduction of the base. |
| [3.1.1.7](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L302) | 150 | Cartesian lifts replace the reduction of the base. |
| [3.2.5.17](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L385) | 201 | Transpose the comparison and use 3.2.5.18 and 3.2.5.20 in place of reduction to simplices. |
| [4.1.2.6](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L435) | 230 | A right-anodyne and right-fibration factorization replaces the contravariant model argument. |
| [4.1.2.7](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L436) | 230 | Anodyne maps and section-space gluing replace left properness. |
| [4.1.2.15](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L444) | 234 | Marked lifting and deformation replace 3.2.2.7. |
| [4.1.3.2](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L449) | 236 | Skeletal gluing replaces 3.2.2.7 and 3.3.1.7. |
| [4.2.1.2](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L452) | 240 | Treat simplices and their skeleta directly in place of reduction to vertices and edges. |
| [4.2.1.5](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L455) | 241 | The unnumbered consequence following this item uses compatibility with postcomposition in place of the adjunction. |
| [4.2.1.7](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L457) | 242 | A core-fibre comparison replaces 3.3.1.5. |
| [4.2.2.3](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L462) | 243 | A marked prism replaces reduction to a point. |
| [4.2.3.4](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L470) | 249 | Solve individual boundary lifts in place of a tower using 4.2.3.3. |
| [4.2.3.14](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L480) | 254 | Skeletal gluing replaces 4.2.3.8 and 4.1.1.8. |
| [4.2.3.16](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L482) | 256 | For general K adapt the finite skeletal construction of Kerodon 6.3.6.14 and 6.3.6.16. |
| [4.4.1.1](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L535) | 294 | A span of trivial Kan fibrations replaces 4.2.3.10. |
| [4.4.4.10](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L557) | 302 | Core homotopy and cylinder transport replace 4.4.4.9. |
| [4.4.5.10](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L567) | 307 | A right-anodyne cone point replaces the final-object argument. |
| [4.4.5.11](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L568) | 307 | Apply Theorem A to the identity in place of the initial-object argument. |
| [4.4.5.17](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L574) | 308 | Filteredness replaces a filtered-union nullhomotopy. |
| [5.2.2.2](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L626) | 340 | Endpoint lifting replaces 5.2.1.3–4. |
| [5.2.3.1](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L637) | 345 | A left-fibration fibre test and gluing replace the fat slice. |
| [5.2.3.2](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L638) | 346 | Clause (1) uses a trivial Kan lift from the empty simplicial set to K in place of Zorn’s lemma. |
| [5.2.7.11](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L672) | 368 | A strict pullback and coCartesian composition replace the exact sequence. |
| [5.3.1.14](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L710) | 383 | Left-fibration lifts replace the joined inclusion. |
| [5.3.1.22](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L718) | 388 | The forward direction constructs finite cones in the comma category in place of the asserted natural equivalence. |
| [5.3.4.14](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L746) | 401 | Use skeletal induction in place of 5.3.4.13. |
| [5.3.5.12](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L762) | 408 | Use accessibility and compact objects in place of counting. |
| [5.3.6.8](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L774) | 415 | Use the universal property of free Ind cocompletion in place of the appeals to 5.5.1.1 and 5.5.1.9. |
| [5.4.4.1](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L810) | 431 | A joined cylinder replaces the fat-join reduction. |
| [5.4.6.1](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L829) | 443 | Relative undercategory compactness replaces 5.4.5.15. |
| [5.4.6.7](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L835) | 448 | Small fibres and generators replace 5.4.4.3 and 5.4.6.6. |
| [5.5.1.9](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L863) | 461 | Use presheaves on compact generators in place of the localization functor. |
| [5.5.4.16](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L907) | 483 | An inverted-arrow criterion replaces the homotopy fibre product. |
| [5.5.4.19](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L910) | 484 | Locality for a small set of maps replaces the restriction equivalence. |
| [5.5.5.7](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L918) | 486 | A small object argument in the overcategory bypasses 5.5.5.10. |
| [5.5.6.17](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L942) | 496 | Boundary lifting replaces fibre homotopy groups. |
| [5.5.7.10](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L963) | 504 | Localization and an inverse replace restriction from the ambient Ind category. |
| [5.5.8.4](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L968) | 506 | Append a last vertex in place of barycentric subdivision. |
| [5.5.8.7](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L971) | 507 | Use the Kan homotopy category in place of Whitehead’s theorem. |
| [5.5.8.10](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L974) | 507 | Clause (1) uses localization sources and a sifted resolution in place of 5.5.4.17–19. |
| [5.5.8.15](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L979) | 510 | Clause (3) shows the extension inverts reflection in place of the right adjoint argument. |
| [6.1.6.7](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1071) | 568 | A Cartesian test diagram avoids assuming pullback closure of compact objects. |
| [6.2.1.3](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1075) | 576 | Accessibility and small representatives replace the appeal to 5.5.6.18. |
| [6.2.2.10](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1088) | 580 | A strict-fibre computation replaces cofinality. |
| [6.2.2.11](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1089) | 581 | The strict-fibre test in 4.3.3.10 replaces cofinality. |
| [6.2.2.18](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1096) | 585 | Sieve locality avoids invoking sheafification. |
| [6.2.3.13](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1109) | 590 | Cartesian transformations replace the lifted subobject triangle. |
| [6.2.3.19](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1115) | 593 | Connective-truncated factorization and 6.2.3.18 replace sheafification. |
| [6.2.4.2](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1119) | 596 | Clause (3) pulls back a monomorphism in place of a double coproduct. |
| [6.2.4.4](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1121) | 597 | Evaluate the first factor in place of the localization argument. |
| [6.2.4.5](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1122) | 598 | Čech images and Yoneda base changes replace the left adjoint argument. |
| [6.3.5.1](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1158) | 616 | Clause (1) uses a slice localization in place of Theorem 6.1.0.6. |
| [6.3.5.17](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1174) | 626 | Clause (a) uses an Ind presentation in place of pullback stability. |
| [6.3.5.18](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1175) | 627 | Left exactness follows from 6.1.5.2 in place of 5.3.5.15 and 7.3.4.7. |
| [6.3.5.28](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1185) | 632 | Clause (1) localizes at a small set of maps in place of 5.5.4.19. |
| [6.4.4.6](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1223) | 651 | Connectivity under pullback replaces reduction to spaces. |
| [6.5.1.2](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1239) | 658 | Product connectivity replaces reduction to presheaves. |
| [6.5.1.12](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1249) | 661 | Connective-truncated factorization replaces homotopy groups of truncations. |
| [6.5.1.16](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1253) | 662 | Clause (5) uses diagonal induction in place of the long exact sequence. |
| [6.5.2.7](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1264) | 667 | Accessibility is tested using truncations. |
| [6.5.2.10](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1267) | 669 | Use 6.5.2.12 in place of truncation functors. |
| [6.5.2.12](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1269) | 669 | The independent argument avoids slices and 6.5.2.10, reversing the dependency. |
| [6.5.2.22](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1279) | 673 | Universality of coproducts and the Čech nerve replaces totalization. |
| [6.5.3.5](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1284) | 676 | Finite-limit connectivity avoids 6.5.3.4. |
| [6.5.4.5](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1298) | 684 | A filtration of a simplicial abelian sheaf replaces the printed family Fₙ. |
| [7.1.5.1](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1332) | 704 | A straight-line criterion bypasses the failed premise in 7.1.5.2. |
| [7.2.1.13](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1370) | 722 | A connective counit replaces 6.5.1.2. |
| [7.2.1.17](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1374) | 724 | Images and skyscraper sheaves replace 7.2.1.14. |
| [7.3.2.3](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1456) | 758 | Descent replaces the site argument. |
| [7.3.2.12](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1465) | 762 | Monomorphism inclusions replace reduction to the Kan square. The square is also proved. |
| [7.3.3.7](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1473) | 766 | Use 5.2.6.5 in place of 5.5.2.9. |
| [A.3.2.13](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1641) | 862 | Cobase change of a trivial cofibration replaces left properness. |
| [A.3.5.6](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1694) | 893 | A path fibration replaces rectification. |
| [A.3.5.15](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1703) | 896 | A tensor filtration replaces the Grothendieck construction on p′. |
| [A.3.6.17](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1720) | 904 | Enriched replacement and a cylinder replace A.3.5.14 and A.3.4.11. |
| [A.3.7.7](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1728) | 912 | The forward direction uses 5.2.4.6–7 in place of A.3.1.12. |

## Omitted or abbreviated steps

| Ledger item | Printed page | Comparison to check |
| --- | ---: | --- |
| [2.1.3.5](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L140) | 68 | Supply the Kan fibre criterion. |
| [2.3.4.13](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L226) | 112 | Construct the cases n ≤ 0 left to the reader, including the quotient preorder nerve. |
| [2.4.3.1](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L260) | 127 | Supply the only-if direction. |
| [2.4.3.2](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L261) | 128 | Supply the only-if direction. |
| [3.1.3.1](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L310) | 154 | Identify the largest Kan complex via the equivalence core. |
| [3.3.3.5](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L410) | 216 | Adapt the argument of 3.3.3.1. |
| [4.3.1.5](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L495) | 261 | Clause (3), described as immediate, uses transfer along a coherent isomorphism cylinder. |
| [5.4.5.14](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L826) | 442 | Verify filteredness of the join. |
| [5.5.2.8](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L871) | 465 | Adapt the Ind proof of 5.5.2.7 as suggested in the text. |
| [6.1.6.2](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1066) | 566 | Use finality of true among monomorphisms and discrete fibres. |
| [7.3.5.4](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1492) | 780 | Adapt 7.3.4.12 to global sections over coherent spaces. |
| [7.3.6.8](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1500) | 783 | Use proper base change and factorization through functor topoi. |
| [A.3.3.6](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1662) | 871 | Supply the enriched postcomposition argument using equalizers. |
| [A.3.3.7](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1663) | 871 | Construct precomposition adjoints and verify the Quillen properties. |

## Possible source corrections

| Ledger item | Printed page | Comparison to check |
| --- | ---: | --- |
| [3.3.2.2](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L399) | 211 | The coCartesian classification needs an objectwise opposite to recover the stated fibres. [Hub #3655](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3655) |
| [5.2.6.7](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L661) | 364 | The proof uses the target Yoneda embedding after f. [Hub #3062](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3062) |
| [5.3.5.15](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L765) | 410 | The target in (b) and for the maps in (a) is Indκ(C). [Hub #3830](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3830) |
| [5.3.5.16](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L766) | 410 | Division by n supplies the example. Multiplication preserves the finitely generated stages. [Hub #3433](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3433) |
| [5.3.6.5](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L771) | 415 | The universal property concerns K-indexed colimits. [Hub #3536](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3536) |
| [5.4.6.5](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L833) | 446 | The last proof sentence uses the wrong cofinality rank. [Hub #3052](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3052) |
| [5.4.6.6](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L834) | 447 | The accessibility test functor takes values in the pullback. [Hub #3053](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3053) |
| [5.5.3.12](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L885) | 469 | The test functor has codomain X′ and specializes to the identity on X′. [Hub #3053](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3053) |
| [5.5.7.10](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L963) | 504 | The small colimits belong to Indκ(C). The finite-set witness refutes their attribution to C. [Hub #4504](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4504) |
| [6.1.5.3](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1064) | 565 | Start with axioms (i)–(iv). Assuming an ∞-topos at the outset assumes the conclusion. [Hub #3344](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3344) |
| [6.2.3.7](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1103) | 588 | The functor in (3) carries maps from X to Y. [Hub #3080](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3080) |
| [6.2.3.8](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1104) | 588 | The base-changed map lands in S. The projection to X changes the other map. [Hub #3143](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3143) |
| [6.2.4.5](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1122) | 598 | Replace F′ by its image in F. [Hub #3584](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3584) |
| [6.5.2.3](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1260) | 666 | The last line identifies the intended localization. The argument itself follows the book. [Hub #3085](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3085) |
| [6.5.2.7](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1264) | 667 | Use (n−1)-truncated morphisms and take an intersection at infinity. [Hub #3250](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3250) |
| [6.5.2.16](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1273) | 671 | Condition (2) concerns the morphism u of X. [Hub #3536](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3536) |
| [7.2.4.7](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1419) | 743 | The inductive boundary bound must be strictly below α. [Hub #4216](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4216) |
| [7.2.4.14](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1426) | 745 | A finite Heyting example refutes the gluing equality. The correction identifies the exceptional set. [Hub #3857](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3857) |
| [7.3.2.12](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1465) | 762 | U lives in Sub(1_Y) so the slice and inverse image are defined. [Hub #3536](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3536) |
| [7.3.3.4](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1470) | 764 | The boundary need not be a quasicategory. The proof repairs the cofinality step by pushout gluing. [Hub #3732](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3732) |
| [7.3.6.1](https://github.com/higher-category-formalization/higher-topos-theory/blob/06c75c530c952581ec92eb159b01cd36d044fd9d/docs/ledger.csv#L1493) | 780 | The inverse image is the left adjoint of the direct image. [Hub #3536](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3536) |
