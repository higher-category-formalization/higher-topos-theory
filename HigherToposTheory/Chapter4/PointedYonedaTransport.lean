module

public import HigherToposTheory.Chapter4.PointedMappingFiberComparison
public import HigherToposTheory.Chapter4.FatJoin
import LeanFormalizations.Quasicategories.JoinExtensionsAdjunction
import LeanFormalizations.Quasicategories.LeftFibrationSmooth
import LeanFormalizations.Quasicategories.PointOvercategoryYoneda
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity

/-!
# Transport along the universal family of arrows to a point

The point overcategory contracts to its identity by appending the point
and collapsing the two last factors. Its projection is the actual
cylinder of the universal join extension. Lifting this cylinder along
a left fibration transports its points to the terminal fibre. The adjoint
of the pointed-spaces Yoneda map agrees up to homotopy with that transport,
by its identity equation.

This supplies the geometric action of the map used in the Book's comparison
for [HTT Proposition 3.3.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=237).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

noncomputable section

private abbrev point {S : SSet.{u}} (y : S _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ S :=
  SSet.const y

private abbrev O {S : SSet.{u}} (y : S _⦋0⦌) := simplicialOvercategory (point y)
private abbrev π {S : SSet.{u}} (y : S _⦋0⦌) := simplicialOvercategoryProjection (point y)

private def appendPointPrism (A : SSet.{u}) :
    A ⊗ Δ[1] ⟶ simplicialJoin A (Δ[0] : SSet.{u}) :=
  (lift (𝟙 A) (SSet.stdSimplex.isTerminalObj₀.from A) ▷ Δ[1]) ≫
    fatJoinCylinderComparison A Δ[0]

private theorem appendPointPrism_zero (A : SSet.{u}) :
    SSet.ι₀ ≫ appendPointPrism A = simplicialJoinInl A Δ[0] := by
  rw [appendPointPrism, SSet.ι₀_comp_assoc, ι₀_fatJoinCylinderComparison,
    lift_fst_assoc, Category.id_comp]

private theorem appendPointPrism_one (A : SSet.{u}) :
    SSet.ι₁ ≫ appendPointPrism A =
      SSet.stdSimplex.isTerminalObj₀.from A ≫ simplicialJoinInr A Δ[0] := by
  rw [appendPointPrism, SSet.ι₁_comp_assoc, ι₁_fatJoinCylinderComparison, lift_snd_assoc]

private theorem appendPointPrism_naturality {A B : SSet.{u}} (f : A ⟶ B) :
    (f ▷ Δ[1]) ≫ appendPointPrism B =
      appendPointPrism A ≫ simplicialJoinBifunctor.map (f ×ₘ 𝟙 Δ[0]) := by
  have h :
      f ≫ lift (𝟙 B) (SSet.stdSimplex.isTerminalObj₀.from B) =
        lift (𝟙 A) (SSet.stdSimplex.isTerminalObj₀.from A) ≫ (f ⊗ₘ 𝟙 Δ[0]) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · apply SSet.stdSimplex.isTerminalObj₀.hom_ext
  rw [appendPointPrism, appendPointPrism, ← comp_whiskerRight_assoc, h,
    comp_whiskerRight_assoc, fatJoinCylinderComparison_naturality, Category.assoc]

private def foldPointJoin (A : SSet.{u}) :
    simplicialJoin (simplicialJoin A (Δ[0] : SSet.{u})) Δ[0] ⟶ simplicialJoin A Δ[0] :=
  (simplicialJoinAssociator A Δ[0] Δ[0]).hom ≫
    simplicialJoinBifunctor.map (𝟙 A ×ₘ SSet.stdSimplex.isTerminalObj₀.from _)

set_option backward.isDefEq.respectTransparency false in
private theorem foldPointJoin_left (A : SSet.{u}) :
    simplicialJoinBifunctor.map (simplicialJoinInl A Δ[0] ×ₘ 𝟙 Δ[0]) ≫ foldPointJoin A = 𝟙 _ := by
  rw [foldPointJoin, ← Category.assoc]
  erw [simplicialJoinMapInl_comp_associator A Δ[0] Δ[0], ← Functor.map_comp, prod_comp,
    Category.id_comp, SSet.stdSimplex.isTerminalObj₀.hom_ext
      (simplicialJoinInr Δ[0] Δ[0] ≫ SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 Δ[0])]
  exact CategoryTheory.Functor.map_id _ _

set_option backward.isDefEq.respectTransparency false in
private theorem foldPointJoin_right (A : SSet.{u}) :
    simplicialJoinBifunctor.map (simplicialJoinInr A Δ[0] ×ₘ 𝟙 Δ[0]) ≫ foldPointJoin A =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ simplicialJoinInr A Δ[0] := by
  rw [foldPointJoin, ← Category.assoc]
  erw [simplicialJoinMapInr_comp_associator A Δ[0] Δ[0], simplicialJoinInr_naturality]
  rfl

private theorem foldPointJoin_apex (A : SSet.{u}) :
    simplicialJoinInr (simplicialJoin A (Δ[0] : SSet.{u})) Δ[0] ≫ foldPointJoin A =
      simplicialJoinInr A Δ[0] := by
  have h := congrArg (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ ·) (foldPointJoin_right A)
  rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, ← Category.assoc,
    SSet.stdSimplex.isTerminalObj₀.hom_ext
      (simplicialJoinInr Δ[0] Δ[0] ≫ SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 Δ[0]),
    Category.id_comp] at h
  exact h

private abbrev universalJoinMap {S : SSet.{u}} (y : S _⦋0⦌) :=
  (simplicialOvercategoryHomEquiv (point y) _ (𝟙 (O y))).val

private theorem actualIdentity_joinMap {S : SSet.{u}} (y : S _⦋0⦌) :
    (simplicialOvercategoryHomEquiv (point y) Δ[0] (actualPointOvercategoryIdentity y)).val =
      SSet.const y := by
  let adj := (simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})).homEquiv Δ[0] (Under.mk (point y))
  let f := adj.symm (SSet.const (pointOvercategoryIdentity y))
  have h := simplicialOvercategoryIsoShared_homEquiv (point y) (actualPointOvercategoryIdentity y)
  erw [actualPointOvercategoryIdentity_shared y] at h
  have h' := simplicialJoinUnderRight_homEquiv_app_right f (op ⦋0⦌)
    (SSet.stdSimplex.obj₀Equiv.symm 0)
  rw [show adj f = SSet.const (pointOvercategoryIdentity y) from Equiv.apply_symm_apply _ _] at h'
  have hv : SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm 0) = 𝟙 (Δ[0] : SSet.{u}) :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  erw [hv, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp] at h'
  have hv' : (SSet.const (X := Δ[0]) (pointOvercategoryIdentity y)).app (op ⦋0⦌)
      (SSet.stdSimplex.obj₀Equiv.symm 0) = pointOvercategoryIdentity y := by
    change (leftJoinExtensions (point y)).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
      (pointOvercategoryIdentity y) = pointOvercategoryIdentity y
    rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
    rfl
  erw [hv'] at h'
  exact h.symm.trans (h'.symm.trans (pointOvercategoryIdentity_right y))

private def pointOvercategoryCone {S : SSet.{u}} (y : S _⦋0⦌) :
    simplicialJoin (O y) (Δ[0] : SSet.{u}) ⟶ O y :=
  (simplicialOvercategoryHomEquiv (point y) _).symm
    ⟨foldPointJoin (O y) ≫ universalJoinMap y, by
      rw [← Category.assoc, foldPointJoin_apex]
      exact (simplicialOvercategoryHomEquiv (point y) _ (𝟙 (O y))).property⟩

private theorem pointOvercategoryCone_probe {S : SSet.{u}} (y : S _⦋0⦌) :
    (simplicialOvercategoryHomEquiv (point y) _ (pointOvercategoryCone y)).val =
      foldPointJoin (O y) ≫ universalJoinMap y := by
  rw [pointOvercategoryCone, Equiv.apply_symm_apply]

private theorem pointOvercategoryCone_zero {S : SSet.{u}} (y : S _⦋0⦌) :
    simplicialJoinInl (O y) Δ[0] ≫ pointOvercategoryCone y = 𝟙 (O y) := by
  apply (simplicialOvercategoryHomEquiv (point y) _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_naturality, pointOvercategoryCone_probe,
    ← Category.assoc, foldPointJoin_left, Category.id_comp]

private theorem pointOvercategoryCone_one {S : SSet.{u}} (y : S _⦋0⦌) :
    simplicialJoinInr (O y) Δ[0] ≫ pointOvercategoryCone y = actualPointOvercategoryIdentity y := by
  apply (simplicialOvercategoryHomEquiv (point y) _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_naturality, pointOvercategoryCone_probe,
    ← Category.assoc, foldPointJoin_right, Category.assoc, actualIdentity_joinMap]
  have h := (simplicialOvercategoryHomEquiv (point y) _ (𝟙 (O y))).property
  change simplicialJoinInr (O y) Δ[0] ≫ universalJoinMap y = point y at h
  rw [h, SSet.comp_const]

set_option backward.isDefEq.respectTransparency false in
private theorem pointOvercategoryCone_projection {S : SSet.{u}} (y : S _⦋0⦌) :
    pointOvercategoryCone y ≫ π y = universalJoinMap y := by
  rw [simplicialOvercategoryProjection_homEquiv, pointOvercategoryCone_probe, ← Category.assoc]
  rw [foldPointJoin, ← Category.assoc]
  erw [simplicialJoinInl_comp_associator (O y) Δ[0] Δ[0]]
  -- Restricting the collapse to the earlier two factors keeps the earlier point.
  erw [← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp,
    SSet.stdSimplex.isTerminalObj₀.hom_ext
      (simplicialJoinInl Δ[0] Δ[0] ≫ SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 Δ[0])]
  rw [← prod_id, CategoryTheory.Functor.map_id]
  exact Category.id_comp _

/-- The cylinder of the universal family of arrows to the specified point. -/
def pointOvercategoryArrowPrism {S : SSet.{u}} (y : S _⦋0⦌) :
    simplicialOvercategory (SSet.const y : Δ[0] ⟶ S) ⊗ Δ[1] ⟶ S :=
  appendPointPrism (O y) ≫ universalJoinMap y

/-- Pulling the universal prism back along any family gives precisely the
cylinder of its actual join extension. -/
theorem pointOvercategoryArrowPrism_probe {S B : SSet.{u}} (y : S _⦋0⦌)
    (b : B ⟶ simplicialOvercategory (SSet.const y : Δ[0] ⟶ S)) :
    (b ▷ Δ[1]) ≫ pointOvercategoryArrowPrism y =
      (lift (𝟙 B) (SSet.stdSimplex.isTerminalObj₀.from B) ▷ Δ[1]) ≫
        fatJoinCylinderComparison B Δ[0] ≫
          (simplicialOvercategoryHomEquiv (SSet.const y : Δ[0] ⟶ S) B b).val := by
  rw [pointOvercategoryArrowPrism, ← Category.assoc, appendPointPrism_naturality,
    Category.assoc, ← simplicialOvercategoryHomEquiv_naturality, Category.comp_id]
  exact Category.assoc _ _ _

private def pointOvercategoryContraction {S : SSet.{u}} (y : S _⦋0⦌) :
    O y ⊗ Δ[1] ⟶ O y := appendPointPrism (O y) ≫ pointOvercategoryCone y

private theorem pointOvercategoryContraction_zero {S : SSet.{u}} (y : S _⦋0⦌) :
    SSet.ι₀ ≫ pointOvercategoryContraction y = 𝟙 (O y) := by
  rw [pointOvercategoryContraction, ← Category.assoc, appendPointPrism_zero, pointOvercategoryCone_zero]

private theorem pointOvercategoryContraction_one {S : SSet.{u}} (y : S _⦋0⦌) :
    SSet.ι₁ ≫ pointOvercategoryContraction y =
      SSet.stdSimplex.isTerminalObj₀.from (O y) ≫ actualPointOvercategoryIdentity y := by
  rw [pointOvercategoryContraction, ← Category.assoc, appendPointPrism_one,
    Category.assoc, pointOvercategoryCone_one]

private theorem pointOvercategoryContraction_projection {S : SSet.{u}} (y : S _⦋0⦌) :
    pointOvercategoryContraction y ≫ π y = pointOvercategoryArrowPrism y := by
  rw [pointOvercategoryContraction, Category.assoc, pointOvercategoryCone_projection]
  rfl

/-- Restriction of the universal arrow prism at its source is the projection. -/
theorem pointOvercategoryArrowPrism_zero {S : SSet.{u}} (y : S _⦋0⦌) :
    SSet.ι₀ ≫ pointOvercategoryArrowPrism y =
      simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ S) := by
  rw [← pointOvercategoryContraction_projection, ← Category.assoc,
    pointOvercategoryContraction_zero, Category.id_comp]

/-- The universal arrow prism is constant at the specified point on its target. -/
theorem pointOvercategoryArrowPrism_one {S : SSet.{u}} (y : S _⦋0⦌) :
    SSet.ι₁ ≫ pointOvercategoryArrowPrism y = SSet.const y := by
  rw [← pointOvercategoryContraction_projection, ← Category.assoc,
    pointOvercategoryContraction_one, Category.assoc, actualPointOvercategoryIdentity_projection,
    SSet.comp_const]

/-- The total space pulled back over the actual overcategory of a point. -/
abbrev pointOvercategoryTotal {E S : SSet.{u}} (p : E ⟶ S) (y : S _⦋0⦌) :=
  pullback (simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ S)) p

/-- Include the fibre at the identity in the pullback over the point overcategory. -/
def pointOvercategoryIdentityInclusion {E S : SSet.{u}} (p : E ⟶ S) (y : S _⦋0⦌) :
    pullback (SSet.const y : Δ[0] ⟶ S) p ⟶ pointOvercategoryTotal p y :=
  ((Over.pullback p).map
    (Over.homMk (actualPointOvercategoryIdentity y) (actualPointOvercategoryIdentity_projection y) :
      Over.mk (point y) ⟶ Over.mk (π y))).left

private theorem pointOvercategoryIdentityInclusion_fst {E S : SSet.{u}}
    (p : E ⟶ S) (y : S _⦋0⦌) :
    pointOvercategoryIdentityInclusion p y ≫ pullback.fst (π y) p =
      pullback.fst (point y) p ≫ actualPointOvercategoryIdentity y :=
  pullback.lift_fst _ _ _

private theorem pointOvercategoryIdentityInclusion_snd {E S : SSet.{u}}
    (p : E ⟶ S) (y : S _⦋0⦌) :
    pointOvercategoryIdentityInclusion p y ≫ pullback.snd (π y) p = pullback.snd (point y) p :=
  pullback.lift_snd _ _ _

/-- A lift of the universal arrow family on a test object, with its
source prescribed by the given map into the pullback. -/
structure PointOvercategoryPrismLift {E S B : SSet.{u}} {p : E ⟶ S} {y : S _⦋0⦌}
    (b : B ⟶ pointOvercategoryTotal p y) where
  arrow : B ⊗ Δ[1] ⟶ E
  over : arrow ≫ p =
    ((b ≫ pullback.fst (simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ S)) p) ▷ Δ[1]) ≫
      pointOvercategoryArrowPrism y
  source : SSet.ι₀ ≫ arrow =
    b ≫ pullback.snd (simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ S)) p

/-- A left fibration lifts the universal arrow family with any prescribed
source. This also applies to families of lifts indexed by an arbitrary
simplicial set. -/
theorem nonempty_pointOvercategoryPrismLift {E S B : SSet.{u}} {p : E ⟶ S}
    (hp : leftFibrations p) {y : S _⦋0⦌} (b : B ⟶ pointOvercategoryTotal p y) :
    Nonempty (PointOvercategoryPrismLift b) := by
  let f := b ≫ pullback.fst (π y) p
  let g := b ≫ pullback.snd (π y) p
  let H := (f ▷ Δ[1]) ≫ pointOvercategoryArrowPrism y
  have sq : CommSq g SSet.ι₀ p H := ⟨by
    dsimp only [g, H, f]
    rw [SSet.ι₀_comp_assoc, pointOvercategoryArrowPrism_zero, Category.assoc,
      Category.assoc, pullback.condition]⟩
  obtain ⟨lift⟩ := ((leftAnodyneExtensions_initialCylinderEndpoint B p hp).sq_hasLift sq).exists_lift
  exact ⟨⟨lift.l, lift.fac_right, lift.fac_left⟩⟩

namespace PointOvercategoryPrismLift

variable {E S B : SSet.{u}} {p : E ⟶ S} {y : S _⦋0⦌} {b : B ⟶ pointOvercategoryTotal p y}
  (L : PointOvercategoryPrismLift b)

private theorem target_over : SSet.ι₁ ≫ L.arrow ≫ p = SSet.const y := by
  rw [L.over, SSet.ι₁_comp_assoc, pointOvercategoryArrowPrism_one, SSet.comp_const]

/-- The transported family, as a map into the actual terminal fibre. -/
def endpoint : B ⟶ pullback (SSet.const y : Δ[0] ⟶ S) p :=
  pullback.lift (SSet.stdSimplex.isTerminalObj₀.from B) (SSet.ι₁ ≫ L.arrow) (by
    rw [SSet.comp_const, Category.assoc, L.target_over])

/-- Forgetting the target label recovers the upper endpoint of the lift. -/
@[reassoc]
theorem endpoint_snd :
    L.endpoint ≫ pullback.snd (SSet.const y : Δ[0] ⟶ S) p = SSet.ι₁ ≫ L.arrow :=
  pullback.lift_snd _ _ _

private def overcategoryFamily : B ⊗ Δ[1] ⟶ pointOvercategoryTotal p y :=
  pullback.lift (((b ≫ pullback.fst (π y) p) ▷ Δ[1]) ≫ pointOvercategoryContraction y) L.arrow (by
    rw [Category.assoc, pointOvercategoryContraction_projection, L.over])

private theorem overcategoryFamily_zero : SSet.ι₀ ≫ L.overcategoryFamily = b := by
  apply pullback.hom_ext
  · rw [overcategoryFamily, Category.assoc, pullback.lift_fst, SSet.ι₀_comp_assoc,
      pointOvercategoryContraction_zero, Category.comp_id]
  · rw [overcategoryFamily, Category.assoc, pullback.lift_snd, L.source]

private theorem overcategoryFamily_one :
    SSet.ι₁ ≫ L.overcategoryFamily = L.endpoint ≫ pointOvercategoryIdentityInclusion p y := by
  apply pullback.hom_ext
  · rw [overcategoryFamily, Category.assoc, pullback.lift_fst, SSet.ι₁_comp_assoc,
      pointOvercategoryContraction_one, Category.assoc, Category.assoc,
      pointOvercategoryIdentityInclusion_fst, endpoint, pullback.lift_fst_assoc]
    have h : b ≫ pullback.fst (π y) p ≫ SSet.stdSimplex.isTerminalObj₀.from (O y) =
        SSet.stdSimplex.isTerminalObj₀.from B :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    simpa only [Category.assoc] using congrArg (· ≫ actualPointOvercategoryIdentity y) h
  · rw [overcategoryFamily, Category.assoc, pullback.lift_snd, Category.assoc,
      pointOvercategoryIdentityInclusion_snd, endpoint, pullback.lift_snd]

/-- The family included into the total space is homotopic to its transport
included through the identity fibre. -/
def homotopyToEndpoint :
    SSet.Homotopy b (L.endpoint ≫ pointOvercategoryIdentityInclusion p y) :=
  simplicialHomotopyOfCylinder L.overcategoryFamily L.overcategoryFamily_zero L.overcategoryFamily_one

end PointOvercategoryPrismLift

/-- The transpose of the actual pointed Yoneda map on total spaces. -/
def pointedMappingYonedaAdjoint (y : spaces.{u} _⦋0⦌) :
    pointOvercategoryTotal pointedSpacesProjection y ⟶ pointedSpaceFiber y :=
  ((mappingRightAdjunction pointedSpacesProjection).homEquiv
    (Over.mk (π y)) (pointedSpaceFiber y)).symm (pointedMappingYoneda y)

/-- At the representable identity the transpose is the identity of the
actual pointed fibre. -/
theorem pointedMappingYonedaAdjoint_identity (y : spaces.{u} _⦋0⦌) :
    pointOvercategoryIdentityInclusion pointedSpacesProjection y ≫ pointedMappingYonedaAdjoint y =
      𝟙 (pointedSpaceFiber y) := by
  let i : Over.mk (point y) ⟶ Over.mk (π y) :=
    Over.homMk (actualPointOvercategoryIdentity y) (actualPointOvercategoryIdentity_projection y)
  have h : i ≫ pointedMappingYoneda y = pointedMappingIdentity y := by
    exact Over.OverMorphism.ext (pointedMappingYoneda_identity y)
  rw [← pointedMappingIdentity_adjoint y, ← h]
  exact ((mappingRightAdjunction pointedSpacesProjection).homEquiv_naturality_left_symm
    i (pointedMappingYoneda y)).symm

/-- On any family of arrows, the actual Yoneda transpose is homotopic to
the endpoint of every lift of the universal prism with that source. -/
theorem pointedMappingYonedaAdjoint_homotopic_transport {B : SSet.{u + 1}} {y : spaces.{u} _⦋0⦌}
    {b : B ⟶ pointOvercategoryTotal pointedSpacesProjection y}
    (L : PointOvercategoryPrismLift b) :
    Nonempty (SSet.Homotopy (b ≫ pointedMappingYonedaAdjoint y) L.endpoint) := by
  simpa only [Category.assoc, pointedMappingYonedaAdjoint_identity, Category.comp_id] using
    KanHomotopyCategory.homotopy_postcomp L.homotopyToEndpoint (pointedMappingYonedaAdjoint y)

/-- The family consisting of a lifted point of `X` and a lifted map from
`X` to `Y`, in the total space over the point overcategory of `Y`. -/
def pointedMappingPrismFamily (X Y : KanCat.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj X.obj ⊗
        (SSet.uliftFunctor.{u + 1, u}).obj ((ihom X.obj).obj Y.obj) ⟶
      pointOvercategoryTotal pointedSpacesProjection (spaces.ofKan Y) :=
  (liftedSpaceToPointedFiber X ▷ _) ≫
    mappingRightFiberFamily pointedSpacesProjection (π (spaces.ofKan Y)) (point (spaces.ofKan X))
      (spacesInternalHomToRightMapping X Y)

/-- The base of the family is the prescribed right mapping-space family. -/
@[reassoc]
theorem pointedMappingPrismFamily_fst (X Y : KanCat.{u}) :
    pointedMappingPrismFamily X Y ≫
        pullback.fst (simplicialOvercategoryProjection (SSet.const (spaces.ofKan Y) : Δ[0] ⟶ spaces))
          pointedSpacesProjection =
      snd _ _ ≫ spacesInternalHomToRightMapping X Y ≫
        pullback.fst (simplicialOvercategoryProjection (SSet.const (spaces.ofKan Y) : Δ[0] ⟶ spaces))
          (SSet.const (spaces.ofKan X)) := by
  rw [pointedMappingPrismFamily, Category.assoc, mappingRightFiberFamily_fst, whiskerRight_snd_assoc]

/-- The total-space leg of the family is its chosen source point. -/
@[reassoc]
theorem pointedMappingPrismFamily_snd (X Y : KanCat.{u}) :
    pointedMappingPrismFamily X Y ≫
        pullback.snd (simplicialOvercategoryProjection (SSet.const (spaces.ofKan Y) : Δ[0] ⟶ spaces))
          pointedSpacesProjection =
      fst _ _ ≫ liftedSpaceToPointedFiber X ≫
        pullback.snd (SSet.const (spaces.ofKan X) : Δ[0] ⟶ spaces) pointedSpacesProjection := by
  rw [pointedMappingPrismFamily, Category.assoc, mappingRightFiberFamily_snd, whiskerRight_fst_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The uncurried normalized fibre map evaluates the total-space transpose
on the actual family of lifted points and maps. -/
theorem pointedMappingYonedaFiberMap_uncurry (X Y : KanCat.{u}) :
    uncurry (spacesInternalHomToRightMapping X Y ≫ pointedMappingYonedaFiberMap X Y ≫
      pointedMappingFiberRestrict X Y) =
    pointedMappingPrismFamily X Y ≫ pointedMappingYonedaAdjoint (spaces.ofKan Y) := by
  rw [pointedMappingFiberRestrict_eq, pointedMappingYonedaFiberMap, pointedMappingPrismFamily,
    pointedMappingYonedaAdjoint, ← Category.assoc, ← Category.assoc,
    uncurry_pre_app]
  simp only [Category.assoc]
  exact congrArg ((liftedSpaceToPointedFiber X ▷ _) ≫ ·)
    (mappingRightFibrationFiberIso_uncurry pointedSpacesProjection (π (spaces.ofKan Y))
      (point (spaces.ofKan X)) (pointedMappingYoneda (spaces.ofKan Y)) (spacesInternalHomToRightMapping X Y))

/-- On the lifted point and map parameters, the uncurried normalized
Yoneda fibre map is homotopic to the endpoint of every prescribed lift. -/
theorem pointedMappingYonedaFiberMap_uncurry_homotopic_transport (X Y : KanCat.{u})
    (L : PointOvercategoryPrismLift (pointedMappingPrismFamily X Y)) :
    Nonempty (SSet.Homotopy
      (uncurry (spacesInternalHomToRightMapping X Y ≫ pointedMappingYonedaFiberMap X Y ≫
        pointedMappingFiberRestrict X Y)) L.endpoint) := by
  rw [pointedMappingYonedaFiberMap_uncurry]
  exact pointedMappingYonedaAdjoint_homotopic_transport L

private def curryHomotopy {A T Y : SSet.{u}} {f g : A ⊗ T ⟶ Y}
    (H : SSet.Homotopy f g) : SSet.Homotopy (curry f) (curry g) :=
  simplicialHomotopyOfCylinder (curry ((α_ A T Δ[1]).inv ≫ H.h))
    (by
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← Category.assoc]
      exact H.h₀)
    (by
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← Category.assoc]
      exact H.h₁)

/-- It suffices to compute the endpoint of a lift of the universal arrow
prism as enriched evaluation on the lifted point and map parameters. -/
theorem pointedMappingYonedaFiberMap_inverse_of_transport (X Y : KanCat.{u})
    (L : PointOvercategoryPrismLift (pointedMappingPrismFamily X Y))
    (H : SSet.Homotopy L.endpoint (uncurry (pointedMappingFiberPostcompose X Y))) :
    HasSimplicialHomotopyInverse (pointedMappingYonedaFiberMap X Y) := by
  let := pointedSpaceFiber_kan (spaces.ofKan Y)
  obtain ⟨K⟩ := pointedMappingYonedaFiberMap_uncurry_homotopic_transport X Y L
  have h := ((equivalence_simplicialHomotopy _ _).trans
    ⟨curryHomotopy K⟩ ⟨curryHomotopy H⟩)
  rw [curry_uncurry, curry_uncurry] at h
  obtain ⟨h⟩ := h
  exact pointedMappingYonedaFiberMap_inverse_of_evaluation X Y h

end

end HigherToposTheory
