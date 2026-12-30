module

public import HigherToposTheory.Chapter7.WielandSieveFactorization
public import HigherToposTheory.Chapter7.WielandFiniteSite
public import HigherToposTheory.Chapter7.CoherentSpaceSheaves
public import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.CofinalityColimitCharacterization
import Mathlib.CategoryTheory.Adjunction.Comma

/-! # Limit restriction along composition of sieve factorizations

A cone on eligible probes is limiting exactly when its pullback along
composition is limiting. The universe-lifted statement applies to the
Book's infinity-category of spaces. For the finite Wieland site the original
cone on all probes restricts along the smaller sieve on one side of the
comparison and along sieve enlargement followed by composition on the other. -/

public section

open CategoryTheory SSet
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.SieveFactorization

universe u

variable {C D : Type u} [SmallCategory C] [SmallCategory D]
    (i : C ⥤ D) {X : D} (R : Sieve X)

local notation "Eligible" => ObjectProperty.FullSubcategory (fun a : CostructuredArrow i X ↦ R (Comma.hom a))

/-- For each eligible arrow, its identity factorization supplies the initial
object in the structured-arrow category testing cofinality. -/
theorem totalCompose_cofinal : IsCofinal (nerveMap (totalCompose i R)) := by
  apply (isCofinal_nerveMap_iff _).2
  intro a
  exact isWeaklyContractible_nerve_of_isInitial (mkInitialOfLeftAdjoint _ (totalAdj i R) a)

private theorem cofinal_double_op {A B : SSet.{u}} {f : A ⟶ B} (hf : IsCofinal f) :
    IsCofinal (SSet.opFunctor.map (SSet.opFunctor.map f)) := by
  let e := SSet.opFunctorCompOpFunctorIso
  have h : SSet.opFunctor.map (SSet.opFunctor.map f) = (e.app A).hom ≫ f ≫ (e.app B).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact e.hom.naturality f
  rw [h]
  exact (isCofinal_of_isIso (e.app A).hom).comp (hf.comp (isCofinal_of_isIso (e.app B).inv))

/-- Reindex a cone on the opposite nerve of eligible arrows by the
opposite of the map that composes each factorization. -/
theorem limit_restrict_iff {K : SSet.{u}} [K.Quasicategory]
    (c : simplicialLeftCone (nerve Eligible).op ⟶ K) :
    IsLimitDiagram c ↔ IsLimitDiagram (simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.opFunctor.map (nerveMap (totalCompose i R))) ≫ c) :=
  isLimitDiagram_restrict_iff_of_op_cofinal (cofinal_double_op (totalCompose_cofinal i R)) c

/-- Map of left cones induced by a functor of ordinary indices, after passing
to opposite nerves and lifting to the universe of space-valued diagrams. -/
noncomputable abbrev liftedConeMap {A B : Type u} [SmallCategory A] [SmallCategory B] (f : A ⥤ B) :
    simplicialLeftCone ((SSet.uliftFunctor.{u+1,u}).obj (nerve A).op) ⟶
      simplicialLeftCone ((SSet.uliftFunctor.{u+1,u}).obj (nerve B).op) :=
  simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u+1}) ×ₘ
    SSet.uliftFunctor.{u+1,u}.map (SSet.opFunctor.map (nerveMap f)))

set_option backward.isDefEq.respectTransparency false in
@[reassoc] theorem liftedConeMap_comp {A B E : Type u}
    [SmallCategory A] [SmallCategory B] [SmallCategory E] (f : A ⥤ B) (g : B ⥤ E) :
    liftedConeMap (f ⋙ g) = liftedConeMap f ≫ liftedConeMap g := by
  unfold liftedConeMap
  rw [← simplicialJoinBifunctor.map_comp]
  apply congrArg simplicialJoinBifunctor.map
  apply Prod.ext
  · exact (Category.id_comp _).symm
  · change SSet.uliftFunctor.map (SSet.opFunctor.map (nerveMap f ≫ nerveMap g)) = _
    rw [SSet.opFunctor.map_comp, SSet.uliftFunctor.map_comp]
    rfl

/-- Cofinality of an ordinary nerve map tests cones after opposite and universe lift. -/
theorem liftedConeMap_limit_iff {A B : Type u} [SmallCategory A] [SmallCategory B]
    (f : A ⥤ B) (hf : IsCofinal (nerveMap f)) {K : SSet.{u+1}} [K.Quasicategory]
    (c : simplicialLeftCone ((SSet.uliftFunctor.{u+1,u}).obj (nerve B).op) ⟶ K) :
    IsLimitDiagram c ↔ IsLimitDiagram (liftedConeMap f ≫ c) := by
  apply isLimitDiagram_restrict_iff_of_op_cofinal
  exact (isCofinal_cofinalLift_iff _).2 (cofinal_double_op hf)

/-- Reindex the lifted opposite-nerve cone, in particular when its target is
the infinity-category of spaces in the original universe. -/
theorem lifted_limit_restrict_iff {K : SSet.{u+1}} [K.Quasicategory]
    (c : simplicialLeftCone ((SSet.uliftFunctor.{u+1,u}).obj (nerve Eligible).op) ⟶ K) :
    IsLimitDiagram c ↔ IsLimitDiagram (simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{u+1}) ×ₘ SSet.uliftFunctor.{u+1,u}.map
        (SSet.opFunctor.map (nerveMap (totalCompose i R)))) ≫ c) :=
  liftedConeMap_limit_iff _ (totalCompose_cofinal i R) c

set_option backward.isDefEq.respectTransparency false in
/-- A cone on probes eligible for a larger sieve may be tested on the smaller
sieve by first enlarging its factorizations and then composing. -/
theorem lifted_inclusion_limit_iff {R S : Sieve X} (h : R ≤ S)
    {K : SSet.{u+1}} [K.Quasicategory]
    (c : simplicialLeftCone ((SSet.uliftFunctor.{u+1,u}).obj
      (nerve (ObjectProperty.FullSubcategory (fun a : CostructuredArrow i X ↦ S a.hom))).op) ⟶ K) :
    IsLimitDiagram (liftedConeMap (eligibleInclusion i h) ≫ c) ↔
      IsLimitDiagram (liftedConeMap (totalInclusion i h ⋙ totalCompose i S) ≫ c) := by
  rw [totalCompose_inclusion, liftedConeMap_comp (totalCompose i R) (eligibleInclusion i h),
    Category.assoc (liftedConeMap (totalCompose i R)) (liftedConeMap (eligibleInclusion i h)) c]
  exact lifted_limit_restrict_iff i R _

/-- A diagram on probes has the same restriction whether we compose the
factorizations first or project directly from the total category. -/
theorem lifted_probeDiagram {K : SSet.{u+1}}
    (F : (SSet.uliftFunctor.{u+1,u}).obj (nerve C).op ⟶ K) :
    SSet.uliftFunctor.{u+1,u}.map (SSet.opFunctor.map (nerveMap (totalCompose i R))) ≫
        SSet.uliftFunctor.{u+1,u}.map (SSet.opFunctor.map
          (nerveMap (ObjectProperty.ι (fun a : CostructuredArrow i X ↦ R a.hom) ⋙
            CostructuredArrow.proj i X))) ≫ F =
      SSet.uliftFunctor.{u+1,u}.map (SSet.opFunctor.map (nerveMap (totalProj i R))) ≫ F := by
  rw [← Category.assoc, ← SSet.uliftFunctor.map_comp, ← SSet.opFunctor.map_comp]
  exact congrArg (fun f ↦ SSet.uliftFunctor.{u+1,u}.map (SSet.opFunctor.map (nerveMap f)) ≫ F)
    (totalCompose_proj i R)

end HigherToposTheory.SieveFactorization

namespace HigherToposTheory.WielandProfiniteSite

open SieveFactorization

variable {p : ℕ} [Fact p.Prime] {X : FiniteSite p} (R : Sieve X)

local notation "I" => orbitInclusion p

set_option backward.isDefEq.respectTransparency false in
/-- Given a space-valued cone on all the orbit probes of X, its restriction to R
is limiting iff it is limiting after enlarging the R-factorizations to top
and composing there. Both sides use the original cone and its actual arrows. -/
theorem orbitProbeCone_limit_iff_total
    (c : simplicialLeftCone ((SSet.uliftFunctor.{1,0}).obj (nerve (CostructuredArrow I X)).op) ⟶
      spaces.{0}) :
    IsLimitDiagram (liftedConeMap (ObjectProperty.ι (fun a : CostructuredArrow I X ↦ R a.hom)) ≫ c) ↔
      IsLimitDiagram (liftedConeMap (totalInclusion I (show R ≤ ⊤ from le_top)) ≫
        liftedConeMap (totalCompose I (⊤ : Sieve X) ⋙
          ObjectProperty.ι (fun a : CostructuredArrow I X ↦ (⊤ : Sieve X) a.hom)) ≫ c) := by
  let h : R ≤ ⊤ := le_top
  let forgetTop := ObjectProperty.ι (fun a : CostructuredArrow I X ↦ (⊤ : Sieve X) a.hom)
  have hc := lifted_inclusion_limit_iff I h (liftedConeMap forgetTop ≫ c)
  rw [← liftedConeMap_comp_assoc (eligibleInclusion I h) forgetTop,
    liftedConeMap_comp_assoc (totalInclusion I h) (totalCompose I ⊤),
    ← liftedConeMap_comp_assoc (totalCompose I ⊤) forgetTop] at hc
  exact hc

end HigherToposTheory.WielandProfiniteSite
