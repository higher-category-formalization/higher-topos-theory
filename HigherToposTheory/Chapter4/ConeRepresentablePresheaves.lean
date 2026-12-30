module

public import HigherToposTheory.Chapter4.StrictEnrichedCoconeHomPresheaf
public import HigherToposTheory.Chapter1.CoherentRealizationOpposite

/-!
# The covariant representables of the original cocone

In the proof of HTT Theorem 4.2.4.1 the strict cocone is sent to a cone on the
covariant representables. Evaluation at a test object uses the original
enriched Hom and precomposition with the original leg.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory MonoidalCategory Opposite SSet
open HigherToposTheory.NativeCoherentOpposite (O)
open scoped Simplicial

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

variable {C : SmallSimplicialCategory.{u}}

local instance (priority := 2000) coneRepresentableEnrichment : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

local instance (priority := 2000) coneRepresentableOrdinaryEnrichment : EnrichedOrdinaryCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

/-- The original covariant representable, presented as a presheaf on the
opposite simplicial category. -/
@[expose] def coneCovariantRepresentable (x : C) : SimplicialPresheaf (O C) :=
  enrichedHomPresheaf (𝟙 (O C)) (op x)

/-- Evaluation of the covariant representable is the literal original Hom. -/
theorem coneCovariantRepresentable_value (x y : C) :
    (coneCovariantRepresentable x).value (op y) = (x ⟶[SSet.{u}] y) := rfl

private def representablePrecomp {x y : C} (p : 𝟙_ SSet.{u} ⟶ (x ⟶[SSet.{u}] y)) (z : O C) :
    (coneCovariantRepresentable y).value z ⟶ (coneCovariantRepresentable x).value z :=
  eHomWhiskerRight SSet.{u} (ForgetEnrichment.homOf SSet.{u} p)
    (ForgetEnrichment.of SSet.{u} z.unop)

private theorem representablePrecomp_action {x y : C}
    (p : 𝟙_ SSet.{u} ⟶ (x ⟶[SSet.{u}] y)) (a b : O C) :
    (coneCovariantRepresentable y).action a b ≫ representablePrecomp p a =
      (a ⟶[SSet.{u}] b) ◁ representablePrecomp p b ≫ (coneCovariantRepresentable x).action a b := by
  change (enrichedHomPresheaf (𝟙 (O C)) (op y)).action a b ≫ representablePrecomp p a =
    (a ⟶[SSet.{u}] b) ◁ representablePrecomp p b ≫
      (enrichedHomPresheaf (𝟙 (O C)) (op x)).action a b
  rw [enrichedHomPresheaf_action, enrichedHomPresheaf_action]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨f, g⟩
  change (eComp SSet.{u} x y a.unop).app n
      ((p.app n PUnit.unit), (eComp SSet.{u} y b.unop a.unop).app n (g, f)) =
    (eComp SSet.{u} x b.unop a.unop).app n
      ((eComp SSet.{u} x y b.unop).app n (p.app n PUnit.unit, g), f)
  exact (ConcreteCategory.congr_hom (congr_app (e_assoc SSet.{u} x y b.unop a.unop) n)
    ⟨p.app n PUnit.unit, g, f⟩).symm

/-- The transformation of covariant representables associated to the
specified enriched point, with the contravariance in its label. -/
def coneCovariantRepresentableMap {x y : C} (p : 𝟙_ SSet.{u} ⟶ (x ⟶[SSet.{u}] y)) :
    (coneCovariantRepresentable y).Transformation (coneCovariantRepresentable x) :=
  SimplicialPresheaf.Transformation.ofAction (representablePrecomp p) (representablePrecomp_action p)

/-- Evaluation of the transformation precomposes with that very point. -/
theorem coneCovariantRepresentableMap_value {x y : C} (p : 𝟙_ SSet.{u} ⟶ (x ⟶[SSet.{u}] y))
    (z : C) :
    (coneCovariantRepresentableMap p).mapValue (op z) =
      eHomWhiskerRight SSet.{u} (ForgetEnrichment.homOf SSet.{u} p)
        (ForgetEnrichment.of SSet.{u} z) :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _

variable {I A : Type u} [SmallCategory I] [SmallCategory A]
  [SimplicialCategory I] [SimplicialCategory A]
  {F : EnrichedFunctor SSet.{u} I A} (c : StrictEnrichedCocone F)

/-- The leg of the representable cone is the transformation induced by the
original leg of the supplied strict enriched cocone. -/
def StrictEnrichedCocone.representableLeg (i : I) :
    (coneCovariantRepresentable (C := EnrichedCat.of SSet.{u} A) c.pt).Transformation
      (coneCovariantRepresentable (C := EnrichedCat.of SSet.{u} A) (F.obj i)) :=
  coneCovariantRepresentableMap (C := EnrichedCat.of SSet.{u} A) (c.leg i)

/-- At each original test object the representable leg agrees with the Hom
cone in the native homotopy-colimit test. -/
theorem StrictEnrichedCocone.representableLeg_value (i : I) (W : A) :
    (c.representableLeg i).mapValue (op W) = c.homConeComponent W i := by
  unfold representableLeg homConeComponent
  rw [coneCovariantRepresentableMap_value (C := EnrichedCat.of SSet.{u} A)]
  simp only [eHomWhiskerRight, Equiv.apply_symm_apply]
  rfl

end

end HigherToposTheory
