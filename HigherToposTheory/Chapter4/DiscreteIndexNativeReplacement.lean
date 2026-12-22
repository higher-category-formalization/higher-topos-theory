module

public import HigherToposTheory.Chapter4.DiscreteIndexEnrichedDiagrams
public import HigherToposTheory.Chapter4.StrictEnrichedCoconeHomPresheaf
public import HigherToposTheory.Chapter1.HomotopyLimitRestriction
public import HigherToposTheory.Chapter2.CoherentDiagramKanReplacement
import all HigherToposTheory.Chapter1.EnrichedNaturalTransformations
import all HigherToposTheory.Chapter2.OrdinaryCoherentBase
import all HigherToposTheory.Chapter4.StrictSimplicialPresheafLimit

/-!
# Injective replacements on the raised discrete simplicial index

The ordinary diagrams here are on the *original* opposite index, but their
values are in the universe of the raised enrichment.  Restricting the action
along ordinary arrows retains the lifting problem and the strict limit legs.
-/

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.DiscreteIndex

noncomputable section

open SimplicialPresheaf StrictEnrichedCocone

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u v

variable {I : Type u} [SmallCategory I]

public abbrev raisedIndex (I : Type u) [SmallCategory I] :=
  discreteSimplicialCategory (Cat.of (AsSmall.{v} I))

/-- Restrict the actual action along arrows of the original index. -/
@[expose] public def ordinaryPresheaf (P : SimplicialPresheaf (raisedIndex.{u,v} I)) : Iᵒᵖ ⥤ SSet.{max u v} where
  obj i := P.value (AsSmall.up.{u,u,v}.obj i.unop)
  map {i j} f := (λ_ _).inv ≫
    point (I := AsSmall.{v} I) (x := AsSmall.up.obj j.unop) (y := AsSmall.up.obj i.unop)
      (AsSmall.up.map f.unop) ▷ P.value (AsSmall.up.{u,u,v}.obj i.unop) ≫
    P.action (AsSmall.up.{u,u,v}.obj j.unop) (AsSmall.up.{u,u,v}.obj i.unop)
  map_id i := P.action_id (AsSmall.up.{u,u,v}.obj i.unop)
  map_comp {i j k} f g := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro t
    exact ConcreteCategory.congr_hom (congr_app (P.action_comp (AsSmall.up.{u,u,v}.obj k.unop)
      (AsSmall.up.{u,u,v}.obj j.unop) (AsSmall.up.{u,u,v}.obj i.unop)) d)
        ⟨AsSmall.up.{u,u,v}.map g.unop, AsSmall.up.{u,u,v}.map f.unop, t⟩

private def ordinaryMap {P Q : SimplicialPresheaf (raisedIndex.{u,v} I)} (a : P.Transformation Q) :
    ordinaryPresheaf P ⟶ ordinaryPresheaf Q where
  app i := Transformation.mapValue (F := P) (G := Q) a (AsSmall.up.{u,u,v}.obj i.unop)
  naturality i j f := by
    simp only [ordinaryPresheaf, Category.assoc]
    rw [Transformation.action_naturality (F := P) (G := Q) a]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro t
    rfl

@[expose] public def presheafAction (R : Iᵒᵖ ⥤ SSet.{max u v}) (x y : raisedIndex.{u,v} I) :
    (x ⟶[SSet.{max u v}] y) ⊗ R.obj (op (AsSmall.down.obj y)) ⟶ R.obj (op (AsSmall.down.obj x)) where
  app d := ↾fun t ↦ (R.map (AsSmall.down.map t.1).op).app d t.2
  naturality d e α := by
    apply ConcreteCategory.hom_ext
    rintro ⟨f, t⟩
    change ((R.map (AsSmall.down.map ((x ⟶[SSet.{max u v}] y).map α f)).op).app e _) = _
    rw [restrict α]
    exact (ConcreteCategory.congr_hom ((R.map (AsSmall.down.map f).op).naturality α) t)

/-- Enrich the ordinary replacement diagram with its literal action. -/
@[expose] public def nativePresheaf (R : Iᵒᵖ ⥤ SSet.{max u v}) : SimplicialPresheaf (raisedIndex.{u,v} I) :=
  ofAction (fun x ↦ R.obj (op (AsSmall.down.obj x))) (presheafAction R) (fun x ↦ by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro t
    exact ConcreteCategory.congr_hom (congr_app (R.map_id (op (AsSmall.down.obj x))) d) t) (fun x y z ↦ by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨f, g, t⟩
    exact ConcreteCategory.congr_hom (congr_app
      (R.map_comp (AsSmall.down.map g).op (AsSmall.down.map f).op) d) t)

private theorem native_action (R : Iᵒᵖ ⥤ SSet.{max u v}) (x y : raisedIndex.{u,v} I) :
    (nativePresheaf R).action x y = presheafAction R x y := ofAction_action _ _ _ _ _ _

/-- The original objectwise maps, natural in all degrees of the discrete enrichment. -/
public def nativeMap {P : SimplicialPresheaf (raisedIndex.{u,v} I)} {R : Iᵒᵖ ⥤ SSet.{max u v}}
    (a : ordinaryPresheaf P ⟶ R) :
    P.Transformation (nativePresheaf R) :=
  Transformation.ofAction (fun x ↦ a.app (op (AsSmall.down.obj x))) (fun x y ↦ by
    rw [native_action]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨f, t⟩
    exact ConcreteCategory.congr_hom (congr_app (a.naturality (AsSmall.down.map f).op) d) t)

public theorem nativeMap_value {P : SimplicialPresheaf (raisedIndex.{u,v} I)} {R : Iᵒᵖ ⥤ SSet.{max u v}}
    (a : ordinaryPresheaf P ⟶ R) (x : raisedIndex.{u,v} I) :
    (nativeMap a).mapValue x = a.app (op (AsSmall.down.obj x)) :=
  Transformation.mapValue_ofAction _ _ _

private def ordinaryNativeIso (R : Iᵒᵖ ⥤ SSet.{max u v}) :
    ordinaryPresheaf (nativePresheaf.{u,v} R) ≅ R :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {i j} f ↦ by
    simp only [Iso.refl_hom, Category.id_comp, Category.comp_id, ordinaryPresheaf, native_action]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro t
    rfl)

private def projections (R : Iᵒᵖ ⥤ SSet.{max u v}) : Cone R where
  pt := strictLimit (nativePresheaf.{u,v} R)
  π :=
    { app i := strictLimitProjection (P := nativePresheaf.{u,v} R) (AsSmall.up.obj i.unop)
      naturality := by
        intro i j f
        have h := (strictLimitCone (nativePresheaf.{u,v} R)).compatibility
          (AsSmall.up.obj j.unop) (AsSmall.up.obj i.unop)
        rw [native_action] at h
        apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        intro t
        exact (ConcreteCategory.congr_hom (congr_app h d) ⟨AsSmall.up.{u,u,v}.map f.unop, t⟩).symm }

private def strictFamily {R : Iᵒᵖ ⥤ SSet.{max u v}} (c : Cone R) :
    StrictCone (nativePresheaf.{u,v} R) c.pt where
  leg x := c.π.app (op (AsSmall.down.obj x))
  compatibility x y := by
    rw [native_action]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨f, t⟩
    exact ConcreteCategory.congr_hom (congr_app (c.w (AsSmall.down.map f).op) d) t

private def projectionsLimit (R : Iᵒᵖ ⥤ SSet.{max u v}) : IsLimit (projections.{u,v} R) where
  lift c := (strictFamily.{u,v} c).lift
  fac c i := StrictCone.lift_projection (strictFamily.{u,v} c) (AsSmall.up.obj i.unop)
  uniq c f h := by
    apply strictLimit_hom_ext
    intro x
    rw [StrictCone.lift_projection]
    exact h (op (AsSmall.down.obj x))

/-- The strict enriched limit computes the ordinary limit, compatibly with
all the original projections. -/
public def nativeLimitIso (R : Iᵒᵖ ⥤ SSet.{max u v}) [HasLimit R] :
    limit R ≅ strictLimit (nativePresheaf.{u,v} R) :=
  (limit.isLimit R).conePointUniqueUpToIso (projectionsLimit R)

public theorem nativeLimitIso_projection (R : Iᵒᵖ ⥤ SSet.{max u v}) [HasLimit R]
    (x : raisedIndex.{u,v} I) : (nativeLimitIso.{u,v} R).hom ≫ strictLimitProjection x =
      limit.π R (op (AsSmall.down.obj x)) :=
  (projectionsLimit R).fac (limit.cone R) (op (AsSmall.down.obj x))

open EnrichedFunctorCategory (component component_comp ordinaryComponent_ext homEquivBraidedUnit)

local instance (priority := 2000) ordinarySelf :
    EnrichedOrdinaryCategory SSet.{u} SSet.{u} := enrichedOrdinaryCategorySelf _
local instance (priority := 2000) enrichedSelf :
    EnrichedCategory SSet.{u} SSet.{u} := enrichedCategorySelf _
open scoped SSet.modelCategoryQuillen
attribute [local instance] kanQuillenModelCategory

private abbrev nativeObj (R : Iᵒᵖ ⥤ SSet.{max u v}) : Presheaves (raisedIndex.{u,v} I) :=
  EnrichedFunctorCategory.of (nativePresheaf.{u,v} R)

private abbrev restrictMap {P Q : Presheaves (raisedIndex.{u,v} I)} (f : P ⟶ Q) :=
  ordinaryMap (P := P.toEnrichedFunctor) (Q := Q.toEnrichedFunctor) (homEquivBraidedUnit _ _ f)

private theorem restrictMap_app {P Q : Presheaves (raisedIndex.{u,v} I)} (f : P ⟶ Q) (i : Iᵒᵖ) :
    (restrictMap f).app i = component f (op (AsSmall.up.obj i.unop)) := rfl

private def extendMap {P : Presheaves (raisedIndex.{u,v} I)} {R : Iᵒᵖ ⥤ SSet.{max u v}}
    (a : ordinaryPresheaf P.toEnrichedFunctor ⟶ R) : P ⟶ nativeObj.{u,v} R :=
  (homEquivBraidedUnit _ _).symm (nativeMap a)

private theorem extendMap_component {P : Presheaves (raisedIndex.{u,v} I)} {R : Iᵒᵖ ⥤ SSet.{max u v}}
    (a : ordinaryPresheaf P.toEnrichedFunctor ⟶ R) (x : (raisedIndex.{u,v} I)ᵒᵖ) :
    component (extendMap a) x = a.app (op (AsSmall.down.obj x.unop)) := by
  change Transformation.mapValue (F := P.toEnrichedFunctor) (G := nativePresheaf.{u,v} R)
    (homEquivBraidedUnit P (nativeObj.{u,v} R) (extendMap a)) x.unop = _
  erw [extendMap, Equiv.apply_symm_apply, nativeMap_value]

variable [HasTerminal (Presheaves (raisedIndex.{u,v} I))]

private theorem native_fibrant {R : Iᵒᵖ ⥤ SSet.{max u v}} (hR : IsInjectivelyFibrant R) :
    EnrichedFunctorCategory.injectiveFibrations (terminal.from (nativeObj.{u,v} R)) := by
  intro X Y i hi
  constructor
  intro a b _
  let T := Functor.isTerminalConst Iᵒᵖ (terminalIsTerminal (C := SSet.{max u v}))
  let a' := restrictMap a ≫ (ordinaryNativeIso.{u,v} R).hom
  have h : HasLiftingProperty (restrictMap i) (T.from R) := hR _
    ⟨fun j ↦ hi.1 (op (AsSmall.up.obj j.unop)), fun j ↦ hi.2 (op (AsSmall.up.obj j.unop))⟩
  have sq : CommSq a' (restrictMap i) (T.from R) (T.from _) := ⟨T.hom_ext _ _⟩
  let := h.sq_hasLift sq
  refine ⟨⟨{ l := extendMap sq.lift, fac_left := ?_, fac_right := terminalIsTerminal.hom_ext _ _ }⟩⟩
  apply ordinaryComponent_ext
  intro x
  rw [component_comp, extendMap_component]
  have he := NatTrans.congr_app sq.fac_left (op (AsSmall.down.obj x.unop))
  simp only [a', NatTrans.comp_app, restrictMap_app, ordinaryNativeIso, NatIso.ofComponents_hom_app,
    Iso.refl_hom] at he
  exact he

/-- Native injective replacement obtained by extending the actual ordinary
replacement. The lifting property here is in the large simplicial universe. -/
public def nativeReplacement {P : SimplicialPresheaf (raisedIndex.{u,v} I)}
    (R : InjectiveFibrantReplacement (ordinaryPresheaf P)) : InjectivePresheafReplacement P where
  diagram := nativePresheaf R.diagram
  hom := nativeMap R.hom
  weakEquivalence x := by
    rw [nativeMap_value]
    exact R.weakEquivalence (op (AsSmall.down.obj x))
  fibrant := native_fibrant R.fibrant

variable {P : SimplicialPresheaf (raisedIndex.{u,v} I)} {K : SSet.{max u v}}

/-- Restrict a strict family without changing the apex or any leg. -/
@[expose] public def ordinaryCone (c : StrictCone P K) : Cone (ordinaryPresheaf P) where
  pt := K
  π :=
    { app i := c.leg (AsSmall.up.obj i.unop)
      naturality := by
        intro i j f
        apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        intro t
        exact (ConcreteCategory.congr_hom (congr_app (c.compatibility
          (AsSmall.up.{u,u,v}.obj j.unop) (AsSmall.up.{u,u,v}.obj i.unop)) d)
          ⟨AsSmall.up.{u,u,v}.map f.unop, t⟩).symm }

omit [HasTerminal (Presheaves (raisedIndex.{u,v} I))] in
/-- The ordinary and native comparisons agree on the nose after changing
only the chosen model for the limit of the replacement. -/
public theorem nativeComparison_eq (c : StrictCone P K)
    (R : InjectiveFibrantReplacement (ordinaryPresheaf P)) [HasLimit R.diagram] :
    (c.map (nativeMap R.hom)).lift =
      R.comparison (ordinaryCone c) ≫ (nativeLimitIso.{u,v} R.diagram).hom := by
  apply strictLimit_hom_ext
  intro x
  rw [StrictCone.lift_projection, StrictCone.map_leg, nativeMap_value, Category.assoc,
    nativeLimitIso_projection, InjectiveFibrantReplacement.comparison, limit.lift_π]
  rfl

/-- The ordinary opposite-index test in the value universe suffices for the
native enriched comparison. No fibrancy claim is moved between universes. -/
public theorem nativeComparison_of_isHomotopyLimit [HasLimitsOfShape Iᵒᵖ SSet.{max u v}]
    (c : StrictCone P K) (h : IsHomotopyLimit (ordinaryCone c)) :
    ∃ R : InjectivePresheafReplacement P, simplicialGeometricWeakEquivalences (c.map R.hom).lift := by
  obtain ⟨R, hR⟩ := h
  refine ⟨nativeReplacement R, ?_⟩
  change simplicialGeometricWeakEquivalences (c.map (nativeMap R.hom)).lift
  rw [nativeComparison_eq]
  exact (weakEquivalence_iff _).1 (inferInstance : WeakEquivalence
    (R.comparison (ordinaryCone c) ≫ (nativeLimitIso.{u,v} R.diagram).hom))

end

end HigherToposTheory.DiscreteIndex
