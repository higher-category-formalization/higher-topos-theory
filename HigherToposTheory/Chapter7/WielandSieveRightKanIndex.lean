module

public import HigherToposTheory.Chapter7.WielandRestrictedSieveIndices
public import HigherToposTheory.Chapter7.WielandSieveFactorization
public import HigherToposTheory.Chapter6.OrdinaryPresheafDensityCone
public import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
public import HigherToposTheory.Chapter3.LeftConeClassifierReduction
public import HigherToposTheory.Chapter4.FiniteProductDiagrams
public import HigherToposTheory.Chapter6.ConnectivityUniverseLift
public import Mathlib.CategoryTheory.Adjunction.Comma
public import Mathlib.CategoryTheory.Adjunction.Opposites
public import Mathlib.CategoryTheory.Limits.Final
import HigherToposTheory.Chapter7.WielandSieveFactorizationLimits

/-! # The iterated right Kan index of a Wieland sieve

For the finite-action presentation of [HTT Warning 7.2.2.31](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754)
(April 2017, printed p. 736), a sieve arrow with domain `Y` indexes the
right Kan value at `Y`. An orbit probe of `Y` in that value gives a
factorization `i(U) ⟶ Y ⟶ X`. Composition lands in the restricted sieve.
Before taking opposites, its left adjoint uses the identity first factor. -/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.OrdinaryPresheafDensity (elementSource Index siteVertex)
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.WielandProfiniteSite.SieveComponents

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {p : ℕ} [Fact p.Prime] {X : FiniteSite p} (R : Sieve X)

/-- The forward index of pairs consisting of a sieve arrow and an orbit probe into its domain. -/
abbrev sieveFactorizations := Comma (orbitInclusion p) (elementSource R.functor)

/-- The index projects to the original probe, before reversing the arrows for limits. -/
abbrev factorizationProbe : sieveFactorizations R ⥤ WielandObj p :=
  Comma.fst _ _

open SieveFactorization

/-- Identify the native comma of sieve elements with the total category of probes.
Both directions keep the probe and its arrow into the domain of the sieve arrow. -/
def factorizationTotalIso :
    Cat.of (sieveFactorizations R) ≅ Cat.of (Total (orbitInclusion p) R) := by
  let toArrows : R.functor.Elementsᵒᵖ ⥤ R.arrows.category :=
    { obj a := R.arrows.categoryMk a.unop.val.val a.unop.val.property
      map f := ObjectProperty.homMk (Over.homMk f.unop.hom.unop
        (congrArg Subtype.val f.unop.map_val)) }
  let toElements : R.arrows.category ⥤ R.functor.Elementsᵒᵖ :=
    { obj a := op (R.functor.elementsMk (op a.obj.left) ⟨a.obj.hom, a.property⟩)
      map f := (Functor.Elements.homMk f.hom.left.op (Subtype.ext (Over.w f.hom))).op }
  refine
    { hom := (Comma.preRight (orbitInclusion p) toArrows R.arrows.diagram ⋙
        CostructuredArrow.commaToGrothendieckPrecompFunctor (orbitInclusion p)
          R.arrows.diagram).toCatHom
      inv := (CostructuredArrow.grothendieckPrecompFunctorToComma (orbitInclusion p)
        R.arrows.diagram ⋙
        Comma.preRight (orbitInclusion p) toElements (elementSource R.functor)).toCatHom
      hom_inv_id := ?_
      inv_hom_id := ?_ } <;>
    apply congrArg Functor.toCatHom <;>
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_ <;>
    intro a b f <;>
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] <;> rfl

/-- Composition retains the probe arrow of each morphism of factorizations. -/
def composeFactorization : sieveFactorizations R ⥤ restrictedOver R :=
  (factorizationTotalIso R).hom.toFunctor ⋙ totalCompose (orbitInclusion p) R

theorem composeFactorization_comp_proj :
    composeFactorization R ⋙ restrictedOverProj R = factorizationProbe R := by
  rw [composeFactorization, Functor.assoc, totalCompose_proj]
  rfl

/-- An eligible probe is a sieve arrow whose domain is already a standard orbit. -/
def identityFactorization : restrictedOver R ⥤ sieveFactorizations R :=
  totalIdentity (orbitInclusion p) R ⋙ (factorizationTotalIso R).inv.toFunctor

/-- The identity factorization is left adjoint to composition in the forward index. -/
def identityFactorizationAdjunction : identityFactorization R ⊣ composeFactorization R :=
  (totalAdj (orbitInclusion p) R).comp (Cat.equivOfIso (factorizationTotalIso R)).symm.toAdjunction

/-- A triangle into the composite lifts uniquely to a map from the identity factorization.
Using the comma-level adjunction makes the middle arrow compute as the image of
the probe arrow followed by the target's first factor. -/
def identityFactorizationHomEquiv (a : restrictedOver R) (b : sieveFactorizations R) :
    ((identityFactorization R).obj a ⟶ b) ≃ (a ⟶ (composeFactorization R).obj b) :=
  let i := orbitInclusion p
  let e := factorizationTotalIso R
  let toComma := e.hom.toFunctor ⋙ CostructuredArrow.grothendieckPrecompFunctorToComma i R.arrows.diagram
  let fromComma := CostructuredArrow.commaToGrothendieckPrecompFunctor i R.arrows.diagram ⋙ e.inv.toFunctor
  let homEquiv : ((identityFactor i R).obj a ⟶ toComma.obj b) ≃
      (a ⟶ (composeFactorization R).obj b) :=
    (identityFactorAdj i R).homEquiv a (toComma.obj b)
  { toFun f := homEquiv (toComma.map f)
    invFun g := fromComma.map (homEquiv.symm g)
    left_inv f := by
      change fromComma.map (homEquiv.symm (homEquiv (toComma.map f))) = f
      rw [Equiv.symm_apply_apply]
      rfl
    right_inv g := by
      change homEquiv (homEquiv.symm g) = g
      exact homEquiv.apply_symm_apply g }

/-- Composition is initial in the orientation used by right Kan limits. -/
theorem composeFactorization_op_initial : (composeFactorization R).op.Initial :=
  Functor.initial_of_adjunction (identityFactorizationAdjunction R).op


/-- The index of the iterated limit, in the universe of space-valued presheaves. -/
abbrev liftedSieveFactorizations := (SSet.uliftFunctor.{1, 0}).obj (nerve (sieveFactorizations R)ᵒᵖ)

/-- The restricted index in the same universe as the orbit presheaf diagrams. -/
abbrev liftedRestrictedOver := (SSet.uliftFunctor.{1, 0}).obj (nerve (restrictedOver R)ᵒᵖ)

/-- Composition of the two factors, on the lifted limit indices. -/
def liftedComposeFactorization : liftedSieveFactorizations R ⟶ liftedRestrictedOver R :=
  (SSet.uliftFunctor.{1, 0}).map (nerveMap (composeFactorization R).op)

/-- The lifted comparison is left cofinal for limits of spaces. -/
theorem isLeftCofinal_liftedComposeFactorization :
    IsLeftCofinal (liftedComposeFactorization R) := by
  let F := composeFactorization R
  have hF : IsCofinal (nerveMap F) := by
    let e := factorizationTotalIso R
    have : IsIso (nerveMap e.hom.toFunctor) := (nerveFunctor.mapIso e).isIso_hom
    change IsCofinal (nerveMap e.hom.toFunctor ≫ nerveMap (totalCompose (orbitInclusion p) R))
    exact (isCofinal_of_isIso _).comp (totalCompose_cofinal (orbitInclusion p) R)
  apply isLeftCofinal_ulift
  have h : IsCofinal (SSet.opFunctor.map (SSet.opFunctor.map (nerveMap F))) := by
    have he : SSet.opFunctor.map (SSet.opFunctor.map (nerveMap F)) =
        (SSet.opFunctorCompOpFunctorIso.app (nerve (sieveFactorizations R))).hom ≫
          nerveMap F ≫ (SSet.opFunctorCompOpFunctorIso.app (nerve (restrictedOver R))).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      exact SSet.opFunctorCompOpFunctorIso.hom.naturality (nerveMap F)
    rw [he]
    exact (isCofinal_of_isIso _).comp (hF.comp (isCofinal_of_isIso _))
  have he : nerveMap F.op = (nerveOpIso _).hom ≫
      SSet.opFunctor.map (nerveMap F) ≫ (nerveOpIso _).inv := by
    rw [← nerveMap_op_comp_nerveOpIso_hom_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [isLeftCofinal_iff_isCofinal_opFunctor,
    show nerveMap (composeFactorization R).op = nerveMap F.op from rfl, he, Functor.map_comp,
    Functor.map_comp]
  exact (isCofinal_of_isIso _).comp (h.comp (isCofinal_of_isIso _))

/-- The lifted projection to the literal opposite orbit nerve used by a space presheaf. -/
def liftedRestrictedOverProj : liftedRestrictedOver R ⟶ Index (D := WielandObj p) :=
  (SSet.uliftFunctor.{1, 0}).map (nerveMap (restrictedOverProj R).op ≫ (nerveOpIso (WielandObj p)).hom)

/-- After composition the diagram still evaluates on the original probe, including its arrows. -/
theorem liftedComposeFactorization_comp_proj :
    liftedComposeFactorization R ≫ liftedRestrictedOverProj R =
      (SSet.uliftFunctor.{1, 0}).map (nerveMap (factorizationProbe R).op ≫ (nerveOpIso (WielandObj p)).hom) := by
  rw [liftedComposeFactorization, liftedRestrictedOverProj, ← Functor.map_comp, ← Category.assoc]
  exact congrArg (fun F : (sieveFactorizations R)ᵒᵖ ⥤ (WielandObj p)ᵒᵖ ↦
    (SSet.uliftFunctor.{1, 0}).map (nerveMap F ≫ (nerveOpIso (WielandObj p)).hom))
    (congrArg Functor.op (composeFactorization_comp_proj R))

/-- The same cone is a limit on the eligible probes exactly when its reindexing
along the factorization comparison is a limit. -/
theorem isLimitDiagram_iff_factorizations {C : SSet.{1}} [C.Quasicategory]
    (c : simplicialLeftCone (liftedRestrictedOver R) ⟶ C) :
    IsLimitDiagram c ↔
      IsLimitDiagram (simplicialLeftConeFunctor.map (liftedComposeFactorization R) ≫ c) :=
  isLimitDiagram_restrict_iff_of_op_cofinal
    ((isLeftCofinal_iff_isCofinal_opFunctor _).1 (isLeftCofinal_liftedComposeFactorization R)) c

section Inclusion

variable {R} {T : Sieve X} (h : R ≤ T)

/-- Enlarge the sieve of middle arrows, keeping the same probe and triangle. -/
def factorizationInclusion : sieveFactorizations R ⥤ sieveFactorizations T :=
  (factorizationTotalIso R).hom.toFunctor ⋙ totalInclusion (orbitInclusion p) h ⋙
    (factorizationTotalIso T).inv.toFunctor

/-- Enlarge the sieve of eligible composite probes. -/
def restrictedOverInclusion : restrictedOver R ⥤ restrictedOver T :=
  eligibleInclusion (orbitInclusion p) h

theorem composeFactorization_inclusion :
    factorizationInclusion h ⋙ composeFactorization T =
      composeFactorization R ⋙ restrictedOverInclusion h :=
  congrArg ((factorizationTotalIso R).hom.toFunctor ⋙ ·) (totalCompose_inclusion (orbitInclusion p) h)

theorem restrictedOverInclusion_elements :
    (restrictedOverInclusion h).op ⋙ overOpToElements T =
      overOpToElements R ⋙ (restrictedInclusion p h).mapElements := rfl

/-- The lifted comparison commutes with enlargement of the sieve, expressed on
the actual categories of elements of its restriction to the orbit site. -/
theorem liftedComposeFactorization_inclusion :
    (SSet.uliftFunctor.{1, 0}).map (nerveMap (factorizationInclusion h).op) ≫
        liftedComposeFactorization T ≫ (SSet.uliftFunctor.{1, 0}).map (nerveMap (overOpToElements T)) =
      liftedComposeFactorization R ≫ (SSet.uliftFunctor.{1, 0}).map (nerveMap (overOpToElements R)) ≫
        (SSet.uliftFunctor.{1, 0}).map (nerveMap (restrictedInclusion p h).mapElements) := by
  simp only [liftedComposeFactorization, ← Functor.map_comp, ← Category.assoc]
  change (SSet.uliftFunctor.{1, 0}).map
      (nerveMap (((factorizationInclusion h ⋙ composeFactorization T).op) ⋙ overOpToElements T)) =
    (SSet.uliftFunctor.{1, 0}).map
      (nerveMap ((composeFactorization R).op ⋙ overOpToElements R ⋙
        (restrictedInclusion p h).mapElements))
  rw [composeFactorization_inclusion]
  exact congrArg (fun F ↦ (SSet.uliftFunctor.{1, 0}).map
    (nerveMap ((composeFactorization R).op ⋙ F))) (restrictedOverInclusion_elements h)

end Inclusion

/-- Projection to the actual outer index for limits over the finite sieve. -/
def factorizationSieve : (sieveFactorizations R)ᵒᵖ ⥤ R.functor.Elements where
  obj a := a.unop.right.unop
  map f := f.unop.right.unop

/-- At a sieve element `Y ⟶ X`, the ordinary pointwise right Kan index consists
of arrows out of `op Y` and into the opposite orbit inclusion. -/
abbrev orbitRightKanComma (Y : FiniteSite p) :=
  StructuredArrow (op Y) (orbitInclusion p).op

/-- Insert a pointwise right Kan probe at a fixed sieve element. -/
def factorizationFiber (y : R.functor.Elements) :
    orbitRightKanComma y.obj.unop ⥤ (sieveFactorizations R)ᵒᵖ where
  obj a := op ⟨a.right.unop, op y, a.hom.unop⟩
  map f := Quiver.Hom.op
    { left := f.right.unop
      right := 𝟙 (op y)
      w := by
        change (orbitInclusion p).map f.right.unop ≫ _ = _ ≫ 𝟙 _
        rw [Category.comp_id]
        exact congrArg Quiver.Hom.unop (StructuredArrow.w f) }
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    refine Comma.hom_ext _ _ rfl ?_
    exact (Category.id_comp _).symm

theorem factorizationFiber_comp_sieve (y : R.functor.Elements) :
    factorizationFiber R y ⋙ factorizationSieve R =
      (Functor.const (orbitRightKanComma y.obj.unop)).obj y := rfl

theorem factorizationFiber_comp_probe (y : R.functor.Elements) :
    factorizationFiber R y ⋙ (factorizationProbe R).op =
      StructuredArrow.proj (op y.obj.unop) (orbitInclusion p).op := rfl

/-- The lifted nerve of the ordinary probe index is the lifted simplicial comma pullback. -/
abbrev liftedOrbitRightKanCommaIso (Y : FiniteSite p) :
    (SSet.uliftFunctor.{1, 0}).obj (nerve (orbitRightKanComma Y)) ≅
      (SSet.uliftFunctor.{1, 0}).obj (pullback (nerveMap (orbitInclusion p).op)
        (simplicialUndercategoryProjection
          (SSet.const (nerveVertex (op Y)) : (Δ[0] : SSet.{0}) ⟶ nerve (FiniteSite p)ᵒᵖ))) :=
  (SSet.uliftFunctor.{1, 0}).mapIso (nerveStructuredArrowIso (orbitInclusion p).op (op Y))

theorem liftedOrbitRightKanCommaIso_fst (Y : FiniteSite p) :
    (liftedOrbitRightKanCommaIso Y).hom ≫ (SSet.uliftFunctor.{1, 0}).map (pullback.fst _ _) =
      (SSet.uliftFunctor.{1, 0}).map (nerveMap (StructuredArrow.proj (op Y) (orbitInclusion p).op)) := by
  rw [liftedOrbitRightKanCommaIso, Functor.mapIso_hom, ← Functor.map_comp]
  exact congrArg (SSet.uliftFunctor.{1, 0}).map
    (nerveStructuredArrowToPullback_fst (orbitInclusion p).op (op Y))

/-- In opposite-nerve coordinates the map in the comma pullback is the literal
lifted map along which the existing right Kan extension is taken. -/
theorem liftedOrbitRightKan_base :
    (SSet.uliftFunctor.{1, 0}).map (nerveMap (orbitInclusion p).op) ≫
        (SSet.uliftFunctor.{1, 0}).map (nerveOpIso (FiniteSite p)).hom =
      (SSet.uliftFunctor.{1, 0}).map (nerveOpIso (WielandObj p)).hom ≫
        (SSet.uliftFunctor.{1, 0}).map (SSet.opFunctor.map (nerveMap (orbitInclusion p))) := by
  rw [← Functor.map_comp, ← Functor.map_comp, nerveMap_op_comp_nerveOpIso_hom]

/-- The comma point in these coordinates is exactly the evaluation vertex of
the finite action in the presheaf index. -/
theorem liftedOrbitRightKan_vertex (Y : FiniteSite p) :
    ((SSet.uliftFunctor.{1, 0}).map (nerveOpIso (FiniteSite p)).hom).app (op ⦋0⦌)
        (ULift.up (nerveVertex (op Y))) = siteVertex Y := rfl

section Pointwise

variable (p)

local notation "Y₀" Y => (SSet.const (nerveVertex (op Y)) : Δ[0] ⟶
  nerve (FiniteSite p)ᵒᵖ)

/-- The simplicial comma pullback of the actual lifted opposite orbit inclusion
at the vertex used for evaluation of a finite-site presheaf. -/
abbrev orbitRightKanIndex (Y : FiniteSite p) :=
  pullback ((SSet.uliftFunctor.{1, 0}).map (SSet.opFunctor.map (nerveMap (orbitInclusion p))))
    (simplicialUndercategoryProjection
      (SSet.const (siteVertex Y) : (Δ[0] : SSet.{1}) ⟶ Index (D := FiniteSite p)))

private def orbitRightKanSliceIso (Y : FiniteSite p) :
    simplicialUndercategory (SSet.const (ULift.up (nerveVertex (op Y))) :
        (Δ[0] : SSet.{1}) ⟶ (SSet.uliftFunctor.{1, 0}).obj (nerve (FiniteSite p)ᵒᵖ)) ≅
      simplicialUndercategory (SSet.const (siteVertex Y) :
        (Δ[0] : SSet.{1}) ⟶ Index (D := FiniteSite p)) := by
  let e := (SSet.uliftFunctor.{1, 0}).mapIso (nerveOpIso (FiniteSite p))
  let a : (Δ[0] : SSet.{1}) ⟶ (SSet.uliftFunctor.{1, 0}).obj (nerve (FiniteSite p)ᵒᵖ) :=
    SSet.const (ULift.up (nerveVertex (op Y)))
  let b : (Δ[0] : SSet.{1}) ⟶ Index (D := FiniteSite p) := SSet.const (siteVertex Y)
  have hab : 𝟙 _ ≫ a ≫ e.hom = b := by
    rw [Category.id_comp, SSet.const_comp]
    rfl
  have hba : 𝟙 _ ≫ b ≫ e.inv = a := by
    rw [Category.id_comp, ← hab, Category.id_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let f := simplicialUndercategoryChange a (𝟙 _) e.hom hab
  let g := simplicialUndercategoryChange b (𝟙 _) e.inv hba
  refine ⟨f, g, ?_, ?_⟩
  · apply (simplicialUndercategoryHomEquiv a _).injective
    apply Subtype.ext
    change (simplicialUndercategoryHomEquiv a _ (f ≫ g)).val = _
    rw [simplicialUndercategoryHomEquiv_change, ← Category.id_comp f,
      simplicialUndercategoryHomEquiv_change]
    simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
    rfl
  · apply (simplicialUndercategoryHomEquiv b _).injective
    apply Subtype.ext
    change (simplicialUndercategoryHomEquiv b _ (g ≫ f)).val = _
    rw [simplicialUndercategoryHomEquiv_change, ← Category.id_comp g,
      simplicialUndercategoryHomEquiv_change]
    simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    rfl

private theorem orbitRightKanSliceIso_projection (Y : FiniteSite p) :
    (orbitRightKanSliceIso p Y).hom ≫ simplicialUndercategoryProjection _ =
      simplicialUndercategoryProjection _ ≫ (SSet.uliftFunctor.{1, 0}).map (nerveOpIso (FiniteSite p)).hom :=
  simplicialUndercategoryChange_projection _ _ _ _

private theorem orbitRightKanPointPullback (Y : FiniteSite p) :
    IsPullback
      ((SSet.uliftFunctor.{1, 0}).map (pullback.fst (nerveMap (orbitInclusion p).op)
        (simplicialUndercategoryProjection (Y₀ Y))) ≫ (SSet.uliftFunctor.{1, 0}).map (nerveOpIso (WielandObj p)).hom)
      ((SSet.uliftFunctor.{1, 0}).map (pullback.snd (nerveMap (orbitInclusion p).op)
        (simplicialUndercategoryProjection (Y₀ Y))) ≫
        (IndAmbient.liftUnderIso.{0, 1} (nerveVertex (op Y))).hom ≫ (orbitRightKanSliceIso p Y).hom)
      ((SSet.uliftFunctor.{1, 0}).map (SSet.opFunctor.map (nerveMap (orbitInclusion p))))
      (simplicialUndercategoryProjection
        (SSet.const (siteVertex Y) : (Δ[0] : SSet.{1}) ⟶ Index (D := FiniteSite p))) := by
  let : PreservesLimitsOfShape WalkingCospan (SSet.uliftFunctor.{1, 0}) := by
    unfold SSet.uliftFunctor
    infer_instance
  let e := IndAmbient.liftUnderIso.{0, 1} (nerveVertex (op Y)) ≪≫ orbitRightKanSliceIso p Y
  apply ((IsPullback.of_hasPullback (nerveMap (orbitInclusion p).op)
    (simplicialUndercategoryProjection (Y₀ Y))).map (SSet.uliftFunctor.{1, 0})).of_iso
      (Iso.refl _) ((SSet.uliftFunctor.{1, 0}).mapIso (nerveOpIso (WielandObj p))) e ((SSet.uliftFunctor.{1, 0}).mapIso (nerveOpIso (FiniteSite p)))
  · simp
  · simp [e]
  · simpa only [Functor.mapIso_hom] using (liftedOrbitRightKan_base (p := p))
  · simp only [e, Iso.trans_hom, Category.assoc, orbitRightKanSliceIso_projection,
      Functor.mapIso_hom]
    rw [← Category.assoc, IndAmbient.liftUnderIso_projection]

/-- The right Kan index for the original lifted map is the lifted nerve of the
ordinary pointwise probe category. -/
@[no_expose] def liftedOrbitRightKanIndexIso (Y : FiniteSite p) :
    (SSet.uliftFunctor.{1, 0}).obj (nerve (orbitRightKanComma Y)) ≅ orbitRightKanIndex p Y :=
  liftedOrbitRightKanCommaIso Y ≪≫ (orbitRightKanPointPullback p Y).isoPullback

/-- The identification of pointwise indices preserves the actual projection
where the input presheaf is evaluated. -/
theorem liftedOrbitRightKanIndexIso_fst (Y : FiniteSite p) :
    (liftedOrbitRightKanIndexIso p Y).hom ≫ pullback.fst _ _ =
      (SSet.uliftFunctor.{1, 0}).map (nerveMap (StructuredArrow.proj (op Y) (orbitInclusion p).op) ≫
        (nerveOpIso (WielandObj p)).hom) := by
  rw [liftedOrbitRightKanIndexIso, Iso.trans_hom, Category.assoc, IsPullback.isoPullback_hom_fst,
    ← Category.assoc, liftedOrbitRightKanCommaIso_fst, ← Functor.map_comp]

end Pointwise

/-- Include the native pointwise index over a chosen sieve arrow into the iterated index. -/
def orbitRightKanIndexToFactorizations (y : R.functor.Elements) :
    orbitRightKanIndex p y.obj.unop ⟶ liftedSieveFactorizations R :=
  (liftedOrbitRightKanIndexIso p y.obj.unop).inv ≫
    (SSet.uliftFunctor.{1, 0}).map (nerveMap (factorizationFiber R y))

/-- The composite index evaluates a presheaf through the original comma pullback
projection, at each actual sieve arrow. -/
theorem orbitRightKanIndexToFactorizations_comp_proj (y : R.functor.Elements) :
    orbitRightKanIndexToFactorizations R y ≫ liftedComposeFactorization R ≫
        liftedRestrictedOverProj R = pullback.fst _ _ := by
  rw [orbitRightKanIndexToFactorizations, Category.assoc, liftedComposeFactorization_comp_proj,
    ← Functor.map_comp]
  have h := congrArg (fun F : orbitRightKanComma y.obj.unop ⥤ (WielandObj p)ᵒᵖ ↦
    (SSet.uliftFunctor.{1, 0}).map (nerveMap F ≫ (nerveOpIso (WielandObj p)).hom))
    (factorizationFiber_comp_probe R y)
  change (liftedOrbitRightKanIndexIso p y.obj.unop).inv ≫
    (SSet.uliftFunctor.{1, 0}).map
      (nerveMap (factorizationFiber R y ⋙ (factorizationProbe R).op) ≫
        (nerveOpIso (WielandObj p)).hom) = _
  rw [h, ← liftedOrbitRightKanIndexIso_fst, Iso.inv_hom_id_assoc]

/-- The top restricted sieve is the restriction of the actual finite-site representable. -/
def restrictedTopIsoYoneda :
    restrictedSieve p (⊤ : Sieve X) ≅ (orbitInclusion p).op ⋙ yoneda.obj X :=
  Functor.isoWhiskerLeft (orbitInclusion p).op
    (NatIso.ofComponents (fun Y ↦
      (Equiv.subtypeUnivEquiv (fun _ : Y.unop ⟶ X ↦ trivial)).toIso)
      (fun _ ↦ rfl))

/-- In the sieve-to-top square, the upper bound gives the actual sieve inclusion
into the finite-site representable, restricted along the orbit inclusion. -/
theorem restrictedInclusion_top_comp_yoneda :
    restrictedInclusion p (le_top : R ≤ ⊤) ≫ (restrictedTopIsoYoneda (p := p) (X := X)).hom =
      Functor.whiskerLeft (orbitInclusion p).op R.functorInclusion := rfl

/-- The lifted index square uses the literal sieve inclusion into the Yoneda
presheaf, through its categories of elements. For a covering sieve this is
the ordinary inclusion underlying its covering subobject. -/
theorem liftedComposeFactorization_coveringInclusion :
    (SSet.uliftFunctor.{1, 0}).map (nerveMap (factorizationInclusion (le_top : R ≤ ⊤)).op) ≫
        liftedComposeFactorization (⊤ : Sieve X) ≫
        (SSet.uliftFunctor.{1, 0}).map (nerveMap (overOpToElements (⊤ : Sieve X))) ≫
        (SSet.uliftFunctor.{1, 0}).map
          (nerveMap (restrictedTopIsoYoneda (p := p) (X := X)).hom.mapElements) =
      liftedComposeFactorization R ≫ (SSet.uliftFunctor.{1, 0}).map (nerveMap (overOpToElements R)) ≫
        (SSet.uliftFunctor.{1, 0}).map
          (nerveMap (Functor.whiskerLeft (orbitInclusion p).op R.functorInclusion).mapElements) := by
  rw [reassoc_of% (liftedComposeFactorization_inclusion (le_top : R ≤ ⊤)), ← Functor.map_comp]
  rfl

/-- An action with no points admits no standard orbit probe, for any sieve. -/
theorem isEmpty_restrictedOver_of_isEmpty_points [IsEmpty ((finitePoints p).obj X)] :
    IsEmpty (restrictedOver R) :=
  ⟨fun a ↦ IsEmpty.false ((finitePoints p).map a.obj.hom
    ((orbitComparison p a.obj.left).inv.hom.hom (0 : ZMod (p ^ a.obj.left.level))))⟩

/-- Emptiness of the restricted probe index is equivalent to emptiness of the
iterated index. Middle objects alone do not contribute to the limit. -/
theorem isEmpty_sieveFactorizations_iff :
    IsEmpty (sieveFactorizations R) ↔ IsEmpty (restrictedOver R) :=
  ⟨fun h ↦ ⟨fun a ↦ h.false ((identityFactorization R).obj a)⟩,
    fun h ↦ ⟨fun a ↦ h.false ((composeFactorization R).obj a)⟩⟩

/-- An empty restricted index requires a terminal cone point. -/
theorem isLimitDiagram_iff_isFinal_of_isEmpty_restrictedOver
    [IsEmpty (restrictedOver R)] {C : SSet.{1}}
    (c : simplicialLeftCone (liftedRestrictedOver R) ⟶ C) :
    IsLimitDiagram c ↔ IsFinal C (SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ c)) := by
  have hempty (d : SimplexCategoryᵒᵖ) : IsEmpty ((liftedRestrictedOver R).obj d) :=
    ⟨fun σ ↦ IsEmpty.false ((σ.down.obj 0).unop)⟩
  let (d : SimplexCategoryᵒᵖ) := hempty d
  let h : Limits.IsInitial (liftedRestrictedOver R) :=
    Limits.IsInitial.ofUniqueHom (fun T ↦
      { app := fun d ↦ TypeCat.ofHom (isEmptyElim (α := (liftedRestrictedOver R).obj d))
        naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ (fun x ↦ isEmptyElim x) }) (fun T f ↦ by
      apply SSet.hom_ext
      intro d
      exact ConcreteCategory.hom_ext _ _ (fun x ↦ isEmptyElim x))
  exact isLimitDiagram_iff_isFinal_of_isInitial h c

end
end HigherToposTheory.WielandProfiniteSite.SieveComponents
