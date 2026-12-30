module

public import HigherToposTheory.Chapter6.OrdinaryPrintedYonedaDensity
public import HigherToposTheory.Chapter4.CofinalUndercategories
public import HigherToposTheory.Chapter4.GeometricUniverseLift
public import HigherToposTheory.Chapter6.DescentToDiscreteObjects

import all HigherToposTheory.Chapter6.OrdinaryPresheafDensityCone
import all HigherToposTheory.Chapter6.OrdinaryPresheafDensityNaturality
import all HigherToposTheory.Chapter6.SlicePresentability
import all HigherToposTheory.Chapter5.TruncatedObjects
import all HigherToposTheory.Chapter7.OrdinaryTruncatedPresheaves
import all HigherToposTheory.Chapter7.OrdinarySieveComparison

/-!
# Density of actual sieve subobjects on ordinary nerve sites

The actual monomorphism corresponding to an ordinary sieve has source
equivalent to the colimit of the actual printed representable diagram of
that sieve. This is the ordinary-site density comparison used for HTT
[Definition 6.2.2.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=597)
and Warning 7.2.2.31 (April 2017). The equivalence of ordinary element
categories identifies the source coordinates. The actual colimit apex map
is an isomorphism compatible with the canonical factorizations through the
given monomorphism, by the restricted Hom comparison and the ordinary
Yoneda cocone universal property.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom quasicategory_ulift_iff)
open HigherToposTheory.OrdinarySieveComparison HigherToposTheory.OrdinaryTruncatedPresheaves
open scoped Simplicial CategoryTheory.Prod CategoryTheory.Join

universe u

namespace HigherToposTheory.OrdinaryPresheafDensity

noncomputable section

variable {D : Type u} [SmallCategory D]
variable {c : (nerve D) _⦋0⦌} {U : (presheaves (nerve D)) _⦋0⦌}
variable (m : Edge U (printedYonedaVertex c)) (S : Sieve (HomotopyCategory.mk c))
variable (hm : IsMonomorphism m)
variable (hS : SiteSheaves.CorrespondsToSieve (sieveEquivObjectSieve c S)
  (SSet.yonedaEquiv.symm m.edge))

include hm in
/-- The source of a monomorphism into a representable on an ordinary nerve
is a zero-truncated presheaf. -/
theorem sieveSource_isTruncated : IsTruncatedObject 0 U :=
  (isTruncatedObject_source_iff_isTruncatedMorphism
    (isTruncatedObject_printedYonedaVertex_nerve D c) m).2
    ((show IsTruncatedMorphism (-1) m from hm).mono (by decide))

/-- The small ordinary component presheaf of the actual monomorphism source. -/
abbrev sourceComponents : Dᵒᵖ ⥤ Type u :=
  (presheafπ₀ D).obj (HomotopyCategory.mk U)

/-- The ordinary sieve presheaf is naturally the source's small component presheaf
pulled back along its actual coordinate equivalence. -/
def sieveComponentsIso :
    S.functor ≅ (coordinates D).op ⋙ sourceComponents (U := U) := by
  let U₀ : TruncatedPresheaves D := ⟨HomotopyCategory.mk U, sieveSource_isTruncated m hm⟩
  let i := (sieveIso m S hS hm).symm ≪≫ objectComparison D U₀
  exact ((fullyFaithfulULiftFunctor.{u + 1, u}).whiskeringRight _).preimageIso i

/-- The ordinary category of elements of the sieve is equivalent to the
ordinary category of elements of the source component presheaf. -/
def sieveIndexEquivalence :
    S.functor.Elementsᵒᵖ ≌ (sourceComponents (U := U)).Elementsᵒᵖ := by
  let i := sieveComponentsIso m S hm hS
  let e := (coordinateEquivalence D).op.congrElements (sourceComponents (U := U))
  exact ((Cat.equivOfIso (Functor.elementsFunctor.mapIso i)).trans e.symm).op

/-- The source coordinate functors agree on all objects and maps under the
actual ordinary element-index equivalence. -/
theorem sieveIndexEquivalence_source :
    (sieveIndexEquivalence m S hm hS).functor ⋙ elementSource (sourceComponents (U := U)) =
      elementSource S.functor ⋙ coordinates D := by
  rfl

/-- The actual original-site source of a sieve element, through the canonical
ordinary nerve equivalence. -/
def sieveNativeSource : S.functor.Elementsᵒᵖ ⥤ D :=
  elementSource S.functor ⋙ (ordinaryNerveHomotopyFunctor (J := D)).asEquivalence.inverse

/-- The ordinary source of the sieve expressed in the native component coordinates agrees
with the reindexed source of the component presheaf. -/
def sieveNativeSourceCoordinatesIso :
    ordinarySourceCoordinates (sieveNativeSource S) ≅
      (sieveIndexEquivalence m S hm hS).functor ⋙ elementSource (sourceComponents (U := U)) := by
  let E := (ordinaryNerveHomotopyFunctor (J := D)).asEquivalence
  unfold ordinarySourceCoordinates sieveNativeSource
  rw [sieveIndexEquivalence_source]
  exact Functor.isoWhiskerRight
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (elementSource S.functor) E.counitIso ≪≫
      Functor.rightUnitor (elementSource S.functor)) (coordinates D)

/-- The native reindexing map from the actual ordinary sieve elements
to the ordinary elements of the source component presheaf. -/
def sieveIndexReindex : ElementsIndex S.functor ⟶ ElementsIndex (sourceComponents (U := U)) :=
  L.map (nerveMap (sieveIndexEquivalence m S hm hS).functor)

theorem sieveIndexReindex_isCofinal : IsCofinal (sieveIndexReindex m S hm hS) := by
  apply isCofinal_of_isCategoricalEquivalence
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  apply categoricalEquivalences_uliftFunctor_map
  exact (isCategoricalEquivalence_nerveMap_of_isEquivalence
    (sieveIndexEquivalence m S hm hS).functor).categoricalEquivalences

/-- The reindexed native discrete density cone on the actual sieve index. -/
def sieveReindexedCone : simplicialRightCone (ElementsIndex S.functor) ⟶
    printedPresheaves (nerve D) :=
  simplicialRightConeFunctor.map (sieveIndexReindex m S hm hS) ≫
    densityCone (sourceComponents (U := U))

theorem isColimitDiagram_sieveReindexedCone :
    IsColimitDiagram (sieveReindexedCone m S hm hS) :=
  (isColimitDiagram_restrict_iff (sieveIndexReindex_isCofinal m S hm hS)
    (densityCone (sourceComponents (U := U)))).1 (isColimitDiagram_densityCone _)

theorem sieveReindexedCone_apex :
    colimitConeApex (sieveReindexedCone m S hm hS) = discretePresheaf (sourceComponents (U := U)) := by
  change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ sieveReindexedCone m S hm hS) = _
  rw [sieveReindexedCone, ← Category.assoc, ← simplicialRightConePoint.naturality]
  change colimitConeApex (densityCone (sourceComponents (U := U))) = _
  exact densityCone_apex _

variable {J J' : Type u} [SmallCategory J] [SmallCategory J']

set_option backward.isDefEq.respectTransparency false in
/-- The native strict discrete presheaf family is natural under reindexing
of the ordinary category. -/
theorem strictFamily_reindex (F : J ⥤ J') (H : J' ⥤ Dᵒᵖ ⥤ Type u) :
    L.map (nerveMap F) ≫ strictFamily H = strictFamily (F ⋙ H) := by
  rw [strictFamily, ← curry_natural_left, ← Category.assoc,
    liftedPairing_naturality, Category.assoc, strictKanDiagramNerve_restrict]
  rfl

/-- The base of the reindexed native density cone is the strict diagram
of ordinary source-component representables. -/
theorem sieveReindexedCone_base :
    simplicialRightConeDiagram.app (ElementsIndex S.functor) ≫ sieveReindexedCone m S hm hS =
      strictFamily ((sieveIndexEquivalence m S hm hS).functor ⋙
        elementSource (sourceComponents (U := U)) ⋙ yoneda) := by
  rw [sieveReindexedCone, ← Category.assoc, ← simplicialRightConeDiagram.naturality,
    Category.assoc, densityCone_base_diagram]
  change L.map (nerveMap (sieveIndexEquivalence m S hm hS).functor) ≫
    strictFamily (elementSource (sourceComponents (U := U)) ⋙ yoneda) = _
  exact strictFamily_reindex _ _

/-- The whole reindexed density base is coherently equivalent to the literal
printed Yoneda diagram of the actual sieve's original-site sources. -/
theorem sieveReindexedCone_base_areHomotopic :
    AreHomotopic
      (simplicialRightConeDiagram.app (ElementsIndex S.functor) ≫ sieveReindexedCone m S hm hS)
      (printedYonedaFamily (sieveNativeSource S)) := by
  rw [sieveReindexedCone_base]
  have i := Functor.isoWhiskerRight (sieveNativeSourceCoordinatesIso m S hm hS).symm yoneda
  change AreHomotopic (strictFamily (((sieveIndexEquivalence m S hm hS).functor ⋙
    elementSource (sourceComponents (U := U))) ⋙ yoneda)) _
  exact (strictFamily_areHomotopic_of_iso i).trans
    (strictFamily_ordinaryYoneda_areHomotopic (sieveNativeSource S))

include hm hS in
/-- There is a native colimit cone on the literal printed Yoneda diagram
indexed by the ordinary sieve, with apex equivalent to the actual source of
the representing monomorphism. -/
theorem exists_sieveDensityCone :
    ∃ q : simplicialRightCone (ElementsIndex S.functor) ⟶ printedPresheaves (nerve D),
      simplicialRightConeDiagram.app (ElementsIndex S.functor) ≫ q =
        printedYonedaFamily (sieveNativeSource S) ∧ IsColimitDiagram q ∧
      Nonempty (HomotopyCategory.mk (colimitConeApex q) ≅ HomotopyCategory.mk U) := by
  obtain ⟨q, hq, he⟩ := exists_homotopic_cone_of_base_homotopy (sieveReindexedCone m S hm hS)
    (sieveReindexedCone_base_areHomotopic m S hm hS)
  obtain ⟨i⟩ := nonempty_iso_homotopyCategory_of_areHomotopic he.symm
    (simplicialRightConeVertex (ElementsIndex S.functor))
  obtain ⟨j⟩ := nonempty_iso_discretePresheaf (sieveSource_isTruncated m hm)
  have hi : HomotopyCategory.mk (colimitConeApex q) ≅
      HomotopyCategory.mk (colimitConeApex (sieveReindexedCone m S hm hS)) := i
  refine ⟨q, hq, (isColimitDiagram_iff_of_areHomotopic he).1
    (isColimitDiagram_sieveReindexedCone m S hm hS), ?_⟩
  exact ⟨hi ≪≫ eqToIso (congrArg HomotopyCategory.mk (sieveReindexedCone_apex m S hm hS)) ≪≫ j.symm⟩

/-- The canonical factorization through the actual sieve subobject of a
sieve member, in the homotopy category of the native presheaf category. -/
def sieveFactor (e : S.functor.Elementsᵒᵖ) :
    (homotopyYoneda (nerve D)).obj ((elementSource S.functor).obj e) ⟶
      HomotopyCategory.mk U :=
  (sieveIso m S hS hm).inv.app (e.unop.obj) (ULift.up e.unop.val)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 50000 in
/-- The canonical factorization of the actual sieve member has the correct
composite with its representing monomorphism. -/
theorem sieveFactor_comp (e : S.functor.Elementsᵒᵖ) :
    sieveFactor m S hm hS e ≫ homMk m =
      (homotopyYoneda (nerve D)).map e.unop.val.val := by
  let d : (nerve D).HomotopyCategoryᵒᵖ := e.unop.obj
  let I : ((homotopyYoneda (nerve D)).obj d.unop ⟶ HomotopyCategory.mk U) ≅
      ULift.{u + 1} (S.functor.obj d) := (sieveIso m S hS hm).app d
  let x : ULift.{u + 1} (S.functor.obj d) := ULift.up e.unop.val
  let k := I.inv x
  have hk : I.hom k = x := I.toEquiv.apply_symm_apply x
  let ff := homotopyYonedaFullyFaithful (nerve D)
  have he : ff.preimage (X := d.unop) (Y := HomotopyCategory.mk c) (k ≫ homMk m) = e.unop.val.val := by
    have h := congrArg (fun a : ULift.{u + 1} (S.functor.obj d) ↦ a.down.val) hk
    change (sieveComponent m S hS d k).down.val = e.unop.val.val at h
    exact h
  have hmap := ff.map_preimage (X := d.unop) (Y := HomotopyCategory.mk c) (k ≫ homMk m)
  change k ≫ homMk m = (homotopyYoneda (nerve D)).map e.unop.val.val
  exact hmap.symm.trans (congrArg (fun f : d.unop ⟶ HomotopyCategory.mk c ↦
    (homotopyYoneda (nerve D)).map f) he)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical actual factorizations are natural in the ordinary sieve index. -/
def sieveFactorNatTrans :
    elementSource S.functor ⋙ homotopyYoneda (nerve D) ⟶
      (Functor.const S.functor.Elementsᵒᵖ).obj (HomotopyCategory.mk U) where
  app e := sieveFactor m S hm hS e
  naturality {e e'} f := by
    change (homotopyYoneda (nerve D)).map ((elementSource S.functor).map f) ≫
        sieveFactor m S hm hS e' = sieveFactor m S hm hS e ≫ 𝟙 _
    rw [Category.comp_id]
    apply hm.homMk_cancel
    rw [Category.assoc, sieveFactor_comp, sieveFactor_comp, ← CategoryTheory.Functor.map_comp]
    exact congrArg (homotopyYoneda (nerve D)).map (congrArg Subtype.val f.unop.map_val)

/-- The ordinary source from the sieve index into the nerve site agrees
with the original homotopy-category source under the canonical nerve equivalence. -/
def sieveNativeSourceIso :
    sieveNativeSource S ⋙ ordinaryNerveHomotopyFunctor ≅ elementSource S.functor := by
  let E := (ordinaryNerveHomotopyFunctor (J := D)).asEquivalence
  change ((elementSource S.functor ⋙ E.inverse) ⋙ E.functor) ≅ _
  exact Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (elementSource S.functor) E.counitIso ≪≫
    Functor.rightUnitor _

/-- The actual printed representable homotopy-category diagram and its
canonical original homotopy-category source are naturally isomorphic. -/
def sieveNativeRepresentableIso :
    liftedNerveHomotopyFunctor ⋙ mapHomotopyCategory (printedYonedaFamily (sieveNativeSource S)) ≅
      elementSource S.functor ⋙ homotopyYoneda (nerve D) :=
  eqToIso (printedYonedaFamily_homotopyCategory (sieveNativeSource S)) ≪≫
    Functor.isoWhiskerRight (sieveNativeSourceIso S) (homotopyYoneda (nerve D))

/-- The canonical factors on the literal printed Yoneda diagram of the original site. -/
def nativeSieveFactorNatTrans :
    liftedNerveHomotopyFunctor ⋙ mapHomotopyCategory (printedYonedaFamily (sieveNativeSource S)) ⟶
      (Functor.const S.functor.Elementsᵒᵖ).obj (HomotopyCategory.mk U) :=
  (sieveNativeRepresentableIso S).hom ≫ sieveFactorNatTrans m S hm hS

/-- The natural family of actual factorization maps on the entire ordinary-lifted nerve
homotopy category, with literal printed Yoneda source. -/
def sieveFactorDiagramNatTrans :
    mapHomotopyCategory (printedYonedaFamily (sieveNativeSource S)) ⟶
      (Functor.const (ElementsIndex S.functor).HomotopyCategory).obj (HomotopyCategory.mk U) := by
  let E := liftedNerveHomotopyFunctor (J := S.functor.Elementsᵒᵖ)
  let ff := Functor.FullyFaithful.ofFullyFaithful
    ((Functor.whiskeringLeft _ _ (printedPresheaves (nerve D)).HomotopyCategory).obj E)
  exact ff.preimage (nativeSieveFactorNatTrans m S hm hS)


theorem sieveFactorDiagramNatTrans_whisker :
    Functor.whiskerLeft (liftedNerveHomotopyFunctor (J := S.functor.Elementsᵒᵖ))
      (sieveFactorDiagramNatTrans m S hm hS) = nativeSieveFactorNatTrans m S hm hS := by
  let E := liftedNerveHomotopyFunctor (J := S.functor.Elementsᵒᵖ)
  let ff := Functor.FullyFaithful.ofFullyFaithful
    ((Functor.whiskeringLeft _ _ (printedPresheaves (nerve D)).HomotopyCategory).obj E)
  exact ff.map_preimage (X := mapHomotopyCategory (printedYonedaFamily (sieveNativeSource S)))
    (Y := (Functor.const (ElementsIndex S.functor).HomotopyCategory).obj (HomotopyCategory.mk U))
    (nativeSieveFactorNatTrans m S hm hS)

/-- On every actual colimit cone with this literal printed Yoneda base,
the canonical factorization family is induced by a map from the apex to U. -/
theorem exists_sieveDensity_apexMap
    (q : simplicialRightCone (ElementsIndex S.functor) ⟶ printedPresheaves (nerve D))
    (hq : IsColimitDiagram q)
    (hb : simplicialRightConeDiagram.app (ElementsIndex S.functor) ≫ q =
      printedYonedaFamily (sieveNativeSource S)) :
    ∃ χ : HomotopyCategory.mk (colimitConeApex q) ⟶ HomotopyCategory.mk U,
      ∀ k : (ElementsIndex S.functor) _⦋0⦌,
        homMk (colimitConeLeg q k) ≫ χ =
          eqToHom (congrArg (fun p : ElementsIndex S.functor ⟶ printedPresheaves (nerve D) ↦
            HomotopyCategory.mk (p.app (op ⦋0⦌) k)) hb) ≫
            (sieveFactorDiagramNatTrans m S hm hS).app (HomotopyCategory.mk k) := by
  let t := eqToHom (congrArg mapHomotopyCategory hb) ≫ sieveFactorDiagramNatTrans m S hm hS
  have ht : ∀ ⦃k k' : (ElementsIndex S.functor) _⦋0⦌⦄ (e : Edge k k'),
      homMk (e.map (colimitConeDiagram q)) ≫ t.app (HomotopyCategory.mk k') =
        t.app (HomotopyCategory.mk k) := by
    intro k k' e
    have h := t.naturality (homMk e)
    rw [mapHomotopyCategory_map_homMk] at h
    exact h.trans (Category.comp_id _)
  obtain ⟨χ, hχ⟩ := hq.exists_homMk_colimitConeLeg_comp_eq (sieveSource_isTruncated m hm)
    (fun k ↦ t.app (HomotopyCategory.mk k)) ht
  refine ⟨χ, fun k ↦ (hχ k).trans ?_⟩
  dsimp only [t, NatTrans.comp_app]
  rw [eqToHom_app]
  rfl

section OrdinaryUniversalProperty

variable {T : (printedPresheaves (nerve D)) _⦋0⦌}

/-- A compatible family on the ordinary sieve of representables gives a map
of the lifted ordinary sieve presheaf into the actual restricted Hom presheaf. -/
def liftedSieveFamilyMap
    (t : elementSource S.functor ⋙ homotopyYoneda (nerve D) ⟶
      (Functor.const S.functor.Elementsᵒᵖ).obj (HomotopyCategory.mk T)) :
    S.functor ⋙ uliftFunctor.{u + 1, u} ⟶ (restrictedHom (nerve D)).obj (HomotopyCategory.mk T) where
  app d := ↾fun x ↦ t.app (op (S.functor.elementsMk d x.down))
  naturality {d d'} f := by
    ext x
    let g : S.functor.elementsMk d x.down ⟶
        S.functor.elementsMk d' (S.functor.map f x.down) := Functor.Elements.homMk f
    have h := t.naturality g.op
    change (homotopyYoneda (nerve D)).map f.unop ≫
        t.app (op (S.functor.elementsMk d x.down)) =
      t.app (op (S.functor.elementsMk d' (S.functor.map f x.down))) ≫ 𝟙 _ at h
    rw [Category.comp_id] at h
    exact h.symm

/-- Every compatible family with zero-truncated target factors through the
canonical actual sieve factors. -/
theorem exists_sieveFactorNatTrans_extension (hT : IsTruncatedObject 0 T)
    (t : elementSource S.functor ⋙ homotopyYoneda (nerve D) ⟶
      (Functor.const S.functor.Elementsᵒᵖ).obj (HomotopyCategory.mk T)) :
    ∃ ψ : HomotopyCategory.mk U ⟶ HomotopyCategory.mk T,
      ∀ e, sieveFactor m S hm hS e ≫ ψ = t.app e := by
  let U₀ : TruncatedPresheaves D := ⟨HomotopyCategory.mk U, sieveSource_isTruncated m hm⟩
  let T₀ : TruncatedPresheaves D := ⟨HomotopyCategory.mk T, hT⟩
  let ff := restrictedHomFullyFaithful D
  let n := (sieveIso m S hS hm).hom ≫ liftedSieveFamilyMap S t
  let ψ : U₀ ⟶ T₀ := ff.preimage n
  have hψ := ff.map_preimage (X := U₀) (Y := T₀) n
  refine ⟨ψ.hom, fun e ↦ ?_⟩
  let d := e.unop.obj
  let x : (S.functor ⋙ uliftFunctor.{u + 1, u}).obj d := ULift.up e.unop.val
  have h := ConcreteCategory.congr_hom (congr_app hψ d)
    ((sieveIso m S hS hm).inv.app d x)
  change sieveFactor m S hm hS e ≫ ψ.hom =
    (liftedSieveFamilyMap S t).app d
      ((sieveIso m S hS hm).hom.app d ((sieveIso m S hS hm).inv.app d x)) at h
  rw [Iso.inv_hom_id_app_apply] at h
  exact h

/-- Maps into a zero-truncated presheaf are determined by their composites
with the canonical actual sieve factorizations. -/
theorem sieveFactor_hom_ext (hT : IsTruncatedObject 0 T)
    {ψ ψ' : HomotopyCategory.mk U ⟶ HomotopyCategory.mk T}
    (h : ∀ e, sieveFactor m S hm hS e ≫ ψ = sieveFactor m S hm hS e ≫ ψ') :
    ψ = ψ' := by
  let U₀ : TruncatedPresheaves D := ⟨HomotopyCategory.mk U, sieveSource_isTruncated m hm⟩
  let T₀ : TruncatedPresheaves D := ⟨HomotopyCategory.mk T, hT⟩
  let ff := restrictedHomFullyFaithful D
  have he : (ObjectProperty.homMk ψ : U₀ ⟶ T₀) = ObjectProperty.homMk ψ' := by
    apply ff.map_injective
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro k
    let i := (sieveIso m S hS hm).app d
    obtain ⟨x, hx⟩ := i.toEquiv.symm.surjective k
    let e := op (S.functor.elementsMk d x.down)
    have hk : sieveFactor m S hm hS e = k := hx
    change k ≫ ψ = k ≫ ψ'
    rw [← hk]
    exact h e
  exact congrArg (fun f : U₀ ⟶ T₀ ↦ f.hom) he

end OrdinaryUniversalProperty

section ConeFactorization

variable {K C : SSet.{u + 1}} [K.Quasicategory] [C.Quasicategory]

/-- The legs of an actual native cone form a natural transformation of
homotopy-category diagrams into the constant cone point. -/
def homotopyConeLegs (q : simplicialRightCone K ⟶ C) :
    mapHomotopyCategory (colimitConeDiagram q) ⟶
      (Functor.const K.HomotopyCategory).obj (HomotopyCategory.mk (colimitConeApex q)) where
  app k := homMk (colimitConeLeg q (HomotopyCategory.objEquiv k))
  naturality x y f := by
    induction x using HomotopyCategory.rec with | mk x =>
      induction y using HomotopyCategory.rec with | mk y =>
        let : ((𝟭 SSet).obj K).Quasicategory := inferInstanceAs K.Quasicategory
        obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
        change K.Edge x y at e
        change (mapHomotopyCategory (colimitConeDiagram q)).map (homMk e) ≫
          homMk (colimitConeLeg q y) = homMk (colimitConeLeg q x) ≫ 𝟙 _
        rw [mapHomotopyCategory_map_homMk, Category.comp_id]
        exact homMk_map_comp_homMk_colimitConeLeg q e

end ConeFactorization

/-- The native colimit legs, with their source identified as the literal
printed Yoneda diagram of the sieve. -/
def sievePrintedConeLegs
    (q : simplicialRightCone (ElementsIndex S.functor) ⟶ printedPresheaves (nerve D))
    (hb : simplicialRightConeDiagram.app (ElementsIndex S.functor) ≫ q =
      printedYonedaFamily (sieveNativeSource S)) :
    mapHomotopyCategory (printedYonedaFamily (sieveNativeSource S)) ⟶
      (Functor.const (ElementsIndex S.functor).HomotopyCategory).obj
        (HomotopyCategory.mk (colimitConeApex q)) := by
  let : (ElementsIndex S.functor).Quasicategory :=
    (quasicategory_ulift_iff (nerve S.functor.Elementsᵒᵖ)).2 inferInstance
  exact eqToHom (congrArg mapHomotopyCategory hb.symm) ≫ homotopyConeLegs q

set_option backward.isDefEq.respectTransparency false in
/-- The map from any native colimit cone apex to the sieve subobject
intertwines the whole natural family of printed representable legs. -/
theorem exists_sievePrintedConeLegs_comp
    (q : simplicialRightCone (ElementsIndex S.functor) ⟶ printedPresheaves (nerve D))
    (hq : IsColimitDiagram q)
    (hb : simplicialRightConeDiagram.app (ElementsIndex S.functor) ≫ q =
      printedYonedaFamily (sieveNativeSource S)) :
    ∃ χ : HomotopyCategory.mk (colimitConeApex q) ⟶ HomotopyCategory.mk U,
      sievePrintedConeLegs S q hb ≫ (Functor.const _).map χ =
        sieveFactorDiagramNatTrans m S hm hS := by
  obtain ⟨χ, hχ⟩ := exists_sieveDensity_apexMap m S hm hS q hq hb
  refine ⟨χ, ?_⟩
  apply NatTrans.ext
  funext k
  induction k using HomotopyCategory.rec with | mk k =>
    let v := fun p : ElementsIndex S.functor ⟶ printedPresheaves (nerve D) ↦
      HomotopyCategory.mk (p.app (op ⦋0⦌) k)
    change (((eqToHom (congrArg mapHomotopyCategory hb.symm)).app (HomotopyCategory.mk k)) ≫
      homMk (colimitConeLeg q k)) ≫ χ = _
    rw [eqToHom_app, Category.assoc]
    change eqToHom (congrArg v hb.symm) ≫ (homMk (colimitConeLeg q k) ≫ χ) = _
    rw [hχ k, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- In the opposite direction, a zero-truncated printed-Yoneda cone receives
a map from the actual sieve subobject intertwining all canonical legs. -/
theorem exists_sievePrintedConeLegs_extension
    (q : simplicialRightCone (ElementsIndex S.functor) ⟶ printedPresheaves (nerve D))
    (hQ : IsTruncatedObject 0 (colimitConeApex q))
    (hb : simplicialRightConeDiagram.app (ElementsIndex S.functor) ≫ q =
      printedYonedaFamily (sieveNativeSource S)) :
    ∃ ψ : HomotopyCategory.mk U ⟶ HomotopyCategory.mk (colimitConeApex q),
      sieveFactorDiagramNatTrans m S hm hS ≫ (Functor.const _).map ψ =
        sievePrintedConeLegs S q hb := by
  let E := liftedNerveHomotopyFunctor (J := S.functor.Elementsᵒᵖ)
  let i := sieveNativeRepresentableIso S
  let legs := Functor.whiskerLeft E (sievePrintedConeLegs S q hb)
  let t := i.inv ≫ legs
  obtain ⟨ψ, hψ⟩ := exists_sieveFactorNatTrans_extension m S hm hS hQ t
  refine ⟨ψ, ?_⟩
  let ff := Functor.FullyFaithful.ofFullyFaithful
    ((Functor.whiskeringLeft _ _ (printedPresheaves (nerve D)).HomotopyCategory).obj E)
  apply ff.map_injective
  change Functor.whiskerLeft E (sieveFactorDiagramNatTrans m S hm hS ≫ (Functor.const _).map ψ) = legs
  rw [Functor.whiskerLeft_comp, sieveFactorDiagramNatTrans_whisker]
  change (i.hom ≫ sieveFactorNatTrans m S hm hS) ≫
    (Functor.const S.functor.Elementsᵒᵖ).map ψ = _
  rw [Category.assoc]
  have h : sieveFactorNatTrans m S hm hS ≫ (Functor.const S.functor.Elementsᵒᵖ).map ψ = t :=
    NatTrans.ext (funext hψ)
  rw [h]
  change i.hom ≫ i.inv ≫ legs = _
  rw [Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- A map from a zero-truncated native printed Yoneda colimit apex to the
actual sieve subobject that intertwines all canonical legs is an isomorphism. -/
theorem isIso_sievePrintedConeLegs_comp
    (q : simplicialRightCone (ElementsIndex S.functor) ⟶ printedPresheaves (nerve D))
    (hq : IsColimitDiagram q) (hQ : IsTruncatedObject 0 (colimitConeApex q))
    (hb : simplicialRightConeDiagram.app (ElementsIndex S.functor) ≫ q =
      printedYonedaFamily (sieveNativeSource S))
    (χ : HomotopyCategory.mk (colimitConeApex q) ⟶ HomotopyCategory.mk U)
    (hχ : sievePrintedConeLegs S q hb ≫ (Functor.const _).map χ =
        sieveFactorDiagramNatTrans m S hm hS) : IsIso χ := by
  obtain ⟨ψ, hψ⟩ := exists_sievePrintedConeLegs_extension m S hm hS q hQ hb
  have hA : sievePrintedConeLegs S q hb ≫ (Functor.const _).map (χ ≫ ψ) =
      sievePrintedConeLegs S q hb := by
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc, hχ, hψ]
  have hB : sieveFactorDiagramNatTrans m S hm hS ≫ (Functor.const _).map (ψ ≫ χ) =
      sieveFactorDiagramNatTrans m S hm hS := by
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc, hψ, hχ]
  have hleft : χ ≫ ψ = 𝟙 _ := by
    obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom (χ ≫ ψ)
    rw [← he, ← HomotopyCategory.homMk_id]
    apply hq.homMk_eq_of_isTruncatedObject hQ
    intro k
    have h := congr_app hA (HomotopyCategory.mk k)
    rw [he, HomotopyCategory.homMk_id, Category.comp_id]
    change ((eqToHom (congrArg mapHomotopyCategory hb.symm)).app (HomotopyCategory.mk k) ≫
      homMk (colimitConeLeg q k)) ≫ (χ ≫ ψ) =
      (eqToHom (congrArg mapHomotopyCategory hb.symm)).app (HomotopyCategory.mk k) ≫
        homMk (colimitConeLeg q k) at h
    rw [Category.assoc] at h
    exact (cancel_epi _).1 h
  have hright : ψ ≫ χ = 𝟙 _ := by
    apply sieveFactor_hom_ext m S hm hS (sieveSource_isTruncated m hm)
    intro e
    let E := liftedNerveHomotopyFunctor (J := S.functor.Elementsᵒᵖ)
    have h := congrArg (Functor.whiskerLeft E) hB
    rw [Functor.whiskerLeft_comp, sieveFactorDiagramNatTrans_whisker] at h
    have h' := congr_app h e
    change ((sieveNativeRepresentableIso S).hom.app e ≫ sieveFactor m S hm hS e) ≫ (ψ ≫ χ) =
      (sieveNativeRepresentableIso S).hom.app e ≫ sieveFactor m S hm hS e at h'
    rw [Category.assoc] at h'
    rw [Category.comp_id]
    exact (cancel_epi _).1 h'
  exact ⟨⟨ψ, hleft, hright⟩⟩

/-- The map from the literal printed-Yoneda colimit apex to the actual sieve
subobject can be chosen as an isomorphism preserving every canonical factor. -/
theorem exists_sieveDensityCone_canonical :
    ∃ (q : simplicialRightCone (ElementsIndex S.functor) ⟶ printedPresheaves (nerve D))
      (hb : simplicialRightConeDiagram.app (ElementsIndex S.functor) ≫ q =
        printedYonedaFamily (sieveNativeSource S)),
      IsColimitDiagram q ∧
      ∃ χ : HomotopyCategory.mk (colimitConeApex q) ⟶ HomotopyCategory.mk U,
        IsIso χ ∧ sievePrintedConeLegs S q hb ≫ (Functor.const _).map χ =
          sieveFactorDiagramNatTrans m S hm hS := by
  obtain ⟨q, hb, hq, ⟨i⟩⟩ := exists_sieveDensityCone m S hm hS
  have hQ : IsTruncatedObject 0 (colimitConeApex q) :=
    (isTruncatedObject_iff_of_iso i 0).2 (sieveSource_isTruncated m hm)
  obtain ⟨χ, hχ⟩ := exists_sievePrintedConeLegs_comp m S hm hS q hq hb
  exact ⟨q, hb, hq, χ, isIso_sievePrintedConeLegs_comp m S hm hS q hq hQ hb χ hχ, hχ⟩

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposing the canonical factors with the actual sieve subobject map
recovers the literal printed Yoneda images of the original sieve arrows. -/
def sieveArrowNatTrans :
    elementSource S.functor ⋙ homotopyYoneda (nerve D) ⟶
      (Functor.const S.functor.Elementsᵒᵖ).obj ((homotopyYoneda (nerve D)).obj (HomotopyCategory.mk c)) where
  app e := (homotopyYoneda (nerve D)).map (X := (elementSource S.functor).obj e)
    (Y := HomotopyCategory.mk c) e.unop.val.val
  naturality {e e'} f := by
    change (homotopyYoneda (nerve D)).map ((elementSource S.functor).map f) ≫
      (homotopyYoneda (nerve D)).map e'.unop.val.val =
      (homotopyYoneda (nerve D)).map e.unop.val.val ≫ 𝟙 _
    rw [← CategoryTheory.Functor.map_comp, Category.comp_id]
    exact congrArg (homotopyYoneda (nerve D)).map (congrArg Subtype.val f.unop.map_val)

theorem sieveFactorNatTrans_comp :
    sieveFactorNatTrans m S hm hS ≫ (Functor.const S.functor.Elementsᵒᵖ).map (homMk m) =
      sieveArrowNatTrans S :=
  NatTrans.ext (funext (sieveFactor_comp m S hm hS))

set_option backward.isDefEq.respectTransparency false in
/-- For the canonical density colimit, composing its legs through the
actual monomorphism gives precisely the ordinary sieve arrows under printed
Yoneda, including the source equivalence. -/
theorem sieveDensityCone_legs_comp
    (q : simplicialRightCone (ElementsIndex S.functor) ⟶ printedPresheaves (nerve D))
    (hb : simplicialRightConeDiagram.app (ElementsIndex S.functor) ≫ q =
      printedYonedaFamily (sieveNativeSource S))
    (χ : HomotopyCategory.mk (colimitConeApex q) ⟶ HomotopyCategory.mk U)
    (hχ : sievePrintedConeLegs S q hb ≫ (Functor.const _).map χ =
      sieveFactorDiagramNatTrans m S hm hS) :
    Functor.whiskerLeft (liftedNerveHomotopyFunctor (J := S.functor.Elementsᵒᵖ))
      (sievePrintedConeLegs S q hb ≫ (Functor.const _).map (χ ≫ homMk m)) =
      (sieveNativeRepresentableIso S).hom ≫ sieveArrowNatTrans S := by
  rw [CategoryTheory.Functor.map_comp, ← Category.assoc, hχ, Functor.whiskerLeft_comp,
    sieveFactorDiagramNatTrans_whisker]
  change ((sieveNativeRepresentableIso S).hom ≫ sieveFactorNatTrans m S hm hS) ≫
    (Functor.const S.functor.Elementsᵒᵖ).map (homMk m) = _
  rw [Category.assoc, sieveFactorNatTrans_comp]

end

end HigherToposTheory.OrdinaryPresheafDensity
