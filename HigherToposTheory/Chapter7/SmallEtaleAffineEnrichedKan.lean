module

public import HigherToposTheory.Chapter7.SmallEtaleAffineEnrichedAdjunction
public import HigherToposTheory.Chapter1.EnrichedQuillenEquivalence

/-! Enrichment of the actual affine right Kan extension. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite SSet MonoidalCategory HomotopicalAlgebra
open HigherToposTheory.LocalModelStructure
open scoped Simplicial
attribute [local instance] diagramSimplicialEnrichment HigherToposTheory.kanQuillenModelCategory

namespace HigherToposTheory.SmallEtaleLimitSite

universe u

variable (X : Scheme.{u})

/-- The counit on an actual affine presheaf. -/
def affineRanCounitIso (F : (AffineSite X)ᵒᵖ ⥤ SSet.{u}) :
    (restrictAffinePresheaves X).obj ((extendAffinePresheaves X).obj F) ≅ F :=
  letI := restrictAffineAdjunction_counit_isIso X
  asIso ((restrictAffineAdjunction X).counit.app F)

set_option backward.isDefEq.respectTransparency false in
instance affineRan_restrictionHom_isIso (P Q : (AffineSite X)ᵒᵖ ⥤ SSet.{u}) :
    IsIso ((restrictAffineEnriched X).map
      ((extendAffinePresheaves X).obj P) ((extendAffinePresheaves X).obj Q)) := by
  let A := (extendAffinePresheaves X).obj P
  let B := (extendAffinePresheaves X).obj Q
  let c := affineRanCounitIso X Q
  let h := eHomWhiskerLeft SSet.{u} ((restrictAffinePresheaves X).obj A) c.hom
  let hh : IsIso h := by
    dsimp only [h]
    change IsIso (((eHomFunctor SSet.{u} _).obj (op ((restrictAffinePresheaves X).obj A))).map c.hom)
    exact Functor.map_isIso _ c.hom
  let hc : IsIso ((restrictAffineEnriched X).map A B ≫ h) :=
    inferInstanceAs (IsIso (affineEnrichedHomAdjunction X A Q))
  exact IsIso.of_isIso_comp_right ((restrictAffineEnriched X).map A B) h

/-- Enriched conjugation by the actual pointwise counit isomorphisms. -/
def affineRanConjugationMap (P Q : (AffineSite X)ᵒᵖ ⥤ SSet.{u}) :
    (P ⟶[SSet.{u}] Q) ⟶
      ((restrictAffinePresheaves X).obj ((extendAffinePresheaves X).obj P) ⟶[SSet.{u}]
        (restrictAffinePresheaves X).obj ((extendAffinePresheaves X).obj Q)) :=
  eHomWhiskerRight SSet.{u} (affineRanCounitIso X P).hom Q ≫
    eHomWhiskerLeft SSet.{u} _ (affineRanCounitIso X Q).inv

set_option backward.isDefEq.respectTransparency false in
private theorem affineRanConjugationMap_id (P : (AffineSite X)ᵒᵖ ⥤ SSet.{u}) :
    eId SSet.{u} P ≫ affineRanConjugationMap X P P =
      eId SSet.{u} ((restrictAffinePresheaves X).obj ((extendAffinePresheaves X).obj P)) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro a
  apply NatTrans.ext
  funext V
  ext m ⟨x, t⟩
  let c := affineRanCounitIso X P
  change (c.inv.app V).app m ((c.hom.app V).app m x) = x
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app c.hom_inv_id V) m) x

set_option backward.isDefEq.respectTransparency false in
private theorem affineRanConjugationMap_comp (P Q R : (AffineSite X)ᵒᵖ ⥤ SSet.{u}) :
    eComp SSet.{u} P Q R ≫ affineRanConjugationMap X P R =
      (affineRanConjugationMap X P Q ⊗ₘ affineRanConjugationMap X Q R) ≫
        eComp SSet.{u} _ _ _ := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  rintro ⟨a, b⟩
  apply NatTrans.ext
  funext V
  ext m ⟨x, t⟩
  let cP := affineRanCounitIso X P
  let cQ := affineRanCounitIso X Q
  let cR := affineRanCounitIso X R
  change (cR.inv.app V).app m ((b.app V).app m ((a.app V).app m ((cP.hom.app V).app m x, t), t)) =
    (cR.inv.app V).app m ((b.app V).app m
      ((cQ.hom.app V).app m ((cQ.inv.app V).app m ((a.app V).app m ((cP.hom.app V).app m x, t))), t))
  have h (y : (Q.obj V).obj m) : (cQ.hom.app V).app m ((cQ.inv.app V).app m y) = y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app cQ.inv_hom_id V) m) y
  rw [h]

/-- The restriction map on homs between right Kan extensions, with its actual inverse. -/
def affineRanRestrictionHomIso (P Q : (AffineSite X)ᵒᵖ ⥤ SSet.{u}) :
    ((extendAffinePresheaves X).obj P ⟶[SSet.{u}] (extendAffinePresheaves X).obj Q) ≅
      ((restrictAffineEnriched X).obj ((extendAffinePresheaves X).obj P) ⟶[SSet.{u}]
        (restrictAffineEnriched X).obj ((extendAffinePresheaves X).obj Q)) :=
  letI := affineRan_restrictionHom_isIso X P Q
  asIso ((restrictAffineEnriched X).map _ _)

set_option backward.isDefEq.respectTransparency false in
/-- Right Kan extension on all enriched mapping complexes. -/
def extendAffineEnriched : EnrichedFunctor SSet.{u}
    ((AffineSite X)ᵒᵖ ⥤ SSet.{u}) ((Site X)ᵒᵖ ⥤ SSet.{u}) where
  obj := (extendAffinePresheaves X).obj
  map P Q := affineRanConjugationMap X P Q ≫ (affineRanRestrictionHomIso X P Q).inv
  map_id P := by
    apply (cancel_mono (affineRanRestrictionHomIso X P P).hom).1
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    change _ = _ ≫ (restrictAffineEnriched X).map _ _
    rw [(restrictAffineEnriched X).map_id, affineRanConjugationMap_id]
    rfl
  map_comp P Q R := by
    apply (cancel_mono (affineRanRestrictionHomIso X P R).hom).1
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
    change _ = _ ≫ eComp SSet.{u} _ _ _ ≫ (restrictAffineEnriched X).map _ _
    rw [(restrictAffineEnriched X).map_comp, ← Category.assoc, tensorHom_comp_tensorHom]
    change _ = ((_ ≫ (affineRanRestrictionHomIso X P Q).inv ≫
      (affineRanRestrictionHomIso X P Q).hom) ⊗ₘ
      (_ ≫ (affineRanRestrictionHomIso X Q R).inv ≫
        (affineRanRestrictionHomIso X Q R).hom)) ≫ _
    simp only [Iso.inv_hom_id, Category.comp_id, affineRanConjugationMap_comp]
    rfl

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem extendAffineEnriched_map_restrict (P Q : (AffineSite X)ᵒᵖ ⥤ SSet.{u}) :
    (extendAffineEnriched X).map P Q ≫
      (restrictAffineEnriched X).map ((extendAffinePresheaves X).obj P)
        ((extendAffinePresheaves X).obj Q) = affineRanConjugationMap X P Q := by
  change (_ ≫ (affineRanRestrictionHomIso X P Q).inv) ≫
    (affineRanRestrictionHomIso X P Q).hom = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem restrictAffineEnriched_ordinary {P Q : (Site X)ᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q) :
    eHomEquiv SSet.{u} f ≫ (restrictAffineEnriched X).map P Q =
      eHomEquiv SSet.{u} ((restrictAffinePresheaves X).map f) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro a
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem affineRanConjugationMap_ordinary {P Q : (AffineSite X)ᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q) :
    eHomEquiv SSet.{u} f ≫ affineRanConjugationMap X P Q =
      eHomEquiv SSet.{u} ((affineRanCounitIso X P).hom ≫ f ≫ (affineRanCounitIso X Q).inv) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro a
  apply NatTrans.ext
  funext V
  ext m ⟨x, t⟩
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The enriched right adjoint recovers the original ordinary right Kan extension. -/
theorem enrichedUnderlying_extendAffine :
    enrichedUnderlying (extendAffineEnriched X) = extendAffinePresheaves X := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun P Q f ↦ ?_)
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  let R := restrictAffinePresheaves X
  let T := extendAffinePresheaves X
  let a := (enrichedUnderlying (extendAffineEnriched X)).map f
  let cP := affineRanCounitIso X P
  let cQ := affineRanCounitIso X Q
  have ha : R.map a = cP.hom ≫ f ≫ cQ.inv := by
    apply (eHomEquiv SSet.{u}).injective
    rw [← restrictAffineEnriched_ordinary, show eHomEquiv SSet.{u} a =
      eHomEquiv SSet.{u} f ≫ (extendAffineEnriched X).map P Q from Equiv.apply_symm_apply _ _,
      Category.assoc]
    change eHomEquiv SSet.{u} f ≫ (extendAffineEnriched X).map P Q ≫
      (restrictAffineEnriched X).map (T.obj P) (T.obj Q) = _
    rw [extendAffineEnriched_map_restrict, affineRanConjugationMap_ordinary]
    rfl
  apply ((restrictAffineAdjunction X).homEquiv (T.obj P) Q).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, ha]
  change (cP.hom ≫ f ≫ cQ.inv) ≫ cQ.hom = R.map (T.map f) ≫ cQ.hom
  rw [Category.assoc, Category.assoc, cQ.inv_hom_id, Category.comp_id]
  exact ((restrictAffineAdjunction X).counit.naturality f).symm

end HigherToposTheory.SmallEtaleLimitSite
