module

import HigherToposTheory.Chapter6.GeometricMorphismsNotSmallComplete
import Mathlib.Data.ZMod.Basic

/-!
# Examples for the Complete Formalization of HTT Warning 6.3.1.12

This example exercises the public API of
`HigherToposTheory.Chapter6.GeometricMorphismsNotSmallComplete`:

1. **Official HTT 6.3.1.10 ∞-topos non-smallness:** invokes
   `not_isEssentiallySmallQuasicategory_funGeometricMorphisms`,
   `not_essentiallySmall_homotopyCategory_funGeometricMorphisms`, and
   `exists_infinityTopoi_not_essentiallySmall_funGeometricMorphisms` on `funGeometricMorphisms`.
2. **Torsion-free and finite-torsion classifying witnesses:** uses
   `ordinaryGeometricMorphismsOpTypeEquivAddCommGrpCat` to produce explicit ordinary geometric
   morphisms `Type 0 ⟶ ClassifyingToposAb.{0}` classifying `ℤ` (infinite, torsion-free) and
   `ZMod 2` (finite, 2-torsion), proves they are non-isomorphic in
   `OrdinaryGeometricMorphisms (Type 0) ClassifyingToposAb.{0}`, and checks via
   `nonempty_iso_mapCommGrp_universalAbGroup` that the inverse image pulls back `universalAbGroup`
   to the classified abelian group object.
3. **Non-`Set` ordinary Grothendieck topos witnesses:** invokes
   `ordinaryGeometricMorphismsOpEquivCommGrp` on `ClassifyingToposAb.{0}` itself
   (`isOrdinaryTopos_classifyingToposAb.{0}`) and `exists_ordinaryGeometricMorphismsOp_equiv_commGrp`
   on an arbitrary `IsOrdinaryTopos.{0} E`.
4. **Classical non-smallness and smallness contrast (negative control):** invokes
   `not_essentiallySmall_ordinaryGeometricMorphisms_type_classifyingToposAb.{0}` alongside
   `isEssentiallySmallQuasicategory_funLower_spaces.{0}` and a direct proof that
   `OrdinaryGeometricMorphisms (Type 0) (Type 0)` is essentially `0`-small (every geometric
   morphism `Type 0 ⟶ Type 0` has direct image isomorphic to `𝟭 (Type 0)`).
-/

open CategoryTheory Limits Opposite HigherToposTheory
open HigherToposTheory.GeometricMorphismsNotSmall

namespace Examples.GeometricMorphismsNotSmallComplete

noncomputable section

/-- 1. Official HTT 6.3.1.10 `funGeometricMorphisms` non-smallness at universe `0`. -/
example :
    ¬ IsEssentiallySmallQuasicategory.{0}
      (funGeometricMorphisms.{0, 1} spaces.{0} classifyingToposOfSets.{0} : SSet.{1}) :=
  not_isEssentiallySmallQuasicategory_funGeometricMorphisms.{0}

example :
    ¬ EssentiallySmall.{0}
      (funGeometricMorphisms.{0, 1} spaces.{0} classifyingToposOfSets.{0} :
        SSet.{1}).HomotopyCategory :=
  not_essentiallySmall_homotopyCategory_funGeometricMorphisms.{0}

example :
    ∃ (X Y : SSet.{1}),
      IsInfinityTopos.{0, 1} X ∧ IsInfinityTopos.{0, 1} Y ∧
        ¬ IsEssentiallySmallQuasicategory.{0} (funGeometricMorphisms.{0, 1} X Y : SSet.{1}) ∧
        ¬ EssentiallySmall.{0} (funGeometricMorphisms.{0, 1} X Y : SSet.{1}).HomotopyCategory :=
  exists_infinityTopoi_not_essentiallySmall_funGeometricMorphisms.{0}

/-- 2. The geometric morphism `Type 0 ⟶ ClassifyingToposAb.{0}` classifying the infinite
torsion-free abelian group `ℤ`. -/
def geomMorphismInt : OrdinaryGeometricMorphisms (Type 0) ClassifyingToposAb.{0} :=
  unop (ordinaryGeometricMorphismsOpTypeEquivAddCommGrpCat.{0}.inverse.obj (AddCommGrpCat.of ℤ))

/-- 3. The geometric morphism `Type 0 ⟶ ClassifyingToposAb.{0}` classifying the finite 2-torsion
abelian group `ZMod 2` (confirming that `ClassifyingToposAb` classifies torsion abelian groups,
not only torsion-free ones). -/
def geomMorphismZMod2 : OrdinaryGeometricMorphisms (Type 0) ClassifyingToposAb.{0} :=
  unop (ordinaryGeometricMorphismsOpTypeEquivAddCommGrpCat.{0}.inverse.obj (AddCommGrpCat.of (ZMod 2)))

/-- `geomMorphismInt` and `geomMorphismZMod2` are non-isomorphic in
`OrdinaryGeometricMorphisms (Type 0) ClassifyingToposAb.{0}`. -/
example : IsEmpty (geomMorphismInt ≅ geomMorphismZMod2) := by
  refine ⟨fun e ↦ ?_⟩
  let eAb : AddCommGrpCat.of ℤ ≅ AddCommGrpCat.of (ZMod 2) :=
    (ordinaryGeometricMorphismsOpTypeEquivAddCommGrpCat.{0}.counitIso.app
      (AddCommGrpCat.of ℤ)).symm ≪≫
    ordinaryGeometricMorphismsOpTypeEquivAddCommGrpCat.{0}.functor.mapIso e.op.symm ≪≫
    ordinaryGeometricMorphismsOpTypeEquivAddCommGrpCat.{0}.counitIso.app (AddCommGrpCat.of (ZMod 2))
  let eType : ℤ ≃ ZMod 2 := Iso.toEquiv ((forget AddCommGrpCat).mapIso eAb)
  exact not_finite_iff_infinite.mpr inferInstance (Finite.of_equiv (ZMod 2) eType.symm)

/-- Pulling back `universalAbGroup.{0}` along the inverse image functor of `geomMorphismZMod2`
recovers an internal abelian group object in `Type 0` isomorphic to the image of
`op geomMorphismZMod2` under `ordinaryGeometricMorphismsOpEquivCommGrp`. -/
example :
    ∃ (L : ClassifyingToposAb.{0} ⥤ Type 0) (_ : L ⊣ geomMorphismZMod2.obj)
      (_ : PreservesFiniteLimits L),
      letI : L.Braided := Functor.Braided.ofChosenFiniteProducts L
      Nonempty
        ((ordinaryGeometricMorphismsOpEquivCommGrp isOrdinaryTopos_type.{0}).functor.obj
            (op geomMorphismZMod2) ≅
          L.mapCommGrp.obj universalAbGroup.{0}) := by
  rcases geomMorphismZMod2.property with ⟨L, ⟨adj⟩, hL⟩
  exact ⟨L, adj, hL,
    nonempty_iso_mapCommGrp_universalAbGroup isOrdinaryTopos_type.{0} geomMorphismZMod2 L adj⟩

/-- 4. Non-`Set` Grothendieck topos witness: `ClassifyingToposAb.{0}` itself is an ordinary
Grothendieck topos, and `ordinaryGeometricMorphismsOpEquivCommGrp` classifies its geometric
endomorphisms by its internal abelian group objects; we also exercise the unbundled theorem
`exists_ordinaryGeometricMorphismsOp_equiv_commGrp` on an arbitrary `IsOrdinaryTopos.{0} E`. -/
example :
    (OrdinaryGeometricMorphisms ClassifyingToposAb.{0} ClassifyingToposAb.{0})ᵒᵖ ≌
      CommGrp ClassifyingToposAb.{0} :=
  ordinaryGeometricMorphismsOpEquivCommGrp isOrdinaryTopos_classifyingToposAb.{0}

example {E : Type 1} [Category.{0} E] (hE : IsOrdinaryTopos.{0} E) :
    letI : HasFiniteLimits E := hE.hasFiniteLimits
    letI : CartesianMonoidalCategory E := CartesianMonoidalCategory.ofHasFiniteProducts
    letI : BraidedCategory E := BraidedCategory.ofCartesianMonoidalCategory
    Nonempty ((OrdinaryGeometricMorphisms E ClassifyingToposAb.{0})ᵒᵖ ≌ CommGrp E) :=
  exists_ordinaryGeometricMorphismsOp_equiv_commGrp hE

/-- 5. Classical non-smallness of `OrdinaryGeometricMorphisms (Type 0) ClassifyingToposAb.{0}`. -/
example : ¬ EssentiallySmall.{0} (OrdinaryGeometricMorphisms (Type 0) ClassifyingToposAb.{0}) :=
  not_essentiallySmall_ordinaryGeometricMorphisms_type_classifyingToposAb.{0}

/-- 6. Negative controls / positive smallness contrasts:
- On the ∞-topos side, `funLower spaces.{0} spaces.{0}` is essentially `0`-small.
- On the classical side, every geometric morphism `Type 0 ⟶ Type 0` has direct image naturally
  isomorphic to `𝟭 (Type 0)`, so `OrdinaryGeometricMorphisms (Type 0) (Type 0)` is essentially
  `0`-small. -/
example : IsEssentiallySmallQuasicategory.{0} (funLower spaces.{0} spaces.{0}) :=
  isEssentiallySmallQuasicategory_funLower_spaces.{0}

example : EssentiallySmall.{0} (OrdinaryGeometricMorphisms (Type 0) (Type 0)) := by
  have hIsoId : ∀ G : OrdinaryGeometricMorphisms (Type 0) (Type 0),
      Nonempty (G ≅ ⟨𝟭 (Type 0), IsOrdinaryGeometricPushforward.of_isEquivalence (𝟭 (Type 0))⟩) := by
    intro G
    rcases G.property with ⟨L, ⟨adj⟩, hL⟩
    have hTerm : IsTerminal (L.obj PUnit) :=
      Types.isTerminalPUnit.isTerminalObj L PUnit
    let eTerm : L.obj PUnit ≅ PUnit := hTerm.uniqueUpToIso Types.isTerminalPUnit
    refine ⟨ObjectProperty.isoMk _ (NatIso.ofComponents (fun X ↦
      { hom := TypeCat.ofHom fun x ↦
          ((adj.homEquiv PUnit X).symm (TypeCat.ofHom fun _ ↦ x)) (eTerm.inv PUnit.unit)
        inv := TypeCat.ofHom fun x ↦
          ((adj.homEquiv PUnit X) (TypeCat.ofHom fun _ ↦ x)) PUnit.unit
        hom_inv_id := by
          ext x
          have hconst : TypeCat.ofHom (fun _ : L.obj PUnit ↦
              ((adj.homEquiv PUnit X).symm (TypeCat.ofHom fun _ ↦ x)) (eTerm.inv PUnit.unit)) =
              (adj.homEquiv PUnit X).symm (TypeCat.ofHom fun _ ↦ x) := by
            ext y
            have hy : y = eTerm.inv PUnit.unit := by
              have h1 := ConcreteCategory.congr_hom eTerm.hom_inv_id y
              change eTerm.inv (eTerm.hom y) = y at h1
              have h2 : eTerm.hom y = PUnit.unit := rfl
              rw [h2] at h1
              exact h1.symm
            rw [hy]
            rfl
          change ((adj.homEquiv PUnit X) (TypeCat.ofHom fun _ : L.obj PUnit ↦
              ((adj.homEquiv PUnit X).symm (TypeCat.ofHom fun _ ↦ x)) (eTerm.inv PUnit.unit))) PUnit.unit = x
          rw [hconst, Equiv.apply_symm_apply]
          rfl
        inv_hom_id := by
          ext x
          have hconst : TypeCat.ofHom (fun _ : PUnit ↦
              ((adj.homEquiv PUnit X) (TypeCat.ofHom fun _ : L.obj PUnit ↦ x)) PUnit.unit) =
              (adj.homEquiv PUnit X) (TypeCat.ofHom fun _ : L.obj PUnit ↦ x) := by
            ext ⟨⟩; rfl
          change ((adj.homEquiv PUnit X).symm (TypeCat.ofHom fun _ : PUnit ↦
              ((adj.homEquiv PUnit X) (TypeCat.ofHom fun _ : L.obj PUnit ↦ x)) PUnit.unit))
              (eTerm.inv PUnit.unit) = x
          rw [hconst, Equiv.symm_apply_apply]
          rfl })
      (fun {X Y} f ↦ by
        ext x
        have h1 := adj.homEquiv_naturality_right_symm (TypeCat.ofHom fun _ : PUnit ↦ x) f
        exact ConcreteCategory.congr_hom h1 (eTerm.inv PUnit.unit)))⟩
  let F : Discrete PUnit.{1} ⥤ OrdinaryGeometricMorphisms (Type 0) (Type 0) :=
    Discrete.functor fun _ ↦
      ⟨𝟭 (Type 0), IsOrdinaryGeometricPushforward.of_isEquivalence (𝟭 (Type 0))⟩
  have : F.Full :=
    { map_surjective := fun {a b} f ↦ by
        rcases a with ⟨⟨⟩⟩
        rcases b with ⟨⟨⟩⟩
        refine ⟨𝟙 _, ?_⟩
        apply ObjectProperty.hom_ext
        ext X x
        have hnat := ConcreteCategory.congr_hom (f.hom.naturality (TypeCat.ofHom fun _ : PUnit ↦ x))
          PUnit.unit
        change f.hom.app X x = x at hnat
        exact hnat.symm }
  have : F.Faithful :=
    { map_injective := fun _ ↦ Subsingleton.elim _ _ }
  have : F.EssSurj :=
    { mem_essImage := fun G ↦ ⟨⟨PUnit.unit⟩, ⟨(hIsoId G).some.symm⟩⟩ }
  have : F.IsEquivalence := {}
  exact ⟨Discrete PUnit.{1}, inferInstance, ⟨F.asEquivalence.symm⟩⟩

end

end Examples.GeometricMorphismsNotSmallComplete
