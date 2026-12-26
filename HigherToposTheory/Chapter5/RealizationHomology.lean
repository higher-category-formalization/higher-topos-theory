module

public import HigherToposTheory.Chapter1.RealizedBooleanCube
public import HigherToposTheory.Chapter1.SingularWeakEquivalences
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import Mathlib.AlgebraicTopology.SingularHomology.Basic

import HigherToposTheory.Chapter5.SimplicialCoveringHomology
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Simplicial homology and singular homology of realizations

The unit of realization followed by singularization induces a natural isomorphism from
simplicial homology to singular homology of the realization. For pairs, realize the inclusion
and apply the singular functor to both spaces and to the realized inclusion. The same unit
induces an isomorphism on relative homology by the long exact sequence.
-/

public section

open CategoryTheory Limits HomologicalComplex SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.KanHomotopyCategory

universe u

namespace HigherToposTheory

/-- A geometric weak equivalence induces a quasi-isomorphism of simplicial chains. -/
theorem quasiIso_chainComplexMap_of_geometricWeakEquivalence (R : AddCommGrpCat.{u})
    {K L : SSet.{u}} {f : K ⟶ L} (hf : simplicialGeometricWeakEquivalences f) :
    QuasiIso (SSet.chainComplexMap f R) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have := toKanHomotopyCategory_isLocalization.{u}
  let H := SSet.homologyFunctor R n
  have hH : anodyneExtensions.IsInvertedBy H := fun _ _ f hf ↦ by
    have := quasiIso_chainComplexMap_of_anodyneExtensions R hf
    exact (quasiIsoAt_iff_isIso_homologyMap (SSet.chainComplexMap f R) n).1 inferInstance
  let F := Localization.lift H hH toKanHomotopyCategory
  let e : toKanHomotopyCategory ⋙ F ≅ H := Localization.fac _ hH _
  have := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences f hf
  change IsIso (H.map f)
  rw [← NatIso.naturality_1 e f]
  change IsIso (e.inv.app _ ≫ F.map (toKanHomotopyCategory.map f) ≫ e.hom.app _)
  infer_instance

/-- The realization–singular adjunction unit induces the natural comparison of absolute
homology in all degrees. -/
noncomputable def simplicialHomologyIsoSingularHomology (R : AddCommGrpCat.{u}) (n : ℕ) :
    SSet.homologyFunctor R n ≅ SSet.toTop ⋙
      (AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{u} n).obj R := by
  refine NatIso.ofComponents (fun K ↦ ?_) (fun {K L} f ↦ ?_)
  · have := quasiIso_chainComplexMap_of_geometricWeakEquivalence R
      (simplicialGeometricWeakEquivalences_unit K)
    let f := SSet.homologyMap (sSetTopAdj.unit.app K) R n
    have hf : IsIso f :=
      (quasiIsoAt_iff_isIso_homologyMap (SSet.chainComplexMap (sSetTopAdj.unit.app K) R) n).1
        inferInstance
    exact @asIso _ _ _ _ f hf
  · change SSet.homologyMap f R n ≫ SSet.homologyMap (sSetTopAdj.unit.app L) R n =
      SSet.homologyMap (sSetTopAdj.unit.app K) R n ≫
        SSet.homologyMap (TopCat.toSSet.map (SSet.toTop.map f)) R n
    rw [← SSet.homologyMap_comp, ← SSet.homologyMap_comp]
    exact congrArg (fun g : K ⟶ TopCat.toSSet.obj (SSet.toTop.obj L) ↦
      SSet.homologyMap g R n) (sSetTopAdj.unit.naturality f)

@[simp]
theorem simplicialHomologyIsoSingularHomology_hom_app (R : AddCommGrpCat.{u}) (n : ℕ)
    (K : SSet.{u}) :
    (simplicialHomologyIsoSingularHomology R n).hom.app K =
      SSet.homologyMap (sSetTopAdj.unit.app K) R n := by
  unfold simplicialHomologyIsoSingularHomology
  rfl

/-- Realize the two simplicial sets in a pair and take the singular complexes of both
realizations and of the realized inclusion. -/
@[expose] noncomputable def realizationSingularPair : SSetPair.{u} ⥤ SSetPair.{u} where
  obj P := by
    haveI : Mono (SSet.toTop.map P.hom) :=
      (TopCat.mono_iff_injective _).2 (RealizedBooleanCube.injective_realization P.hom)
    exact SSetPair.of (TopCat.toSSet.map (SSet.toTop.map P.hom))
  map {P Q} φ := SSetPair.homMk
    ((SSet.toTop ⋙ TopCat.toSSet).map φ.left)
    ((SSet.toTop ⋙ TopCat.toSSet).map φ.right) (by
      change ((SSet.toTop ⋙ TopCat.toSSet).map φ.left) ≫
          ((SSet.toTop ⋙ TopCat.toSSet).map Q.hom) =
        ((SSet.toTop ⋙ TopCat.toSSet).map P.hom) ≫ ((SSet.toTop ⋙ TopCat.toSSet).map φ.right)
      simpa only [← Functor.map_comp] using (SSet.toTop ⋙ TopCat.toSSet).congr_map (MorphismProperty.Arrow.w φ))
  map_id P := by
    apply MorphismProperty.Arrow.Hom.ext
    · exact (SSet.toTop ⋙ TopCat.toSSet).map_id P.left
    · exact (SSet.toTop ⋙ TopCat.toSSet).map_id P.right
  map_comp φ ψ := by
    apply MorphismProperty.Arrow.Hom.ext
    · exact (SSet.toTop ⋙ TopCat.toSSet).map_comp φ.left ψ.left
    · exact (SSet.toTop ⋙ TopCat.toSSet).map_comp φ.right ψ.right

/-- The two adjunction unit maps form a morphism of pairs. -/
noncomputable def realizationSingularPairUnit :
    𝟭 SSetPair.{u} ⟶ realizationSingularPair.{u} where
  app P := SSetPair.homMk (sSetTopAdj.unit.app P.left) (sSetTopAdj.unit.app P.right)
    (sSetTopAdj.unit.naturality P.hom).symm
  naturality _ _ φ := MorphismProperty.Arrow.Hom.ext
    (sSetTopAdj.unit.naturality φ.left) (sSetTopAdj.unit.naturality φ.right)

private noncomputable def pairChainComplexShortComplexMap {P Q : SSetPair.{u}} (φ : P ⟶ Q)
    (R : AddCommGrpCat.{u}) : P.chainComplexShortComplex R ⟶ Q.chainComplexShortComplex R where
  τ₁ := SSet.chainComplexMap φ.left R
  τ₂ := SSet.chainComplexMap φ.right R
  τ₃ := SSetPair.chainComplexMap φ R
  comm₁₂ := by
    change ((SSet.chainComplexFunctor AddCommGrpCat.{u}).obj R).map φ.left ≫
        ((SSet.chainComplexFunctor AddCommGrpCat.{u}).obj R).map Q.hom =
      ((SSet.chainComplexFunctor AddCommGrpCat.{u}).obj R).map P.hom ≫
        ((SSet.chainComplexFunctor AddCommGrpCat.{u}).obj R).map φ.right
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact ((SSet.chainComplexFunctor AddCommGrpCat.{u}).obj R).congr_map
      (MorphismProperty.Arrow.w φ)
  comm₂₃ := ((SSetPair.chainComplexFunctorπ AddCommGrpCat.{u}).app R).naturality φ

/-- The connecting map in relative simplicial homology commutes with the maps of a pair. -/
@[reassoc]
theorem relativeSimplicialHomology_boundary_naturality {P Q : SSetPair.{u}} (φ : P ⟶ Q)
    (R : AddCommGrpCat.{u}) (n m : ℕ) (h : m + 1 = n) :
    P.homologyδ R n m h ≫ SSet.homologyMap φ.left R m =
      SSetPair.homologyMap φ R n ≫ Q.homologyδ R n m h :=
  HomologicalComplex.HomologySequence.δ_naturality (pairChainComplexShortComplexMap φ R)
    (P.shortExact_chainComplexShortComplex R) (Q.shortExact_chainComplexShortComplex R)
    n m (by simpa using h)

/-- A map of pairs inducing geometric weak equivalences on both simplicial sets
induces a quasi-isomorphism on relative chains. -/
theorem quasiIso_pairChainComplexMap_of_geometricWeakEquivalences
    (R : AddCommGrpCat.{u}) {P Q : SSetPair.{u}} (φ : P ⟶ Q)
    (hl : simplicialGeometricWeakEquivalences φ.left)
    (hr : simplicialGeometricWeakEquivalences φ.right) :
    QuasiIso (SSetPair.chainComplexMap φ R) :=
  HomologicalComplex.HomologySequence.quasiIso_τ₃
    (pairChainComplexShortComplexMap φ R)
    (P.shortExact_chainComplexShortComplex R)
    (Q.shortExact_chainComplexShortComplex R)
    (quasiIso_chainComplexMap_of_geometricWeakEquivalence R hl)
    (quasiIso_chainComplexMap_of_geometricWeakEquivalence R hr)

/-- The comparison of relative simplicial homology with singular homology of the realized
pair, induced by the realization–singular unit. -/
noncomputable def relativeSimplicialHomologyIsoSingularHomology (R : AddCommGrpCat.{u}) (n : ℕ) :
    SSetPair.homologyFunctor R n ≅ realizationSingularPair ⋙ SSetPair.homologyFunctor R n := by
  let α := Functor.whiskerRight realizationSingularPairUnit (SSetPair.homologyFunctor R n)
  have h (P : SSetPair.{u}) : IsIso (α.app P) := by
    have := quasiIso_pairChainComplexMap_of_geometricWeakEquivalences R
      (realizationSingularPairUnit.app P)
      (simplicialGeometricWeakEquivalences_unit P.left)
      (simplicialGeometricWeakEquivalences_unit P.right)
    exact (quasiIsoAt_iff_isIso_homologyMap _ n).1 inferInstance
  haveI : IsIso α := (NatTrans.isIso_iff_isIso_app α).2 h
  exact asIso α

@[simp]
theorem relativeSimplicialHomologyIsoSingularHomology_hom_app (R : AddCommGrpCat.{u})
    (n : ℕ) (P : SSetPair.{u}) :
    (relativeSimplicialHomologyIsoSingularHomology R n).hom.app P =
      SSetPair.homologyMap (realizationSingularPairUnit.app P) R n := by
  unfold relativeSimplicialHomologyIsoSingularHomology
  rfl

end HigherToposTheory
