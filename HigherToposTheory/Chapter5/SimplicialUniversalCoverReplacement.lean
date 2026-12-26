module

public import HigherToposTheory.Chapter5.SimplicialUniversalCover

import HigherToposTheory.Chapter1.FundamentalGroupoidComparison
import HigherToposTheory.Chapter1.FundamentalGroupoidTower
import HigherToposTheory.Chapter1.KanModelStructure
import all HigherToposTheory.Chapter5.SingularUnitFundamentalGroupoid

/-!
# Universal-cover recognition for arbitrary connected simplicial sets

Anodyne replacement over the group nerve preserves the fundamental groupoids of both the
base and its actual simplicial cover.
-/

public section

open CategoryTheory HomotopicalAlgebra SSet Opposite
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.simplicialCover

noncomputable section

variable {G : Type u} [Group G] {A : SSet.{u}}

private theorem mapFundamentalGroupoid_comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    SSet.mapFundamentalGroupoid (f ≫ g) = SSet.mapFundamentalGroupoid f ⋙
      SSet.mapFundamentalGroupoid g := by
  simpa only [SSet.mapFundamentalGroupoid, Functor.map_comp] using
    Truncated.mapFundamentalGroupoid_comp ((SSet.truncation 2).map f) ((SSet.truncation 2).map g)

private theorem mapHomotopyCategory_based_bijective_of_mapFundamentalGroupoid
    {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) (x : X _⦋0⦌)
    (hf : Function.Bijective ((SSet.mapFundamentalGroupoid f).map
      (X := SSet.FundamentalGroupoid.mk x) (Y := SSet.FundamentalGroupoid.mk x))) :
    Function.Bijective ((mapHomotopyCategory f).map
      (X := HomotopyCategory.mk x) (Y := HomotopyCategory.mk x)) := by
  let xh := HomotopyCategory.mk x
  let y := (mapHomotopyCategory f).obj xh
  let FF := Cat.equivOfIso (homotopyCategoryIsoFundamentalGroupoid X)
  let GG := Cat.equivOfIso (homotopyCategoryIsoFundamentalGroupoid Y)
  have hX : Function.Bijective ((toFundamentalGroupoid X).map (X := xh) (Y := xh)) :=
    FF.fullyFaithfulFunctor.map_bijective xh xh
  have hY : Function.Bijective ((toFundamentalGroupoid Y).map (X := y) (Y := y)) :=
    GG.fullyFaithfulFunctor.map_bijective y y
  apply (hY.of_comp_iff' _).1
  change Function.Bijective ((mapHomotopyCategory f ⋙ toFundamentalGroupoid Y).map
    (X := xh) (Y := xh))
  rw [toFundamentalGroupoid_natural]
  exact hf.comp hX

private theorem anodyneExtensions_mapOver {X Y : SSet.{u}} (f : X ⟶ Y)
    {α : X ⟶ BG G} {β : Y ⟶ BG G} (h : f ≫ β = α) (hf : SSet.anodyneExtensions f) :
    SSet.anodyneExtensions (mapOver f h) := by
  subst α
  have hs : mapOver f (β := β) rfl = map f β := by
    ext n p
    exact mapOver_app f rfl n p
  rw [hs]
  exact anodyneExtensions_map hf β

private def realizationFundamentalGroupoidEquiv (X : SSet.{u}) :
    X.FundamentalGroupoid ≌ _root_.FundamentalGroupoid (SSet.toTop.obj X) := by
  let Y := SSet.toTop.obj X
  let : (TopCat.toSSet.obj Y).KanComplex :=
    FundamentalGroupoidTower.singularInfinityGroupoid_kanComplex Y
  let : (SSet.mapFundamentalGroupoid (sSetTopAdj.unit.app X)).IsEquivalence :=
    isEquivalence_mapFundamentalGroupoid_singularRealizationUnit X
  exact (SSet.mapFundamentalGroupoid (sSetTopAdj.unit.app X)).asEquivalence.trans
    ((Cat.equivOfIso (homotopyCategoryIsoFundamentalGroupoid (TopCat.toSSet.obj Y))).symm.trans
      (Cat.equivOfIso (FundamentalGroupoidTower.singularHomotopyCategoryIsoFundamentalGroupoid Y)))

/-- The realization of the actual simplicial cover classified by a map inducing a based
fundamental-group isomorphism on a connected simplicial set is simply connected. -/
theorem simplyConnectedSpace_toTop_of_bijective_based_fundamentalGroup (α : A ⟶ BG G)
    [A.IsConnected] (b : A _⦋0⦌)
    (hα : Function.Bijective ((SSet.mapFundamentalGroupoid α).map
      (X := SSet.FundamentalGroupoid.mk b) (Y := SSet.FundamentalGroupoid.mk b))) :
    SimplyConnectedSpace (SSet.toTop.obj (simplicialCover α)) := by
  let F := MorphismProperty.factorizationData modelCategoryQuillen.J.rlp.llp
    modelCategoryQuillen.J.rlp α
  let b' := F.i.app (op ⦋0⦌) b
  have hi : SSet.anodyneExtensions F.i := F.hi
  let : Fibration F.p := (modelCategoryQuillen.fibration_iff _).2 F.hp
  let : F.Z.KanComplex := isFibrant_of_fibration F.p
  have hwi := simplicialGeometricWeakEquivalences_of_anodyneExtensions hi
  let e₀ := Equiv.ofBijective (SSet.mapπ₀ F.i)
    ((CategoryTheory.isIso_iff_bijective _).1
      (simplicialGeometricWeakEquivalences_invertedBy_components F.i hwi))
  let : F.Z.IsConnected := (SSet.isConnected_iff _).2
    ⟨⟨fun x y ↦ e₀.symm.injective (Subsingleton.elim _ _)⟩, ⟨b'⟩⟩
  let : (SSet.mapFundamentalGroupoid F.i).IsEquivalence :=
    isEquivalence_mapFundamentalGroupoid_of_simplicialGeometricWeakEquivalences hwi
  let a := SSet.FundamentalGroupoid.mk b
  let a' := SSet.FundamentalGroupoid.mk b'
  have hcomp : Function.Bijective ((SSet.mapFundamentalGroupoid F.i ⋙
      SSet.mapFundamentalGroupoid F.p).map (X := a) (Y := a)) := by
    rw [← mapFundamentalGroupoid_comp, F.fac]
    exact hα
  have hib : Function.Bijective ((SSet.mapFundamentalGroupoid F.i).map (X := a) (Y := a)) :=
    (Functor.FullyFaithful.ofFullyFaithful _).map_bijective a a
  have hpb : Function.Bijective ((SSet.mapFundamentalGroupoid F.p).map (X := a') (Y := a')) :=
    (Function.Bijective.of_comp_iff _ hib).1 hcomp
  have hsc := simplyConnectedSpace_toTop_of_kan_of_bijective_based_end F.p b'
    (mapHomotopyCategory_based_bijective_of_mapFundamentalGroupoid F.p b' hpb)
  let k : simplicialCover α ⟶ simplicialCover F.p := mapOver F.i F.fac
  let : (SSet.mapFundamentalGroupoid k).IsEquivalence :=
    isEquivalence_mapFundamentalGroupoid_of_simplicialGeometricWeakEquivalences
      (simplicialGeometricWeakEquivalences_of_anodyneExtensions (anodyneExtensions_mapOver F.i F.fac hi))
  let E := (realizationFundamentalGroupoidEquiv (simplicialCover α)).symm.trans
    ((SSet.mapFundamentalGroupoid k).asEquivalence.trans
      (realizationFundamentalGroupoidEquiv (simplicialCover F.p)))
  exact ⟨hsc.equiv_unit.map E.trans⟩

end
end HigherToposTheory.simplicialCover
