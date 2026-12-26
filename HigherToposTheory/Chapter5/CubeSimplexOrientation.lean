module

public import HigherToposTheory.Chapter1.CubeBoundaryExtension
public import HigherToposTheory.Chapter1.RealizedSimplexBoundary
public import HigherToposTheory.Chapter5.AttachmentKillsRelativeHomology

import all HigherToposTheory.Chapter5.RealizationHomology

/-!
# The integral orientation of the full cube pair

The cube and realized simplex give two models of the same disk pair. This
comparison uses their actual boundary inclusions, including the empty boundary
in dimension zero. The orientation of the simplex transports to relative
singular homology of the cube pair. The class of a map out of the cube pair
then agrees with the class of the corresponding realized relative disk.
-/

public section

open CategoryTheory SSet
open scoped Topology unitInterval

universe u

namespace HigherToposTheory.CubeSimplexOrientation

open RelativeDiskAttachment

noncomputable section

/-- The inclusion of the full cube boundary, with both spaces lifted to `TopCat.{u}`. -/
abbrev cubeBoundaryInclusion (n : ℕ) :
    TopCat.of (ULift.{u} (Cube.boundary (Fin n))) ⟶ TopCat.of (ULift.{u} (I^(Fin n))) :=
  TopCat.ofHom ⟨fun x ↦ ULift.up x.down.val,
    continuous_uliftUp.comp (continuous_subtype_val.comp continuous_uliftDown)⟩

instance (n : ℕ) : Mono (cubeBoundaryInclusion.{u} n) :=
  (TopCat.mono_iff_injective _).2 fun _ _ h ↦
    ULift.ext (Subtype.ext (congrArg ULift.down h))

/-- The cube and its full boundary as an arrow in spaces. -/
abbrev cubePair (n : ℕ) : Arrow TopCat.{u} :=
  Arrow.mk (cubeBoundaryInclusion n)

private def cubeToDiskPairIso : (n : ℕ) →
    cubePair.{u} n ≅ Arrow.mk (TopCat.diskBoundaryInclusion n)
  | 0 => by
    letI : IsEmpty (Cube.boundary (Fin 0)) := ⟨fun x ↦ by
      obtain ⟨i, _⟩ := x.property
      exact Fin.elim0 i⟩
    letI : IsEmpty (TopCat.diskBoundary.{u} 0) :=
      inferInstanceAs (IsEmpty (ULift.{u} (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1)))
    letI : Unique (TopCat.disk.{u} 0) := by
      change Unique (ULift.{u} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1))
      exact ⟨⟨ULift.up ⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩,
        fun _ ↦ Subsingleton.elim _ _⟩
    let boundary : ULift.{u} (Cube.boundary (Fin 0)) ≃ₜ TopCat.diskBoundary.{u} 0 :=
      Homeomorph.empty
    let cube : ULift.{u} (I^(Fin 0)) ≃ₜ TopCat.disk.{u} 0 :=
      Homeomorph.homeomorphOfUnique _ _
    refine Arrow.isoMk (TopCat.isoOfHomeo boundary) (TopCat.isoOfHomeo cube) ?_
    apply TopCat.ext
    intro x
    obtain ⟨i, _⟩ := (x : ULift.{u} (Cube.boundary (Fin 0))).down.property
    exact Fin.elim0 i
  | d + 1 => by
    let boundary := (Homeomorph.ulift.trans (CubeBoundarySphere.cubeBoundaryToSphere d)).trans
      Homeomorph.ulift.symm
    let cube := (Homeomorph.ulift.trans (CubeBoundarySphere.cubeToBall d)).trans
      Homeomorph.ulift.symm
    refine Arrow.isoMk (TopCat.isoOfHomeo boundary) (TopCat.isoOfHomeo cube) ?_
    apply TopCat.ext
    intro x
    apply ULift.ext
    apply Subtype.ext
    change (CubeBoundarySphere.cubeBoundaryToSphere d x.down).val =
      (CubeBoundarySphere.cubeToBall d x.down.val).val
    have h := DFunLike.congr_fun (CubeBoundarySphere.cubeToBall_comp_subtypeVal d) x.down
    exact (SphereExtendsToBall.sphereInclusion_val d _).symm.trans
      (congrArg Subtype.val h).symm

/-- The strict comparison of the full cube pair with the realized simplex and its boundary. -/
def cubeToSimplexPairIso (n : ℕ) :
    cubePair.{u} n ≅ Arrow.mk (SSet.toTop.map (SSet.boundary.{u} n).ι) :=
  cubeToDiskPairIso n ≪≫ (RealizedSimplex.boundaryArrowIso n).symm

/-- The singular simplicial pair of the lifted cube and its full boundary. -/
abbrev singularCubePair (n : ℕ) : SSetPair.{u} :=
  singularPairOfMono (cubeBoundaryInclusion n)

/-- A strict cube pair map induces a map of the actual singular simplicial pairs. -/
def singularCubePairMap {X A : TopCat.{u}} {i : A ⟶ X} [Mono i] {n : ℕ}
    (q : cubePair n ⟶ Arrow.mk i) : singularCubePair n ⟶ singularPairOfMono i :=
  let f := TopCat.toSSet.mapArrow.map q
  SSetPair.homMk f.left f.right (Arrow.w f)

/-- The singular pair comparison induced by the strict cube-to-simplex isomorphism. -/
def singularCubeToSimplexPairIso (n : ℕ) :
    singularCubePair.{u} n ≅ realizationSingularPair.obj (simplexDiskPair n) :=
  let e := TopCat.toSSet.mapArrow.mapIso (cubeToSimplexPairIso n)
  MorphismProperty.Arrow.isoMk (Arrow.leftFunc.mapIso e) (Arrow.rightFunc.mapIso e)
    (Arrow.w e.hom)

/-- The top relative homology of the singular cube pair, oriented by the standard simplex. -/
def cubeTopHomologyIso (n : ℕ) (R : AddCommGrpCat.{u}) :
    R ≅ (singularCubePair.{u} n).homology R n :=
  diskTopHomologyIso n R ≪≫
    (relativeSimplicialHomologyIsoSingularHomology R n).app (simplexDiskPair n) ≪≫
    (SSetPair.homologyFunctor R n).mapIso (singularCubeToSimplexPairIso n).symm

/-- The image of the integral unit under the transported simplex orientation. -/
def cubeGenerator (n : ℕ) :
    (singularCubePair.{u} n).homology (C := AddCommGrpCat.{u})
      (AddCommGrpCat.of (ULift.{u} ℤ)) n :=
  (cubeTopHomologyIso n (AddCommGrpCat.of (ULift.{u} ℤ))).hom (ULift.up 1)

private theorem unit_comp_singularCubePairMap {X A : TopCat.{u}} {i : A ⟶ X} [Mono i] {n : ℕ}
    (q : cubePair n ⟶ Arrow.mk i) :
    realizationSingularPairUnit.app (simplexDiskPair n) ≫
        (singularCubeToSimplexPairIso n).inv ≫ singularCubePairMap q =
      singularDiskMap ((cubeToSimplexPairIso n).inv ≫ q) := by
  have hr : (realizationSingularPairUnit.app (simplexDiskPair n) ≫
      (singularCubeToSimplexPairIso n).inv ≫ singularCubePairMap q).right =
      (singularDiskMap ((cubeToSimplexPairIso n).inv ≫ q)).right := by
    rw [singularDiskMap_right]
    change sSetTopAdj.unit.app _ ≫ TopCat.toSSet.map (cubeToSimplexPairIso n).inv.right ≫
        TopCat.toSSet.map q.right =
      sSetTopAdj.homEquiv _ _ ((cubeToSimplexPairIso n).inv.right ≫ q.right)
    rw [Adjunction.homEquiv_unit, Functor.map_comp]
  apply MorphismProperty.Arrow.Hom.ext
  · apply (cancel_mono (singularPairOfMono i).hom).1
    rw [MorphismProperty.Arrow.w, MorphismProperty.Arrow.w, hr]
  · exact hr

/-- The image of the cube generator is the simplex disk class of the composed disk map. -/
theorem homologyMap_cubeGenerator {X A : TopCat.{u}} {i : A ⟶ X} [Mono i] {n : ℕ}
    (q : cubePair n ⟶ Arrow.mk i) :
    SSetPair.homologyMap (singularCubePairMap q) (AddCommGrpCat.of (ULift.{u} ℤ)) n
        (cubeGenerator n) =
      SSetPair.homologyMap (singularDiskMap ((cubeToSimplexPairIso n).inv ≫ q))
        (AddCommGrpCat.of (ULift.{u} ℤ)) n
        ((diskTopHomologyIso n (AddCommGrpCat.of (ULift.{u} ℤ))).hom (ULift.up 1)) := by
  let R := AddCommGrpCat.of (ULift.{u} ℤ)
  have h : (cubeTopHomologyIso n R).hom ≫ SSetPair.homologyMap (singularCubePairMap q) R n =
      (diskTopHomologyIso n R).hom ≫
        SSetPair.homologyMap (singularDiskMap ((cubeToSimplexPairIso n).inv ≫ q)) R n := by
    simp only [cubeTopHomologyIso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom,
      relativeSimplicialHomologyIsoSingularHomology_hom_app, Category.assoc]
    change _ ≫ SSetPair.homologyMap (realizationSingularPairUnit.app (simplexDiskPair n)) R n ≫
        SSetPair.homologyMap (singularCubeToSimplexPairIso n).inv R n ≫
        SSetPair.homologyMap (singularCubePairMap q) R n = _
    rw [← SSetPair.homologyMap_comp, ← SSetPair.homologyMap_comp, unit_comp_singularCubePairMap]
  exact ConcreteCategory.congr_hom h (ULift.up 1)

end

end HigherToposTheory.CubeSimplexOrientation
