module

public import HigherToposTheory.Chapter6.DerivedProperBaseChangeCubicalOrdinary
public import LeanFormalizations.Topology.RelativeSingularHomotopy
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.CategoryTheory.Types.Basic

/-!
# The comparison triangle for the literal relative pairs

The singular side is the integral dual of the short exact sequence of singular
chains. The comparison takes a square on the two absolute section values and
identifies the supported vertex and its connecting map.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite Pretriangulated TopologicalSpace
open scoped Simplicial

namespace HigherToposTheory.DerivedProperBaseChange

private abbrev Z := AddCommGrpCat.of (ULift.{0} ℤ)

private abbrev pairCochainDual :=
  (HomologicalComplex.opFunctor AddCommGrpCat.{0} (ComplexShape.down ℕ)) ⋙
    (preadditiveYoneda.obj Z).mapHomologicalComplex (ComplexShape.down ℕ).symm

/-- Dualize the stock short complex of singular chains of a pair. -/
def singularPairCochainSequence (P : TopPair.{0}) :
    ShortComplex (CochainComplex AddCommGrpCat.{0} ℕ) := by
  let D : (ChainComplex AddCommGrpCat.{0} ℕ)ᵒᵖ ⥤ CochainComplex AddCommGrpCat.{0} ℕ := pairCochainDual
  let S := ((TopPair.toSSetPair.obj P).chainComplexShortComplex Z).op
  have hD : D.PreservesZeroMorphisms := by
    refine ⟨fun A B ↦ ?_⟩
    ext n : 1
    change (preadditiveYoneda.obj Z).map ((0 : unop B ⟶ unop A).f n).op = 0
    simp
  exact ShortComplex.mk (D.map S.f) (D.map S.g) (by rw [← D.map_comp, S.zero, hD.map_zero])

private def singularChainSplitting (P : SSetPair.{0}) (n : ℕ) :
    ((P.chainComplexShortComplex Z).map (eval _ _ n)).Splitting := by
  classical
  let S := (P.chainComplexShortComplex Z).map (eval _ _ n)
  have hS : S.ShortExact := (P.shortExact_chainComplexShortComplex Z).map_of_exact _
  let i := P.hom.app (op ⦋n⦌)
  have hi : Function.Injective i := (CategoryTheory.mono_iff_injective i).mp inferInstance
  let r : S.X₂ ⟶ S.X₁ := Sigma.desc fun y ↦
    if hy : ∃ x, i x = y then P.left.ιChainComplex (R := Z) hy.choose else 0
  refine ShortComplex.Splitting.ofExactOfRetraction S hS.exact r ?_ hS.epi_g
  apply SSet.chainComplex_hom_ext
  intro x
  change P.left.ιChainComplex x ≫ (SSet.chainComplexMap P.hom Z).f n ≫ r =
    P.left.ιChainComplex x ≫ 𝟙 _
  rw [SSet.ι_chainComplexMap_f_assoc, Category.comp_id]
  change Sigma.ι (fun _ ↦ Z) (i x) ≫ r = _
  dsimp only [r]
  rw [Sigma.ι_comp_desc, dite_eq_left (show ∃ x', i x' = i x from ⟨x, rfl⟩)]
  congr 1
  exact hi (Classical.choose_spec (show ∃ x', i x' = i x from ⟨x, rfl⟩))

/-- The dual sequence is exact because the inclusion of the simplices of the
subspace splits in each chain degree. -/
theorem singularPairCochainSequence_shortExact (P : TopPair.{0}) :
    (singularPairCochainSequence P).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro n
  exact (((singularChainSplitting (TopPair.toSSetPair.obj P) n).op).map
    (preadditiveYoneda.obj Z)).shortExact

private abbrev eNat := ComplexShape.embeddingUpNat

/-- Extend the short exact cochain sequence to integer degrees by zero. -/
def singularPairCochainSequenceZ (P : TopPair.{0}) :
    ShortComplex (CochainComplex AddCommGrpCat.{0} ℤ) :=
  (singularPairCochainSequence P).map (eNat.extendFunctor _)

theorem singularPairCochainSequenceZ_shortExact (P : TopPair.{0}) :
    (singularPairCochainSequenceZ P).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro j
  let S := singularPairCochainSequence P
  by_cases hj : ∃ i, eNat.f i = j
  · obtain ⟨i, hi⟩ := hj
    exact ShortComplex.shortExact_of_iso
      (S.mapNatIso (eNat.extendFunctorCompEvalIso AddCommGrpCat.{0} hi)).symm
      ((singularPairCochainSequence_shortExact P).map_of_exact (eval _ _ i))
  · exact (ShortComplex.Splitting.ofIsZero _
      (S.X₁.isZero_extend_X eNat j (fun i hi ↦ hj ⟨i, hi⟩))
      (S.X₂.isZero_extend_X eNat j (fun i hi ↦ hj ⟨i, hi⟩))
      (S.X₃.isZero_extend_X eNat j (fun i hi ↦ hj ⟨i, hi⟩))).shortExact

private def singularPairChainSequenceMap {P Q : SSetPair.{0}} (f : P ⟶ Q) :
    P.chainComplexShortComplex Z ⟶ Q.chainComplexShortComplex Z where
  τ₁ := SSet.chainComplexMap f.hom.left Z
  τ₂ := SSet.chainComplexMap f.hom.right Z
  τ₃ := SSetPair.chainComplexMap f Z
  comm₁₂ := by
    let F := (SSet.chainComplexFunctor AddCommGrpCat.{0}).obj Z
    change F.map f.hom.left ≫ F.map Q.hom = F.map P.hom ≫ F.map f.hom.right
    rw [← F.map_comp, ← F.map_comp]
    exact F.congr_map f.hom.w
  comm₂₃ := ((SSetPair.chainComplexFunctorπ AddCommGrpCat.{0}).app Z).naturality f

private def singularPairCochainSequenceMap {P Q : TopPair.{0}} (f : P ⟶ Q) :
    singularPairCochainSequence Q ⟶ singularPairCochainSequence P := by
  let D : (ChainComplex AddCommGrpCat.{0} ℕ)ᵒᵖ ⥤ CochainComplex AddCommGrpCat.{0} ℕ :=
    pairCochainDual
  let g := ShortComplex.opMap (singularPairChainSequenceMap (TopPair.toSSetPair.map f))
  refine ShortComplex.Hom.mk (D.map g.τ₁) (D.map g.τ₂) (D.map g.τ₃) ?_ ?_
  · change D.map g.τ₁ ≫ D.map _ = D.map _ ≫ D.map g.τ₂
    rw [← D.map_comp, ← D.map_comp, g.comm₁₂]
  · change D.map g.τ₂ ≫ D.map _ = D.map _ ≫ D.map g.τ₃
    rw [← D.map_comp, ← D.map_comp, g.comm₂₃]

/-- The actual open and its intersection with the closed complement, as a
topological pair with its literal inclusion. -/
abbrev literalBoundaryPair {Y : TopCat.{0}} (V U : Opens Y) : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of U) (Subtype.val ⁻¹' (V : Set Y)ᶜ)

/-- The relative open in the closed complement and the closed part of the
singular pair have the same points with their open and boundary conditions
in the opposite order. -/
def literalBoundaryPairHomeomorph {Y : TopCat.{0}} (V U : Opens Y) :
    (literalBoundaryPair V U).snd ≃ₜ OpenExtensionByZero.boundaryOpen V U where
  toFun x := ⟨⟨x.val.val, x.property⟩, x.val.property⟩
  invFun x := ⟨⟨x.val.val, x.property⟩, x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

/-- Inclusion of literal pairs, along a shrinking of the ambient open. -/
def literalBoundaryPairInclusion {Y : TopCat.{0}} (V : Opens Y) {U U' : Opens Y} (h : U' ≤ U) :
    literalBoundaryPair V U' ⟶ literalBoundaryPair V U :=
  let j : U' → U := Set.inclusion h
  let hj : Continuous j := continuous_inclusion h
  TopPair.ofHom (TopCat.ofHom ⟨j, hj⟩)
    (TopCat.ofHom ⟨fun x ↦ ⟨j x.val, x.property⟩,
      (hj.comp continuous_subtype_val).subtype_mk _⟩) rfl

local instance : HasDerivedCategory.{1} AddCommGrpCat.{0} := HasDerivedCategory.standard _

local instance (Y : TopCat.{0}) : HasDerivedCategory.{1} (Y.Sheaf AddCommGrpCat.{0}) :=
  HasDerivedCategory.standard _

/-- The singular triangle whose second arrow is ordinary restriction of
singular cochains and whose first vertex is the relative cochain complex. -/
def singularPairTriangle (P : TopPair.{0}) : Triangle (DerivedCategory AddCommGrpCat.{0}) :=
  DerivedCategory.triangleOfSES (singularPairCochainSequenceZ_shortExact P)

theorem singularPairTriangle_distinguished (P : TopPair.{0}) :
    singularPairTriangle P ∈ distTriang (DerivedCategory AddCommGrpCat.{0}) :=
  DerivedCategory.triangleOfSES_distinguished _

/-- Restriction of singular cochains on all three vertices, including the
relative cochains, commutes with the connecting morphism. -/
def singularPairTriangleMap {P Q : TopPair.{0}} (f : P ⟶ Q) :
    singularPairTriangle Q ⟶ singularPairTriangle P :=
  DerivedCategory.triangleOfSES.map (singularPairCochainSequenceZ_shortExact Q)
    (singularPairCochainSequenceZ_shortExact P)
    ((eNat.extendFunctor AddCommGrpCat.{0}).mapShortComplex.map (singularPairCochainSequenceMap f))

/-- The ordinary section triangle viewed in the unbounded derived category. -/
def ordinarySectionTriangle {Y : TopCat.{0}} (V U : Opens Y) :
    Triangle (DerivedCategory AddCommGrpCat.{0}) :=
  DerivedCategory.Plus.ι.mapTriangle.obj (derivedBoundarySectionTriangle V U)

theorem ordinarySectionTriangle_distinguished {Y : TopCat.{0}} (V U : Opens Y) :
    ordinarySectionTriangle V U ∈ distTriang (DerivedCategory AddCommGrpCat.{0}) :=
  DerivedCategory.Plus.ι.map_distinguished _ (derivedBoundarySectionTriangle_distinguished V U)

/-- Restriction of ordinary derived sections on the three vertices, induced
by the usual open-restriction natural transformation. -/
def ordinarySectionTriangleRestriction {Y : TopCat.{0}} (V : Opens Y)
    {U U' : Opens Y} (h : U' ≤ U) :
    ordinarySectionTriangle V U ⟶ ordinarySectionTriangle V U' := by
  let τ := ((CategoryTheory.sheafSections (Opens.grothendieckTopology Y) AddCommGrpCat.{0}).map
    (homOfLE h).op).rightDerivedFunctorPlus
  let T := ordinaryBoundaryTriangle V
  apply DerivedCategory.Plus.ι.mapTriangle.map
  refine Triangle.homMk _ _ (τ.app T.obj₁) (τ.app T.obj₂) (τ.app T.obj₃)
    (τ.naturality T.mor₁) (τ.naturality T.mor₂) ?_
  change ((abelianOpenSections U).rightDerivedFunctorPlus.map T.mor₃ ≫
      (Functor.commShiftIso (abelianOpenSections U).rightDerivedFunctorPlus (1 : ℤ)).hom.app T.obj₁) ≫
        (τ.app T.obj₁)⟦(1 : ℤ)⟧' =
    τ.app T.obj₃ ≫ ((abelianOpenSections U').rightDerivedFunctorPlus.map T.mor₃ ≫
      (Functor.commShiftIso (abelianOpenSections U').rightDerivedFunctorPlus (1 : ℤ)).hom.app T.obj₁)
  rw [Category.assoc, NatTrans.shift_app_comm τ, ← Category.assoc, τ.naturality, Category.assoc]

/-- The remaining comparison at a literal pair. The isomorphisms of the two
absolute values must identify their actual restriction arrows. -/
structure AbsoluteSectionComparison {Y : TopCat.{0}} (V U : Opens Y) where
  ambient : (ordinarySectionTriangle V U).obj₂ ≅ (singularPairTriangle (literalBoundaryPair V U)).obj₂
  boundary : (ordinarySectionTriangle V U).obj₃ ≅ (singularPairTriangle (literalBoundaryPair V U)).obj₃
  restriction : (ordinarySectionTriangle V U).mor₂ ≫ boundary.hom =
    ambient.hom ≫ (singularPairTriangle (literalBoundaryPair V U)).mor₂

/-- A supplied comparison of restriction arrows gives a comparison of the
relative vertices that intertwines the connecting maps. This asserts existence
at the specified pair. Naturality across different pairs requires coherent data. -/
theorem AbsoluteSectionComparison.exists_triangleIso {Y : TopCat.{0}} {V U : Opens Y}
    (h : AbsoluteSectionComparison V U) :
    ∃ (e : ordinarySectionTriangle V U ≅ singularPairTriangle (literalBoundaryPair V U)),
      e.hom.hom₂ = h.ambient.hom ∧ e.hom.hom₃ = h.boundary.hom := by
  let S := ordinarySectionTriangle V U
  let T := singularPairTriangle (literalBoundaryPair V U)
  have hS : S ∈ distTriang _ := ordinarySectionTriangle_distinguished V U
  have hT : T ∈ distTriang _ := singularPairTriangle_distinguished _
  obtain ⟨a, h₁, h₃⟩ :=
    complete_distinguished_triangle_morphism₁ S T hS hT h.ambient.hom h.boundary.hom h.restriction
  let f : S ⟶ T := Triangle.homMk S T a h.ambient.hom h.boundary.hom h₁ h.restriction h₃
  have ha : IsIso f.hom₁ := isIso₁_of_isIso₂₃ f hS hT
    (show IsIso h.ambient.hom from inferInstance) (show IsIso h.boundary.hom from inferInstance)
  have : IsIso f := Triangle.isIso_of_isIsos f ha
    (show IsIso h.ambient.hom from inferInstance) (show IsIso h.boundary.hom from inferInstance)
  exact ⟨asIso f, rfl, rfl⟩

/-- A coherent comparison over all ambient opens. It suffices to supply
isomorphisms on the two absolute vertices of the natural triangle map. -/
structure NaturalSectionTriangleComparison {Y : TopCat.{0}} (V : Opens Y) where
  map (U : Opens Y) : ordinarySectionTriangle V U ⟶ singularPairTriangle (literalBoundaryPair V U)
  ambient_isIso (U : Opens Y) : IsIso (map U).hom₂
  boundary_isIso (U : Opens Y) : IsIso (map U).hom₃
  naturality {U U' : Opens Y} (h : U' ≤ U) :
    ordinarySectionTriangleRestriction V h ≫ map U' =
      map U ≫ singularPairTriangleMap (literalBoundaryPairInclusion V h)

/-- A natural comparison on the absolute vertices gives the relative
comparison on the original supported vertex. -/
def NaturalSectionTriangleComparison.relativeIso {Y : TopCat.{0}} {V : Opens Y}
    (c : NaturalSectionTriangleComparison V) (U : Opens Y) :
    (ordinarySectionTriangle V U).obj₁ ≅ (singularPairTriangle (literalBoundaryPair V U)).obj₁ :=
  letI := isIso₁_of_isIso₂₃ (c.map U) (ordinarySectionTriangle_distinguished V U)
    (singularPairTriangle_distinguished _) (c.ambient_isIso U) (c.boundary_isIso U)
  asIso (c.map U).hom₁

/-- The relative isomorphisms respect the actual restriction maps. -/
theorem NaturalSectionTriangleComparison.relativeIso_natural {Y : TopCat.{0}} {V U U' : Opens Y}
    (c : NaturalSectionTriangleComparison V) (h : U' ≤ U) :
    (ordinarySectionTriangleRestriction V h).hom₁ ≫ (c.relativeIso U').hom =
      (c.relativeIso U).hom ≫ (singularPairTriangleMap (literalBoundaryPairInclusion V h)).hom₁ :=
  congrArg TriangleMorphism.hom₁ (c.naturality h)

/-- The comparison carries the ordinary connecting homomorphism to the
singular connecting homomorphism in every degree. -/
theorem NaturalSectionTriangleComparison.connecting {Y : TopCat.{0}} {V : Opens Y}
    (c : NaturalSectionTriangleComparison V) (U : Opens Y) (n : ℤ) :
    (DerivedCategory.homologyFunctor _ n).map (c.map U).hom₃ ≫
        DerivedCategory.HomologySequence.δ (singularPairTriangle (literalBoundaryPair V U)) n (n + 1) =
      DerivedCategory.HomologySequence.δ (ordinarySectionTriangle V U) n (n + 1) ≫
        (DerivedCategory.homologyFunctor _ (n + 1)).map (c.relativeIso U).hom :=
  (DerivedCategory.homologyFunctor _ 0).homologySequenceδ_naturality (c.map U) n (n + 1) rfl

/-- A natural comparison on this cube identifies the homology of the actual
shifted stage sections with the shifted integral relative singular cohomology
of the literal preimage pair. -/
def NaturalSectionTriangleComparison.shiftedStageHomologyIso (n : ℕ)
    (c : NaturalSectionTriangleComparison (cubeInterior (n + 1)))
    (I : InjectiveResolution (cubicalCoefficient (n + 1)))
    (V : Opens (HilbertCube × unitInterval)) (d : ℤ) :
    (shiftedStageSections n I V).homology d ≅
      ((singularPairCochainSequenceZ
        (literalBoundaryPair (cubeInterior (n + 1)) (Opens.comap (cubicalStage n) V))).X₁⟦(n : ℤ) + 1⟧).homology d := by
  let U := Opens.comap (cubicalStage n) V
  let K := (singularPairCochainSequenceZ (literalBoundaryPair (cubeInterior (n + 1)) U)).X₁
  let k := (n : ℤ) + 1
  let H := DerivedCategory.homologyFunctor AddCommGrpCat.{0} d
  have e : DerivedCategory.Q.obj (shiftedStageSections n I V) ≅
      (DerivedCategory.Q.obj K)⟦k⟧ :=
    shiftedStageDerivedSectionsIso n I V ≪≫ (shiftFunctor _ k).mapIso (c.relativeIso U)
  exact ((DerivedCategory.homologyFunctorFactors AddCommGrpCat.{0} d).app _).symm ≪≫
    H.mapIso (e ≪≫ ((DerivedCategory.Q.commShiftIso k).app K).symm) ≪≫
    (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{0} d).app _

end HigherToposTheory.DerivedProperBaseChange
