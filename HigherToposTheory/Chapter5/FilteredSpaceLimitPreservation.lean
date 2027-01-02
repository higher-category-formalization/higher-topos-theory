module

public import HigherToposTheory.Chapter4.ClassifiedLeftFibrationLimits
import all HigherToposTheory.Chapter4.ClassifiedLeftFibrationLimits
public import HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter2.CovariantPerfectness
import HigherToposTheory.Chapter2.LocallyCartesianConsequences
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.SmoothCovariantFiberEquivalence
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.FilteredGeometricWeakEquivalences
import all HigherToposTheory.Chapter5.FilteredSimplicialSetCharacterization
import HigherToposTheory.Chapter5.FilteredStageUnion
import HigherToposTheory.Chapter5.SmallFunctorCoreColimits
import LeanFormalizations.CategoryTheory.FilteredColimitTerminalCellReplacement
import LeanFormalizations.Quasicategories.FilteredColimitFiniteCotensor
import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne
import LeanFormalizations.Quasicategories.PosetNerveSubsets
import LeanFormalizations.Quasicategories.SimplicialDependentProduct
import LeanFormalizations.Quasicategories.SimplicialJoinSmallness

/-!
# Sections and filtered colimits of space diagrams

The forward implication of [HTT Proposition 5.3.3.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=412)
uses the left fibration of the universal colimit cone. Over a poset nerve, its
restrictions to principal lower ideals form an ordinary diagram in the
covariant slice. The inclusion of each maximal vertex is cofinal, so the
corresponding restriction has the same section test as the original vertex.

The ordinary colimit uses the actual inclusion cocone of the lower ideals.
Left-fibration replacement preserves this colimit. Section spaces over both
the input shape and its left cone commute with the ordinary colimit, and
pointwise colimitingness identifies the result with the actual universal apex.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- Sections over a fixed test diagram, functorial in maps over its base. -/
@[expose] def sectionSpaceInSlice {K S : SSet.{u}} (b : K ⟶ S) : Over S ⥤ SSet.{u} :=
  Over.post (ihom K) ⋙ Over.pullback (functionSpaceDiagramPoint b) ⋙ Over.forget _

theorem sectionSpaceInSlice_obj {K S : SSet.{u}} (b : K ⟶ S) (P : Over S) :
    (sectionSpaceInSlice b).obj P = sectionSpace P.hom b := rfl

theorem sectionSpaceInSlice_map {K S : SSet.{u}} (b : K ⟶ S) {P Q : Over S} (f : P ⟶ Q) :
    (sectionSpaceInSlice b).map f = sectionSpacePostcompose P.hom Q.hom f.left f.w b := by
  apply pullback.hom_ext <;> simp [sectionSpaceInSlice, sectionSpacePostcompose]

/-- Restriction on the actual sections, natural in the object of the slice. -/
def sectionSpaceInSliceRestriction {L K S : SSet.{u}} (i : L ⟶ K) (b : K ⟶ S) :
    sectionSpaceInSlice b ⟶ sectionSpaceInSlice (i ≫ b) where
  app P := sectionSpaceRestriction i P.hom b
  naturality P Q f := by
    rw [sectionSpaceInSlice_map, sectionSpaceInSlice_map]
    change sectionSpacePostcompose P.hom Q.hom f.left f.w b ≫
        sectionSpaceRestriction i Q.hom b =
      sectionSpaceRestriction i P.hom b ≫ sectionSpacePostcompose P.hom Q.hom f.left f.w (i ≫ b)
    apply pullback.hom_ext (f := (ihom L).map Q.hom) (g := functionSpaceDiagramPoint (i ≫ b))
    · simp only [sectionSpaceRestriction, sectionSpacePostcompose, Category.assoc,
        pullback.lift_fst_assoc, pullback.lift_fst]
      rw [← (pre i).naturality]
    · apply stdSimplex.isTerminalObj₀.hom_ext

/-- Sections over a `κ`-small simplicial test diagram commute with ordinary
`κ`-filtered colimits in the slice, including at `κ = ℵ₀`. -/
theorem preservesColimitsOfShape_sectionSpaceInSlice {K S : SSet.{u}} {κ : Cardinal.{u}}
    [Fact κ.IsRegular] (hK : IsKappaSmall K κ) (b : K ⟶ S)
    (A : Type u) [SmallCategory A] [IsCardinalFiltered A κ] :
    PreservesColimitsOfShape A (sectionSpaceInSlice b) := by
  let : PreservesColimitsOfShape A (ihom K) := by
    obtain h | h := (Fact.out : κ.IsRegular).aleph0_le.eq_or_lt
    · subst κ
      let : K.Finite := (isKappaSmall_aleph0_iff K).1 hK
      let : CategoryTheory.IsFiltered A := isFiltered_of_isCardinalFiltered A Cardinal.aleph0
      infer_instance
    · exact preservesCardinalFilteredColimits_ihom h hK A
  let : (Over.pullback (functionSpaceDiagramPoint b)).IsLeftAdjoint :=
    simplicialSlicePullback_isLeftAdjoint _
  let : PreservesColimitsOfShape A (Over.post (X := S) (ihom K)) := by
    constructor
    intro F
    constructor
    intro c hc
    refine ⟨isColimitOfReflects (Over.forget _) ?_⟩
    exact isColimitOfPreserves (ihom K) (isColimitOfPreserves (Over.forget S) hc)
  unfold sectionSpaceInSlice
  infer_instance

/-- If the stages and the colimit are left fibrations, a `κ`-small
section restriction that is an equivalence at each stage remains an
equivalence at the colimit. The restriction is along the original map
of simplicial test shapes. -/
theorem hasSimplicialHomotopyInverse_sectionSpaceRestriction_of_filtered_colimit
    {L K S : SSet.{u}} {κ : Cardinal.{u}} [Fact κ.IsRegular]
    (hL : IsKappaSmall L κ) (hK : IsKappaSmall K κ) (i : L ⟶ K) (b : K ⟶ S)
    {A : Type u} [SmallCategory A] [IsCardinalFiltered A κ] {F : A ⥤ Over S}
    {c : Cocone F} (hc : IsColimit c)
    (hp : leftFibrations c.pt.hom)
    (h : ∀ a, HasSimplicialHomotopyInverse (sectionSpaceRestriction i (F.obj a).hom b)) :
    HasSimplicialHomotopyInverse (sectionSpaceRestriction i c.pt.hom b) := by
  let : CategoryTheory.IsFiltered A := isFiltered_of_isCardinalFiltered A κ
  let : PreservesColimitsOfShape A (sectionSpaceInSlice b) :=
    preservesColimitsOfShape_sectionSpaceInSlice hK b A
  let : PreservesColimitsOfShape A (sectionSpaceInSlice (i ≫ b)) :=
    preservesColimitsOfShape_sectionSpaceInSlice hL (i ≫ b) A
  let r := sectionSpaceInSliceRestriction i b
  let : (sectionSpace c.pt.hom b).KanComplex := kanComplex_sectionSpace_left hp _
  let : (sectionSpace c.pt.hom (i ≫ b)).KanComplex := kanComplex_sectionSpace_left hp _
  apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
  exact isIso_toKanHomotopyCategory_map_of_filtered_isColimit
    (Functor.whiskerLeft F r) (isColimitOfPreserves (sectionSpaceInSlice b) hc)
    (isColimitOfPreserves (sectionSpaceInSlice (i ≫ b)) hc) (r.app c.pt)
    (fun a ↦ r.naturality (c.ι.app a))
    (fun a ↦ isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      (simplicialGeometricWeakEquivalences_of_homotopyInverse (h a)))

private theorem leftFibrationReplacementUnit_covariant {S : SSet.{u}} (X : Over S) :
    covariantHEquivalences S ((leftFibrationReplacementUnit S).app X) :=
  covariantHEquivalences_of_isLeftAnodyne _ ((isLeftAnodyne_iff_leftAnodyneExtensions _).2
    (leftAnodyneExtensions_leftFibrationReplacementUnit X))

private theorem zigzag_leftFibrationReplacement {S : SSet.{u}} {X Y : Over S}
    (f : X ⟶ Y) (hX : leftFibrations X.hom) (hf : covariantHEquivalences S f) :
    LeftFibrationCovariantZigzag X ((leftFibrationReplacement S).obj Y) :=
  .rel _ _ ⟨hX, leftFibrations_leftFibrationReplacement Y, f ≫ (leftFibrationReplacementUnit S).app Y,
    covariantHEquivalences_comp hf (leftFibrationReplacementUnit_covariant Y)⟩

/-- Transfer the section test through a strict filtered colimit in the
covariant slice. At each stage and at the target one may use a left
fibration compared to the strict model by actual covariant equivalences. -/
theorem hasSimplicialHomotopyInverse_sectionSpaceRestriction_of_filtered_covariantColimit
    {L K S : SSet.{u}} {κ : Cardinal.{u}} [Fact κ.IsRegular]
    (hL : IsKappaSmall L κ) (hK : IsKappaSmall K κ) (i : L ⟶ K) (b : K ⟶ S)
    {A : Type u} [SmallCategory A] [IsCardinalFiltered A κ] {F : A ⥤ Over S}
    {c : Cocone F} (hc : IsColimit c)
    (h : ∀ a, ∃ (X : Over S) (f : X ⟶ F.obj a), leftFibrations X.hom ∧
      covariantHEquivalences S f ∧ HasSimplicialHomotopyInverse (sectionSpaceRestriction i X.hom b))
    {P Q : Over S} (hQ : leftFibrations Q.hom)
    (f : c.pt ⟶ P) (g : Q ⟶ P) (hf : covariantHEquivalences S f) (hg : covariantHEquivalences S g) :
    HasSimplicialHomotopyInverse (sectionSpaceRestriction i Q.hom b) := by
  let R := leftFibrationReplacement S
  let : CategoryTheory.IsFiltered A := isFiltered_of_isCardinalFiltered A κ
  let : PreservesColimitsOfShape A R :=
    LeanFormalizations.CategoryTheory.preservesColimitsOfShape_terminalCellReplacement
      (leftHornOver (S := S))
  have hStrict := hasSimplicialHomotopyInverse_sectionSpaceRestriction_of_filtered_colimit
    hL hK i b (isColimitOfPreserves R hc) (leftFibrations_leftFibrationReplacement c.pt)
    (fun a ↦ by
      obtain ⟨X, f, hX, hf, h⟩ := h a
      exact ((zigzag_leftFibrationReplacement f hX hf).sectionRestriction_iff b i).1 h)
  have comparison : LeftFibrationCovariantZigzag (R.obj c.pt) (R.obj P) :=
    .rel _ _ ⟨leftFibrations_leftFibrationReplacement _, leftFibrations_leftFibrationReplacement _,
      R.map f, (covariantHEquivalences_iff_leftFibrationReplacement f).1 hf⟩
  exact ((zigzag_leftFibrationReplacement g hQ hg).sectionRestriction_iff b i).2
    ((comparison.sectionRestriction_iff b i).1 hStrict)

private abbrev restrictProjection {E S D : SSet.{u}} (a : E ⟶ S) (d : E ⟶ D) :
    Over D ⥤ Over S :=
  Over.pullback d ⋙ Over.map a

set_option backward.isDefEq.respectTransparency false in
private def restrictProjectionBaseChange {E S D R V : SSet.{u}}
    {a : E ⟶ S} (d : E ⟶ D) {e : R ⟶ E} {t : R ⟶ V} {v : V ⟶ S}
    (h : IsPullback e t a v) :
    Over.pullback (e ≫ d) ⋙ Over.forget R ≅
      restrictProjection a d ⋙ Over.pullback v ⋙ Over.forget V := by
  let B := Over.pullback d
  let P (J : Over D) := (B.obj J).hom
  have square (J : Over D) :
      IsPullback (pullback.fst (P J) e) (pullback.snd (P J) e ≫ t)
        ((restrictProjection a d).obj J).hom v :=
    (IsPullback.of_hasPullback (P J) e).paste_vert h
  let E₁ := Functor.isoWhiskerRight (Over.pullbackComp e d) (Over.forget R)
  refine E₁ ≪≫ ?_
  refine NatIso.ofComponents (fun J ↦ (square J).isoPullback) ?_
  intro J J' f
  apply pullback.hom_ext (f := ((restrictProjection a d).obj J').hom) (g := v)
  · simp only [Functor.comp_map, Over.forget_map, Over.pullback_map_left, Category.assoc,
      IsPullback.isoPullback_hom_fst, pullback.lift_fst]
    dsimp only [P, B]
    rw [pullback.lift_fst, IsPullback.isoPullback_hom_fst_assoc]
    rfl
  · simp only [Functor.comp_map, Over.forget_map, Over.pullback_map_left, Category.assoc,
      IsPullback.isoPullback_hom_snd, pullback.lift_snd]
    dsimp only [P, B]
    rw [pullback.lift_snd_assoc]

private def horizontalRow {S D : SSet.{u}} (v : S _⦋0⦌) : D ⟶ S ⊗ D :=
  lift (SSet.const v) (𝟙 D)

private theorem isPullback_horizontalRow {S D : SSet.{u}} (v : S _⦋0⦌) :
    IsPullback (horizontalRow (D := D) v) (stdSimplex.isTerminalObj₀.from D)
      (fst S D) (SSet.const v : Δ[0] ⟶ S) := by
  apply IsPullback.mk' (by simp [horizontalRow, SSet.comp_const])
  · intro Z f g hf _
    simpa [horizontalRow] using congrArg (· ≫ snd S D) hf
  · intro Z f g w
    refine ⟨f ≫ snd S D, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    apply CartesianMonoidalCategory.hom_ext
    · simpa [horizontalRow, SSet.comp_const] using w.symm
    · simp [horizontalRow]

set_option backward.isDefEq.respectTransparency false in
private theorem isSmooth_restrictProjection {E S D : SSet.{u}} {p : E ⟶ S ⊗ D}
    (hp : leftFibrations p) (J : Over D) :
    IsSmooth ((restrictProjection (p ≫ fst S D) (p ≫ snd S D)).obj J).hom := by
  exact isSmooth_productProjectionRestriction hp J

private def verticalColumn {S D : SSet.{u}} (j : (Δ[0] : SSet.{u}) ⟶ D) : S ⟶ S ⊗ D :=
  lift (𝟙 S) (stdSimplex.isTerminalObj₀.from S ≫ j)

private theorem isPullback_verticalColumn {E S D : SSet.{u}} (p : E ⟶ S ⊗ D)
    (j : (Δ[0] : SSet.{u}) ⟶ D) :
    IsPullback (pullback.snd j (p ≫ snd S D))
      ((restrictProjection (p ≫ fst S D) (p ≫ snd S D)).obj (Over.mk j)).hom
      p (verticalColumn j) := by
  exact isPullback_productProjectionRestriction_column p j

private abbrev rowProjection {E S D : SSet.{u}} (p : E ⟶ S ⊗ D) (v : S _⦋0⦌) :=
  pullback.snd p (horizontalRow v)

private theorem covariantHEquivalences_restrictProjection {E S D : SSet.{u}} [S.Quasicategory]
    {p : E ⟶ S ⊗ D} (hp : leftFibrations p) {J J' : Over D} (f : J ⟶ J')
    (h : ∀ v, simplicialGeometricWeakEquivalences ((Over.pullback (rowProjection p v)).map f).left) :
    covariantHEquivalences S ((restrictProjection (p ≫ fst S D) (p ≫ snd S D)).map f) := by
  apply (covariantHEquivalences_iff_geometric_vertexFibers_of_smooth _
    (isSmooth_restrictProjection hp J) (isSmooth_restrictProjection hp J')).2
  intro v
  have square := (IsPullback.of_hasPullback p (horizontalRow v)).paste_vert
    (isPullback_horizontalRow (D := D) v)
  have hrow : pullback.fst p (horizontalRow v) ≫ (p ≫ snd S D) = rowProjection p v := by
    rw [← Category.assoc, pullback.condition]
    simp [horizontalRow, rowProjection]
  let iso := restrictProjectionBaseChange (p ≫ snd S D) square
  let F := Over.pullback (pullback.fst p (horizontalRow v) ≫ p ≫ snd S D) ⋙
    Over.forget (pullback p (horizontalRow v))
  let G := restrictProjection (p ≫ fst S D) (p ≫ snd S D) ⋙
    Over.pullback (SSet.const v : Δ[0] ⟶ S) ⋙ Over.forget Δ[0]
  let e : Arrow.mk (F.map f) ≅ Arrow.mk (G.map f) :=
    Arrow.isoMk (iso.app J) (iso.app J') (iso.hom.naturality f).symm
  apply (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff e).1
  let pull (r : pullback p (horizontalRow v) ⟶ D) :=
    Over.pullback r ⋙ Over.forget (pullback p (horizontalRow v))
  change simplicialGeometricWeakEquivalences ((pull (pullback.fst p (horizontalRow v) ≫ p ≫ snd S D)).map f)
  rw [hrow]
  exact h v

section Poset

variable {A : Type u} [PartialOrder A]

private def lowerIdealSubcomplex (a : A) : (nerve A).Subcomplex :=
  Subcomplex.range (nerveSubsetInclusion (Set.Iic a))

private theorem lowerIdealSubcomplex_mono : Monotone (lowerIdealSubcomplex (A := A)) := by
  intro a b hab d x hx
  obtain ⟨y, rfl⟩ := hx
  let m : Set.Iic a → Set.Iic b := fun z ↦ ⟨z.1, z.2.trans hab⟩
  let F := (show Monotone m from fun _ _ h ↦ h).functor
  refine ⟨(nerveMap F).app d y, ?_⟩
  exact ComposableArrows.ext
    (fun k ↦ (nerveSubsetInclusion_app_obj (Set.Iic b) ((nerveMap F).app d y) k).trans
      (nerveSubsetInclusion_app_obj (Set.Iic a) y k).symm)
    (by intros; apply Subsingleton.elim)

private theorem iSup_lowerIdealSubcomplex : (⨆ a : A, lowerIdealSubcomplex a) = ⊤ := by
  apply top_unique
  intro d x _
  let a := x.obj (Fin.last d.unop.len)
  rw [Subfunctor.iSup_obj, Set.mem_iUnion]
  let vertices : Fin (d.unop.len + 1) → Set.Iic a := fun k ↦
    ⟨x.obj k, leOfHom (x.map (homOfLE (Fin.le_last k)))⟩
  have hm : Monotone vertices := fun i j h ↦ leOfHom (x.map (homOfLE h))
  let z : (nerve (Set.Iic a)).obj d := hm.functor
  refine ⟨a, z, ?_⟩
  exact ComposableArrows.ext (fun k ↦ (nerveSubsetInclusion_app_obj (Set.Iic a) z k).trans rfl)
    (by intros; apply Subsingleton.elim)

private def lowerIdealPoint (a : A) : (Δ[0] : SSet.{u}) ⟶ lowerIdealSubcomplex a :=
  (SSet.const (nerveEquiv.symm (⊤ : Set.Iic a))) ≫
    Subcomplex.toRange (nerveSubsetInclusion (Set.Iic a))

set_option backward.isDefEq.respectTransparency false in
private theorem isCofinal_lowerIdealPoint (a : A) : IsCofinal (lowerIdealPoint a) := by
  have ht := (isFinal_nerve_iff_nonempty_isTerminal (⊤ : Set.Iic a)).2 ⟨isTerminalTop⟩
  have h : IsCofinal (SSet.const (nerveEquiv.symm (⊤ : Set.Iic a)) : Δ[0] ⟶ nerve (Set.Iic a)) :=
    isCofinal_of_isRightAnodyne
      ((isRightAnodyne_iff_rightAnodyneExtensions _).2 ht.rightAnodyneExtensions_point)
  exact IsCofinal.comp h (isCofinal_of_isIso _)

set_option backward.isDefEq.respectTransparency false in
private theorem lowerIdealPoint_ι (a : A) :
    lowerIdealPoint a ≫ (lowerIdealSubcomplex a).ι = SSet.const (nerveEquiv.symm a) := by
  rw [lowerIdealPoint, Category.assoc]
  change SSet.const _ ≫ (Subcomplex.toRange (nerveSubsetInclusion (Set.Iic a)) ≫
    (Subcomplex.range _).ι) = _
  rw [Subcomplex.toRange_ι, SSet.const_comp]
  congr 1
  let z : (nerve (Set.Iic a)) _⦋0⦌ := nerveEquiv.symm (⊤ : Set.Iic a)
  exact ComposableArrows.ext
    (fun k ↦ (nerveSubsetInclusion_app_obj (Set.Iic a) (d := op ⦋0⦌) z k).trans rfl)
    (by intros; apply Subsingleton.elim)

private def lowerIdealCocone {D : SSet.{u}} (j : nerve A ⟶ D) :
    Cocone (Over.lift _ ((subcomplexUnionCocone lowerIdealSubcomplex_mono).ι ≫
      (Functor.const A).map j)) where
  pt := Over.mk j
  ι.app a := Over.homMk (lowerIdealSubcomplex a).ι rfl

private def isColimit_lowerIdealCocone [CategoryTheory.IsFiltered A]
    {D : SSet.{u}} (j : nerve A ⟶ D) : IsColimit (lowerIdealCocone j) :=
  isColimitOfReflects (Over.forget D)
    (isColimit_subcomplexUnionCocone lowerIdealSubcomplex_mono iSup_lowerIdealSubcomplex)

end Poset

private abbrev entireShape {D V : SSet.{u}} (j : V ⟶ D) : Over.mk j ⟶ Over.mk (𝟙 D) :=
  Over.homMk j (Category.comp_id _)

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_pullback_entireShape_iff {D V R : SSet.{u}} (j : V ⟶ D) (r : R ⟶ D) :
    simplicialGeometricWeakEquivalences ((Over.pullback r).map (entireShape j)).left ↔
      simplicialGeometricWeakEquivalences (pullback.fst r j) := by
  let f := ((Over.pullback r).map (entireShape j)).left
  have h : f ≫ pullback.snd (𝟙 D) r = (pullbackSymmetry j r).hom ≫ pullback.fst r j := by
    rw [pullbackSymmetry_hom_comp_fst]
    exact pullback.lift_snd _ _ _
  rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ (pullback.snd (𝟙 D) r),
    h, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]

set_option backward.isDefEq.respectTransparency false in
private theorem covariantHEquivalences_restrictProjection_of_cofinal
    {E S D : SSet.{u}} [S.Quasicategory] {p : E ⟶ S ⊗ D} (hp : leftFibrations p)
    {J J' : Over D} (f : J ⟶ J') (hf : IsCofinal f.left) :
    covariantHEquivalences S ((restrictProjection (p ≫ fst S D) (p ≫ snd S D)).map f) := by
  apply covariantHEquivalences_restrictProjection hp f
  intro v
  let r := rowProjection p v
  have hr : leftFibrations r :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback p (horizontalRow v)) hp
  have hq : leftFibrations (pullback.fst J'.hom r) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback J'.hom r).flip hr
  apply simplicialGeometricWeakEquivalences_of_isCofinal
  exact hf.of_isPullback_isSmooth (isPullback_baseChangeMap f.w r)
    (isSmooth_of_isLeftFibration ((isLeftFibration_iff_leftFibrations _).2 hq))

private abbrev columnObject {E S D : SSet.{u}} (p : E ⟶ S ⊗ D)
    (j : (Δ[0] : SSet.{u}) ⟶ D) : Over S :=
  (restrictProjection (p ≫ fst S D) (p ≫ snd S D)).obj (Over.mk j)

private theorem leftFibrations_columnObject {E S D : SSet.{u}} {p : E ⟶ S ⊗ D}
    (hp : leftFibrations p) (j : (Δ[0] : SSet.{u}) ⟶ D) :
    leftFibrations (columnObject p j).hom :=
  leftFibrations.of_isPullback (isPullback_verticalColumn p j) hp

set_option backward.isDefEq.respectTransparency false in
private theorem filteredPoset_sectionRestriction_apex
    {A : Type u} [PartialOrder A] {κ : Cardinal.{u}} [Fact κ.IsRegular] [IsCardinalFiltered A κ]
    {L K S E : SSet.{u}} [S.Quasicategory] (hL : IsKappaSmall L κ) (hK : IsKappaSmall K κ)
    (i : L ⟶ K) (b : K ⟶ S) {p : E ⟶ S ⊗ simplicialRightCone (nerve A)}
    (hp : leftFibrations p)
    (hRows : ∀ v, simplicialGeometricWeakEquivalences
      (pullback.fst (rowProjection p v) (simplicialRightConeDiagram.app (nerve A))))
    (hColumns : ∀ a : A, HasSimplicialHomotopyInverse
      (sectionSpaceRestriction i (columnObject p
        (SSet.const (nerveEquiv.symm a) ≫ simplicialRightConeDiagram.app (nerve A))).hom b)) :
    HasSimplicialHomotopyInverse
      (sectionSpaceRestriction i (columnObject p (simplicialRightConePoint.app (nerve A))).hom b) := by
  let : CategoryTheory.IsFiltered A := isFiltered_of_isCardinalFiltered A κ
  let D := simplicialRightCone (nerve A)
  let J := simplicialRightConeDiagram.app (nerve A)
  let j := simplicialRightConePoint.app (nerve A)
  let R := restrictProjection (p ≫ fst S D) (p ≫ snd S D)
  let : (Over.pullback (p ≫ snd S D)).IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint _
  let : R.IsLeftAdjoint := inferInstanceAs
    ((Over.pullback (p ≫ snd S D) ⋙ Over.map (p ≫ fst S D)).IsLeftAdjoint)
  refine hasSimplicialHomotopyInverse_sectionSpaceRestriction_of_filtered_covariantColimit
    hL hK i b (isColimitOfPreserves R (isColimit_lowerIdealCocone J)) ?_
    (leftFibrations_columnObject hp j) (R.map (entireShape J)) (R.map (entireShape j)) ?_ ?_
  · intro a
    let v : (Δ[0] : SSet.{u}) ⟶ D := SSet.const (nerveEquiv.symm a) ≫ J
    let k : Over.mk v ⟶ Over.mk ((lowerIdealSubcomplex a).ι ≫ J) :=
      Over.homMk (lowerIdealPoint a) (by
        change lowerIdealPoint a ≫ (lowerIdealSubcomplex a).ι ≫ J = v
        rw [← Category.assoc, lowerIdealPoint_ι])
    exact ⟨R.obj (Over.mk v), R.map k, leftFibrations_columnObject hp v,
      covariantHEquivalences_restrictProjection_of_cofinal hp k (isCofinal_lowerIdealPoint a),
      hColumns a⟩
  · exact covariantHEquivalences_restrictProjection hp _ (fun v ↦
      (geometric_pullback_entireShape_iff J (rowProjection p v)).2 (hRows v))
  · have hj : IsCofinal j := isCofinal_of_isRightAnodyne ((isRightAnodyne_iff_rightAnodyneExtensions j).2
      (rightAnodyneExtensions_simplicialJoinInr_point (nerve A)))
    exact covariantHEquivalences_restrictProjection_of_cofinal hp (entireShape j) hj

private abbrev pointedFamily {S : SSet.{u + 1}} (b : S ⟶ spaces.{u}) : Over S :=
  (Over.pullback b).obj (Over.mk pointedSpacesProjection)

private theorem leftFibrations_pointedFamily {S : SSet.{u + 1}} (b : S ⟶ spaces.{u}) :
    leftFibrations (pointedFamily b).hom :=
  leftFibrations.of_isPullback (IsPullback.of_hasPullback pointedSpacesProjection b)
    leftFibrations_pointedSpacesProjection

private theorem zigzag_of_iso {S : SSet.{u}} {P Q : Over S} (e : P ≅ Q)
    (hp : leftFibrations P.hom) (hq : leftFibrations Q.hom) : LeftFibrationCovariantZigzag P Q := by
  apply LeftFibrationCovariantZigzag.of_vertexFibres e.hom hp hq
  intro v
  let F := Over.pullback v ⋙ Over.forget Δ[0]
  exact simplicialGeometricWeakEquivalences.of_isIso (F.map e.hom)

set_option backward.isDefEq.respectTransparency false in
private theorem isLimitDiagram_iff_columnSectionRestriction {S D K : SSet.{u + 1}}
    (b : S ⊗ D ⟶ spaces.{u}) (j : (Δ[0] : SSet.{u + 1}) ⟶ D)
    (q : simplicialLeftCone K ⟶ S) :
    IsLimitDiagram (q ≫ verticalColumn j ≫ b) ↔
      HasSimplicialHomotopyInverse (sectionSpaceRestriction (simplicialLeftConeDiagram.app K)
        (columnObject (pointedFamily b).hom j).hom q) := by
  let e := verticalColumn (S := S) j ≫ b
  let p := (pointedFamily b).hom
  let C := columnObject p j
  have hC : leftFibrations C.hom := leftFibrations_columnObject (leftFibrations_pointedFamily b) j
  have hsq := (isPullback_verticalColumn p j).paste_horiz
    (IsPullback.of_hasPullback pointedSpacesProjection b)
  let iso : C ≅ pointedFamily e :=
    Over.isoMk hsq.isoPullback hsq.isoPullback_hom_snd
  let iso' : (Over.pullback q).obj C ≅ pointedFamily (q ≫ e) :=
    (Over.pullback q).mapIso iso ≪≫ ((Over.pullbackComp q e).symm.app _)
  let r := ((Over.pullback q).obj C).hom
  have hr : leftFibrations r := leftFibrations.of_isPullback (IsPullback.of_hasPullback C.hom q) hC
  have h := isLimitDiagram_iff_classifiedSectionRestriction (q ≫ e) r
    (zigzag_of_iso iso' hr (leftFibrations_pointedFamily (q ≫ e)))
  exact h.trans (sectionRestriction_iff_baseChange hC q _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_row_of_isColimitDiagram {I S : SSet.{u + 1}} [FunctorToTypes.Small.{u} I]
    (c : simplicialRightCone I ⟶ (ihom S).obj spaces.{u}) (v : S _⦋0⦌)
    (hc : IsColimitDiagram (c ≫ evalAtVertex v spaces.{u})) :
    simplicialGeometricWeakEquivalences
      (pullback.fst (rowProjection (pointedFamily (uncurry c)).hom v)
        (simplicialRightConeDiagram.app I)) := by
  let e := horizontalRow (D := simplicialRightCone I) v
  let b := e ≫ uncurry c
  have he : c ≫ evalAtVertex v spaces.{u} = b := comp_evalAtVertex v c
  let r := rowProjection (pointedFamily (uncurry c)).hom v
  have hr : leftFibrations r := leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
    (leftFibrations_pointedFamily (uncurry c))
  let iso : (Over.mk r) ≅ pointedFamily b := (Over.pullbackComp e (uncurry c)).symm.app _
  exact ((classifiedLeftFibrationColimitConditions_tfae b r hr
    (zigzag_of_iso iso hr (leftFibrations_pointedFamily b))).out 1 3).1 (he ▸ hc)

private theorem terminalFrom_comp_point {S D : SSet.{u}} (j : (Δ[0] : SSet.{u}) ⟶ D) :
    stdSimplex.isTerminalObj₀.from S ≫ j = SSet.const (SSet.yonedaEquiv j) := by
  conv_lhs => rw [← Equiv.symm_apply_apply SSet.yonedaEquiv j, SSet.yonedaEquiv_symm_zero]
  exact SSet.comp_const _ _

set_option backward.isDefEq.respectTransparency false in
private theorem verticalColumn_uncurry {S D C : SSet.{u}} (c : D ⟶ (ihom S).obj C)
    (j : (Δ[0] : SSet.{u}) ⟶ D) :
    verticalColumn j ≫ uncurry c =
      (SSet.functionSpaceVertexEquiv S C).symm (SSet.yonedaEquiv (j ≫ c)) := by
  have h := transposeFamily_apply c (SSet.yonedaEquiv j)
  rw [comp_evalAtVertex, transposeFamily, uncurry_curry, ← SSet.yonedaEquiv_comp] at h
  rw [show verticalColumn (S := S) j =
      lift (SSet.const (SSet.yonedaEquiv j)) (𝟙 S) ≫ (β_ D S).hom by
    apply CartesianMonoidalCategory.hom_ext <;> simp [verticalColumn, terminalFrom_comp_point]]
  simpa only [Category.assoc] using h

set_option backward.isDefEq.respectTransparency false in
private theorem universalColimitColumn_base {I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I]
    (x : I _⦋0⦌) :
    verticalColumn (SSet.const x ≫ simplicialRightConeDiagram.app I) ≫
      uncurry (spaceColimitCone I) = evalAtVertex x spaces.{u} := by
  let S := functorSimplicialSet I spaces.{u}
  let j := simplicialRightConeDiagram.app I
  have h : verticalColumn (S := S) (SSet.const x ≫ j) =
      verticalColumn (S := S) (SSet.const x) ≫ S ◁ j := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [verticalColumn]
  rw [h, Category.assoc, ← uncurry_natural_left, spaceColimitCone_base, uncurry_curry]
  rw [← Category.id_comp (evalAtVertex x spaces.{u}), comp_evalAtVertex, uncurry_id_eq_ev]
  simp only [← Category.assoc]
  congr 1

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_evalAtVertex_point {C : SSet.{u}} (x : (Δ[0] : SSet.{u}) _⦋0⦌) :
    IsIso (evalAtVertex x C) := by
  let F := (ihom (Δ[0] : SSet.{u})).obj C
  let e := evalAtVertex x C
  let g : C ⟶ F := curry (snd Δ[0] C)
  have h : e = lift (SSet.const x) (𝟙 F) ≫ (ihom.ev Δ[0]).app C := by
    rw [← Category.id_comp e]
    exact (comp_evalAtVertex x (𝟙 F)).trans (by rw [uncurry_id_eq_ev])
  refine ⟨⟨g, ?_, ?_⟩⟩
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_id_eq_ev]
    dsimp only [g]
    rw [uncurry_curry, whiskerLeft_snd]
    change snd Δ[0] F ≫ e = _
    have hs : snd Δ[0] F ≫ lift (SSet.const x) (𝟙 F) = 𝟙 (Δ[0] ⊗ F) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply stdSimplex.isTerminalObj₀.hom_ext
      · simp
    rw [h, ← Category.assoc, hs, Category.id_comp]
  · rw [show g ≫ e = lift (SSet.const x) (𝟙 C) ≫ uncurry g from comp_evalAtVertex x g]
    dsimp only [g]
    rw [uncurry_curry, lift_snd]

set_option backward.isDefEq.respectTransparency false in
private theorem isLimitDiagram_evalAtVertex_spaceFamily {I K : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] {q : simplicialLeftCone K ⟶ functorSimplicialSet I spaces.{u}}
    (hq : IsLimitDiagram q) (x : I _⦋0⦌) :
    IsLimitDiagram (q ≫ evalAtVertex x spaces.{u}) := by
  let j : (Δ[0] : SSet.{u + 1}) ⟶ I := SSet.const x
  let z := stdSimplex.obj₀Equiv.symm (0 : Fin 1)
  let e := evalAtVertex z spaces.{u}
  let : IsIso e := isIso_evalAtVertex_point z
  let : ((ihom (Δ[0] : SSet.{u + 1})).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have h := (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso e) (q ≫ (pre j).app spaces.{u})).2
    (isLimitDiagram_spaceFamily_pre j hq)
  rw [Category.assoc, show (pre j).app spaces.{u} ≫ e = evalAtVertex x spaces.{u} by
    dsimp only [e]
    rw [evalAtVertex_pre]
    simp [j]] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The colimit functor on a small ordinary `κ`-filtered poset nerve
preserves limits of arbitrary `κ`-small simplicial shape. -/
theorem preservesKappaSmallSpaceLimits_spaceColimitFunctor_poset {A : Type (u + 1)}
    [PartialOrder A] [FunctorToTypes.Small.{u} (nerve A)] {κ : Cardinal.{u}}
    (hA : IsKappaFiltered (nerve A) κ) :
    PreservesKappaSmallSpaceLimits (spaceColimitFunctor (nerve A)) κ := by
  intro K hK q hq
  let μ := Cardinal.lift.{u + 1} κ
  let : Fact μ.IsRegular := ⟨hA.2.1.lift⟩
  let : IsCardinalFiltered A μ :=
    isCardinalFiltered_of_filteredPosetNerve ((isKappaFiltered_lift_iff (nerve A) κ).2 hA)
  let : FunctorToTypes.Small.{u} K := small_simplicialSet_of_hasCardinalLT hK
  let : (functorSimplicialSet (nerve A) spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hK' : IsKappaSmall K μ := (hasCardinalLT_lift_iff K.N κ).2 hK
  have hPoint : IsKappaSmall (Δ[0] : SSet.{u + 1}) μ :=
    hasCardinalLT_of_finite (Δ[0] : SSet.{u + 1}).N μ (Fact.out : μ.IsRegular).aleph0_le
  have hCone : IsKappaSmall (simplicialLeftCone K) μ :=
    IsKappaSmall.join (Fact.out : μ.IsRegular).aleph0_le hPoint hK'
  let c := spaceColimitCone (nerve A)
  let j := simplicialRightConePoint.app (nerve A)
  have h := filteredPoset_sectionRestriction_apex hK' hCone (simplicialLeftConeDiagram.app K) q
    (leftFibrations_pointedFamily (uncurry c))
    (fun v ↦ geometric_row_of_isColimitDiagram c v
      ((isColimitDiagram_functorSpaces_iff c).1 (isColimitDiagram_spaceColimitCone (nerve A)) v))
    (fun a ↦ (isLimitDiagram_iff_columnSectionRestriction (uncurry c) _ q).1
      (by
        let v : (nerve A) _⦋0⦌ := nerveEquiv.symm a
        let S := functorSimplicialSet (nerve A) spaces.{u}
        exact (congrArg (fun f : S ⟶ spaces.{u} ↦ IsLimitDiagram (q ≫ f))
          (universalColimitColumn_base v)).mpr (isLimitDiagram_evalAtVertex_spaceFamily hq v)))
  have hh := (isLimitDiagram_iff_columnSectionRestriction (uncurry c) j q).2 h
  have hApex : verticalColumn j ≫ uncurry c = spaceColimitFunctor (nerve A) :=
    verticalColumn_uncurry c j
  simpa only [hApex] using hh

/-- Forward implication of HTT Proposition 5.3.3.3 for an index small
in the space-value universe. -/
theorem IsKappaFiltered.preservesKappaSmallSpaceLimits_spaceColimitFunctor {I : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} I] {κ : Cardinal.{u}} (hI : IsKappaFiltered I κ) :
    PreservesKappaSmallSpaceLimits (spaceColimitFunctor I) κ :=
  preservesKappaSmallSpaceLimits_of_filteredPosets hI
    (fun _ _ _ _ hA ↦ preservesKappaSmallSpaceLimits_spaceColimitFunctor_poset hA)

/-- Apply filtered colimit preservation directly to a given coherent limit cone. -/
theorem IsKappaFiltered.isLimitDiagram_spaceColimitFunctor {I K : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} I] {κ : Cardinal.{u}} (hI : IsKappaFiltered I κ)
    (hK : HasCardinalLT K.N κ) (q : simplicialLeftCone K ⟶ functorSimplicialSet I spaces.{u})
    (hq : IsLimitDiagram q) : IsLimitDiagram (q ≫ spaceColimitFunctor I) :=
  hI.preservesKappaSmallSpaceLimits_spaceColimitFunctor hK q hq

end

end HigherToposTheory
