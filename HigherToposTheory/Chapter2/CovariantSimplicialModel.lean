module

public import HigherToposTheory.Chapter2.CoherentUnstraighteningEnrichment
public import HigherToposTheory.Chapter2.CovariantModelCategory
public import Mathlib.CategoryTheory.Comma.Over.Pullback

import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter1.GeometricKanLifting
import HigherToposTheory.Chapter1.SimplicialGeometricEnrichment
import HigherToposTheory.Chapter2.CovariantPerfectness
import HigherToposTheory.Chapter2.CovariantGeometricEquivalence
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
import LeanFormalizations.Quasicategories.StandardSimplexInitialEdgeFace
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion
import LeanFormalizations.Quasicategories.OneSidedFactorizations
import LeanFormalizations.Quasicategories.CategoricalPushoutSpanEquivalences
import LeanFormalizations.InfinityCosmos.LeibnizCotensor
import HigherToposTheory.Chapter4.FatJoinGeneral

/-!
# The simplicial structure of the covariant model category

The tensors and cotensors of the slice use the original product projection
and the pullback of the exponentiated structure map.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite BraidedCategory
open CartesianMonoidalCategory (fst snd lift whiskerRight_fst whiskerRight_snd)
open LeanFormalizations.Quasicategories
  (sectionSpace sectionSpaceHomEquiv sectionSpaceHomEquiv_comp_parameter leftAnodyneExtensions
    leftAnodyneExtensions_cartesianPushoutProduct leftAnodyneExtensions_initialVertex leftFibrations
    leftAnodyneExtensions_le_anodyneExtensions leftFibrations_terminal_iff_kanComplex
    categoricalEquivalences_iff_kanComplex_and_isIso toKanHomotopyCategory)
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory

noncomputable section

variable {S : SSet.{u}}

/-- The tensor of a slice object with a simplicial set uses the structure
map carried by the first projection of the original product. -/
abbrev sliceSimplicialTensor (S K : SSet.{u}) : Over S ⥤ Over S :=
  Over.post (tensorRight K) ⋙ Over.map (fst S K)

/-- Right product by a simplicial set is adjoint to its internal hom. -/
@[expose]
def sliceSimplicialProductAdjunction (K : SSet.{u}) :
    tensorRight K ⊣ ihom K :=
  (ihom.adjunction K).ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight K)

/-- The cotensor in the slice first pulls back along the first projection
and then along the unit of the product–internal-hom adjunction. -/
abbrev sliceSimplicialCotensor (S K : SSet.{u}) : Over S ⥤ Over S :=
  Over.pullback (fst S K) ⋙ Over.post (ihom K) ⋙
    Over.pullback ((sliceSimplicialProductAdjunction K).unit.app S)

/-- The ordinary adjunction between the actual slice tensor and cotensor. -/
def sliceSimplicialTensorCotensorAdjunction (S K : SSet.{u}) :
    sliceSimplicialTensor S K ⊣ sliceSimplicialCotensor S K :=
  (Over.postAdjunctionLeft (sliceSimplicialProductAdjunction K)).comp (Over.mapPullbackAdj (fst S K))

/-- Maps out of the tensor are the Book's parameterized maps over the
unchanged base, with the literal product as their domain. -/
def sliceSimplicialTensorHomEquiv (A B : Over S) (K : SSet.{u}) :
    ((sliceSimplicialTensor S K).obj A ⟶ B) ≃ SliceParameterizedMap A B K where
  toFun f := ⟨f.left, f.w⟩
  invFun f := Over.homMk f.val f.property
  left_inv _ := Over.OverMorphism.ext rfl
  right_inv _ := rfl

/-- The section space of the structure map identifies with the simplicial Hom
object of the existing enrichment, acting by the actual parameterized map. -/
def sliceSimplicialSectionIso (A B : Over S) :
    sectionSpace B.hom A.hom ≅ sliceEnrichedMapping A B :=
  NatIso.ofComponents (fun d ↦ Equiv.toIso
    (SSet.yonedaEquiv.symm.trans (sectionSpaceHomEquiv B.hom A.hom (SSet.stdSimplex.obj d.unop))))
    (by
      intro d e r
      apply ConcreteCategory.hom_ext
      intro x
      apply Subtype.ext
      change (sectionSpaceHomEquiv B.hom A.hom _
        (SSet.yonedaEquiv.symm ((sectionSpace B.hom A.hom).map r x))).val =
        A.left ◁ SSet.stdSimplex.map r.unop ≫
          (sectionSpaceHomEquiv B.hom A.hom _ (SSet.yonedaEquiv.symm x)).val
      have hr : SSet.stdSimplex.map r.unop ≫ SSet.yonedaEquiv.symm x =
          SSet.yonedaEquiv.symm ((sectionSpace B.hom A.hom).map r x) := by
        simpa only [Quiver.Hom.op_unop] using
          SSet.yonedaEquiv_symm_naturality_left (X := sectionSpace B.hom A.hom) r.unop x
      rw [← hr]
      exact sectionSpaceHomEquiv_comp_parameter B.hom A.hom _ _)

/-- The actual slice Hom simplicial set represents the tensor parameter. -/
def sliceSimplicialMappingHomEquiv (A B : Over S) (K : SSet.{u}) :
    (K ⟶ sliceEnrichedMapping A B) ≃ ((sliceSimplicialTensor S K).obj A ⟶ B) :=
  ((Iso.refl K).homCongr (sliceSimplicialSectionIso A B).symm).trans
    ((sectionSpaceHomEquiv B.hom A.hom K).trans (sliceSimplicialTensorHomEquiv A B K).symm)

/-- The actual map of slice tensors takes the product of the original two maps. -/
abbrev sliceSimplicialTensorMap {A B : Over S} {K L : SSet.{u}} (f : A ⟶ B) (g : K ⟶ L) :
    (sliceSimplicialTensor S K).obj A ⟶ (sliceSimplicialTensor S L).obj B :=
  Over.homMk (f.left ⊗ₘ g) (by
    change (f.left ⊗ₘ g) ≫ fst B.left L ≫ B.hom = fst A.left K ≫ A.hom
    rw [CartesianMonoidalCategory.tensorHom_fst_assoc, Over.w])

private theorem leftAnodyneExtensions_tensorParameter (X : SSet.{u}) {K L : SSet.{u}}
    {g : K ⟶ L} (hg : leftAnodyneExtensions g) : leftAnodyneExtensions (X ◁ g) := by
  let : (tensorRight K).IsLeftAdjoint := (sliceSimplicialProductAdjunction K).isLeftAdjoint
  let : (tensorRight L).IsLeftAdjoint := (sliceSimplicialProductAdjunction L).isLeftAdjoint
  let : PreservesColimitsOfShape (Discrete PEmpty.{1}) ((curriedTensor SSet).flip.obj K) :=
    inferInstanceAs (PreservesColimitsOfShape (Discrete PEmpty.{1}) (tensorRight K))
  let : PreservesColimitsOfShape (Discrete PEmpty.{1}) ((curriedTensor SSet).flip.obj L) :=
    inferInstanceAs (PreservesColimitsOfShape (Discrete PEmpty.{1}) (tensorRight L))
  exact leftAnodyneExtensions_cartesianPushoutProduct hg
    (Functor.PushoutObjObj.ofIsInitialLeft (curriedTensor SSet) (initial.to X) g initialIsInitial)

/-- Projection off the simplex factor is the original slice map of
HTT Proposition 2.1.4.8. Its section is given by the initial vertex. -/
theorem covariantHEquivalences_tensorStdSimplexProjection (A : Over S) (n : ℕ) :
    covariantHEquivalences S (Over.homMk (fst A.left (Δ[n] : SSet.{u})) rfl :
      (sliceSimplicialTensor S (Δ[n] : SSet.{u})).obj A ⟶ A) := by
  let j : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)
  let P : (sliceSimplicialTensor S (Δ[n] : SSet.{u})).obj A ⟶ A := Over.homMk (fst _ _) rfl
  let e : A ⟶ (sliceSimplicialTensor S (Δ[0] : SSet.{u})).obj A :=
    Over.homMk (CartesianMonoidalCategory.lift (𝟙 A.left) (SSet.stdSimplex.isTerminalObj₀.from _))
      (by simp)
  have he : IsIso e.left := by
    refine ⟨fst _ _, ?_, ?_⟩
    · exact CartesianMonoidalCategory.lift_fst _ _
    · apply CartesianMonoidalCategory.hom_ext <;> simp [e]
      exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  let hPerfect := isPerfectMorphismClass_covariantHEquivalences S
  let : (covariantHEquivalences S).HasTwoOutOfThreeProperty := hPerfect.twoOutOfThree
  have hl := leftAnodyneExtensions_tensorParameter A.left (leftAnodyneExtensions_initialVertex n)
  have hw : covariantHEquivalences S (e ≫ sliceSimplicialTensorMap (𝟙 A) j) := by
    apply covariantHEquivalences_of_isLeftAnodyne
    apply (isLeftAnodyne_iff_leftAnodyneExtensions _).2
    change leftAnodyneExtensions (e.left ≫ (𝟙 A.left ⊗ₘ j))
    rw [id_tensorHom]
    change leftFibrations.llp (e.left ≫ A.left ◁ j)
    exact leftFibrations.llp.comp_mem _ _ (leftFibrations.llp.of_isIso _) hl
  apply (covariantHEquivalences S).of_precomp _ _ hw
  have h : (e ≫ sliceSimplicialTensorMap (𝟙 A) j) ≫ P = 𝟙 A := by
    apply Over.OverMorphism.ext
    change e.left ≫ (𝟙 A.left ⊗ₘ j) ≫ fst A.left Δ[n] = 𝟙 A.left
    rw [CartesianMonoidalCategory.tensorHom_fst, Category.comp_id]
    exact CartesianMonoidalCategory.lift_fst _ _
  rw [h]
  exact hPerfect.containsIsomorphisms _ inferInstance

@[simp]
theorem sliceSimplicialTensorMap_comp {A B C : Over S} {K L M : SSet.{u}}
    (a : A ⟶ B) (b : B ⟶ C) (f : K ⟶ L) (g : L ⟶ M) :
    sliceSimplicialTensorMap a f ≫ sliceSimplicialTensorMap b g =
      sliceSimplicialTensorMap (a ≫ b) (f ≫ g) := by
  apply Over.OverMorphism.ext
  change (a.left ⊗ₘ f) ≫ (b.left ⊗ₘ g) = (a.left ≫ b.left) ⊗ₘ (f ≫ g)
  rw [tensorHom_comp_tensorHom]

/-- The ordinary tensor bifunctor uses the original product in both variables. -/
def sliceSimplicialTensorBifunctor (S : SSet.{u}) : Over S × SSet.{u} ⥤ Over S where
  obj A := (sliceSimplicialTensor S A.2).obj A.1
  map f := sliceSimplicialTensorMap f.1 f.2
  map_id _ := by
    apply Over.OverMorphism.ext
    exact id_tensorHom_id _ _
  map_comp f g := (sliceSimplicialTensorMap_comp f.1 g.1 f.2 g.2).symm

/-- For a fixed simplicial parameter, the tensor bifunctor is left adjoint. -/
theorem isLeftAdjoint_sliceSimplicialTensorObj (K : SSet.{u}) :
    (Prod.sectL (Over S) K ⋙ sliceSimplicialTensorBifunctor S).IsLeftAdjoint := by
  let : (sliceSimplicialTensor S K).IsLeftAdjoint :=
    (sliceSimplicialTensorCotensorAdjunction S K).isLeftAdjoint
  apply Functor.isLeftAdjoint_of_iso (F := sliceSimplicialTensor S K)
  refine NatIso.ofComponents (fun _ ↦ Iso.refl _) ?_
  intro A B f
  simp only [Iso.refl_hom]
  apply Over.OverMorphism.ext
  exact (tensorHom_id f.left K).symm

/-- With the slice object fixed, the tensor bifunctor preserves small colimits,
as they are computed by the forgetful functor and product is a left adjoint. -/
theorem preservesColimits_sliceSimplicialTensorParameter (A : Over S) :
    PreservesColimitsOfSize.{v, w} (Prod.sectR A SSet.{u} ⋙ sliceSimplicialTensorBifunctor S) := by
  let F := Prod.sectR A SSet.{u} ⋙ sliceSimplicialTensorBifunctor S
  have e : tensorLeft A.left ≅ F ⋙ Over.forget S := by
    refine NatIso.ofComponents (fun _ ↦ Iso.refl _) ?_
    intro K L f
    simp only [Iso.refl_hom]
    exact (id_tensorHom A.left f).symm
  let : PreservesColimitsOfSize.{v, w} (F ⋙ Over.forget S) := preservesColimits_of_natIso e
  exact preservesColimits_of_reflects_of_preserves F (Over.forget S)

/-- A categorical equivalence of total simplicial sets is a covariant equivalence over the base. -/
theorem covariantHEquivalences_of_sliceUnderlyingCategoricalEquivalence
    {A B : Over S} (f : A ⟶ B) (hf : SSet.categoricalEquivalences f.left) :
    covariantHEquivalences S f := by
  rw [covariantHEquivalences_iff]
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  let P : SSet.{u} := Δ[0]
  let i := simplicialJoinInr P A.left
  let j := simplicialJoinInr P B.left
  let m := simplicialJoinBifunctor.map (𝟙 P ×ₘ f.left)
  let : Mono i := LeanFormalizations.Quasicategories.mono_inr _ _
  let : Mono j := LeanFormalizations.Quasicategories.mono_inr _ _
  have h₁ : i ≫ m = f.left ≫ j := simplicialJoinInr_naturality _ _
  have h₂ : A.hom ≫ 𝟙 S = f.left ≫ B.hom := by rw [Category.comp_id, Over.w]
  have hm := SSet.categoricalEquivalences_pushout_map_of_mono_left i A.hom j B.hom
    f.left m (𝟙 S) h₁ h₂ hf
    (categoricalEquivalences_simplicialJoin_map (SSet.categoricalEquivalences.id_mem P) hf)
    (SSet.categoricalEquivalences.id_mem S)
  convert hm using 1
  apply pushout.hom_ext
  · change simplicialRelativeLeftConeLeg A.hom ≫ _ = _
    rw [simplicialRelativeLeftConeLeg_map]
    exact (pushout.inl_desc _ _ _).symm
  · change simplicialRelativeLeftConeBase A.hom ≫ _ = _
    rw [simplicialRelativeLeftConeBase_map]
    symm
    change pushout.inr i A.hom ≫ pushout.map i A.hom j B.hom m (𝟙 S) f.left h₁ h₂ =
      pushout.inr j B.hom
    simp [pushout.map]

private def sliceKanReplacement (K : SSet.{u}) :
    MapFactorizationData leftAnodyneExtensions leftFibrations (terminal.from K) :=
  factorizationData _ _ _

private theorem sliceKanReplacement_kan (K : SSet.{u}) : (sliceKanReplacement K).Z.KanComplex := by
  apply (leftFibrations_terminal_iff_kanComplex _).1
  rw [show terminal.from (sliceKanReplacement K).Z = (sliceKanReplacement K).p from
    terminal.hom_ext _ _]
  exact (sliceKanReplacement K).hp

private theorem sliceKanReplacement_geometric (K : SSet.{u}) :
    simplicialGeometricWeakEquivalences (sliceKanReplacement K).i :=
  simplicialGeometricWeakEquivalences_of_anodyneExtensions
    (leftAnodyneExtensions_le_anodyneExtensions _ (sliceKanReplacement K).hi)

/-- The slice tensor sends an actual geometric weak equivalence of parameters
to a covariant equivalence. Replace both parameters by Kan complexes, compare
their replacements, and cancel the left-anodyne units after taking products. -/
theorem covariantHEquivalences_sliceSimplicialTensorParameter (A : Over S)
    {K L : SSet.{u}} (f : K ⟶ L) (hf : simplicialGeometricWeakEquivalences f) :
    covariantHEquivalences S (sliceSimplicialTensorMap (𝟙 A) f) := by
  let D := sliceKanReplacement K
  let E := sliceKanReplacement L
  have sq : CommSq (f ≫ E.i) D.i E.p D.p := ⟨terminal.hom_ext _ _⟩
  let : HasLiftingProperty D.i E.p := D.hi _ E.hp
  let g := sq.lift
  have hg : simplicialGeometricWeakEquivalences g := by
    let F := toKanHomotopyCategory.{u}
    let : IsIso (F.map D.i) :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
        (sliceKanReplacement_geometric K)
    have h : IsIso (F.map D.i ≫ F.map g) := by
      rw [← F.map_comp, show D.i ≫ g = f ≫ E.i from sq.fac_left]
      exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
        (simplicialGeometricWeakEquivalences.comp_mem _ _ hf (sliceKanReplacement_geometric L))
    exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
      (IsIso.of_isIso_comp_left (F.map D.i) (F.map g))
  let : D.Z.KanComplex := sliceKanReplacement_kan K
  let : E.Z.KanComplex := sliceKanReplacement_kan L
  have hc : SSet.categoricalEquivalences g :=
    (categoricalEquivalences_iff_kanComplex_and_isIso g).2
      ⟨inferInstance, (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map g).1 hg⟩
  have ht : covariantHEquivalences S (sliceSimplicialTensorMap (𝟙 A) g) := by
    apply covariantHEquivalences_of_sliceUnderlyingCategoricalEquivalence
    change SSet.categoricalEquivalences (𝟙 A.left ⊗ₘ g)
    rw [id_tensorHom]
    exact hc.whiskerLeft _
  have unit {P Q : SSet.{u}} {j : P ⟶ Q} (hj : leftAnodyneExtensions j) :
      covariantHEquivalences S (sliceSimplicialTensorMap (𝟙 A) j) := by
    apply covariantHEquivalences_of_isLeftAnodyne
    apply (isLeftAnodyne_iff_leftAnodyneExtensions _).2
    change leftAnodyneExtensions (𝟙 A.left ⊗ₘ j)
    rw [id_tensorHom]
    exact leftAnodyneExtensions_tensorParameter _ hj
  let : (covariantHEquivalences S).HasTwoOutOfThreeProperty :=
    (isPerfectMorphismClass_covariantHEquivalences S).twoOutOfThree
  apply (covariantHEquivalences S).of_postcomp _ _ (unit E.hi)
  have fac : D.i ≫ g = f ≫ E.i := sq.fac_left
  have comparison : sliceSimplicialTensorMap (𝟙 A) f ≫ sliceSimplicialTensorMap (𝟙 A) E.i =
      sliceSimplicialTensorMap (𝟙 A) D.i ≫ sliceSimplicialTensorMap (𝟙 A) g := by
    rw [sliceSimplicialTensorMap_comp, sliceSimplicialTensorMap_comp, fac]
  rw [comparison]
  exact (covariantHEquivalences S).comp_mem _ _ (unit D.hi) ht

private theorem leftAnodyneExtensions_sliceTensor {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : leftAnodyneExtensions f) (K : SSet.{u}) : leftAnodyneExtensions (f ▷ K) := by
  let e : Arrow.mk (f ▷ K) ≅ Arrow.mk (K ◁ f) :=
    Arrow.isoMk (β_ X K) (β_ Y K) (by
      change (β_ X K).hom ≫ (K ◁ f) = (f ▷ K) ≫ (β_ Y K).hom
      rw [← tensorHom_id, ← id_tensorHom]
      exact (braiding_naturality f (𝟙 K)).symm)
  exact (leftFibrations.llp.arrow_mk_iso_iff e).2 (leftAnodyneExtensions_tensorParameter K hf)

private theorem leftFibrations_sliceTensor {A : Over S} (K : SSet.{u}) [K.KanComplex]
    (hp : leftFibrations A.hom) : leftFibrations ((sliceSimplicialTensor S K).obj A).hom := by
  have pb := IsPullback.of_is_product'
    (CartesianMonoidalCategory.tensorProductIsBinaryProduct A.left K) terminalIsTerminal
  change leftFibrations (fst A.left K ≫ A.hom)
  exact leftFibrations.comp_mem _ _
    (leftFibrations.of_isPullback pb.flip ((leftFibrations_terminal_iff_kanComplex K).2 inferInstance)) hp

private theorem isPullback_sliceTensorFiber (A : Over S) (K V : SSet.{u}) (v : V ⟶ S) :
    IsPullback (pullback.fst A.hom v ▷ K)
      (fst (pullback A.hom v) K ≫ pullback.snd A.hom v) (fst A.left K ≫ A.hom) v := by
  apply IsPullback.mk'
  · rw [← Category.assoc, whiskerRight_fst, Category.assoc, pullback.condition, Category.assoc]
  · intro T a b h₁ h₂
    apply CartesianMonoidalCategory.hom_ext
    · apply pullback.hom_ext
      · simpa only [Category.assoc, whiskerRight_fst] using congrArg (· ≫ fst A.left K) h₁
      · simpa only [Category.assoc] using h₂
    · simpa only [Category.assoc, whiskerRight_snd] using congrArg (· ≫ snd A.left K) h₁
  · intro T a b h
    let c : T ⟶ pullback A.hom v := pullback.lift (a ≫ fst A.left K) b (by simpa only [Category.assoc] using h)
    refine ⟨lift c (a ≫ snd A.left K), ?_, ?_⟩
    · apply CartesianMonoidalCategory.hom_ext
      · simp [c]
      · simp
    · simp [c]

/-- The strict fiber of the tensor is the product of the strict fiber and
the same parameter. -/
def sliceSimplicialTensorFiberIso (A : Over S) (K : SSet.{u}) {V : SSet.{u}} (v : V ⟶ S) :
    pullback A.hom v ⊗ K ≅ pullback ((sliceSimplicialTensor S K).obj A).hom v :=
  (isPullback_sliceTensorFiber A K V v).isoPullback

private theorem sliceSimplicialTensorFiberIso_naturality {A B : Over S}
    (f : A ⟶ B) (K : SSet.{u}) {V : SSet.{u}} (v : V ⟶ S) :
    (((Over.pullback v).map f).left ▷ K) ≫ (sliceSimplicialTensorFiberIso B K v).hom =
      (sliceSimplicialTensorFiberIso A K v).hom ≫
        ((Over.pullback v).map (sliceSimplicialTensorMap f (𝟙 K))).left := by
  have hA := isPullback_sliceTensorFiber A K V v
  have hB := isPullback_sliceTensorFiber B K V v
  let a : pullback A.hom v ⟶ pullback B.hom v := ((Over.pullback v).map f).left
  let b : pullback (fst A.left K ≫ A.hom) v ⟶ pullback (fst B.left K ≫ B.hom) v :=
    ((Over.pullback v).map (sliceSimplicialTensorMap f (𝟙 K))).left
  have ha₁ : a ≫ pullback.fst B.hom v = pullback.fst A.hom v ≫ f.left := pullback.lift_fst _ _ _
  have ha₂ : a ≫ pullback.snd B.hom v = pullback.snd A.hom v := pullback.lift_snd _ _ _
  have hb₁ : b ≫ pullback.fst (fst B.left K ≫ B.hom) v =
      pullback.fst (fst A.left K ≫ A.hom) v ≫ (f.left ⊗ₘ 𝟙 K) := pullback.lift_fst _ _ _
  have hb₂ : b ≫ pullback.snd (fst B.left K ≫ B.hom) v =
      pullback.snd (fst A.left K ≫ A.hom) v := pullback.lift_snd _ _ _
  apply pullback.hom_ext
  · change ((a ▷ K) ≫ hB.isoPullback.hom) ≫ pullback.fst _ _ =
      (hA.isoPullback.hom ≫ b) ≫ pullback.fst _ _
    rw [Category.assoc, Category.assoc, hB.isoPullback_hom_fst, hb₁, hA.isoPullback_hom_fst_assoc,
      tensorHom_id, ← comp_whiskerRight, ← comp_whiskerRight, ha₁]
  · change ((a ▷ K) ≫ hB.isoPullback.hom) ≫ pullback.snd _ _ =
      (hA.isoPullback.hom ≫ b) ≫ pullback.snd _ _
    rw [Category.assoc, Category.assoc, hB.isoPullback_hom_snd, hb₂, hA.isoPullback_hom_snd,
      ← Category.assoc, whiskerRight_fst, Category.assoc, ha₂]

private theorem covariantHEquivalences_sliceSimplicialTensorLeftFibrations {A B : Over S} (f : A ⟶ B)
    (K : SSet.{u}) [K.KanComplex] (hA : leftFibrations A.hom) (hB : leftFibrations B.hom)
    (hf : covariantHEquivalences S f) :
    covariantHEquivalences S (sliceSimplicialTensorMap f (𝟙 K)) := by
  apply (covariantHEquivalences_iff_geometric_vertexFibres _ (leftFibrations_sliceTensor K hA)
    (leftFibrations_sliceTensor K hB)).2
  intro v
  let a := ((Over.pullback v).map f).left
  let b := ((Over.pullback v).map (sliceSimplicialTensorMap f (𝟙 K))).left
  have ha : simplicialGeometricWeakEquivalences (a ▷ K) := by
    rw [← tensorHom_id]
    exact simplicialGeometricWeakEquivalences_tensor _ _
      ((covariantHEquivalences_iff_geometric_vertexFibres f hA hB).1 hf v)
      (simplicialGeometricWeakEquivalences.id_mem _)
  exact (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff
    (Arrow.isoMk (sliceSimplicialTensorFiberIso A K v) (sliceSimplicialTensorFiberIso B K v)
      (sliceSimplicialTensorFiberIso_naturality f K v).symm : Arrow.mk (a ▷ K) ≅ Arrow.mk b)).1 ha

private theorem covariantHEquivalences_sliceSimplicialTensorOfKan {A B : Over S} (f : A ⟶ B)
    (K : SSet.{u}) [K.KanComplex] (hf : covariantHEquivalences S f) :
    covariantHEquivalences S (sliceSimplicialTensorMap f (𝟙 K)) := by
  let D := functorialFactorizationData leftAnodyneExtensions.{u} leftFibrations.{u}
  let F := D.factorizationData A.hom
  let G := D.factorizationData B.hom
  let A' := Over.mk F.p
  let B' := Over.mk G.p
  let a : A ⟶ A' := Over.homMk F.i F.fac
  let b : B ⟶ B' := Over.homMk G.i G.fac
  let φ : Arrow.mk A.hom ⟶ Arrow.mk B.hom := Arrow.homMk f.left (𝟙 S) (by simp)
  let g : A' ⟶ B' := Over.homMk (D.mapZ φ) (by
    change D.mapZ φ ≫ G.p = F.p
    rw [FunctorialFactorizationData.mapZ_p]
    exact Category.comp_id _)
  have natural : a ≫ g = f ≫ b := Over.OverMorphism.ext (D.i_mapZ φ)
  have ha : covariantHEquivalences S a :=
    covariantHEquivalences_of_isLeftAnodyne a ((isLeftAnodyne_iff_leftAnodyneExtensions _).2 F.hi)
  have hb : covariantHEquivalences S b :=
    covariantHEquivalences_of_isLeftAnodyne b ((isLeftAnodyne_iff_leftAnodyneExtensions _).2 G.hi)
  let : (covariantHEquivalences S).HasTwoOutOfThreeProperty :=
    (isPerfectMorphismClass_covariantHEquivalences S).twoOutOfThree
  have hg : covariantHEquivalences S g := by
    apply (covariantHEquivalences S).of_precomp _ _ ha
    rw [natural]
    exact (covariantHEquivalences S).comp_mem _ _ hf hb
  have unit {P Q : Over S} {i : P ⟶ Q} (hi : leftAnodyneExtensions i.left) :
      covariantHEquivalences S (sliceSimplicialTensorMap i (𝟙 K)) := by
    apply covariantHEquivalences_of_isLeftAnodyne
    apply (isLeftAnodyne_iff_leftAnodyneExtensions _).2
    change leftAnodyneExtensions (i.left ⊗ₘ 𝟙 K)
    rw [tensorHom_id]
    exact leftAnodyneExtensions_sliceTensor hi K
  have h : sliceSimplicialTensorMap f (𝟙 K) ≫ sliceSimplicialTensorMap b (𝟙 K) =
      sliceSimplicialTensorMap a (𝟙 K) ≫ sliceSimplicialTensorMap g (𝟙 K) := by
    rw [sliceSimplicialTensorMap_comp, sliceSimplicialTensorMap_comp, natural]
  apply (covariantHEquivalences S).of_postcomp _ _ (unit (i := b) G.hi)
  rw [h]
  exact (covariantHEquivalences S).comp_mem _ _ (unit (i := a) F.hi)
    (covariantHEquivalences_sliceSimplicialTensorLeftFibrations g K F.hp G.hp hg)

/-- Tensoring with any simplicial set preserves the original covariant
equivalences of the slice. -/
theorem covariantHEquivalences_sliceSimplicialTensor {A B : Over S} (f : A ⟶ B) (K : SSet.{u})
    (hf : covariantHEquivalences S f) :
    covariantHEquivalences S (sliceSimplicialTensorMap f (𝟙 K)) := by
  let R := sliceKanReplacement K
  let : R.Z.KanComplex := sliceKanReplacement_kan K
  have h : sliceSimplicialTensorMap f (𝟙 K) ≫ sliceSimplicialTensorMap (𝟙 B) R.i =
      sliceSimplicialTensorMap (𝟙 A) R.i ≫ sliceSimplicialTensorMap f (𝟙 R.Z) := by
    simp only [sliceSimplicialTensorMap_comp, Category.id_comp, Category.comp_id]
  let : (covariantHEquivalences S).HasTwoOutOfThreeProperty :=
    (isPerfectMorphismClass_covariantHEquivalences S).twoOutOfThree
  apply (covariantHEquivalences S).of_postcomp _ _
    (covariantHEquivalences_sliceSimplicialTensorParameter B R.i (sliceKanReplacement_geometric K))
  rw [h]
  exact (covariantHEquivalences S).comp_mem _ _
    (covariantHEquivalences_sliceSimplicialTensorParameter A R.i (sliceKanReplacement_geometric K))
    (covariantHEquivalences_sliceSimplicialTensorOfKan f R.Z hf)

/-- The underlying simplicial pushout square of the slice tensor maps. -/
abbrev sliceTensorPushoutSquare {A B : Over S} {K L : SSet.{u}}
    (f : A ⟶ B) (g : K ⟶ L) : (curriedTensor SSet).PushoutObjObj f.left g :=
  Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) f.left g

/-- The pushout of both tensor maps lies over the original base through its
map to the target tensor. -/
abbrev sliceSimplicialPushoutProductSource {A B : Over S} {K L : SSet.{u}}
    (f : A ⟶ B) (g : K ⟶ L) : Over S :=
  Over.mk ((sliceTensorPushoutSquare f g).ι ≫ ((sliceSimplicialTensor S L).obj B).hom)

/-- The actual slice pushout-product has underlying map the simplicial
pushout-product of the original two morphisms. -/
abbrev sliceSimplicialPushoutProduct {A B : Over S} {K L : SSet.{u}} (f : A ⟶ B) (g : K ⟶ L) :
    sliceSimplicialPushoutProductSource f g ⟶ (sliceSimplicialTensor S L).obj B :=
  Over.homMk (sliceTensorPushoutSquare f g).ι rfl

/-- The pushout inclusion from the tensor with the first parameter. -/
abbrev sliceSimplicialPushoutProductInl {A B : Over S} {K L : SSet.{u}} (f : A ⟶ B) (g : K ⟶ L) :
    (sliceSimplicialTensor S K).obj B ⟶ sliceSimplicialPushoutProductSource f g :=
  Over.homMk (sliceTensorPushoutSquare f g).inl (by
    change (sliceTensorPushoutSquare f g).inl ≫ (sliceTensorPushoutSquare f g).ι ≫
      ((sliceSimplicialTensor S L).obj B).hom = _
    rw [← Category.assoc, Functor.PushoutObjObj.inl_ι]
    exact (sliceSimplicialTensorMap (𝟙 B) g).w)

/-- The pushout inclusion from the tensor of the first slice object. -/
abbrev sliceSimplicialPushoutProductInr {A B : Over S} {K L : SSet.{u}} (f : A ⟶ B) (g : K ⟶ L) :
    (sliceSimplicialTensor S L).obj A ⟶ sliceSimplicialPushoutProductSource f g :=
  Over.homMk (sliceTensorPushoutSquare f g).inr (by
    change (sliceTensorPushoutSquare f g).inr ≫ (sliceTensorPushoutSquare f g).ι ≫
      ((sliceSimplicialTensor S L).obj B).hom = _
    rw [← Category.assoc, Functor.PushoutObjObj.inr_ι]
    exact (sliceSimplicialTensorMap f (𝟙 L)).w)

/-- The square defining the simplicial pushout-product is the literal
pushout square of the slice tensor maps. -/
theorem isPushout_sliceSimplicialPushoutProduct {A B : Over S} {K L : SSet.{u}}
    (f : A ⟶ B) (g : K ⟶ L) :
    IsPushout (sliceSimplicialTensorMap f (𝟙 K)) (sliceSimplicialTensorMap (𝟙 A) g)
      (sliceSimplicialPushoutProductInl f g) (sliceSimplicialPushoutProductInr f g) := by
  apply IsPushout.of_map_of_faithful (Over.forget S)
  change IsPushout (f.left ⊗ₘ 𝟙 K) (𝟙 A.left ⊗ₘ g)
    (sliceTensorPushoutSquare f g).inl (sliceTensorPushoutSquare f g).inr
  rw [tensorHom_id, id_tensorHom]
  exact (sliceTensorPushoutSquare f g).isPushout

private theorem mono_simplicialTensorHom {A B K L : SSet.{u}} (f : A ⟶ B) (g : K ⟶ L)
    [Mono f] [Mono g] : Mono (f ⊗ₘ g) := by
  constructor
  intro C a b h
  apply CartesianMonoidalCategory.hom_ext
  · apply (cancel_mono f).1
    simpa only [Category.assoc, CartesianMonoidalCategory.tensorHom_fst] using
      congrArg (· ≫ fst B L) h
  · apply (cancel_mono g).1
    simpa only [Category.assoc, CartesianMonoidalCategory.tensorHom_snd] using
      congrArg (· ≫ snd B L) h

/-- The pushout-product of a slice cofibration and a simplicial
monomorphism is a slice cofibration. It is a covariant equivalence if either
the slice cofibration or the simplicial monomorphism is a weak equivalence
in its original model structure. -/
theorem covariantCofibrations_sliceSimplicialPushoutProduct {A B : Over S} {K L : SSet.{u}}
    (f : A ⟶ B) (g : K ⟶ L) (hf : covariantCofibrations S f) (hg : Mono g) :
    covariantCofibrations S (sliceSimplicialPushoutProduct f g) ∧
      ((covariantHEquivalences S f ∨ simplicialGeometricWeakEquivalences g) →
        covariantHEquivalences S (sliceSimplicialPushoutProduct f g)) := by
  let : Mono f.left := (covariantCofibrations_iff f).1 hf
  let : Mono g := hg
  let q := sliceTensorPushoutSquare f g
  let w := sliceSimplicialPushoutProduct f g
  let pb := isPushout_sliceSimplicialPushoutProduct f g
  refine ⟨(covariantCofibrations_iff w).2 (SSet.mono_pushoutProduct q), ?_⟩
  have hl : sliceSimplicialPushoutProductInl f g ≫ w = sliceSimplicialTensorMap (𝟙 B) g := by
    apply Over.OverMorphism.ext
    change q.inl ≫ q.ι = 𝟙 B.left ⊗ₘ g
    rw [id_tensorHom]
    exact q.inl_ι
  have hr : sliceSimplicialPushoutProductInr f g ≫ w = sliceSimplicialTensorMap f (𝟙 L) := by
    apply Over.OverMorphism.ext
    change q.inr ≫ q.ι = f.left ⊗ₘ 𝟙 L
    rw [tensorHom_id]
    exact q.inr_ι
  let : (covariantHEquivalences S).HasTwoOutOfThreeProperty :=
    (isPerfectMorphismClass_covariantHEquivalences S).twoOutOfThree
  rintro (hf' | hg')
  · have hw : covariantHEquivalences S (sliceSimplicialPushoutProductInr f g) :=
      covariantHEquivalences_of_isPushout_of_covariantCofibration pb
        (covariantHEquivalences_sliceSimplicialTensor f K hf')
        ((covariantCofibrations_iff _).2 (mono_simplicialTensorHom (𝟙 A.left) g))
    apply (covariantHEquivalences S).of_precomp _ _ hw
    rw [hr]
    exact covariantHEquivalences_sliceSimplicialTensor f L hf'
  · have hw : covariantHEquivalences S (sliceSimplicialPushoutProductInl f g) :=
      covariantHEquivalences_of_isPushout_of_covariantCofibration pb.flip
        (covariantHEquivalences_sliceSimplicialTensorParameter A g hg')
        ((covariantCofibrations_iff _).2 (mono_simplicialTensorHom f.left (𝟙 K)))
    apply (covariantHEquivalences S).of_precomp _ _ hw
    rw [hl]
    exact covariantHEquivalences_sliceSimplicialTensorParameter B g hg'

private theorem sliceSimplicialMappingHomEquiv_comp_parameter (A B : Over S)
    {K L : SSet.{u}} (u : K ⟶ L) (m : L ⟶ sliceEnrichedMapping A B) :
    sliceSimplicialMappingHomEquiv A B K (u ≫ m) =
      sliceSimplicialTensorMap (𝟙 A) u ≫ sliceSimplicialMappingHomEquiv A B L m := by
  apply Over.OverMorphism.ext
  let r := (sliceSimplicialSectionIso A B).inv
  change (sectionSpaceHomEquiv B.hom A.hom K ((𝟙 K) ≫ (u ≫ m) ≫ r)).val =
    (𝟙 A.left ⊗ₘ u) ≫ (sectionSpaceHomEquiv B.hom A.hom L ((𝟙 L) ≫ m ≫ r)).val
  rw [Category.id_comp, Category.id_comp, Category.assoc, id_tensorHom]
  exact sectionSpaceHomEquiv_comp_parameter B.hom A.hom (m ≫ r) u

private theorem sliceSimplicialMappingHomEquiv_symm_comp_parameter (A B : Over S)
    {K L : SSet.{u}} (u : K ⟶ L) (m : (sliceSimplicialTensor S L).obj A ⟶ B) :
    (sliceSimplicialMappingHomEquiv A B K).symm (sliceSimplicialTensorMap (𝟙 A) u ≫ m) =
      u ≫ (sliceSimplicialMappingHomEquiv A B L).symm m := by
  apply (sliceSimplicialMappingHomEquiv A B K).injective
  rw [Equiv.apply_symm_apply, sliceSimplicialMappingHomEquiv_comp_parameter,
    Equiv.apply_symm_apply]

private def simplicialIsoOfHomEquiv {X Y : SSet.{u}} (E : ∀ K : SSet.{u}, (K ⟶ X) ≃ (K ⟶ Y))
    (naturality : ∀ {K L : SSet.{u}} (u : K ⟶ L) (f : L ⟶ X), E K (u ≫ f) = u ≫ E L f) :
    X ≅ Y := by
  let f := E X (𝟙 X)
  let g := (E Y).symm (𝟙 Y)
  have comp (K : SSet.{u}) (a : K ⟶ X) : E K a = a ≫ f := by
    simpa only [Category.comp_id] using naturality a (𝟙 X)
  have h : g ≫ f = 𝟙 Y := (comp Y g).symm.trans (Equiv.apply_symm_apply (E Y) (𝟙 Y))
  refine ⟨f, g, (E X).injective ?_, h⟩
  rw [comp, comp, Category.assoc, h, Category.comp_id, Category.id_comp]

private def sliceSimplicialTensorAssociator (A : Over S) (K L : SSet.{u}) :
    (sliceSimplicialTensor S L).obj ((sliceSimplicialTensor S K).obj A) ≅
      (sliceSimplicialTensor S (K ⊗ L)).obj A :=
  Over.isoMk (α_ A.left K L) (by
    change (α_ A.left K L).hom ≫ fst A.left (K ⊗ L) ≫ A.hom =
      fst (A.left ⊗ K) L ≫ fst A.left K ≫ A.hom
    rw [← Category.assoc, CartesianMonoidalCategory.associator_hom_fst, Category.assoc])

/-- The tensor represents the internal Hom from the parameter into the
actual enriched mapping simplicial set. -/
def sliceSimplicialTensorEnrichedHomIso (A B : Over S) (K : SSet.{u}) :
    sliceEnrichedMapping ((sliceSimplicialTensor S K).obj A) B ≅ (ihom K).obj (sliceEnrichedMapping A B) := by
  let E (L : SSet.{u}) :=
    (sliceSimplicialMappingHomEquiv ((sliceSimplicialTensor S K).obj A) B L).trans
      (((sliceSimplicialTensorAssociator A K L).homCongr (Iso.refl B)).trans
        ((sliceSimplicialMappingHomEquiv A B (K ⊗ L)).symm.trans
          ((ihom.adjunction K).homEquiv L (sliceEnrichedMapping A B))))
  refine simplicialIsoOfHomEquiv E ?_
  intro L M u m
  simp only [E, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id]
  rw [← Adjunction.homEquiv_naturality_left,
    ← sliceSimplicialMappingHomEquiv_symm_comp_parameter A B (K := K ⊗ L) (L := K ⊗ M)
      ((tensorLeft K).map u),
    sliceSimplicialMappingHomEquiv_comp_parameter]
  apply congrArg ((ihom.adjunction K).homEquiv L (sliceEnrichedMapping A B))
  apply congrArg (sliceSimplicialMappingHomEquiv A B (K ⊗ L)).symm
  rw [← Category.assoc, ← Category.assoc]
  congr 1

/-- The cotensor represents the internal Hom from the parameter into the
same enriched mapping simplicial set. -/
def sliceSimplicialCotensorEnrichedHomIso (A B : Over S) (K : SSet.{u}) :
    sliceEnrichedMapping A ((sliceSimplicialCotensor S K).obj B) ≅ (ihom K).obj (sliceEnrichedMapping A B) := by
  let E (L : SSet.{u}) :=
    (sliceSimplicialMappingHomEquiv A ((sliceSimplicialCotensor S K).obj B) L).trans
      (((sliceSimplicialTensorCotensorAdjunction S K).homEquiv _ B).symm.trans
        (((sliceSimplicialTensorAssociator A L K).homCongr (Iso.refl B)).trans
          ((sliceSimplicialMappingHomEquiv A B (L ⊗ K)).symm.trans
            ((sliceSimplicialProductAdjunction K).homEquiv L (sliceEnrichedMapping A B)))))
  refine simplicialIsoOfHomEquiv E ?_
  intro L M u m
  simp only [E, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id]
  rw [← Adjunction.homEquiv_naturality_left,
    ← sliceSimplicialMappingHomEquiv_symm_comp_parameter A B (K := L ⊗ K) (L := M ⊗ K)
      ((tensorRight K).map u),
    sliceSimplicialMappingHomEquiv_comp_parameter, Adjunction.homEquiv_naturality_left_symm]
  apply congrArg ((sliceSimplicialProductAdjunction K).homEquiv L (sliceEnrichedMapping A B))
  apply congrArg (sliceSimplicialMappingHomEquiv A B (L ⊗ K)).symm
  rw [← Category.assoc, ← Category.assoc]
  congr 1

open scoped SimplicialUnstraightening

private theorem sliceSimplicialMappingHomEquiv_yoneda (A B : Over S) {n : SimplexCategoryᵒᵖ}
    (m : (sliceEnrichedMapping A B).obj n) :
    (sliceSimplicialMappingHomEquiv A B (SSet.stdSimplex.obj n.unop)
      (SSet.yonedaEquiv.symm m)).left = m.val := by
  let K := SSet.stdSimplex.obj n.unop
  let e := sliceSimplicialSectionIso A B
  change (sectionSpaceHomEquiv B.hom A.hom K ((𝟙 K) ≫ SSet.yonedaEquiv.symm m ≫ e.inv)).val = _
  have hy := SSet.yonedaEquiv_symm_comp m e.inv
  rw [Category.id_comp, hy]
  change (e.hom.app n (e.inv.app n m)).val = _
  have hh := NatTrans.congr_app e.inv_hom_id n
  simp only [NatTrans.comp_app, NatTrans.id_app] at hh
  rw [← ConcreteCategory.comp_apply, hh, ConcreteCategory.id_apply]

private theorem sliceSimplicialMappingHomEquiv_symm_app (A B : Over S) {K : SSet.{u}} {n : SimplexCategoryᵒᵖ}
    (m : (sliceSimplicialTensor S K).obj A ⟶ B) (z : K.obj n) :
    (((sliceSimplicialMappingHomEquiv A B K).symm m).app n z).val =
      (A.left ◁ SSet.yonedaEquiv.symm z) ≫ m.left := by
  rw [← sliceSimplicialMappingHomEquiv_yoneda A B, ← SSet.yonedaEquiv_symm_comp,
    sliceSimplicialMappingHomEquiv_comp_parameter, Equiv.apply_symm_apply]
  change (𝟙 A.left ⊗ₘ SSet.yonedaEquiv.symm z) ≫ m.left = _
  rw [id_tensorHom]

/-- The parameter map corresponding to the identity of a tensor. -/
abbrev sliceSimplicialTensorEnrichedUnit (A : Over S) (K : SSet.{u}) :
    K ⟶ sliceEnrichedMapping A ((sliceSimplicialTensor S K).obj A) :=
  (sliceSimplicialMappingHomEquiv A ((sliceSimplicialTensor S K).obj A) K).symm (𝟙 _)

/-- The tensor comparison is the transpose of enriched composition with
the tensor unit. -/
theorem sliceSimplicialTensorEnrichedHomIso_hom_eq (A B : Over S) (K : SSet.{u}) :
    (sliceSimplicialTensorEnrichedHomIso A B K).hom =
      (ihom.adjunction K).homEquiv _ _
        ((sliceSimplicialTensorEnrichedUnit A K ⊗ₘ 𝟙 _) ≫
          EnrichedCategory.comp A ((sliceSimplicialTensor S K).obj A) B) := by
  let X := (sliceSimplicialTensor S K).obj A
  let L := sliceEnrichedMapping X B
  let m := sliceSimplicialMappingHomEquiv X B L (𝟙 L)
  change (ihom.adjunction K).homEquiv L _
      ((sliceSimplicialMappingHomEquiv A B (K ⊗ L)).symm
        ((sliceSimplicialTensorAssociator A K L).inv ≫ m)) = _
  apply congrArg ((ihom.adjunction K).homEquiv L (sliceEnrichedMapping A B))
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨k, l⟩
  apply Subtype.ext
  change (((sliceSimplicialMappingHomEquiv A B (K ⊗ L)).symm
        ((sliceSimplicialTensorAssociator A K L).inv ≫ m)).app n ⟨k, l⟩).val =
    (SliceParameterizedMap.comp ((sliceSimplicialTensorEnrichedUnit A K).app n k) l).val
  have hkl := sliceSimplicialMappingHomEquiv_symm_app A B ((sliceSimplicialTensorAssociator A K L).inv ≫ m)
    (⟨k, l⟩ : (K ⊗ L).obj n)
  rw [hkl]
  have hl : l.val = (X.left ◁ SSet.yonedaEquiv.symm l) ≫ m.left := by
    simpa only [m, Equiv.symm_apply_apply, NatTrans.id_app, ConcreteCategory.id_apply] using
      (sliceSimplicialMappingHomEquiv_symm_app X B m l)
  change _ = lift (((sliceSimplicialTensorEnrichedUnit A K).app n k).val) (snd _ _) ≫ l.val
  have hk := sliceSimplicialMappingHomEquiv_symm_app A X (𝟙 X) k
  rw [hk, hl]
  change (A.left ◁ SSet.yonedaEquiv.symm (⟨k, l⟩ : (K ⊗ L).obj n)) ≫
      (α_ A.left K L).inv ≫ m.left =
    lift ((A.left ◁ SSet.yonedaEquiv.symm k) ≫ 𝟙 _) (snd _ _) ≫
      (X.left ◁ SSet.yonedaEquiv.symm l) ≫ m.left
  rfl

/-- The parameter map corresponding to evaluation of the cotensor. -/
abbrev sliceSimplicialCotensorEnrichedCounit (B : Over S) (K : SSet.{u}) :
    K ⟶ sliceEnrichedMapping ((sliceSimplicialCotensor S K).obj B) B :=
  (sliceSimplicialMappingHomEquiv ((sliceSimplicialCotensor S K).obj B) B K).symm
    ((sliceSimplicialTensorCotensorAdjunction S K).counit.app B)

/-- The cotensor comparison is the transpose of enriched composition with
the cotensor counit. -/
theorem sliceSimplicialCotensorEnrichedHomIso_hom_eq (A B : Over S) (K : SSet.{u}) :
    (sliceSimplicialCotensorEnrichedHomIso A B K).hom =
      (sliceSimplicialProductAdjunction K).homEquiv _ _
        ((𝟙 _ ⊗ₘ sliceSimplicialCotensorEnrichedCounit B K) ≫
          EnrichedCategory.comp A ((sliceSimplicialCotensor S K).obj B) B) := by
  let X := (sliceSimplicialCotensor S K).obj B
  let L := sliceEnrichedMapping A X
  let m := sliceSimplicialMappingHomEquiv A X L (𝟙 L)
  let a := sliceSimplicialTensorCotensorAdjunction S K
  change (sliceSimplicialProductAdjunction K).homEquiv L _
      ((sliceSimplicialMappingHomEquiv A B (L ⊗ K)).symm
        ((sliceSimplicialTensorAssociator A L K).inv ≫ (a.homEquiv _ B).symm m)) = _
  rw [Adjunction.homEquiv_counit]
  apply congrArg ((sliceSimplicialProductAdjunction K).homEquiv L (sliceEnrichedMapping A B))
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨l, k⟩
  apply Subtype.ext
  change (((sliceSimplicialMappingHomEquiv A B (L ⊗ K)).symm
        ((sliceSimplicialTensorAssociator A L K).inv ≫
          (sliceSimplicialTensor S K).map m ≫ a.counit.app B)).app n ⟨l, k⟩).val =
    (SliceParameterizedMap.comp l ((sliceSimplicialCotensorEnrichedCounit B K).app n k)).val
  have hlk := sliceSimplicialMappingHomEquiv_symm_app A B
    ((sliceSimplicialTensorAssociator A L K).inv ≫ (sliceSimplicialTensor S K).map m ≫ a.counit.app B)
    (⟨l, k⟩ : (L ⊗ K).obj n)
  rw [hlk]
  have hl : l.val = (A.left ◁ SSet.yonedaEquiv.symm l) ≫ m.left := by
    simpa only [m, Equiv.symm_apply_apply, NatTrans.id_app, ConcreteCategory.id_apply] using
      (sliceSimplicialMappingHomEquiv_symm_app A X m l)
  change _ = lift l.val (snd _ _) ≫ ((sliceSimplicialCotensorEnrichedCounit B K).app n k).val
  have hk := sliceSimplicialMappingHomEquiv_symm_app X B (a.counit.app B) k
  rw [hk, hl]
  change (A.left ◁ SSet.yonedaEquiv.symm (⟨l, k⟩ : (L ⊗ K).obj n)) ≫
      (α_ A.left L K).inv ≫ (m.left ▷ K) ≫ (a.counit.app B).left =
    lift ((A.left ◁ SSet.yonedaEquiv.symm l) ≫ m.left) (snd _ _) ≫
      (X.left ◁ SSet.yonedaEquiv.symm k) ≫ (a.counit.app B).left
  rfl

open HomotopicalAlgebra in
/-- HTT Proposition 2.1.4.8. The covariant model structure over an arbitrary
simplicial set is a simplicial model structure for the natural slice enrichment.
Enriched composition gives the tensor and cotensor comparisons. The tensor
preserves colimits separately, and the literal pushout-product satisfies the
cofibration and trivial cofibration axioms. -/
theorem exists_covariantSimplicialModelCategory (S : SSet.{u}) :
    ∃ M : ModelCategory (Over S), letI := M
      cofibrations (Over S) = covariantCofibrations S ∧
      weakEquivalences (Over S) = covariantHEquivalences S ∧
      fibrations (Over S) = covariantHFibrations S ∧
      (∀ K : SSet.{u}, Nonempty (sliceSimplicialTensor S K ⊣ sliceSimplicialCotensor S K)) ∧
      (∀ (A B : Over S) (K : SSet.{u}),
        (∃ i : ((sliceSimplicialTensor S K).obj A ⟶[SSet.{u}] B) ≅ (ihom K).obj (A ⟶[SSet.{u}] B),
          i.hom = (ihom.adjunction K).homEquiv _ _ ((sliceSimplicialTensorEnrichedUnit A K ⊗ₘ 𝟙 _) ≫
            EnrichedCategory.comp A ((sliceSimplicialTensor S K).obj A) B)) ∧
        (∃ i : (A ⟶[SSet.{u}] (sliceSimplicialCotensor S K).obj B) ≅ (ihom K).obj (A ⟶[SSet.{u}] B),
          i.hom = (sliceSimplicialProductAdjunction K).homEquiv _ _
            ((𝟙 _ ⊗ₘ sliceSimplicialCotensorEnrichedCounit B K) ≫
              EnrichedCategory.comp A ((sliceSimplicialCotensor S K).obj B) B))) ∧
      (∀ K : SSet.{u}, (Prod.sectL (Over S) K ⋙ sliceSimplicialTensorBifunctor S).IsLeftAdjoint) ∧
      (∀ A : Over S, PreservesColimits
        (Prod.sectR A SSet.{u} ⋙ sliceSimplicialTensorBifunctor S)) ∧
      ∀ ⦃A B : Over S⦄ ⦃K L : SSet.{u}⦄ (f : A ⟶ B) (g : K ⟶ L),
        cofibrations (Over S) f → Mono g →
          cofibrations (Over S) (sliceSimplicialPushoutProduct f g) ∧
          ((trivialCofibrations (Over S) f ∨ SSet.anodyneExtensions g) →
            trivialCofibrations (Over S) (sliceSimplicialPushoutProduct f g)) := by
  obtain ⟨M, _, _, hC, hW, hF, _, _⟩ := exists_covariantModelCategory S
  let := M
  refine ⟨M, hC, hW, hF, fun K ↦ ⟨sliceSimplicialTensorCotensorAdjunction S K⟩,
    fun A B K ↦ ⟨⟨sliceSimplicialTensorEnrichedHomIso A B K,
      sliceSimplicialTensorEnrichedHomIso_hom_eq A B K⟩,
      ⟨sliceSimplicialCotensorEnrichedHomIso A B K, sliceSimplicialCotensorEnrichedHomIso_hom_eq A B K⟩⟩,
    isLeftAdjoint_sliceSimplicialTensorObj, preservesColimits_sliceSimplicialTensorParameter, ?_⟩
  intro A B K L f g hf hg
  rw [hC] at hf ⊢
  rw [trivialCofibrations, hC, hW]
  obtain ⟨hcof, hweak⟩ := covariantCofibrations_sliceSimplicialPushoutProduct f g hf hg
  refine ⟨hcof, ?_⟩
  rintro (h | h)
  · exact ⟨hcof, hweak (Or.inl h.2)⟩
  · exact ⟨hcof, hweak (Or.inr ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences g).1 h).2)⟩

end

end HigherToposTheory
