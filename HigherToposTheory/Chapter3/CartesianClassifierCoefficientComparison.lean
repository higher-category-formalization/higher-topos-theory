module

public import HigherToposTheory.Chapter3.CartesianClassifierSectionLimit
public import HigherToposTheory.Chapter3.UniversalRightFibrationAmbient
public import HigherToposTheory.Chapter3.MarkedStraighteningAnodyne
public import HigherToposTheory.Chapter3.MarkedPointStraighteningQuillen
public import HigherToposTheory.Chapter3.CartesianEquivalenceCharacterization
public import HigherToposTheory.Chapter2.RepresentableCoherentUnstraightening
public import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import all HigherToposTheory.Chapter2.RepresentableCoherentUnstraightening
import all HigherToposTheory.Chapter2.CoherentUnstraighteningProducts
import all HigherToposTheory.Chapter2.CoherentUnstraighteningFiber
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import all HigherToposTheory.Chapter2.CoherentPresheafCorrespondence
import HigherToposTheory.Chapter2.CoherentFirstFiberComparison
import HigherToposTheory.Chapter2.CoherentRelativeFirstFiberNaturality
import all HigherToposTheory.Chapter4.CategoricalIntervals
import HigherToposTheory.Chapter2.JoyalModelCategory
import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import all HigherToposTheory.Chapter1.SimplicialCategoryProducts
import all HigherToposTheory.Chapter3.AmbientMarkedEvaluation
import HigherToposTheory.Chapter3.MarkedQRealizationEquivalence
import HigherToposTheory.Chapter3.MarkedStraighteningFormalProperties
import HigherToposTheory.Chapter3.MarkedAnodyneReplacement
import HigherToposTheory.Chapter3.CartesianStrongInverse
import HigherToposTheory.Chapter3.CartesianEquivalenceClosure
import all HigherToposTheory.Chapter3.MarkedModelTransport
import HigherToposTheory.Chapter3.RightFibrationEquivalenceTests
import HigherToposTheory.Chapter6.UniversalCartesianTransport
import all HigherToposTheory.Chapter3.SharpCoherentUnstraightening
import all HigherToposTheory.Chapter3.CartesianClassifierSectionLimit
import all LeanFormalizations.Quasicategories.CartesianEdgeAmbientChange
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma

/-!
# Coefficients of the categorical classifier

For [HTT Proposition 3.3.3.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=232)
(April 9, 2017, printed pp. 214–215), the point overcategory testing a
coefficient is the coherent unstraightening of an enriched representable
on the original classifier base. Transposing marked evaluation gives a
map to the strict coefficient right fibration. Its fiber is compared to
evaluation into the equivalence core of the original function space.
-/

public section

open CategoryTheory BraidedCategory EnrichedCategory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift tensorHom_fst tensorHom_snd
  whiskerRight_fst_assoc whiskerRight_snd_assoc)
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory

universe u v

namespace HigherToposTheory

noncomputable section

variable {S : SSet.{u + 1}}

namespace MarkedSSet

variable {B : SSet.{v}}

/-- The coefficient object represents marked families on a maximally
marked probe times a flat coefficient, over the original base. -/
private def coefficientOverHomEquiv (C : SSet.{v}) (P : Over B) (Z : MarkedSSetOver B) :
    (diagramParameter ((sharpOver B).obj P) (flat.obj C) ⟶ Z) ≃
      (P ⟶ Over.mk (coefficientProjection C Z)) :=
  (coefficientCotensorHomEquiv C (sharpDiagram P.hom) Z).trans
    ((markedCoreSliceHomEquiv P.hom (coefficientCotensor C Z)).trans
      { toFun := fun f ↦ Over.homMk f.1 ((Category.assoc _ _ _).symm.trans f.2)
        invFun := fun f ↦ ⟨f.left, (Category.assoc _ _ _).trans (Over.w f)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl })

set_option backward.isDefEq.respectTransparency false in
private theorem coefficientOverHomEquiv_precomp (C : SSet.{v}) {P Q : Over B}
    (i : P ⟶ Q) (Z : MarkedSSetOver B)
    (e : diagramParameter ((sharpOver B).obj Q) (flat.obj C) ⟶ Z) :
    coefficientOverHomEquiv C P Z (diagramParameterMap ((sharpOver B).map i) (𝟙 _) ≫ e) =
      i ≫ coefficientOverHomEquiv C Q Z e := by
  apply Over.OverMorphism.ext
  apply (cancel_mono (markedCore (coefficientCotensor C Z).left).ι).1
  change (markedCoreSliceHomEquiv _ _ (coefficientCotensorHomEquiv C _ Z
    (diagramParameterMap ((sharpOver B).map i) (𝟙 _) ≫ e))).1 ≫ _ =
      (i.left ≫ (markedCoreSliceHomEquiv _ _ (coefficientCotensorHomEquiv C _ Z e)).1) ≫ _
  rw [Category.assoc, markedCoreSliceHomEquiv_ι, markedCoreSliceHomEquiv_ι,
    coefficientCotensorHomEquiv_natural]
  rfl

set_option backward.isDefEq.respectTransparency false in
private def sharpCoefficientParameter (B C : SSet.{v}) : Over B ⥤ MarkedSSetOver B where
  obj P := diagramParameter ((sharpOver B).obj P) (flat.obj C)
  map i := diagramParameterMap ((sharpOver B).map i) (𝟙 _)
  map_id P := by
    apply Over.OverMorphism.ext
    change ((sharpOver B).map (𝟙 P)).left ⊗ₘ 𝟙 _ = 𝟙 _
    rw [CategoryTheory.Functor.map_id, Over.id_left, tensorHom_id, id_whiskerRight]
  map_comp i j := by
    apply Over.OverMorphism.ext
    change ((sharpOver B).map (i ≫ j)).left ⊗ₘ 𝟙 _ =
      (((sharpOver B).map i).left ⊗ₘ 𝟙 _) ≫ (((sharpOver B).map j).left ⊗ₘ 𝟙 _)
    rw [CategoryTheory.Functor.map_comp, Over.comp_left, tensorHom_comp_tensorHom, Category.id_comp]

private def coefficientOverFunctor (B C : SSet.{v}) : MarkedSSetOver B ⥤ Over B :=
  Adjunction.rightAdjointOfEquiv (F := sharpCoefficientParameter B C) (coefficientOverHomEquiv C)
    (fun _ _ _ f g ↦ coefficientOverHomEquiv_precomp C f _ g)

private def coefficientOverAdjunction (B C : SSet.{v}) :
    sharpCoefficientParameter B C ⊣ coefficientOverFunctor B C :=
  Adjunction.adjunctionOfEquivRight (F := sharpCoefficientParameter B C) (coefficientOverHomEquiv C)
    (fun _ _ _ f g ↦ coefficientOverHomEquiv_precomp C f _ g)

private theorem coefficientOverAdjunction_homEquiv (C : SSet.{v}) (P : Over B)
    (Z : MarkedSSetOver B) :
    (coefficientOverAdjunction B C).homEquiv P Z = coefficientOverHomEquiv C P Z := by
  unfold coefficientOverAdjunction Adjunction.adjunctionOfEquivRight
  exact congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) P) Z

set_option backward.isDefEq.respectTransparency false in
private def sharpCoefficientParameter_baseChange {T : SSet.{v}} (b : T ⟶ B) (C : SSet.{v}) :
    Over.map b ⋙ sharpCoefficientParameter B C ≅
      sharpCoefficientParameter T C ⋙ Over.map (sharp.map b) :=
  NatIso.ofComponents (fun P ↦ Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ (fst _ _ ≫ sharp.map P.hom) ≫ sharp.map b =
      fst _ _ ≫ sharp.map (P.hom ≫ b)
    rw [Category.id_comp, Category.assoc, CategoryTheory.Functor.map_comp])) (by
    intro P Q f
    apply Over.OverMorphism.ext
    change ((sharp.map f.left) ⊗ₘ 𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ ((sharp.map f.left) ⊗ₘ 𝟙 _)
    rw [Category.comp_id, Category.id_comp])

private def coefficientOverPullbackIso {T : SSet.{v}} (b : T ⟶ B) (C : SSet.{v}) :
    coefficientOverFunctor B C ⋙ Over.pullback b ≅
      Over.pullback (sharp.map b) ⋙ coefficientOverFunctor T C :=
  Adjunction.rightAdjointUniq
    (((Over.mapPullbackAdj b).comp (coefficientOverAdjunction B C)).ofNatIsoLeft
      (sharpCoefficientParameter_baseChange b C))
    ((coefficientOverAdjunction T C).comp (Over.mapPullbackAdj (sharp.map b)))

set_option backward.isDefEq.respectTransparency false in
private theorem coefficientOverPullbackIso_family {T : SSet.{v}} (b : T ⟶ B) (C : SSet.{v})
    (P : Over T) (Z : MarkedSSetOver B)
    (g : P ⟶ (Over.pullback b).obj ((coefficientOverFunctor B C).obj Z)) :
    ((coefficientOverHomEquiv C P ((Over.pullback (sharp.map b)).obj Z)).symm
      (g ≫ (coefficientOverPullbackIso b C).hom.app Z)).left ≫ pullback.fst Z.hom (sharp.map b) =
      ((coefficientOverHomEquiv C ((Over.map b).obj P) Z).symm
        (((Over.mapPullbackAdj b).homEquiv _ _).symm g)).left := by
  let adj₁ := ((Over.mapPullbackAdj b).comp (coefficientOverAdjunction B C)).ofNatIsoLeft
    (sharpCoefficientParameter_baseChange b C)
  let adj₂ := (coefficientOverAdjunction T C).comp (Over.mapPullbackAdj (sharp.map b))
  let e := Adjunction.rightAdjointUniq adj₁ adj₂
  have w : (adj₂.homEquiv P Z).symm (g ≫ e.hom.app Z) = (adj₁.homEquiv P Z).symm g := by
    exact (adj₂.homEquiv_naturality_left_symm g (e.hom.app Z)).trans
      ((congrArg (_ ≫ ·) (Adjunction.homEquiv_symm_rightAdjointUniq_hom_app adj₁ adj₂ Z)).trans
        (adj₁.homEquiv_counit _ _ g).symm)
  dsimp only [adj₁, adj₂] at w
  rw [Adjunction.homEquiv_ofNatIsoLeft_symm_apply, Adjunction.comp_homEquiv, Adjunction.comp_homEquiv] at w
  simp only [Equiv.symm_trans_apply, coefficientOverAdjunction_homEquiv] at w
  let g' := (coefficientOverHomEquiv C P ((Over.pullback (sharp.map b)).obj Z)).symm (g ≫ e.hom.app Z)
  have hw := (congrArg Over.Hom.left ((Over.mapPullbackAdj (sharp.map b)).homEquiv_counit _ _ g')).symm.trans
    (congrArg Over.Hom.left w)
  change _ ≫ pullback.fst Z.hom (sharp.map b) = 𝟙 _ ≫ _ at hw
  exact hw.trans (Category.id_comp _)

private theorem exists_reverse_cartesianEquivalence {X Y : MarkedSSetOver B}
    (hx : markedAnodyne.rlp X.hom) (hy : markedAnodyne.rlp Y.hom)
    (f : X ⟶ Y) (hf : IsCartesianEquivalence f) :
    ∃ g : Y ⟶ X, IsCartesianEquivalence g := by
  obtain ⟨p, hp⟩ := (rlp_markedAnodyne_toSharp_iff_eq_natural X.left X.hom.hom).1 hx
  obtain ⟨q, hq⟩ := (rlp_markedAnodyne_toSharp_iff_eq_natural Y.left Y.hom.hom).1 hy
  let naturalIso (Z : MarkedSSetOver B) (h : IsCartesianFibration Z.hom.hom)
      (hm : Z.left = natural Z.hom.hom h) :
      Z ≅ MarkedSSetOver.mk (natural Z.hom.hom h) Z.hom.hom :=
    Over.isoMk (eqToIso hm) (by
      apply hom_ext
      have hw : (eqToHom hm).hom = 𝟙 Z.left.obj := by
        change forget.map (eqToHom hm) = _
        rw [eqToHom_map]
        rfl
      change (eqToHom hm).hom ≫ Z.hom.hom = Z.hom.hom
      exact (congrArg (· ≫ Z.hom.hom) hw).trans (Category.id_comp _))
  let eX := naturalIso X p hp
  let eY := naturalIso Y q hq
  let k := eX.inv ≫ f ≫ eY.hom
  let W := cartesianEquivalences B
  have hk : W k := W.comp_mem _ _ (isCartesianEquivalence_of_isIso _)
    (W.comp_mem _ _ hf (isCartesianEquivalence_of_isIso _))
  obtain ⟨r, h₁, h₂⟩ := exists_strongInverse_of_isCartesianEquivalence p q (f := k) hk
  exact ⟨eY.hom ≫ r ≫ eX.inv, W.comp_mem _ _ (isCartesianEquivalence_of_isIso _)
    (W.comp_mem _ _ (isCartesianEquivalence_of_strongInverse r k h₂ h₁)
      (isCartesianEquivalence_of_isIso _))⟩

/-- A zigzag of Cartesian equivalences ending at a lifting object gives
an actual comparison towards that object over the original base. -/
private theorem exists_cartesianEquivalence_of_zigzag {X Y : MarkedSSetOver B}
    (hy : markedAnodyne.rlp Y.hom)
    (h : Relation.EqvGen
      (fun X Y : MarkedSSetOver B ↦ ∃ f : X ⟶ Y, IsCartesianEquivalence f) X Y) :
    ∃ f : X ⟶ Y, IsCartesianEquivalence f := by
  let R := markedAnodyneReplacement B
  let i := markedAnodyneReplacementUnit B
  let W := cartesianEquivalences B
  have hi (Z : MarkedSSetOver B) : W (i.app Z) :=
    isCartesianEquivalence_of_markedAnodyne _ (markedAnodyneReplacementUnit_markedAnodyne Z)
  have hR : ∃ r : R.obj X ⟶ R.obj Y, W r := by
    clear hy
    induction h with
    | rel P Q h =>
      obtain ⟨f, hf⟩ := h
      refine ⟨R.map f, W.of_precomp _ _ (hi P) ?_⟩
      rw [← i.naturality f]
      exact W.comp_mem _ _ hf (hi Q)
    | refl P =>
      exact ⟨𝟙 _, W.id_mem _⟩
    | symm P Q _ ih =>
      obtain ⟨f, hf⟩ := ih
      exact exists_reverse_cartesianEquivalence (markedAnodyneReplacement_rlp P)
        (markedAnodyneReplacement_rlp Q) f hf
    | trans P Q T _ _ ihPQ ihQT =>
      obtain ⟨f, hf⟩ := ihPQ
      obtain ⟨g, hg⟩ := ihQT
      exact ⟨f ≫ g, W.comp_mem _ _ hf hg⟩
  obtain ⟨f, hf⟩ := hR
  let sq : CommSq (𝟙 Y.left) (i.app Y).left Y.hom (R.obj Y).hom :=
    ⟨(Category.id_comp _).trans (Over.w (i.app Y)).symm⟩
  let := hy _ (markedAnodyneReplacementUnit_markedAnodyne Y)
  let r : R.obj Y ⟶ Y := Over.homMk sq.lift sq.fac_right
  have hr : i.app Y ≫ r = 𝟙 Y := Over.OverMorphism.ext sq.fac_left
  exact ⟨i.app X ≫ f ≫ r, W.comp_mem _ _ (hi X) (W.comp_mem _ _ hf
    (W.of_precomp _ _ (hi Y) (hr.symm ▸ W.id_mem Y)))⟩

set_option backward.isDefEq.respectTransparency false in
private theorem rlp_coefficientOverFunctor_map (C : SSet.{v}) {X Y : MarkedSSetOver B}
    (f : X ⟶ Y) (hf : (cofibrationsOver B).rlp f) :
    (MorphismProperty.monomorphisms SSet.{v}).rlp ((coefficientOverFunctor B C).map f).left := by
  let R := coefficientOverFunctor B C
  let L := sharpCoefficientParameter B C
  let g := R.map f
  intro K M i hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  let v := b ≫ (R.obj Y).hom
  let i' : Over.mk (i ≫ v) ⟶ Over.mk v := Over.homMk i rfl
  let b' : Over.mk v ⟶ R.obj Y := Over.homMk b rfl
  have ha : a ≫ (R.obj X).hom = i ≫ v := by rw [← Over.w g, ← Category.assoc, sq.w, Category.assoc]
  let a' : Over.mk (i ≫ v) ⟶ R.obj X := Over.homMk a ha
  let sq' : CommSq a' i' g b' := ⟨Over.OverMorphism.ext sq.w⟩
  have hi' : cofibrationsOver B (L.map i') := by
    change cofibrations (L.map i').left
    apply (cofibrations_iff _).2
    change Mono ((sharp.map i ⊗ₘ 𝟙 (flat.obj C)).hom)
    rw [tensorHom_id, whiskerRight_hom]
    let : Mono i := hi
    exact (tensorRight C).map_mono i
  let := ((coefficientOverAdjunction B C).hasLiftingProperty_iff i' f).1 (hf _ hi')
  exact ⟨⟨sq'.lift.left, congrArg Over.Hom.left sq'.fac_left, congrArg Over.Hom.left sq'.fac_right⟩⟩

open HomotopicalAlgebra in
private theorem pointwiseEquivalence_coefficientOverFunctor_map (C : SSet.{v})
    {X Y : MarkedSSetOver B} (hx : markedAnodyne.rlp X.hom) (hy : markedAnodyne.rlp Y.hom)
    (f : X ⟶ Y) (hf : IsCartesianEquivalence f) :
    RightFibrationPointwiseEquivalence ((coefficientOverFunctor B C).map f) := by
  let R := coefficientOverFunctor B C
  apply (rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence (R.map f)
    (rightFibrations_coefficientProjection C X hx)
    (rightFibrations_coefficientProjection C Y hy)).2
  obtain ⟨M, _, hC, hW, hF, _⟩ := exists_cartesianModelCategory B
  let := M
  let : IsFibrant X := (isFibrant_cartesian_iff hF X).2 hx
  let : IsFibrant Y := (isFibrant_cartesian_iff hF Y).2 hy
  let : WeakEquivalence f := (weakEquivalence_iff f).2 (by rw [hW]; exact hf)
  let fac := Classical.choice (inferInstance : Nonempty (FibrantBrownFactorization f))
  have htriv : ∀ {P Q : MarkedSSetOver B} (k : P ⟶ Q), Fibration k → WeakEquivalence k →
      categoricalEquivalences (R.map k).left := by
    intro P Q k hkF hkW
    have hk : trivialFibrations (MarkedSSetOver B) k := (mem_trivialFibrations_iff _).2 ⟨hkF, hkW⟩
    rw [← cofibrations_rlp, hC] at hk
    exact categoricalEquivalence_of_rlp_monomorphisms (rlp_coefficientOverFunctor_map C k hk)
  have hr : categoricalEquivalences (R.map fac.r).left := htriv _ inferInstance inferInstance
  have hp : categoricalEquivalences (R.map fac.p).left := htriv _ inferInstance inferInstance
  have hir : (R.map fac.i).left ≫ (R.map fac.r).left = 𝟙 _ := by
    rw [← Over.comp_left, ← CategoryTheory.Functor.map_comp, fac.i_r,
      CategoryTheory.Functor.map_id, Over.id_left]
  have hi := categoricalEquivalences.of_postcomp (R.map fac.i).left (R.map fac.r).left hr
    (hir.symm ▸ categoricalEquivalences.id_mem _)
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  rw [← fac.fac, CategoryTheory.Functor.map_comp, Over.comp_left]
  exact categoricalEquivalences.comp_mem _ _ hi hp

private abbrev coefficientPointProbe (T : SSet.{v}) : Over (Δ[0] : SSet.{v}) :=
  Over.mk (stdSimplex.isTerminalObj₀.from T)

private def coefficientPointProbeHomEquiv (T : SSet.{v}) (P : Over (Δ[0] : SSet.{v})) :
    (T ⟶ P.left) ≃ (coefficientPointProbe T ⟶ P) where
  toFun f := Over.homMk f (stdSimplex.isTerminalObj₀.hom_ext _ _)
  invFun f := f.left
  left_inv _ := rfl
  right_inv _ := rfl

private def markedPointHomEquiv (M N : MarkedSSetOver (Δ[0] : SSet.{v})) :
    (M ⟶ N) ≃ (M.left ⟶ N.left) where
  toFun f := f.left
  invFun f := Over.homMk f (hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _))
  left_inv _ := rfl
  right_inv _ := rfl

private def absoluteCoefficientHomEquiv (C T : SSet.{v}) (Z : MarkedSSetOver (Δ[0] : SSet.{v})) :
    (T ⟶ ((coefficientOverFunctor (Δ[0] : SSet.{v}) C).obj Z).left) ≃
      (T ⟶ (markedCore ((ihom (flat.obj C)).obj Z.left) : SSet.{v})) :=
  (coefficientPointProbeHomEquiv T _).trans
    ((coefficientOverHomEquiv C _ Z).symm.trans
      ((markedPointHomEquiv _ _).trans
        (((β_ (flat.obj C) (sharp.obj T)).symm.homCongr (Iso.refl _)).trans
          ((ihomEquiv (sharp.obj T)).trans (sharpCoreAdjunction.homEquiv _ _)))))

set_option backward.isDefEq.respectTransparency false in
private theorem absoluteCoefficientHomEquiv_natural (C : SSet.{v})
    (Z : MarkedSSetOver (Δ[0] : SSet.{v}))
    {T U : SSet.{v}} (f : T ⟶ U)
    (g : U ⟶ ((coefficientOverFunctor (Δ[0] : SSet.{v}) C).obj Z).left) :
    absoluteCoefficientHomEquiv C T Z (f ≫ g) =
      f ≫ absoluteCoefficientHomEquiv C U Z g := by
  let f' : coefficientPointProbe T ⟶ coefficientPointProbe U :=
    coefficientPointProbeHomEquiv T _ f
  let g' := coefficientPointProbeHomEquiv U _ g
  have h := coefficientOverHomEquiv_precomp C f' Z ((coefficientOverHomEquiv C _ Z).symm g')
  rw [Equiv.apply_symm_apply] at h
  have hw : coefficientPointProbeHomEquiv T _ (f ≫ g) = f' ≫ g' := rfl
  have hh := congrArg (coefficientOverHomEquiv C (coefficientPointProbe T) Z).symm h
  rw [Equiv.symm_apply_apply] at hh
  let a := (coefficientOverHomEquiv C _ Z).symm g'
  let k (V : SSet.{v}) (t : sharp.obj V ⊗ flat.obj C ⟶ Z.left) :=
    (sharpCoreAdjunction.homEquiv V _) (ihomEquiv (sharp.obj V) ((β_ (flat.obj C) (sharp.obj V)).hom ≫ t))
  have ht : ((coefficientOverHomEquiv C _ Z).symm
      (coefficientPointProbeHomEquiv T _ (f ≫ g))).left = (sharp.map f ⊗ₘ 𝟙 _) ≫ a.left :=
    (congrArg Over.Hom.left ((congrArg (coefficientOverHomEquiv C _ Z).symm hw).trans hh.symm)).trans rfl
  have hk (V : SSet.{v}) (t : V ⟶ ((coefficientOverFunctor (Δ[0] : SSet.{v}) C).obj Z).left) :
      absoluteCoefficientHomEquiv C V Z t = k V ((coefficientOverHomEquiv C _ Z).symm
        (coefficientPointProbeHomEquiv V _ t)).left := by
    change (sharpCoreAdjunction.homEquiv V _) (ihomEquiv (sharp.obj V) (_ ≫ _ ≫ 𝟙 _)) = _
    rw [Category.comp_id]
    rfl
  rw [hk, hk, ht]
  change (sharpCoreAdjunction.homEquiv T _) (ihomEquiv (sharp.obj T) _) =
    f ≫ (sharpCoreAdjunction.homEquiv U _) (ihomEquiv (sharp.obj U) _)
  rw [← Adjunction.homEquiv_naturality_left, ← ihomEquiv_naturality]
  apply congrArg (fun w ↦ (sharpCoreAdjunction.homEquiv T _) (ihomEquiv (sharp.obj T) w))
  change (β_ _ _).hom ≫ ((sharp.map f ⊗ₘ 𝟙 _) ≫ a.left) =
    ((flat.obj C) ◁ sharp.map f) ≫ (β_ _ _).hom ≫ a.left
  rw [tensorHom_id, ← braiding_naturality_right_assoc]

private def absoluteCoefficientMarkedCoreIso (C : SSet.{v}) (Z : MarkedSSetOver (Δ[0] : SSet.{v})) :
    ((coefficientOverFunctor (Δ[0] : SSet.{v}) C).obj Z).left ≅
      (markedCore ((ihom (flat.obj C)).obj Z.left) : SSet.{v}) :=
  isoOfNaturalHomEquiv (fun T ↦ absoluteCoefficientHomEquiv C T Z)
    (absoluteCoefficientHomEquiv_natural C Z)

private theorem mem_marked_overPoint_iff (Z : MarkedSSetOver (Δ[0] : SSet.{v}))
    (hZ : markedAnodyne.rlp Z.hom) (s : Z.left.obj _⦋1⦌) :
    SSet.yonedaEquiv.symm s ∈ Z.left.marked ↔ Nonempty (Edge.mk' s).InvStruct := by
  obtain ⟨hp, hn⟩ := (rlp_markedAnodyne_toSharp_iff Z.left Z.hom.hom).1 hZ
  let : (Δ[0] : SSet.{v}).Quasicategory := quasicategory_stdSimplex 0
  let : InnerFibration Z.hom.hom := hp.innerFibration
  let : Z.left.obj.Quasicategory := quasicategory_of_innerFibration Z.hom.hom
  rw [hn]
  exact (isCartesianEdge_iff_isIso_homMk_of_isTerminal Z.hom.hom stdSimplex.isTerminalObj₀
    (Edge.mk' s)).trans (isIso_homMk_iff_nonempty_invStruct _)

private theorem quasicategory_marked_overPoint (Z : MarkedSSetOver (Δ[0] : SSet.{v}))
    (hZ : markedAnodyne.rlp Z.hom) : Z.left.obj.Quasicategory := by
  let : (Δ[0] : SSet.{v}).Quasicategory := quasicategory_stdSimplex 0
  let : InnerFibration Z.hom.hom := ((rlp_markedAnodyne_toSharp_iff _ _).1 hZ).1.innerFibration
  exact quasicategory_of_innerFibration Z.hom.hom

private theorem absoluteCoefficientCore_eq (C : SSet.{v}) (Z : MarkedSSetOver (Δ[0] : SSet.{v}))
    (hZ : markedAnodyne.rlp Z.hom) :
    markedCore (flatExp C Z.left) = equivalenceCore ((ihom C).obj Z.left.obj) := by
  let : Z.left.obj.Quasicategory := quasicategory_marked_overPoint Z hZ
  let : ((ihom C).obj Z.left.obj).Quasicategory := quasicategory_ihom _ _
  apply markedCore_eq_equivalenceCore
  intro e
  rw [mem_flatExp_marked_iff, ← isIso_homMk_iff_nonempty_invStruct,
    PointwiseIsomorphisms.isIso_homMk_iff]
  apply forall_congr'
  intro c
  let v := evalAtVertex c Z.left.obj
  let d := (Edge.mk' e).map v
  have hv : yonedaEquiv.symm e ≫ v = yonedaEquiv.symm d.edge := by
    rw [Edge.map_edge, Edge.mk'_edge, yonedaEquiv_symm_comp]
  change yonedaEquiv.symm e ≫ v ∈ Z.left.marked ↔ IsIso (HomotopyCategory.homMk d)
  rw [hv, mem_marked_overPoint_iff Z hZ]
  exact (isIso_homMk_iff_nonempty_invStruct (Edge.mk' d.edge)).symm.trans
    ⟨fun h ↦ isIso_homMk_of_edge_eq (Edge.mk' d.edge) d rfl h,
      fun h ↦ isIso_homMk_of_edge_eq d (Edge.mk' d.edge) rfl h⟩

private def absoluteCoefficientCoreIso (C : SSet.{v}) (Z : MarkedSSetOver (Δ[0] : SSet.{v}))
    (hZ : markedAnodyne.rlp Z.hom) :
    ((coefficientOverFunctor (Δ[0] : SSet.{v}) C).obj Z).left ≅
      (equivalenceCore ((ihom C).obj Z.left.obj) : SSet.{v}) :=
  absoluteCoefficientMarkedCoreIso C Z ≪≫ markedCoreFlatExpIso C Z.left ≪≫
    Subcomplex.eqToIso (absoluteCoefficientCore_eq C Z hZ)

set_option backward.isDefEq.respectTransparency false in
private theorem absoluteCoefficientCoreIso_family (C : SSet.{v}) (Z : MarkedSSetOver (Δ[0] : SSet.{v}))
    (hZ : markedAnodyne.rlp Z.hom) {T : SSet.{v}}
    (g : T ⟶ ((coefficientOverFunctor (Δ[0] : SSet.{v}) C).obj Z).left) :
    g ≫ (absoluteCoefficientCoreIso C Z hZ).hom ≫ (equivalenceCore ((ihom C).obj Z.left.obj)).ι =
      MonoidalClosed.curry ((β_ C T).hom ≫ ((coefficientOverHomEquiv C _ Z).symm
        (coefficientPointProbeHomEquiv T _ g)).left.hom) := by
  have hg : g ≫ (absoluteCoefficientMarkedCoreIso C Z).hom = absoluteCoefficientHomEquiv C T Z g :=
    (absoluteCoefficientHomEquiv_natural C Z g (𝟙 _)).symm.trans
      (congrArg (absoluteCoefficientHomEquiv C T Z) (Category.comp_id g))
  rw [absoluteCoefficientCoreIso, Iso.trans_hom, Iso.trans_hom, ← Category.assoc, ← Category.assoc, hg]
  simp only [Category.assoc, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι,
    markedCoreFlatExpIso, CategoryTheory.Functor.mapIso_hom, markedCoreMap_ι]
  rw [← Category.assoc]
  let a := ((coefficientOverHomEquiv C _ Z).symm (coefficientPointProbeHomEquiv T _ g)).left
  let q : flat.obj C ⊗ sharp.obj T ⟶ Z.left := (β_ _ _).hom ≫ a
  let k := curryHom q
  have hq : absoluteCoefficientHomEquiv C T Z g = sharpHomEquivMarkedCore T _ k := by
    change (sharpCoreAdjunction.homEquiv T _) (ihomEquiv (sharp.obj T) (_ ≫ _ ≫ 𝟙 _)) = _
    rw [Category.comp_id]
    rfl
  rw [hq]
  have hι : (sharpHomEquivMarkedCore T _ k ≫ (markedCore _).ι) = k.hom :=
    Subcomplex.lift_ι _ (range_le_markedCore k)
  exact (congrArg (· ≫ (ihomFlatIso C Z.left).hom.hom) hι).trans (curryHom_hom_ι q)

private abbrev coefficientPointPullback {B : SSet.{v}} (b : (Δ[0] : SSet.{v}) ⟶ B)
    (Z : MarkedSSetOver B) := (Over.pullback (sharp.map b)).obj Z

private def coefficientVertexCoreIso (C : SSet.{v}) (Z : MarkedSSetOver B)
    (hZ : markedAnodyne.rlp Z.hom) (b : (Δ[0] : SSet.{v}) ⟶ B) :
    pullback (coefficientProjection C Z) b ≅
      (equivalenceCore ((ihom C).obj (coefficientPointPullback b Z).left.obj) : SSet.{v}) :=
  (Over.forget _).mapIso ((coefficientOverPullbackIso b C).app Z) ≪≫
    absoluteCoefficientCoreIso C (coefficientPointPullback b Z) (markedAnodyne.rlp.pullback_snd _ _ hZ)

set_option backward.isDefEq.respectTransparency false in
private theorem coefficientVertexCoreIso_family (C : SSet.{v}) (Z : MarkedSSetOver B)
    (hZ : markedAnodyne.rlp Z.hom) (b : (Δ[0] : SSet.{v}) ⟶ B)
    {T : SSet.{v}} (g : T ⟶ pullback (coefficientProjection C Z) b) :
    MonoidalClosed.uncurry (g ≫ (coefficientVertexCoreIso C Z hZ b).hom ≫
        (equivalenceCore ((ihom C).obj (coefficientPointPullback b Z).left.obj)).ι) ≫
      (pullback.fst Z.hom (sharp.map b)).hom =
      (β_ C T).hom ≫ ((coefficientOverHomEquiv C _ Z).symm
        (((Over.mapPullbackAdj b).homEquiv (coefficientPointProbe T) _).symm
          (coefficientPointProbeHomEquiv T ((Over.pullback b).obj
            ((coefficientOverFunctor B C).obj Z)) g))).left.hom := by
  let g' := coefficientPointProbeHomEquiv T ((Over.pullback b).obj
    ((coefficientOverFunctor B C).obj Z)) g
  have h := coefficientOverPullbackIso_family b C _ Z g'
  let j : T ⟶ ((coefficientOverFunctor (Δ[0] : SSet.{v}) C).obj (coefficientPointPullback b Z)).left :=
    g ≫ ((coefficientOverPullbackIso b C).hom.app Z).left
  have w := absoluteCoefficientCoreIso_family C (coefficientPointPullback b Z)
    (markedAnodyne.rlp.pullback_snd _ _ hZ) j
  have hj : g ≫ (coefficientVertexCoreIso C Z hZ b).hom =
      j ≫ (absoluteCoefficientCoreIso C (coefficientPointPullback b Z)
        (markedAnodyne.rlp.pullback_snd _ _ hZ)).hom := (Category.assoc _ _ _).symm
  have hu := congrArg (fun k ↦ MonoidalClosed.uncurry k ≫ (pullback.fst Z.hom (sharp.map b)).hom) w
  rw [MonoidalClosed.uncurry_curry, Category.assoc] at hu
  let ι := (equivalenceCore ((ihom C).obj (coefficientPointPullback b Z).left.obj)).ι
  have hk : g ≫ (coefficientVertexCoreIso C Z hZ b).hom ≫ ι =
      j ≫ (absoluteCoefficientCoreIso C (coefficientPointPullback b Z)
        (markedAnodyne.rlp.pullback_snd _ _ hZ)).hom ≫ ι :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ι) hj).trans (Category.assoc _ _ _))
  refine (congrArg (fun k ↦ MonoidalClosed.uncurry k ≫ (pullback.fst Z.hom (sharp.map b)).hom) hk).trans
    (hu.trans ?_)
  exact congrArg ((β_ C T).hom ≫ ·) (congrArg Hom.hom h)

end MarkedSSet

section QSingular

open HomotopicalAlgebra

attribute [local instance] joyalModelCategory

private theorem qRealization_categoricalEquivalences {X Y : SSet.{v}} (f : X ⟶ Y)
    (hf : categoricalEquivalences f) : categoricalEquivalences (rightMappingRealization.map f) := by
  have h := coherentRightMappingProjection.naturality f
  exact categoricalEquivalences.of_postcomp _ _ (coherentRightMappingProjection_categoricalEquivalence Y)
    (h.symm ▸ categoricalEquivalences.comp_mem _ _
      (coherentRightMappingProjection_categoricalEquivalence X) hf)

private theorem qRealization_joyalQuillen : IsQuillenAdjunction coherentRightMappingAdjunction.{v} := by
  have hc : cofibrations SSet.{v} = MorphismProperty.monomorphisms SSet.{v} :=
    joyalModelCategory_classes.1
  have hw : weakEquivalences SSet.{v} = categoricalEquivalences.{v} :=
    joyalModelCategory_classes.2.1
  let := preservesMonomorphisms_rightMappingRealization coherentRealizationObjectsIso
    coherentRealizationStdSimplexIso coherentRightMapping_preserves
  have hm : ∀ ⦃X Y : SSet.{v}⦄ (f : X ⟶ Y),
      cofibrations SSet.{v} f → cofibrations SSet.{v} (rightMappingRealization.map f) := by
    intro X Y f hf
    rw [hc] at hf ⊢
    let : Mono f := hf
    exact inferInstanceAs (Mono (rightMappingRealization.map f))
  refine ⟨hm, ?_⟩
  intro X Y f hf
  refine ⟨hm f hf.1, ?_⟩
  rw [hw]
  exact qRealization_categoricalEquivalences f (hw ▸ hf.2)

set_option backward.isDefEq.respectTransparency false in
/-- The mate of the Q projection is a categorical equivalence at a
quasicategory. This uses the Joyal model structure on the same
realization, whose derived functor is identified with the identity. -/
private theorem coherentSingularUnit_categoricalEquivalence (X : SSet.{v}) [X.Quasicategory] :
    categoricalEquivalences (coherentSingularUnit.app X) := by
  let h := qRealization_joyalQuillen.{v}
  let W := weakEquivalences SSet.{v}
  let L := W.Q
  let (Y : SSet.{v}) : IsCofibrant Y := by
    rw [isCofibrant_iff, cofibration_iff, joyalModelCategory_classes.1]
    infer_instance
  let : IsFibrant X := by
    rw [isFibrant_iff, fibration_iff, joyalModelCategory_classes.2.2]
    exact (quasicategory_iff_categoricalFibrations_terminal_from X).1 inferInstance
  let : IsIso h.leftComparison := NatIso.isIso_of_isIso_app _
  let : Localization.Lifting L W (rightMappingRealization ⋙ L) h.leftDerived :=
    ⟨asIso h.leftComparison⟩
  let : Localization.Lifting L W L (𝟭 _) := ⟨CategoryTheory.Functor.rightUnitor L⟩
  have hp (Y : SSet.{v}) : W (coherentRightMappingProjection.app Y) := by
    change weakEquivalences SSet.{v} _
    rw [joyalModelCategory_classes.2.1]
    exact coherentRightMappingProjection_categoricalEquivalence Y
  let t : rightMappingRealization ⋙ L ≅ L :=
    NatIso.ofComponents (fun Y ↦
      haveI : IsIso (L.map (coherentRightMappingProjection.app Y)) :=
        Localization.inverts L W _ (hp Y)
      asIso (L.map (coherentRightMappingProjection.app Y))) (fun g ↦ by
        change L.map (rightMappingRealization.map g) ≫ L.map _ = L.map _ ≫ L.map g
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
          coherentRightMappingProjection.naturality, CategoryTheory.Functor.id_map])
  let e := Localization.liftNatIso L W _ _ h.leftDerived (𝟭 _) t
  let : h.leftDerived.IsEquivalence := CategoryTheory.Functor.isEquivalence_of_iso e.symm
  have hW := (h.left_isEquivalence_iff_criterion).1 inferInstance X X (coherentSingularUnit.app X)
  rw [← joyalModelCategory_classes.2.1]
  apply (weakEquivalence_iff _).1 (hW.2 ?_)
  apply (weakEquivalence_iff _).2
  change W ((coherentRightMappingAdjunction.homEquiv X X).symm
    ((coherentRightMappingAdjunction.homEquiv X X) (coherentRightMappingProjection.app X)))
  rw [Equiv.symm_apply_apply]
  exact hp X

end QSingular

set_option backward.isDefEq.respectTransparency false in
private theorem coherentFiberComparison_map {T : SSet.{v}} {D : SmallSimplicialCategory.{v}}
    (φ : coherentRealization.obj T ⟶ D) {F G : SimplicialPresheafDiagram D}
    (a : F ⟶ G) (s : T _⦋0⦌) :
    coherentUnstraighteningFunctorFiberComparison φ F s ≫
        coherentFirstFiberMap s ((coherentUnstraighteningFunctor φ).map a) =
      SimplicialPresheafDiagram.component a (coherentUnstraighteningLabel φ s) ≫
        coherentUnstraighteningFunctorFiberComparison φ G s := by
  let P := (coherentUnstraighteningFunctor φ).obj F
  let Q := (coherentUnstraighteningFunctor φ).obj G
  let m : Over.mk P.hom ⟶ P := Over.homMk (𝟙 _) (Category.id_comp _)
  let f := (coherentUnstraighteningFunctor φ).map a
  let eF := coherentUnstraighteningFunctorFiberIso φ F s
  let eG := coherentUnstraighteningFunctorFiberIso φ G s
  let τ := SimplicialPresheafDiagram.component a (coherentUnstraighteningLabel φ s)
  let adj := coherentStraighteningAdjunction φ
  have hm : coherentFirstFiberMap s m = 𝟙 _ := by
    apply pullback.hom_ext
    · change pullback.lift (pullback.fst P.hom _ ≫ 𝟙 _) _ _ ≫ _ = _
      rw [pullback.lift_fst, Category.comp_id, Category.id_comp]
    · change pullback.lift (pullback.fst P.hom _ ≫ 𝟙 _) _ _ ≫ _ = _
      rw [pullback.lift_snd, Category.id_comp]
      rfl
  have ha : (adj.homEquiv (Over.mk P.hom) G).symm (m ≫ f) =
      (adj.homEquiv (Over.mk P.hom) F).symm m ≫ a :=
    adj.homEquiv_naturality_right_symm m a
  have hF := coherentFirstFiberComparison_mate P.hom φ s F m
  have hG := coherentFirstFiberComparison_mate P.hom φ s G (m ≫ f)
  change (coherentRightMappingAdjunction.homEquiv _ _).symm (coherentFirstFiberMap s m ≫ eF.hom) = _ at hF
  rw [hm, Category.id_comp] at hF
  change (coherentRightMappingAdjunction.homEquiv _ _).symm
    (coherentFirstFiberMap s (m ≫ f) ≫ eG.hom) =
    coherentFirstFiberComparison P.hom φ s ≫ SimplicialPresheafDiagram.component
      ((adj.homEquiv (Over.mk P.hom) G).symm (m ≫ f)) _ at hG
  rw [ha, SimplicialPresheafDiagram.component_comp, ← Category.assoc] at hG
  have hmf : coherentFirstFiberMap s (m ≫ f) = coherentFirstFiberMap s f := by
    change (((Over.pullback _).map (m ≫ f)).left) = _
    rw [CategoryTheory.Functor.map_comp, Over.comp_left]
    exact (congrArg (· ≫ coherentFirstFiberMap s f) hm).trans (Category.id_comp _)
  rw [hmf, ← hF, ← coherentRightMappingAdjunction.homEquiv_naturality_right_symm] at hG
  have hn := (coherentRightMappingAdjunction.homEquiv _ _).symm.injective hG
  apply (cancel_mono eG.hom).1
  calc
    _ = coherentUnstraighteningFunctorFiberComparison φ F s ≫
        (coherentFirstFiberMap s f ≫ eG.hom) := Category.assoc _ _ _
    _ = (coherentUnstraighteningFunctorFiberComparison φ F s ≫ eF.hom) ≫
        (rightMappingSingular coherentRealizationObjectsIso).map τ :=
      (congrArg (coherentUnstraighteningFunctorFiberComparison φ F s ≫ ·) hn).trans
        (Category.assoc _ _ _).symm
    _ = τ ≫ coherentSingularUnit.app (G.presheaf.value (coherentUnstraighteningLabel φ s)) :=
      (congrArg (· ≫ (rightMappingSingular coherentRealizationObjectsIso).map τ)
        (coherentUnstraighteningFunctorFiberComparison_comp_iso φ F s)).trans
        (coherentSingularUnit.naturality τ).symm
    _ = _ := (congrArg (τ ≫ ·)
      (coherentUnstraighteningFunctorFiberComparison_comp_iso φ G s).symm).trans
      (Category.assoc _ _ _).symm

private theorem coherentNerveVertex_image {D E : SmallSimplicialCategory.{v}} (j : D ⟶ E) (x : D) :
    (simplicialNerveFunctor.map j).app (op ⦋0⦌) ((coherentNerveVertexEquiv D).symm x) =
      (coherentNerveVertexEquiv E).symm (j.obj x) := by
  apply (coherentNerveVertexEquiv E).injective
  rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_naturality, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem nerveRightMapping_transport {D : SmallSimplicialCategory.{v}}
    {x y x' y' : (simplicialNerveFunctor.obj D) _⦋0⦌} (hx : x = x') (hy : y = y') :
    eqToHom (congrArg₂ HigherToposTheory.rightMappingSpace hx hy) ≫
        (coherentNerveRightMappingIso x' y').hom =
      (coherentNerveRightMappingIso x y).hom ≫
        (rightMappingSingular coherentRealizationObjectsIso).map
          (eqToHom (by rw [hx, hy] :
            (coherentNerveVertexEquiv D x ⟶[SSet.{v}] coherentNerveVertexEquiv D y) =
            (coherentNerveVertexEquiv D x' ⟶[SSet.{v}] coherentNerveVertexEquiv D y'))) := by
  subst x' y'
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem coherentNerveRightMappingIsoOfObjects_map
    {D E : SmallSimplicialCategory.{v}} (j : D ⟶ E) (x y : D) :
    rightMappingSpaceMapOfEq (simplicialNerveFunctor.map j)
        (coherentNerveVertex_image j x) (coherentNerveVertex_image j y) ≫
        (coherentNerveRightMappingIsoOfObjects (j.obj x) (j.obj y)).hom =
      (coherentNerveRightMappingIsoOfObjects x y).hom ≫
        (rightMappingSingular coherentRealizationObjectsIso).map (j.map x y) := by
  let x₀ := (coherentNerveVertexEquiv D).symm x
  let y₀ := (coherentNerveVertexEquiv D).symm y
  let hx := coherentNerveVertex_image j x
  let hy := coherentNerveVertex_image j y
  simp only [rightMappingSpaceMapOfEq, coherentNerveRightMappingIsoOfObjects, Iso.trans_hom,
    CategoryTheory.Functor.mapIso_hom, Category.assoc]
  rw [← Category.assoc (eqToHom _) (coherentNerveRightMappingIso _ _).hom,
    nerveRightMapping_transport hx hy]
  simp only [Category.assoc]
  rw [reassoc_of% (coherentNerveRightMappingIso_naturality x₀ y₀ j)]
  simp only [← CategoryTheory.Functor.map_comp]
  apply congrArg ((coherentNerveRightMappingIso x₀ y₀).hom ≫ ·)
  apply congrArg (rightMappingSingular coherentRealizationObjectsIso).map
  have ex : (coherentNerveVertexEquiv D) x₀ = x := Equiv.apply_symm_apply _ _
  have ey : (coherentNerveVertexEquiv D) y₀ = y := Equiv.apply_symm_apply _ _
  simp only [RightMappingComparison.homMap, eqToIso.hom, Category.assoc, eqToHom_trans]
  have hw (x' y' : D) (hx' : x' = x) (hy' : y' = y) :
      j.map x' y' ≫ eqToHom (by rw [hx', hy'] :
        (j.obj x' ⟶[SSet.{v}] j.obj y') = (j.obj x ⟶[SSet.{v}] j.obj y)) =
      eqToHom (by rw [hx', hy'] : (x' ⟶[SSet.{v}] y') = (x ⟶[SSet.{v}] y)) ≫ j.map x y := by
    subst x' y'
    simp
  exact hw _ _ ex ey

open LeanFormalizations.Quasicategories.RightMappingComparison (vertex vertex_map) in
private theorem exteriorProductLabel_vertex_fst {T U : SSet.{v}}
    {D E : SmallSimplicialCategory.{v}} (φ : coherentRealization.obj T ⟶ D)
    (ψ : coherentRealization.obj U ⟶ E) (s : (T ⊗ U) _⦋0⦌) :
    (coherentUnstraighteningLabel (exteriorProductLabel φ ψ) s).1 =
      coherentUnstraighteningLabel φ ((fst T U).app _ s) :=
  congrArg φ.obj (vertex_map coherentRealization coherentRealizationObjectsIso (fst T U) s)

open LeanFormalizations.Quasicategories.RightMappingComparison (vertex vertex_map) in
private theorem exteriorProductLabel_vertex_snd {T U : SSet.{v}}
    {D E : SmallSimplicialCategory.{v}} (φ : coherentRealization.obj T ⟶ D)
    (ψ : coherentRealization.obj U ⟶ E) (s : (T ⊗ U) _⦋0⦌) :
    (coherentUnstraighteningLabel (exteriorProductLabel φ ψ) s).2 =
      coherentUnstraighteningLabel ψ ((snd T U).app _ s) :=
  congrArg ψ.obj (vertex_map coherentRealization coherentRealizationObjectsIso (snd T U) s)

set_option backward.isDefEq.respectTransparency false in
private theorem coherentUnstraighteningFiberProbe
    {T U : SSet.{v}} {D : SmallSimplicialCategory.{v}}
    (φ : coherentRealization.obj T ⟶ D) (a : D) (s : T _⦋0⦌)
    (f : U ⟶ coherentUnstraighteningFiber φ a s) :
    (HigherToposTheory.rightMappingSpaceHomEquiv U _ _
      (f ≫ (coherentUnstraighteningFiberRightMappingIso φ a s).hom)).val =
    (simplicialOvercategoryHomEquiv (coherentUnstraighteningNervePoint a) U
      (f ≫ pullback.fst (coherentUnstraightening φ a).hom (SSet.const s) ≫
        pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))
          ((coherentRealizationAdjunction.homEquiv T D) φ))).val := by
  rw [rightMappingSpaceHomEquiv_val, simplicialOvercategoryFiberHomEquiv_val,
    Category.assoc, coherentUnstraighteningFiber_restriction]

set_option backward.isDefEq.respectTransparency false in
private theorem coherentFiberComparison_of_joinProbe
    {T U : SSet.{v}} {D E : SmallSimplicialCategory.{v}}
    (φ : coherentRealization.obj T ⟶ D) (ψ : coherentRealization.obj U ⟶ E)
    (s : T _⦋0⦌) (t : U _⦋0⦌) (j : D ⟶ E) {a : D} {b : E}
    (hx : j.obj (coherentUnstraighteningLabel φ s) = coherentUnstraighteningLabel ψ t)
    (hy : j.obj a = b) (m : coherentUnstraighteningFiber φ a s ⟶ coherentUnstraighteningFiber ψ b t)
    (hm : (HigherToposTheory.rightMappingSpaceHomEquiv _ _ _
        (m ≫ (coherentUnstraighteningFiberRightMappingIso ψ b t).hom)).val =
      (HigherToposTheory.rightMappingSpaceHomEquiv _ _ _
        (coherentUnstraighteningFiberRightMappingIso φ a s).hom).val ≫ simplicialNerveFunctor.map j) :
    coherentUnstraighteningFiberComparison φ a s ≫ m =
      RightMappingComparison.homMap j hx hy ≫ coherentUnstraighteningFiberComparison ψ b t := by
  let x := coherentUnstraighteningLabel φ s
  let y := coherentUnstraighteningLabel ψ t
  let N := simplicialNerveFunctor.map j
  let eD := coherentUnstraighteningFiberRightMappingIso φ a s
  let eE := coherentUnstraighteningFiberRightMappingIso ψ b t
  let h₁ := (coherentNerveVertex_image j x).trans
    (congrArg (coherentNerveVertexEquiv E).symm hx)
  let h₂ := (coherentNerveVertex_image j a).trans
    (congrArg (coherentNerveVertexEquiv E).symm hy)
  have hn : m ≫ eE.hom = eD.hom ≫ rightMappingSpaceMapOfEq N h₁ h₂ := by
    apply (HigherToposTheory.rightMappingSpaceHomEquiv _ _ _).injective
    apply Subtype.ext
    rw [rightMappingSpaceMapOfEq_homEquiv]
    exact hm
  have hw {y' b' : E} (e₁ : j.obj x = y') (e₂ : j.obj a = b') :
      rightMappingSpaceMapOfEq N
          ((coherentNerveVertex_image j x).trans (congrArg (coherentNerveVertexEquiv E).symm e₁))
          ((coherentNerveVertex_image j a).trans (congrArg (coherentNerveVertexEquiv E).symm e₂)) ≫
        (coherentNerveRightMappingIsoOfObjects y' b').hom =
      (coherentNerveRightMappingIsoOfObjects x a).hom ≫
        (rightMappingSingular coherentRealizationObjectsIso).map
          (RightMappingComparison.homMap j e₁ e₂) := by
    subst y' b'
    simpa only [RightMappingComparison.homMap, eqToHom_refl, Category.comp_id] using
      coherentNerveRightMappingIsoOfObjects_map j x a
  have he : m ≫ (coherentUnstraighteningFiberIso ψ b t).hom =
      (coherentUnstraighteningFiberIso φ a s).hom ≫
        (rightMappingSingular coherentRealizationObjectsIso).map (RightMappingComparison.homMap j hx hy) := by
    rw [coherentUnstraighteningFiberIso_hom, coherentUnstraighteningFiberIso_hom, Category.assoc,
      ← Category.assoc m, hn, Category.assoc, hw hx hy]
  apply (cancel_mono (coherentUnstraighteningFiberIso ψ b t).hom).1
  rw [Category.assoc, he, ← Category.assoc, coherentUnstraighteningFiberComparison_comp_iso,
    Category.assoc, coherentUnstraighteningFiberComparison_comp_iso]
  exact (coherentSingularUnit.naturality (RightMappingComparison.homMap j hx hy)).symm

section ExteriorProduct

open SimplicialPresheaf SimplicialPresheaf.Correspondence

variable {T U : SSet.{v}} {D E : SmallSimplicialCategory.{v}}
  (F : SimplicialPresheaf D) (G : SimplicialPresheaf E)
  (φ : coherentRealization.obj T ⟶ D) (ψ : coherentRealization.obj U ⟶ E)

private abbrev exteriorLabel :=
  exteriorProductLabel φ ψ ≫ inclusion (exteriorProduct F G)

private abbrev exteriorUnstraightening :=
  (exteriorProduct F G).unstraightening (exteriorProductLabel φ ψ)

private abbrev coordinateFunctorFst :=
  exteriorProductComparison F G ≫ SimplicialCategoryProduct.π₁ (asSCat F) (asSCat G)

private abbrev coordinateFunctorSnd :=
  exteriorProductComparison F G ≫ SimplicialCategoryProduct.π₂ (asSCat F) (asSCat G)

private abbrev coherentJoinProbe {T X : SSet.{v}} {D : SmallSimplicialCategory.{v}}
    (φ : coherentRealization.obj T ⟶ D) (a : D) (p : X ⟶ (coherentUnstraightening φ a).left) :=
  (simplicialOvercategoryHomEquiv (coherentUnstraighteningNervePoint a) X
    (p ≫ unstraighteningSliceLeg φ a)).val

set_option backward.isDefEq.respectTransparency false in
private theorem coherentExteriorProduct_probe_fst
    {P : Over (T ⊗ U)} (p : P ⟶ exteriorUnstraightening F G φ ψ) :
    coherentJoinProbe (φ ≫ inclusion F) (apex F)
        (p.left ≫ (coherentUnstraighteningExteriorProductIso F G φ ψ).hom.left ≫ fst _ _) =
      coherentJoinProbe (exteriorLabel F G φ ψ) (apex (exteriorProduct F G)) p.left ≫
        simplicialNerveFunctor.map (coordinateFunctorFst F G) := by
  let label := exteriorProductLabel φ ψ
  let J := exteriorProduct F G
  let g := coherentUnstraighteningHomEquiv P.hom label (inclusion J) (apex J) (probeMkEquiv P _ p)
  let g₁ := (markedExteriorProductEquiv F G P.hom label g).1
  let c := coordinateProbeEquiv P label (SimplicialCategoryProduct.π₁ D E ≫ inclusion F)
    (apex F) (fst T U) (φ ≫ inclusion F) (exteriorProductLabel_comp₁ F φ ψ) g₁
  let e := overExteriorProductHomEquiv (F.unstraightening φ) (G.unstraightening ψ) P
  have h : c.left = p.left ≫ (coherentUnstraighteningExteriorProductIso F G φ ψ).hom.left ≫ fst _ _ := by
    have he := e.apply_symm_apply (exteriorProductProbeEquiv F G φ ψ P p)
    change e (exteriorProductOverProbeEquiv F G φ ψ P p) = _ at he
    rw [exteriorProductOverProbeEquiv_eq] at he
    exact (congrArg (fun m ↦ m.1.left) he).symm.trans (Category.assoc _ _ _)
  apply (coherentRealizationAdjunction.homEquiv _ _).symm.injective
  rw [← h]
  have h₁ := coordinateProbeEquiv_coneLeg P label (SimplicialCategoryProduct.π₁ D E ≫ inclusion F)
    (apex F) (fst T U) (φ ≫ inclusion F) (exteriorProductLabel_comp₁ F φ ψ) g₁
  have h₂ := coherentUnstraighteningHomEquiv_coneLeg P.hom label (inclusion J) (apex J)
    (probeMkEquiv P _ p)
  exact h₁.symm.trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ coordinateFunctorFst F G) h₂).trans
      (coherentRealizationAdjunction.homEquiv_naturality_right_symm _ _).symm))

set_option backward.isDefEq.respectTransparency false in
private theorem coherentExteriorProduct_probe_snd
    {P : Over (T ⊗ U)} (p : P ⟶ exteriorUnstraightening F G φ ψ) :
    coherentJoinProbe (ψ ≫ inclusion G) (apex G)
        (p.left ≫ (coherentUnstraighteningExteriorProductIso F G φ ψ).hom.left ≫ snd _ _) =
      coherentJoinProbe (exteriorLabel F G φ ψ) (apex (exteriorProduct F G)) p.left ≫
        simplicialNerveFunctor.map (coordinateFunctorSnd F G) := by
  let label := exteriorProductLabel φ ψ
  let J := exteriorProduct F G
  let g := coherentUnstraighteningHomEquiv P.hom label (inclusion J) (apex J) (probeMkEquiv P _ p)
  let g₂ := (markedExteriorProductEquiv F G P.hom label g).2
  let c := coordinateProbeEquiv P label (SimplicialCategoryProduct.π₂ D E ≫ inclusion G)
    (apex G) (snd T U) (ψ ≫ inclusion G) (exteriorProductLabel_comp₂ G φ ψ) g₂
  let e := overExteriorProductHomEquiv (F.unstraightening φ) (G.unstraightening ψ) P
  have h : c.left = p.left ≫ (coherentUnstraighteningExteriorProductIso F G φ ψ).hom.left ≫ snd _ _ := by
    have he := e.apply_symm_apply (exteriorProductProbeEquiv F G φ ψ P p)
    change e (exteriorProductOverProbeEquiv F G φ ψ P p) = _ at he
    rw [exteriorProductOverProbeEquiv_eq] at he
    exact (congrArg (fun m ↦ m.2.left) he).symm.trans (Category.assoc _ _ _)
  apply (coherentRealizationAdjunction.homEquiv _ _).symm.injective
  rw [← h]
  have h₁ := coordinateProbeEquiv_coneLeg P label (SimplicialCategoryProduct.π₂ D E ≫ inclusion G)
    (apex G) (snd T U) (ψ ≫ inclusion G) (exteriorProductLabel_comp₂ G φ ψ) g₂
  have h₂ := coherentUnstraighteningHomEquiv_coneLeg P.hom label (inclusion J) (apex J)
    (probeMkEquiv P _ p)
  exact h₁.symm.trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ coordinateFunctorSnd F G) h₂).trans
      (coherentRealizationAdjunction.homEquiv_naturality_right_symm _ _).symm))

set_option backward.isDefEq.respectTransparency false in
private theorem coherentExteriorProduct_fiber_fst (s : (T ⊗ U) _⦋0⦌) :
    coherentUnstraighteningFunctorFiberComparison (exteriorProductLabel φ ψ)
        ⟨exteriorProduct F G⟩ s ≫
      pullback.fst (exteriorUnstraightening F G φ ψ).hom (SSet.const s) ≫
        (coherentUnstraighteningExteriorProductIso F G φ ψ).hom.left ≫ fst _ _ =
      (fst (F.value (coherentUnstraighteningLabel (exteriorProductLabel φ ψ) s).1)
          (G.value (coherentUnstraighteningLabel (exteriorProductLabel φ ψ) s).2) ≫
        eqToHom (congrArg F.value (exteriorProductLabel_vertex_fst φ ψ s))) ≫
          coherentUnstraighteningFunctorFiberComparison φ ⟨F⟩ ((fst T U).app _ s) ≫
          pullback.fst (F.unstraightening φ).hom (SSet.const ((fst T U).app _ s)) := by
  let P := exteriorUnstraightening F G φ ψ
  let Q := F.unstraightening φ
  let e := coherentUnstraighteningExteriorProductIso F G φ ψ
  let k := e.hom.left ≫ fst Q.left (G.unstraightening ψ).left
  have hk : k ≫ Q.hom = P.hom ≫ fst T U := by
    have he : e.hom.left ≫ (Q.hom ⊗ₘ (G.unstraightening ψ).hom) = P.hom := Over.w e.hom
    change (e.hom.left ≫ fst _ _) ≫ Q.hom = _
    rw [Category.assoc, ← CartesianMonoidalCategory.tensorHom_fst Q.hom (G.unstraightening ψ).hom,
      ← Category.assoc, he]
  let m := relativeFirstFiberBaseChange P.hom Q.hom k (fst T U) hk s
  let v := (fst T U).app (op ⦋0⦌) s
  let b := apex (exteriorProduct F G)
  have hm : m ≫ pullback.fst Q.hom (SSet.const v) = pullback.fst P.hom (SSet.const s) ≫ k :=
    relativeFirstFiberBaseChange_fst P.hom Q.hom k (fst T U) hk s
  have hm' : m ≫ pullback.fst (coherentUnstraightening (φ ≫ inclusion F) (apex F)).hom
      (SSet.const v) = pullback.fst P.hom (SSet.const s) ≫ k := hm
  have h := coherentFiberComparison_of_joinProbe (exteriorLabel F G φ ψ)
    (φ ≫ inclusion F) s v (coordinateFunctorFst F G) (a := b) (b := apex F)
    (congrArg (old F) (exteriorProductLabel_vertex_fst φ ψ s)) rfl m (by
      rw [coherentUnstraighteningFiberProbe, ← Category.id_comp
        (coherentUnstraighteningFiberRightMappingIso (exteriorLabel F G φ ψ) b s).hom,
        coherentUnstraighteningFiberProbe, Category.id_comp, ← Category.assoc m,
        hm', Category.assoc]
      let t : (Δ[0] : SSet.{v}) ⟶ T ⊗ U := SSet.const s
      let p : Over.mk (pullback.snd P.hom t ≫ t) ⟶ P :=
        Over.homMk (pullback.fst P.hom t) pullback.condition
      exact coherentExteriorProduct_probe_fst F G φ ψ p)
  have hh := congrArg (· ≫ pullback.fst Q.hom (SSet.const v)) h
  simp only [Category.assoc, hm, k] at hh
  have hc : RightMappingComparison.homMap (coordinateFunctorFst F G)
      (a := coherentUnstraighteningLabel (exteriorLabel F G φ ψ) s) (b := b)
      (c := coherentUnstraighteningLabel (φ ≫ inclusion F) v) (d := apex F)
      (congrArg (old F) (exteriorProductLabel_vertex_fst φ ψ s)) (rfl : _ = apex F) =
    fst (F.value (coherentUnstraighteningLabel (exteriorProductLabel φ ψ) s).1)
        (G.value (coherentUnstraighteningLabel (exteriorProductLabel φ ψ) s).2) ≫
      eqToHom (congrArg F.value (exteriorProductLabel_vertex_fst φ ψ s)) := by
    unfold RightMappingComparison.homMap
    change (𝟙 _ ≫ fst _ _) ≫ _ = _
    rw [Category.id_comp]
    rfl
  rw [hc] at hh
  rw [Category.assoc] at hh
  exact hh

set_option backward.isDefEq.respectTransparency false in
private theorem coherentExteriorProduct_fiber_snd (s : (T ⊗ U) _⦋0⦌) :
    coherentUnstraighteningFunctorFiberComparison (exteriorProductLabel φ ψ)
        ⟨exteriorProduct F G⟩ s ≫
      pullback.fst (exteriorUnstraightening F G φ ψ).hom (SSet.const s) ≫
        (coherentUnstraighteningExteriorProductIso F G φ ψ).hom.left ≫ snd _ _ =
      (snd (F.value (coherentUnstraighteningLabel (exteriorProductLabel φ ψ) s).1)
          (G.value (coherentUnstraighteningLabel (exteriorProductLabel φ ψ) s).2) ≫
        eqToHom (congrArg G.value (exteriorProductLabel_vertex_snd φ ψ s))) ≫
          coherentUnstraighteningFunctorFiberComparison ψ ⟨G⟩ ((snd T U).app _ s) ≫
          pullback.fst (G.unstraightening ψ).hom (SSet.const ((snd T U).app _ s)) := by
  let P := exteriorUnstraightening F G φ ψ
  let Q := G.unstraightening ψ
  let e := coherentUnstraighteningExteriorProductIso F G φ ψ
  let k := e.hom.left ≫ snd (F.unstraightening φ).left Q.left
  have hk : k ≫ Q.hom = P.hom ≫ snd T U := by
    have he : e.hom.left ≫ ((F.unstraightening φ).hom ⊗ₘ Q.hom) = P.hom := Over.w e.hom
    change (e.hom.left ≫ snd _ _) ≫ Q.hom = _
    rw [Category.assoc, ← CartesianMonoidalCategory.tensorHom_snd (F.unstraightening φ).hom Q.hom,
      ← Category.assoc, he]
  let m := relativeFirstFiberBaseChange P.hom Q.hom k (snd T U) hk s
  let v := (snd T U).app (op ⦋0⦌) s
  let b := apex (exteriorProduct F G)
  have hm : m ≫ pullback.fst Q.hom (SSet.const v) = pullback.fst P.hom (SSet.const s) ≫ k :=
    relativeFirstFiberBaseChange_fst P.hom Q.hom k (snd T U) hk s
  have hm' : m ≫ pullback.fst (coherentUnstraightening (ψ ≫ inclusion G) (apex G)).hom
      (SSet.const v) = pullback.fst P.hom (SSet.const s) ≫ k := hm
  have h := coherentFiberComparison_of_joinProbe (exteriorLabel F G φ ψ)
    (ψ ≫ inclusion G) s v (coordinateFunctorSnd F G) (a := b) (b := apex G)
    (congrArg (old G) (exteriorProductLabel_vertex_snd φ ψ s)) rfl m (by
      rw [coherentUnstraighteningFiberProbe, ← Category.id_comp
        (coherentUnstraighteningFiberRightMappingIso (exteriorLabel F G φ ψ) b s).hom,
        coherentUnstraighteningFiberProbe, Category.id_comp, ← Category.assoc m,
        hm', Category.assoc]
      let t : (Δ[0] : SSet.{v}) ⟶ T ⊗ U := SSet.const s
      let p : Over.mk (pullback.snd P.hom t ≫ t) ⟶ P :=
        Over.homMk (pullback.fst P.hom t) pullback.condition
      exact coherentExteriorProduct_probe_snd F G φ ψ p)
  have hh := congrArg (· ≫ pullback.fst Q.hom (SSet.const v)) h
  simp only [Category.assoc, hm, k] at hh
  have hc : RightMappingComparison.homMap (coordinateFunctorSnd F G)
      (a := coherentUnstraighteningLabel (exteriorLabel F G φ ψ) s) (b := b)
      (c := coherentUnstraighteningLabel (ψ ≫ inclusion G) v) (d := apex G)
      (congrArg (old G) (exteriorProductLabel_vertex_snd φ ψ s)) (rfl : _ = apex G) =
    snd (F.value (coherentUnstraighteningLabel (exteriorProductLabel φ ψ) s).1)
        (G.value (coherentUnstraighteningLabel (exteriorProductLabel φ ψ) s).2) ≫
      eqToHom (congrArg G.value (exteriorProductLabel_vertex_snd φ ψ s)) := by
    unfold RightMappingComparison.homMap
    change (𝟙 _ ≫ snd _ _) ≫ _ = _
    rw [Category.id_comp]
    rfl
  rw [hc] at hh
  rw [Category.assoc] at hh
  exact hh

end ExteriorProduct

section ParameterFiber

open SimplicialPresheaf

variable {T : SSet.{v}} {D : SmallSimplicialCategory.{v}}
  (F : SimplicialPresheaf D) (φ : coherentRealization.obj T ⟶ D)
  (s : T _⦋0⦌) (K : SSet.{v})

private abbrev pointProductVertex : (T ⊗ (Δ[0] : SSet.{v})) _⦋0⦌ :=
  ⟨s, stdSimplex.obj₀Equiv.symm (0 : Fin 1)⟩

private abbrev parameterLabel :=
  exteriorProductLabel φ (𝟙 pointParameterCategory.{v})

private abbrev parameterLabel_eq :
    (coherentUnstraighteningLabel (parameterLabel φ) (pointProductVertex s)).1 =
      coherentUnstraighteningLabel φ s :=
  exteriorProductLabel_vertex_fst φ (𝟙 pointParameterCategory) (pointProductVertex s)

private abbrev fiberComparisonTotal :
    F.value (coherentUnstraighteningLabel φ s) ⟶ (F.unstraightening φ).left :=
  coherentUnstraighteningFunctorFiberComparison φ ⟨F⟩ s ≫
    pullback.fst (F.unstraightening φ).hom (SSet.const s)

private abbrev exteriorParameterFiberComparisonTotal :
    F.value (coherentUnstraighteningLabel φ s) ⊗ K ⟶
      (coherentUnstraighteningParameterOver F φ K).left :=
  (eqToHom (congrArg F.value (parameterLabel_eq φ s).symm) ▷ K) ≫
    fiberComparisonTotal (exteriorProduct F (pointParameterPresheaf K))
      (parameterLabel φ) (pointProductVertex s)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exteriorParameterFiberComparisonTotal_eq :
    exteriorParameterFiberComparisonTotal F φ s K ≫ (coherentUnstraighteningParameterIso F φ K).hom =
      fiberComparisonTotal F φ s ⊗ₘ coherentSingularUnit.app K := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, parameterIso_fst, tensorHom_fst]
    let l := eqToHom (congrArg F.value (parameterLabel_eq φ s).symm)
    let r := eqToHom (congrArg F.value (parameterLabel_eq φ s))
    have h := coherentExteriorProduct_fiber_fst F (pointParameterPresheaf K) φ
      (𝟙 pointParameterCategory) (pointProductVertex s)
    change fiberComparisonTotal (exteriorProduct F (pointParameterPresheaf K)) (parameterLabel φ)
        (pointProductVertex s) ≫ _ ≫ fst _ _ =
      (fst _ K ≫ r) ≫ fiberComparisonTotal F φ s at h
    change ((l ▷ K) ≫ fiberComparisonTotal (exteriorProduct F (pointParameterPresheaf K))
        (parameterLabel φ) (pointProductVertex s)) ≫ _ ≫ fst _ _ = fst _ K ≫ fiberComparisonTotal F φ s
    rw [Category.assoc, h, Category.assoc, whiskerRight_fst_assoc, ← Category.assoc l r]
    have hlr : l ≫ r = 𝟙 _ := by simp [l, r]
    rw [hlr, Category.id_comp]
  · simp only [Category.assoc, parameterIso_snd, tensorHom_snd]
    have h := coherentExteriorProduct_fiber_snd F (pointParameterPresheaf K) φ
      (𝟙 pointParameterCategory) (pointProductVertex s)
    have he : eqToHom (congrArg (pointParameterPresheaf K).value
      (exteriorProductLabel_vertex_snd φ (𝟙 pointParameterCategory) (pointProductVertex s))) =
        𝟙 K := eqToHom_refl _ _
    rw [he] at h
    change fiberComparisonTotal (exteriorProduct F (pointParameterPresheaf K)) (parameterLabel φ)
        (pointProductVertex s) ≫ _ ≫ snd _ _ =
      (snd _ K ≫ 𝟙 K) ≫ fiberComparisonTotal (pointParameterPresheaf K) (𝟙 pointParameterCategory)
        (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) at h
    have hh := congrArg (fun f ↦ (eqToHom (congrArg F.value (parameterLabel_eq φ s).symm) ▷ K) ≫
      f ≫ (coherentUnstraighteningPointIso K).hom) h
    have hPoint : fiberComparisonTotal (pointParameterPresheaf K) (𝟙 pointParameterCategory)
        (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) ≫ (coherentUnstraighteningPointIso K).hom =
        coherentSingularUnit.app K :=
      coherentUnstraighteningPointComparison_comp_iso K
    have hh' : exteriorParameterFiberComparisonTotal F φ s K ≫
        ((coherentUnstraighteningExteriorProductIso F (pointParameterPresheaf K)
          φ (𝟙 pointParameterCategory)).hom.left ≫ snd _ _ ≫ (coherentUnstraighteningPointIso K).hom) =
      (eqToHom (congrArg F.value (parameterLabel_eq φ s).symm) ▷ K) ≫ snd _ _ ≫
        𝟙 K ≫ fiberComparisonTotal (pointParameterPresheaf K) (𝟙 pointParameterCategory)
          (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) ≫ (coherentUnstraighteningPointIso K).hom := by
      simpa only [exteriorParameterFiberComparisonTotal, Category.assoc] using hh
    change exteriorParameterFiberComparisonTotal F φ s K ≫ _ ≫ snd _ _ ≫
      (coherentUnstraighteningPointIso K).hom = snd _ K ≫ _
    rw [hh', Category.id_comp, whiskerRight_snd_assoc, hPoint]

set_option backward.isDefEq.respectTransparency false in
private theorem exteriorParameterFiberComparisonTotal_map
    {G : SimplicialPresheaf D} (a : ParameterizedTransformation F G K) :
    exteriorParameterFiberComparisonTotal F φ s K ≫
        (coherentUnstraighteningMap (parameterLabel φ) a.exterior).left =
      lift (a.app (coherentUnstraighteningLabel φ s)) (snd _ _) ≫
        exteriorParameterFiberComparisonTotal G φ s K := by
  let w := pointProductVertex s
  let b := parameterLabel φ
  let A := SimplicialPresheafDiagram.mk (exteriorProduct F (pointParameterPresheaf K))
  let B := SimplicialPresheafDiagram.mk (exteriorProduct G (pointParameterPresheaf K))
  let f := (coherentUnstraighteningFunctor b).map a.exterior
  have hw : coherentFirstFiberMap w f ≫ pullback.fst ((coherentUnstraighteningFunctor b).obj B).hom
      (SSet.const w) = pullback.fst ((coherentUnstraighteningFunctor b).obj A).hom (SSet.const w) ≫ f.left :=
    pullback.lift_fst _ _ _
  have h := congrArg (· ≫ pullback.fst ((coherentUnstraighteningFunctor b).obj B).hom (SSet.const w))
    (coherentFiberComparison_map b a.exterior w)
  rw [Category.assoc, hw, Category.assoc] at h
  change (_ ▷ K) ≫ coherentUnstraighteningFunctorFiberComparison b A w ≫
      pullback.fst _ _ ≫ f.left =
    lift (a.app (coherentUnstraighteningLabel φ s)) (snd _ _) ≫
      (_ ▷ K) ≫ fiberComparisonTotal B.presheaf b w
  rw [h, SimplicialPresheaf.ParameterizedTransformation.exterior_component, ← Category.assoc]
  have hc {x y : D} (e : x = y) :
      (eqToHom (congrArg F.value e) ▷ K) ≫ lift (a.app y) (snd _ _) =
        lift (a.app x) (snd _ _) ≫ (eqToHom (congrArg G.value e) ▷ K) := by
    subst y
    simp
  have hh := congrArg (· ≫ fiberComparisonTotal B.presheaf b w) (hc (parameterLabel_eq φ s).symm)
  exact (Category.assoc _ _ _).trans (hh.trans (Category.assoc _ _ _))

set_option backward.isDefEq.respectTransparency false in
private theorem coherentParameterizedMap_fiberComparison
    {G : SimplicialPresheaf D} (a : ParameterizedTransformation F G K) :
    (fiberComparisonTotal F φ s ▷ K) ≫ coherentUnstraighteningParameterizedMap F φ a =
      a.app (coherentUnstraighteningLabel φ s) ≫ fiberComparisonTotal G φ s := by
  have h := exteriorParameterFiberComparisonTotal_eq F φ s K
  have h' : (fiberComparisonTotal F φ s ⊗ₘ coherentSingularUnit.app K) ≫
      (coherentUnstraighteningParameterIso F φ K).inv =
        exteriorParameterFiberComparisonTotal F φ s K :=
    (Iso.eq_comp_inv _).2 h |>.symm
  unfold coherentUnstraighteningParameterizedMap unstraighteningParameterTransport
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc, ← tensorHom_def,
    h', exteriorParameterFiberComparisonTotal_map]
  simp only [Category.assoc, reassoc_of% (exteriorParameterFiberComparisonTotal_eq G φ s K),
    tensorHom_fst, CartesianMonoidalCategory.lift_fst_assoc]

end ParameterFiber

private abbrev coefficientObject (C : SmallQuasicategory.{u}) :
    ambientOppositeQuasicategories.{u} :=
  op C

private abbrev ambientClassifierLabel (p : S ⟶ catInfinity.{u}.op) :
    coherentRealization.obj S ⟶ ambientOppositeQuasicategories.{u} :=
  (coherentRealizationAdjunction.homEquiv S _).symm (p ≫ catInfinity.oppositeIso.hom)

private theorem coefficientPoint_comp_oppositeIso (C : SmallQuasicategory.{u}) :
    (SSet.const (categoricalClassifierVertex C) : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫
        catInfinity.oppositeIso.hom =
      coherentUnstraighteningNervePoint (coefficientObject C) := by
  rw [SSet.const_comp]
  apply congrArg SSet.const
  apply (coherentNerveVertexEquiv _).injective
  rw [Equiv.apply_symm_apply]
  exact (catInfinity.oppositeIso_vertex (catInfinity.vertexEquiv.symm C)).trans
    (congrArg op (Equiv.apply_symm_apply catInfinity.vertexEquiv C))

set_option backward.isDefEq.respectTransparency false in
private def coefficientPointSliceIso (C : SmallQuasicategory.{u}) :
    simplicialOvercategory
        (SSet.const (categoricalClassifierVertex C) : (Δ[0] : SSet.{u + 1}) ⟶ _) ≅
      simplicialOvercategory (coherentUnstraighteningNervePoint (coefficientObject C)) :=
  simplicialOvercategoryIsoShared _ ≪≫
    ambientOvercategoryIso catInfinity.oppositeIso _ _ (coefficientPoint_comp_oppositeIso C) ≪≫
      (simplicialOvercategoryIsoShared _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem coefficientPointSliceIso_projection (C : SmallQuasicategory.{u}) :
    (coefficientPointSliceIso C).hom ≫
        simplicialOvercategoryProjection (coherentUnstraighteningNervePoint (coefficientObject C)) =
      simplicialOvercategoryProjection
          (SSet.const (categoricalClassifierVertex C) : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫
        catInfinity.oppositeIso.hom := by
  let a := coherentUnstraighteningNervePoint (coefficientObject C)
  have h := (simplicialOvercategoryIsoShared a).inv_comp_eq.2
    (simplicialOvercategoryIsoShared_projection a).symm
  simp only [coefficientPointSliceIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [h, ambientOvercategoryIso_hom _ _ _ (coefficientPoint_comp_oppositeIso C), Category.assoc,
    leftJoinExtensions_transport_projection, leftJoinExtensionsPostcomp_projection,
    ← Category.assoc, simplicialOvercategoryIsoShared_projection]
  exact coefficientPoint_comp_oppositeIso C

set_option backward.isDefEq.respectTransparency false in
/-- The literal coefficient slice over the supplied opposite classifier
is the unstraightening of the corresponding enriched representable. -/
private def classifierCoefficientRepresentableIso (p : S ⟶ catInfinity.{u}.op)
    (C : SmallQuasicategory.{u}) :
    classifierCoefficientOver p C ≅
      coherentRepresentableUnstraightening (ambientClassifierLabel p) (coefficientObject C) := by
  let e := catInfinity.oppositeIso.{u}
  let f := simplicialOvercategoryProjection
    (SSet.const (categoricalClassifierVertex C) : (Δ[0] : SSet.{u + 1}) ⟶ _)
  let g := (coherentRealizationAdjunction.homEquiv S _) (ambientClassifierLabel p)
  have hg : g = p ≫ e.hom := Equiv.apply_symm_apply _ _
  let h := (IsPullback.of_hasPullback f p).of_iso
    (Iso.refl _) (coefficientPointSliceIso C) (Iso.refl S) e
    (Category.id_comp _).symm (Category.id_comp _).symm
    (coefficientPointSliceIso_projection C).symm (hg.symm.trans (Category.id_comp _).symm)
  let j : Over.mk (pullback.snd f p) ≅ Over.mk (pullback.snd _ g) :=
    Over.isoMk h.isoPullback h.isoPullback_hom_snd
  exact j ≪≫
    (coherentRepresentableUnstraighteningIso (ambientClassifierLabel p) (coefficientObject C)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The marked pullback is the unstraightening of the ambient evaluation
restricted by the label adjoint to the supplied classifier. -/
private def cartesianClassifierPullbackIso (p : S ⟶ catInfinity.{u}.op) :
    cartesianClassifierPullback p ≅
      (coherentMarkedUnstraighteningFunctor (ambientClassifierLabel p)).obj
        ambientMarkedEvaluation.{u} := by
  let b := p ≫ catInfinity.oppositeIso.hom
  let ψ := coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u}
  have hb : coherentRealization.map b ≫ ψ = ambientClassifierLabel p :=
    (coherentRealizationAdjunction.homEquiv_counit _ _ b).symm
  let e := coherentMarkedStraighteningSourceChange b ψ ≪≫
    eqToIso (congrArg coherentMarkedStraighteningFunctor hb)
  exact (Adjunction.rightAdjointUniq
    (((Over.mapPullbackAdj (MarkedSSet.sharp.map b)).comp
      (coherentMarkedStraighteningAdjunction ψ)).ofNatIsoLeft e)
    (coherentMarkedStraighteningAdjunction (ambientClassifierLabel p))).app ambientMarkedEvaluation

private abbrev evaluationFibration (p : S ⟶ catInfinity.{u}.op) :=
  (coherentMarkedUnstraighteningFunctor (ambientClassifierLabel p)).obj ambientMarkedEvaluation.{u}

private abbrev evaluatedLabel (p : S ⟶ catInfinity.{u}.op) (s : S _⦋0⦌) :=
  coherentUnstraighteningLabel (ambientClassifierLabel p) s

private abbrev evaluationVertexFiber (p : S ⟶ catInfinity.{u}.op) (s : S _⦋0⦌) :=
  (Over.pullback (MarkedSSet.sharp.map (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ S))).obj
    (evaluationFibration p)

private theorem evaluationVertexFiber_rlp (p : S ⟶ catInfinity.{u}.op) (s : S _⦋0⦌)
    (h : MarkedSSet.markedAnodyne.rlp (evaluationFibration p).hom) :
    MarkedSSet.markedAnodyne.rlp (evaluationVertexFiber p s).hom :=
  MarkedSSet.markedAnodyne.rlp.pullback_snd _ _ h

private def evaluationVertexFiberIso (p : S ⟶ catInfinity.{u}.op) (s : S _⦋0⦌) :
    (evaluationVertexFiber p s).left.obj ≅
      coherentUnstraighteningFunctorFiber (ambientClassifierLabel p) ambientMarkedEvaluation.diagram s :=
  ((IsPullback.of_hasPullback (evaluationFibration p).hom
    (MarkedSSet.sharp.map (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ S))).map MarkedSSet.forget).isoPullback

private def valueToEvaluationVertexFiber (p : S ⟶ catInfinity.{u}.op) (s : S _⦋0⦌) :
    (ambientMarkedValue (evaluatedLabel p s)).obj ⟶ (evaluationVertexFiber p s).left.obj :=
  coherentUnstraighteningFunctorFiberComparison (ambientClassifierLabel p) ambientMarkedEvaluation.diagram s ≫
    (evaluationVertexFiberIso p s).inv

set_option backward.isDefEq.respectTransparency false in
private theorem valueToEvaluationVertexFiber_total (p : S ⟶ catInfinity.{u}.op) (s : S _⦋0⦌) :
    valueToEvaluationVertexFiber p s ≫
        (pullback.fst (evaluationFibration p).hom (MarkedSSet.sharp.map
          (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ S))).hom =
      fiberComparisonTotal ambientMarkedEvaluation.diagram.presheaf (ambientClassifierLabel p) s := by
  let h := (IsPullback.of_hasPullback (evaluationFibration p).hom
    (MarkedSSet.sharp.map (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ S))).map MarkedSSet.forget
  have he := h.isoPullback_hom_fst
  change coherentUnstraighteningFunctorFiberComparison (ambientClassifierLabel p) ambientMarkedEvaluation.diagram s ≫
    h.isoPullback.inv ≫ MarkedSSet.forget.map _ = _
  exact (congrArg (fun f ↦
    coherentUnstraighteningFunctorFiberComparison (ambientClassifierLabel p) ambientMarkedEvaluation.diagram s ≫
      h.isoPullback.inv ≫ f) he.symm).trans
    (congrArg (_ ≫ ·) (h.isoPullback.inv_hom_id_assoc _))

private theorem categoricalEquivalence_valueToEvaluationVertexFiber
    (p : S ⟶ catInfinity.{u}.op) (s : S _⦋0⦌) :
    categoricalEquivalences (valueToEvaluationVertexFiber p s) := by
  let x := evaluatedLabel p s
  let e := coherentUnstraighteningFunctorFiberIso (ambientClassifierLabel p) ambientMarkedEvaluation.diagram s
  let : (ambientMarkedValue x).obj.Quasicategory :=
    inferInstanceAs ((catInfinity.lift (show SmallQuasicategory.{u}ᵒᵖ from x).unop).Quasicategory)
  have h : categoricalEquivalences
      (coherentUnstraighteningFunctorFiberComparison (ambientClassifierLabel p) ambientMarkedEvaluation.diagram s) := by
    rw [← categoricalEquivalences.cancel_right_of_respectsIso _ e.hom]
    change categoricalEquivalences
      (coherentUnstraighteningFunctorFiberComparison (ambientClassifierLabel p) ambientMarkedEvaluation.diagram s ≫
        (coherentUnstraighteningFunctorFiberIso (ambientClassifierLabel p) ambientMarkedEvaluation.diagram s).hom)
    rw [coherentUnstraighteningFunctorFiberComparison_comp_iso]
    exact coherentSingularUnit_categoricalEquivalence (ambientMarkedValue x).obj
  exact categoricalEquivalences.comp_mem _ _ h (categoricalEquivalences.of_isIso _)


private abbrev coefficientRepresentable (C : SmallQuasicategory.{u}) :=
  coherentRepresentableDiagram (coefficientObject C)

set_option backward.isDefEq.respectTransparency false in
/-- The family evaluating the enriched representable on the actual
coefficient. Its naturality equation is the composition law of the
ambient marked evaluation. -/
private def coefficientEvaluation (C : SmallQuasicategory.{u}) :
    SimplicialPresheaf.ParameterizedTransformation (coefficientRepresentable C).presheaf
      ambientMarkedEvaluation.{u}.diagram.presheaf (catInfinity.lift C) where
  app x := ambientMarkedEvaluation.diagram.presheaf.action x (coefficientObject C)
  naturality x y := by
    have h : (enrichedHomPresheaf (𝟙 _) (coefficientObject C)).action x y =
        eComp SSet.{u + 1} x y (coefficientObject C) := by
      rw [enrichedHomPresheaf_action]
      change 𝟙 _ ▷ _ ≫ _ = _
      rw [id_whiskerRight, Category.id_comp]
      rfl
    change _ ≫ ((enrichedHomPresheaf (𝟙 _) (coefficientObject C)).action x y ▷ _) ≫ _ = _
    rw [h]
    exact ambientMarkedEvaluation.{u}.diagram.presheaf.action_comp x y (coefficientObject C)

private abbrev markedRepresentable (C : SmallQuasicategory.{u}) :=
  MarkedSimplicialPresheafDiagram.sharp.obj (coefficientRepresentable C)

set_option backward.isDefEq.respectTransparency false in
private def coefficientEvaluationAtVertexHom (C : SmallQuasicategory.{u})
    (v : (catInfinity.lift C) _⦋0⦌) : coefficientRepresentable C ⟶ ambientMarkedEvaluation.{u}.diagram :=
  SimplicialPresheaf.Transformation.ofAction
    (fun x ↦ lift (𝟙 _) (SSet.const v) ≫ (coefficientEvaluation C).app x) (by
      intro x y
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      rintro ⟨h, w⟩
      exact (coefficientEvaluation C).naturality_app x y d h w
        ((SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ _).app d
          ((stdSimplex.isTerminalObj₀.from _).app d w)))

set_option backward.isDefEq.respectTransparency false in
private def coefficientEvaluationAtVertex (C : SmallQuasicategory.{u})
    (v : (catInfinity.lift C) _⦋0⦌) : markedRepresentable C ⟶ ambientMarkedEvaluation.{u} where
  hom := coefficientEvaluationAtVertexHom C v
  map_mem x e _ := by
    change (Δ[1] : SSet.{u + 1}) ⟶ (coefficientRepresentable C).presheaf.value x at e
    change e ≫ (coefficientEvaluationAtVertexHom C v).mapValue x ∈ _
    rw [coefficientEvaluationAtVertexHom, SimplicialPresheaf.Transformation.mapValue_ofAction,
      ← Category.assoc, CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const]
    exact ambientMarkedEvaluation.action_mem e ((ambientMarkedValue (coefficientObject C)).const_mem v)

set_option backward.isDefEq.respectTransparency false in
private theorem coefficientEvaluation_reparameterize_vertex (C : SmallQuasicategory.{u})
    (v : (catInfinity.lift C) _⦋0⦌) :
    (coefficientEvaluation C).reparameterize
        (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ _) =
      SimplicialPresheaf.ParameterizedTransformation.ofTransformation _ _
        (coefficientEvaluationAtVertexHom C v) := by
  apply SimplicialPresheaf.ParameterizedTransformation.ext
  funext x
  rw [SimplicialPresheaf.ParameterizedTransformation.reparameterize,
    SimplicialPresheaf.ParameterizedTransformation.ofTransformation]
  change _ = fst _ _ ≫ SimplicialPresheaf.Transformation.mapValue
    (SimplicialPresheaf.Transformation.ofAction _ _) x
  rw [SimplicialPresheaf.Transformation.mapValue_ofAction, ← Category.assoc]
  congr 1

set_option backward.isDefEq.respectTransparency false in
private def coefficientEvaluationFamily (p : S ⟶ catInfinity.{u}.op) (C : SmallQuasicategory.{u}) :
    MarkedSSet.diagramParameter
        ((MarkedSSet.sharpOver S).obj
          (coherentRepresentableUnstraightening (ambientClassifierLabel p) (coefficientObject C)))
        (MarkedSSet.flat.obj (catInfinity.lift C)) ⟶
      (coherentMarkedUnstraighteningFunctor (ambientClassifierLabel p)).obj ambientMarkedEvaluation := by
  let F := (coefficientRepresentable C).presheaf
  let φ := ambientClassifierLabel p
  let a := coefficientEvaluation C
  refine Over.homMk ⟨coherentUnstraighteningParameterizedMap F φ a, ?_⟩
    (MarkedSSet.hom_ext (coherentUnstraighteningParameterizedMap_over F φ a))
  intro e he
  obtain ⟨v, hv⟩ := he.2
  change SSet.const v = e ≫ snd (F.unstraightening φ).left (catInfinity.lift C) at hv
  let e' := lift (e ≫ fst (F.unstraightening φ).left (catInfinity.lift C))
    (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}))
  have he' : e' ≫ ((F.unstraightening φ).left ◁ (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ _)) = e := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [e']
    · simpa [e', Category.assoc, SSet.comp_const] using hv
  have hw := coherentUnstraighteningParameterizedMap_reparameterize F φ
    (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ _) a
  have hVertex : a.reparameterize (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ _) = _ :=
    coefficientEvaluation_reparameterize_vertex C v
  have hConst : fst (F.unstraightening φ).left (Δ[0] : SSet.{u + 1}) ≫
      (coherentUnstraighteningMap φ (coefficientEvaluationAtVertexHom C v)).left =
      (F.unstraightening φ).left ◁ (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫
        coherentUnstraighteningParameterizedMap F φ a :=
    (coherentUnstraighteningParameterizedMap_ofTransformation F φ _
      (coefficientEvaluationAtVertexHom C v)).symm.trans
      ((congrArg (coherentUnstraighteningParameterizedMap F φ) hVertex).symm.trans hw)
  change e ≫ coherentUnstraighteningParameterizedMap F φ a ∈ _
  rw [← he', Category.assoc, ← hConst, ← Category.assoc, CartesianMonoidalCategory.lift_fst]
  exact ((coherentMarkedUnstraighteningFunctor φ).map (coefficientEvaluationAtVertex C v)).left.map_mem
    (show e ≫ fst _ _ ∈ (coherentMarkedUnstraightening φ (markedRepresentable C)).left.marked from trivial)

private abbrev evaluationRepresentableOver (p : S ⟶ catInfinity.{u}.op) (C : SmallQuasicategory.{u}) :=
  coherentRepresentableUnstraightening (ambientClassifierLabel p) (coefficientObject C)

private def evaluationCoefficientMap (p : S ⟶ catInfinity.{u}.op) (C : SmallQuasicategory.{u}) :
    evaluationRepresentableOver p C ⟶
      Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift C) (evaluationFibration p)) :=
  MarkedSSet.coefficientOverHomEquiv (catInfinity.lift C) _ _ (coefficientEvaluationFamily p C)

private theorem rightFibrations_evaluationRepresentableOver (p : S ⟶ catInfinity.{u}.op)
    (C : SmallQuasicategory.{u}) : rightFibrations (evaluationRepresentableOver p C).hom := by
  let f := simplicialOvercategoryProjection
    (SSet.const (categoricalClassifierVertex C) : (Δ[0] : SSet.{u + 1}) ⟶ _)
  let : catInfinity.{u}.op.Quasicategory := quasicategory_op
  have hf : rightFibrations f := (isRightFibration_iff_rightFibrations _).1
    (isRightFibration_simplicialOvercategoryProjection _)
  let e := classifierCoefficientRepresentableIso p C
  let j : Arrow.mk (classifierCoefficientOver p C).hom ≅ Arrow.mk (evaluationRepresentableOver p C).hom :=
    Arrow.isoMk ((Over.forget _).mapIso e) (Iso.refl S)
    (by
      change e.hom.left ≫ _ = (classifierCoefficientOver p C).hom ≫ 𝟙 _
      exact e.hom.w.trans (Category.comp_id _).symm)
  apply (rightFibrations.arrow_mk_iso_iff j).1
  exact rightFibrations.pullback_snd _ _ hf

set_option backward.isDefEq.respectTransparency false in
private theorem ambientCoefficientEval_braiding (C x : SmallQuasicategory.{u}) :
    (β_ (catInfinity.lift C) (C ⟶[SSet.{u + 1}] x)).hom ≫
        ambientMarkedEvaluation.diagram.presheaf.action (Opposite.op x) (coefficientObject C) =
      MonoidalClosed.uncurry (catInfinity.homInclusion C x) := by
  let y : ambientOppositeQuasicategories.{u} := Opposite.op x
  let z := coefficientObject C
  let K := catInfinity.lift C
  let H := (C ⟶[SSet.{u + 1}] x)
  have heval : ambientMarkedEvaluation.diagram.presheaf.action y z = eval y z :=
    SimplicialPresheaf.ofAction_action (fun w ↦ (ambientMarkedValue w).obj) eval eval_id eval_comp y z
  refine (congrArg ((β_ K H).hom ≫ ·) (heval.trans (eval_eq y z))).trans ?_
  change (β_ K H).hom ≫ (β_ H K).hom ≫ MonoidalClosed.uncurry (catInfinity.homInclusion C x) = _
  rw [SymmetricCategory.symmetry_assoc]

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem evaluationCoefficientMap_fiber_factor (p : S ⟶ catInfinity.{u}.op)
    (C : SmallQuasicategory.{u}) (hU : MarkedSSet.markedAnodyne.rlp (evaluationFibration p).hom)
    (s : S _⦋0⦌) :
    let K := catInfinity.lift C
    let F := coefficientRepresentable C
    let φ := ambientClassifierLabel p
    let x := (show SmallQuasicategory.{u}ᵒᵖ from evaluatedLabel p s).unop
    let m := evaluationCoefficientMap p C
    let b : (Δ[0] : SSet.{u + 1}) ⟶ S := SSet.const s
    coherentUnstraighteningFunctorFiberComparison φ F s ≫
        vertexFiberMap _ _ m.left m.w b ≫
          (MarkedSSet.coefficientVertexCoreIso K (evaluationFibration p) hU b).hom =
      (catInfinity.homIsoEquivalenceCore C x).hom ≫
        equivalenceCoreMap ((ihom K).map (valueToEvaluationVertexFiber p s)) := by
  dsimp only
  let K := catInfinity.lift C
  let F := coefficientRepresentable C
  let φ := ambientClassifierLabel p
  let x := (show SmallQuasicategory.{u}ᵒᵖ from evaluatedLabel p s).unop
  let P := evaluationRepresentableOver p C
  let Z := evaluationFibration p
  let Q := (MarkedSSet.coefficientOverFunctor S K).obj Z
  let m := evaluationCoefficientMap p C
  let b : (Δ[0] : SSet.{u + 1}) ⟶ S := SSet.const s
  let c := coherentUnstraighteningFunctorFiberComparison φ F s
  let d := valueToEvaluationVertexFiber p s
  let g := c ≫ vertexFiberMap P.hom Q.hom m.left m.w b
  let e := MarkedSSet.coefficientVertexCoreIso K Z hU b
  let π := pullback.fst Z.hom (MarkedSSet.sharp.map b)
  let H := F.presheaf.value (evaluatedLabel p s)
  let a : (Over.map b).obj (MarkedSSet.coefficientPointProbe H) ⟶ P :=
    Over.homMk (fiberComparisonTotal F.presheaf φ s) (by
      change (c ≫ pullback.fst P.hom b) ≫ P.hom = _
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ b) (stdSimplex.isTerminalObj₀.hom_ext _ _))
  have hm : ((Over.mapPullbackAdj b).homEquiv (MarkedSSet.coefficientPointProbe H) Q).symm
      (MarkedSSet.coefficientPointProbeHomEquiv H _ g) = a ≫ m := by
    rw [(Over.mapPullbackAdj b).homEquiv_counit]
    apply Over.OverMorphism.ext
    change (c ≫ vertexFiberMap P.hom Q.hom m.left m.w b) ≫ pullback.fst Q.hom b =
      (c ≫ pullback.fst P.hom b) ≫ m.left
    rw [Category.assoc, vertexFiberMap, pullback.lift_fst, Category.assoc]
  have hfamily := MarkedSSet.coefficientVertexCoreIso_family K Z hU b g
  change _ = (β_ K H).hom ≫ ((MarkedSSet.coefficientOverHomEquiv K _ Z).symm
    (((Over.mapPullbackAdj b).homEquiv (MarkedSSet.coefficientPointProbe H) Q).symm
      (MarkedSSet.coefficientPointProbeHomEquiv H ((Over.pullback b).obj Q) g))).left.hom at hfamily
  rw [hm] at hfamily
  have hm' : a ≫ m = MarkedSSet.coefficientOverHomEquiv K _ Z
      (MarkedSSet.diagramParameterMap ((MarkedSSet.sharpOver S).map a) (𝟙 _) ≫
        coefficientEvaluationFamily p C) :=
    (MarkedSSet.coefficientOverHomEquiv_precomp K a Z (coefficientEvaluationFamily p C)).symm
  rw [hm', Equiv.symm_apply_apply] at hfamily
  change _ = (β_ K H).hom ≫ ((fiberComparisonTotal F.presheaf φ s ⊗ₘ 𝟙 K) ≫
    coherentUnstraighteningParameterizedMap F.presheaf φ (coefficientEvaluation C)) at hfamily
  rw [tensorHom_id] at hfamily
  let : Mono b := ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  let : Mono π.hom :=
    ((IsPullback.of_hasPullback Z.hom (MarkedSSet.sharp.map b)).map MarkedSSet.forget).mono_fst_of_mono
      (show Mono b from inferInstance)
  let eC := catInfinity.homIsoEquivalenceCore C x
  let core := equivalenceCore ((ihom K).obj (evaluationVertexFiber p s).left.obj)
  change g ≫ e.hom = eC.hom ≫ equivalenceCoreMap ((ihom K).map d)
  apply (cancel_mono core.ι).1
  apply MonoidalClosed.uncurry_injective
  apply (cancel_mono π.hom).1
  have hl : MonoidalClosed.uncurry ((g ≫ e.hom) ≫ core.ι) ≫ π.hom =
      (β_ K H).hom ≫ (fiberComparisonTotal F.presheaf φ s ▷ K) ≫
        coherentUnstraighteningParameterizedMap F.presheaf φ (coefficientEvaluation C) :=
    (congrArg (fun h ↦ MonoidalClosed.uncurry h ≫ π.hom) (Category.assoc _ _ _)).trans hfamily
  have hr : (eC.hom ≫ equivalenceCoreMap ((ihom K).map d)) ≫ core.ι =
      catInfinity.homInclusion C x ≫ (ihom K).map d := by
    rw [Category.assoc]
    refine (congrArg (eC.hom ≫ ·) (equivalenceCoreMap_ι ((ihom K).map d))).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (ihom K).map d) (catInfinity.homIsoEquivalenceCore_hom_ι C x))
  rw [hl, hr, ← MonoidalClosed.uncurry_natural_right, Category.assoc]
  change (β_ K H).hom ≫
      (fiberComparisonTotal F.presheaf φ s ▷ K) ≫
        coherentUnstraighteningParameterizedMap F.presheaf φ (coefficientEvaluation C) =
      MonoidalClosed.uncurry (catInfinity.homInclusion C x) ≫ d ≫ π.hom
  rw [coherentParameterizedMap_fiberComparison, valueToEvaluationVertexFiber_total]
  have hcomp : (β_ K H).hom ≫
      ambientMarkedEvaluation.diagram.presheaf.action (evaluatedLabel p s) (coefficientObject C) =
      MonoidalClosed.uncurry (catInfinity.homInclusion C x) := ambientCoefficientEval_braiding C x
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hcomp)

private theorem evaluationCoefficientMap_pointwise (p : S ⟶ catInfinity.{u}.op)
    (C : SmallQuasicategory.{u}) (hU : MarkedSSet.markedAnodyne.rlp (evaluationFibration p).hom) :
    RightFibrationPointwiseEquivalence (evaluationCoefficientMap p C) := by
  intro b
  let s := SSet.yonedaEquiv b
  have hb : SSet.const s = b := by
    apply SSet.yonedaEquiv.injective
    exact SSet.yonedaEquiv_const s
  rw [← hb]
  let K := catInfinity.lift C
  let F := coefficientRepresentable C
  let φ := ambientClassifierLabel p
  let x := (show SmallQuasicategory.{u}ᵒᵖ from evaluatedLabel p s).unop
  let R := evaluationRepresentableOver p C
  let Q := (MarkedSSet.coefficientOverFunctor S K).obj (evaluationFibration p)
  let m := evaluationCoefficientMap p C
  let g := vertexFiberMap R.hom Q.hom m.left m.w (SSet.const s)
  let c := coherentUnstraighteningFunctorFiberComparison φ F s
  let e := MarkedSSet.coefficientVertexCoreIso K (evaluationFibration p) hU (SSet.const s)
  let W := simplicialGeometricWeakEquivalences.{u + 1}
  have : W.HasTwoOutOfThreeProperty := by
    rw [show W = simplicialGeometricWeakEquivalences from rfl,
      simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  let : (F.presheaf.value (evaluatedLabel p s)).KanComplex :=
    ambientOppositeQuasicategories_kanComplex _ _
  have hc : W c := simplicialGeometricWeakEquivalences_of_homotopyInverse
    (coherentUnstraighteningFunctorFiberComparison_homotopyInverse φ F s)
  let : (evaluationVertexFiber p s).left.obj.Quasicategory :=
    MarkedSSet.quasicategory_marked_overPoint _ (evaluationVertexFiber_rlp p s hU)
  let : (ambientMarkedValue (evaluatedLabel p s)).obj.Quasicategory :=
    inferInstanceAs ((catInfinity.lift x).Quasicategory)
  have hd : W (equivalenceCoreMap ((ihom K).map (valueToEvaluationVertexFiber p s))) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences
        ((categoricalEquivalence_valueToEvaluationVertexFiber p s).ihom_map K))
  have hf : W ((c ≫ g) ≫ e.hom) := by
    have hw : (c ≫ g) ≫ e.hom = _ := (Category.assoc _ _ _).trans
      (evaluationCoefficientMap_fiber_factor p C hU s)
    exact hw.symm ▸ W.comp_mem _ _ (W.of_isIso (catInfinity.homIsoEquivalenceCore C x).hom) hd
  let : (Δ[0] : SSet.{u + 1}).KanComplex := kanComplex_standardPoint
  let : (pullback R.hom (SSet.const s : Δ[0] ⟶ S)).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_evaluationRepresentableOver p C) _
  let : (pullback Q.hom (SSet.const s : Δ[0] ⟶ S)).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (MarkedSSet.rightFibrations_coefficientProjection K _ hU) _
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan g).1
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map g).1
      (W.of_precomp c g hc (W.of_postcomp _ e.hom (W.of_isIso _) hf)))

set_option backward.isDefEq.respectTransparency false in
/-- The coefficient comparison on the literal pullback, as a map in the
slice over the supplied classifier base. -/
def classifierCoefficientPullbackMap (p : S ⟶ catInfinity.{u}.op)
    (C : SmallQuasicategory.{u}) :
    classifierCoefficientOver p C ⟶
      Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift C) (cartesianClassifierPullback p)) := by
  let P := classifierCoefficientOver p C
  let Z := cartesianClassifierPullback p
  let K := catInfinity.lift C
  let family := MarkedSSet.diagramParameterMap
      ((MarkedSSet.sharpOver S).map (classifierCoefficientRepresentableIso p C).hom)
      (𝟙 (MarkedSSet.flat.obj K)) ≫
    coefficientEvaluationFamily p C ≫ (cartesianClassifierPullbackIso p).inv
  exact MarkedSSet.coefficientOverHomEquiv K P Z family

set_option backward.isDefEq.respectTransparency false in
private theorem classifierCoefficientPullbackMap_eq (p : S ⟶ catInfinity.{u}.op)
    (C : SmallQuasicategory.{u}) :
    classifierCoefficientPullbackMap p C =
      (classifierCoefficientRepresentableIso p C).hom ≫ evaluationCoefficientMap p C ≫
        (MarkedSSet.coefficientOverFunctor S (catInfinity.lift C)).map (cartesianClassifierPullbackIso p).inv := by
  let K := catInfinity.lift C
  let A := MarkedSSet.coefficientOverAdjunction S K
  let e := classifierCoefficientRepresentableIso p C
  let g := coefficientEvaluationFamily p C
  let i := (cartesianClassifierPullbackIso p).inv
  have h := A.homEquiv_naturality_right g i
  dsimp only [A] at h
  rw [MarkedSSet.coefficientOverAdjunction_homEquiv, MarkedSSet.coefficientOverAdjunction_homEquiv] at h
  change MarkedSSet.coefficientOverHomEquiv K _ _ (g ≫ i) =
    evaluationCoefficientMap p C ≫ (MarkedSSet.coefficientOverFunctor S K).map i at h
  rw [classifierCoefficientPullbackMap, ← h]
  exact MarkedSSet.coefficientOverHomEquiv_precomp K e.hom _ (g ≫ i)

/-- A comparison to the supplied marked Cartesian fibration over the
original classifier base. This is obtained from the classification
zigzag using marked-anodyne replacement. -/
def cartesianClassifierTransport (p : S ⟶ catInfinity.{u}.op) (Z : MarkedSSetOver S)
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (h : CartesianFibrationClassifiedBy Z p) :
    cartesianClassifierPullback p ⟶ Z :=
  (MarkedSSet.exists_cartesianEquivalence_of_zigzag hZ h.symm).choose

theorem isCartesianEquivalence_cartesianClassifierTransport (p : S ⟶ catInfinity.{u}.op)
    (Z : MarkedSSetOver S)
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (h : CartesianFibrationClassifiedBy Z p) :
    MarkedSSet.IsCartesianEquivalence (cartesianClassifierTransport p Z hZ h) :=
  (MarkedSSet.exists_cartesianEquivalence_of_zigzag hZ h.symm).choose_spec

/-- Evaluation of the coefficient representable followed by transport to
the actual classified marked fibration, as a single map over the base. -/
def classifierCoefficientMap (p : S ⟶ catInfinity.{u}.op) (Z : MarkedSSetOver S)
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (h : CartesianFibrationClassifiedBy Z p)
    (C : SmallQuasicategory.{u}) :
    classifierCoefficientOver p C ⟶ Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift C) Z) :=
  classifierCoefficientPullbackMap p C ≫
    (MarkedSSet.coefficientOverFunctor S (catInfinity.lift C)).map (cartesianClassifierTransport p Z hZ h)

set_option backward.isDefEq.respectTransparency false in
private theorem classifierCoefficientMap_family (p : S ⟶ catInfinity.{u}.op)
    (Z : MarkedSSetOver S)
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (h : CartesianFibrationClassifiedBy Z p)
    (C : SmallQuasicategory.{u}) {P : Over S} (a : P ⟶ classifierCoefficientOver p C) :
    (MarkedSSet.coefficientOverHomEquiv (catInfinity.lift C) P Z).symm
        (a ≫ classifierCoefficientMap p Z hZ h C) =
      MarkedSSet.diagramParameterMap
          ((MarkedSSet.sharpOver S).map (a ≫ (classifierCoefficientRepresentableIso p C).hom))
          (𝟙 (MarkedSSet.flat.obj (catInfinity.lift C))) ≫
        coefficientEvaluationFamily p C ≫ (cartesianClassifierPullbackIso p).inv ≫
          cartesianClassifierTransport p Z hZ h := by
  let adj := MarkedSSet.coefficientOverAdjunction S (catInfinity.lift C)
  let m := cartesianClassifierTransport p Z hZ h
  have hw := adj.homEquiv_naturality_right_symm (a ≫ classifierCoefficientPullbackMap p C) m
  change (MarkedSSet.coefficientOverHomEquiv (catInfinity.lift C) P Z).symm
      ((a ≫ classifierCoefficientPullbackMap p C) ≫ (MarkedSSet.coefficientOverFunctor _ _).map m) =
    (MarkedSSet.coefficientOverHomEquiv (catInfinity.lift C) P (cartesianClassifierPullback p)).symm
      (a ≫ classifierCoefficientPullbackMap p C) ≫ m at hw
  rw [classifierCoefficientMap, ← Category.assoc, hw, classifierCoefficientPullbackMap,
    ← MarkedSSet.coefficientOverHomEquiv_precomp, Equiv.symm_apply_apply]
  have hcomp := (MarkedSSet.sharpCoefficientParameter S (catInfinity.lift C)).map_comp
    a (classifierCoefficientRepresentableIso p C).hom
  change MarkedSSet.diagramParameterMap
      ((MarkedSSet.sharpOver S).map (a ≫ (classifierCoefficientRepresentableIso p C).hom)) (𝟙 _) =
    MarkedSSet.diagramParameterMap ((MarkedSSet.sharpOver S).map a) (𝟙 _) ≫
      MarkedSSet.diagramParameterMap
        ((MarkedSSet.sharpOver S).map (classifierCoefficientRepresentableIso p C).hom) (𝟙 _) at hcomp
  rw [hcomp]
  simp only [Category.assoc]
  rfl

/-- The marked evaluation map transported along the given classification
is a simplicial homotopy equivalence on every strict vertex fiber. -/
theorem rightFibrationPointwiseEquivalence_classifierCoefficientMap_of_pullbackFibrant
    (p : S ⟶ catInfinity.{u}.op) (Z : MarkedSSetOver S)
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (hp : CartesianFibrationClassifiedBy Z p)
    (h₀ : MarkedSSet.markedAnodyne.rlp (cartesianClassifierPullback p).hom)
    (C : SmallQuasicategory.{u}) :
    RightFibrationPointwiseEquivalence (classifierCoefficientMap p Z hZ hp C) := by
  let P := classifierCoefficientOver p C
  let K := catInfinity.lift C
  let R := MarkedSSet.coefficientOverFunctor S K
  let Z₀ := cartesianClassifierPullback p
  let e := cartesianClassifierPullbackIso p
  have hU : MarkedSSet.markedAnodyne.rlp (evaluationFibration p).hom := by
    rw [← MarkedSSet.markedAnodyne.rlp.cancel_left_of_respectsIso e.hom.left, Over.w e.hom]
    exact h₀
  let f := simplicialOvercategoryProjection
    (SSet.const (categoricalClassifierVertex C) : (Δ[0] : SSet.{u + 1}) ⟶ _)
  let : catInfinity.{u}.op.Quasicategory := quasicategory_op
  have hf : rightFibrations f := (isRightFibration_iff_rightFibrations _).1
    (isRightFibration_simplicialOvercategoryProjection _)
  have hP : rightFibrations P.hom := rightFibrations.pullback_snd _ _ hf
  have hQ : rightFibrations (R.obj Z).hom := MarkedSSet.rightFibrations_coefficientProjection K Z hZ
  let m := evaluationCoefficientMap p C
  have hm := (rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence m
    (rightFibrations_evaluationRepresentableOver p C)
    (MarkedSSet.rightFibrations_coefficientProjection K (evaluationFibration p) hU)).1
      (evaluationCoefficientMap_pointwise p C hU)
  let t := R.map (cartesianClassifierTransport p Z hZ hp)
  have ht := (rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence t
    (MarkedSSet.rightFibrations_coefficientProjection K Z₀ h₀) hQ).1
      (MarkedSSet.pointwiseEquivalence_coefficientOverFunctor_map K h₀ hZ _
        (isCartesianEquivalence_cartesianClassifierTransport p Z hZ hp))
  refine (rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence _ hP hQ).2 ?_
  rw [classifierCoefficientMap, classifierCoefficientPullbackMap_eq]
  change SimplicialMap.IsCategoricalEquivalence
    (((classifierCoefficientRepresentableIso p C).hom.left ≫
      m.left ≫ (R.map e.inv).left) ≫ t.left)
  let e' := (Over.forget S).mapIso (R.mapIso e)
  let e'' := (Over.forget S).mapIso (classifierCoefficientRepresentableIso p C)
  exact ((SimplicialMap.IsCategoricalEquivalence.of_isIso e''.hom).comp
    (hm.comp (SimplicialMap.IsCategoricalEquivalence.of_isIso e'.inv))).comp ht

/-- Cartesian fibrancy of the ambient marked unstraightening supplies the
coefficient provider on the original classifier base. -/
theorem cartesianClassifierCoefficientProvider_of_ambientFibrant
    (hA : MarkedSSet.markedAnodyne.rlp ambientMarkedUniversalProjection.{u}.hom) :
    CartesianClassifierCoefficientProvider.{u} := by
  intro S p Z hZ hp C
  exact ⟨classifierCoefficientMap p Z hZ hp C,
    rightFibrationPointwiseEquivalence_classifierCoefficientMap_of_pullbackFibrant p Z hZ hp
      (MarkedSSet.markedAnodyne.rlp.pullback_snd _ _ hA) C⟩

/-- The pullback of the actual ambient marked projection is Cartesian fibrant. -/
theorem cartesianClassifierPullback_rlp (p : S ⟶ catInfinity.{u}.op) :
    MarkedSSet.markedAnodyne.rlp (cartesianClassifierPullback p).hom :=
  MarkedSSet.markedAnodyne.rlp.pullback_snd _ _ rlp_markedAnodyne_ambientMarkedUniversalProjection

/-- The literal classifier point-slice comparison is a simplicial homotopy
equivalence on every strict vertex fiber. -/
theorem rightFibrationPointwiseEquivalence_classifierCoefficientMap
    (p : S ⟶ catInfinity.{u}.op) (Z : MarkedSSetOver S)
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (hp : CartesianFibrationClassifiedBy Z p)
    (C : SmallQuasicategory.{u}) :
    RightFibrationPointwiseEquivalence (classifierCoefficientMap p Z hZ hp C) :=
  rightFibrationPointwiseEquivalence_classifierCoefficientMap_of_pullbackFibrant p Z hZ hp
    (cartesianClassifierPullback_rlp p) C

/-- The point-slice comparison for every small coefficient of a given classifier. -/
theorem cartesianClassifierCoefficientProvider : CartesianClassifierCoefficientProvider.{u} :=
  fun p Z hZ hp C ↦ ⟨classifierCoefficientMap p Z hZ hp C,
    rightFibrationPointwiseEquivalence_classifierCoefficientMap p Z hZ hp C⟩

/-- The Cartesian section criterion expressed in the opposite classifier. -/
theorem isColimitDiagram_iff_cartesianSectionRestriction
    {K : SSet.{u + 1}} (p : simplicialRightCone K ⟶ catInfinity.{u}.op)
    (Z : MarkedSSetOver (simplicialRightCone K)) (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (hp : CartesianFibrationClassifiedBy Z p) :
    IsColimitDiagram p ↔ categoricalEquivalences (MarkedSSet.flatMapOverPrecomp
      (MarkedSSet.sharpDiagramRestriction (simplicialRightConeDiagram.app K) (𝟙 _)) Z) :=
  isColimitDiagram_iff_cartesianSectionRestriction_of_provider cartesianClassifierCoefficientProvider p Z hZ hp

/-- HTT Proposition 3.3.3.1. The given cone is limiting after opposition
exactly when the restriction to Cartesian sections of the marked pullback
along the original cone inclusion is a categorical equivalence. -/
theorem isLimitDiagram_opposite_iff_cartesianSectionPullbackRestriction
    {K : SSet.{u + 1}} (p : simplicialRightCone K ⟶ catInfinity.{u}.op)
    (Z : MarkedSSetOver (simplicialRightCone K)) (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (hp : CartesianFibrationClassifiedBy Z p) :
    IsLimitDiagram (oppositeCoconeDiagram p) ↔ categoricalEquivalences
      (MarkedSSet.markedSectionRestriction (simplicialRightConeDiagram.app K) Z).hom :=
  isLimitDiagram_opposite_iff_cartesianSectionPullbackRestriction_of_provider
    cartesianClassifierCoefficientProvider p Z hZ hp

end

end HigherToposTheory
