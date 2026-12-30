module

public import HigherToposTheory.Chapter6.ArrowClassCategoricalSectionLimit
public import HigherToposTheory.Chapter3.CartesianClassifierCoefficientComparison
import HigherToposTheory.Chapter3.CartesianEquivalenceClosure
import HigherToposTheory.Chapter3.CartesianStrongInverse
import HigherToposTheory.Chapter3.MarkedMappingBaseChange
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import Mathlib.Tactic.TFAE
public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter6.SmallUniversalColimits
import HigherToposTheory.Chapter5.PresentableSpaceCotensors
public import HigherToposTheory.Chapter6.LocalClassesEffectiveEpimorphisms

/-!
# HTT Lemma 6.1.3.5

[April 9, 2017 edition, printed pp. 546–547](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=564).
The two supplied classifiers are evaluated on the given colimit cone. The
Cartesian case uses HTT Proposition 3.3.3.1 on the naturally marked actual
arrow fibration restricted to that cone.
-/

public section

open CategoryTheory Limits SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory

universe u v

namespace HigherToposTheory

noncomputable section

namespace MarkedSSet

open CartesianMonoidalCategory (snd)
open MonoidalCategory

set_option backward.isDefEq.respectTransparency false in
private theorem stronglyHomotopic_pullback {B A : SSet.{u}} (g : A ⟶ B)
    {X Y : MarkedSSetOver B} {f k : X ⟶ Y} (h : StronglyHomotopic f k) :
    StronglyHomotopic ((Over.pullback (sharp.map g)).map f)
      ((Over.pullback (sharp.map g)).map k) := by
  let P := Over.pullback (sharp.map g)
  let X' := P.obj X
  let Y' := P.obj Y
  let b := markedMapOverBaseChange g X Y
  have vertex (a : X ⟶ Y) :
      flatMapOverVertexEquiv X Y a ≫ b.hom =
        flatMapOverVertexEquiv X' Y' (P.map a) := by
    let I := flat.obj (Δ[0] : SSet.{u})
    have hw {D : SSet.{u}} (Z W : MarkedSSetOver D) (m : Z ⟶ W) :
        (markedMapOverEquiv Z W I
          ((flatHomEquiv _ _).symm (flatMapOverVertexEquiv Z W m))).1 =
          CartesianMonoidalCategory.fst _ _ ≫ m.left := by
      have he := flatMapOverEquiv_vertex m
      change (β_ Z.left I).inv ≫
        (markedMapOverEquiv Z W I ((flatHomEquiv _ _).symm
          (flatMapOverVertexEquiv Z W m))).1 ≫ 𝟙 _ = snd _ _ ≫ m.left at he
      rw [Category.comp_id] at he
      rw [← Category.id_comp ((markedMapOverEquiv Z W I _).1),
        ← (β_ Z.left I).hom_inv_id, Category.assoc, he,
        ← Category.assoc, CartesianMonoidalCategory.braiding_hom_snd]
    apply (flatHomEquiv (Δ[0] : SSet.{u}) (markedMapOver X' Y')).symm.injective
    change (flatHomEquiv _ _).symm (flatMapOverVertexEquiv X Y a) ≫ b =
      (flatHomEquiv _ _).symm (flatMapOverVertexEquiv X' Y' (P.map a))
    apply (markedMapOverEquiv X' Y' I).injective
    apply Subtype.ext
    apply pullback.hom_ext
    · rw [markedMapOverEquiv_comp_baseChange, hw, hw, Category.assoc]
      change _ = CartesianMonoidalCategory.fst _ _ ≫
        ((P.map a).left ≫ pullback.fst Y.hom (sharp.map g))
      simp only [P, Over.pullback_map_left, Over.pullback_obj_left, pullback.lift_fst,
        CartesianMonoidalCategory.whiskerRight_fst_assoc]
    · exact ((markedMapOverEquiv X' Y' I _).2).trans
        ((markedMapOverEquiv X' Y' I _).2).symm
  obtain ⟨l, hx, hy⟩ := (stronglyHomotopic_iff_coherentIso f k).1 h
  refine (stronglyHomotopic_iff_coherentIso _ _).2 ⟨l ≫ b.hom, ?_, ?_⟩
  · rw [← Category.assoc, hx, vertex]
  · rw [← Category.assoc, hy, vertex]

set_option backward.isDefEq.respectTransparency false in
private def naturalIsoOfRlp {B : SSet.{u}} (Z : MarkedSSetOver B)
    (h : IsCartesianFibration Z.hom.hom) (hm : Z.left = natural Z.hom.hom h) :
    Z ≅ MarkedSSetOver.mk (natural Z.hom.hom h) Z.hom.hom :=
  Over.isoMk (eqToIso hm) (by
    apply hom_ext
    have he : (eqToHom hm).hom = 𝟙 Z.left.obj := by
      change forget.map (eqToHom hm) = _
      rw [eqToHom_map]
      rfl
    change (eqToHom hm).hom ≫ Z.hom.hom = Z.hom.hom
    rw [he, Category.id_comp])

/-- Pullback preserves Cartesian equivalences between marked Cartesian fibrations. -/
theorem isCartesianEquivalence_pullback_of_rlp {B A : SSet.{u}} (g : A ⟶ B)
    {X Y : MarkedSSetOver B} (hX : markedAnodyne.rlp X.hom) (hY : markedAnodyne.rlp Y.hom)
    (f : X ⟶ Y) (hf : IsCartesianEquivalence f) :
    IsCartesianEquivalence ((Over.pullback (sharp.map g)).map f) := by
  obtain ⟨p, hp⟩ := (rlp_markedAnodyne_toSharp_iff_eq_natural X.left X.hom.hom).1 hX
  obtain ⟨q, hq⟩ := (rlp_markedAnodyne_toSharp_iff_eq_natural Y.left Y.hom.hom).1 hY
  let eX := naturalIsoOfRlp X p hp
  let eY := naturalIsoOfRlp Y q hq
  let m := eX.inv ≫ f ≫ eY.hom
  have hm : cartesianEquivalences B m :=
    (cartesianEquivalences B).comp_mem _ _ (isCartesianEquivalence_of_isIso _)
      ((cartesianEquivalences B).comp_mem _ _ hf (isCartesianEquivalence_of_isIso _))
  obtain ⟨r, hrX, hrY⟩ := exists_strongInverse_of_isCartesianEquivalence _ _ (f := m) hm
  let P := Over.pullback (sharp.map g)
  have hPm : IsCartesianEquivalence (P.map m) :=
    isCartesianEquivalence_of_strongInverse (P.map m) (P.map r)
      (by
        rw [← P.map_comp, ← P.map_id]
        exact stronglyHomotopic_pullback g hrX)
      (by
        rw [← P.map_comp, ← P.map_id]
        exact stronglyHomotopic_pullback g hrY)
  have hEq : P.map f = P.map eX.hom ≫ P.map m ≫ P.map eY.inv := by
    rw [← P.map_comp, ← P.map_comp]
    simp [m]
  rw [hEq]
  exact (cartesianEquivalences A).comp_mem _ _ (isCartesianEquivalence_of_isIso _)
    ((cartesianEquivalences A).comp_mem _ _ hPm (isCartesianEquivalence_of_isIso _))

end MarkedSSet

/-- Restriction of a supplied classification to any map into its original base. -/
theorem CartesianFibrationClassifiedBy.pullback {B A : SSet.{u + 1}}
    {Z : MarkedSSetOver B} {f : B ⟶ catInfinity.{u}.op}
    (hf : CartesianFibrationClassifiedBy Z f) (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (g : A ⟶ B) :
    CartesianFibrationClassifiedBy ((Over.pullback (MarkedSSet.sharp.map g)).obj Z) (g ≫ f) := by
  let P := Over.pullback (MarkedSSet.sharp.map g)
  let m := cartesianClassifierTransport f Z hZ hf
  have hm : MarkedSSet.IsCartesianEquivalence (P.map m) :=
    MarkedSSet.isCartesianEquivalence_pullback_of_rlp g (cartesianClassifierPullback_rlp f) hZ m
      (isCartesianEquivalence_cartesianClassifierTransport f Z hZ hf)
  have w : MarkedSSet.sharp.map ((g ≫ f) ≫ catInfinity.oppositeIso.hom) =
      MarkedSSet.sharp.map g ≫ MarkedSSet.sharp.map (f ≫ catInfinity.oppositeIso.hom) := by
    rw [Category.assoc, Functor.map_comp]
  let e : cartesianClassifierPullback (g ≫ f) ≅ P.obj (cartesianClassifierPullback f) := by
    change (Over.pullback (MarkedSSet.sharp.map ((g ≫ f) ≫ catInfinity.oppositeIso.hom))).obj
      ambientMarkedUniversalProjection ≅ _
    rw [w]
    exact (Over.pullbackComp _ _).app _
  unfold CartesianFibrationClassifiedBy
  exact (Relation.EqvGen.rel _ _ ⟨e.hom ≫ P.map m,
    (MarkedSSet.cartesianEquivalences A).comp_mem _ _
      (MarkedSSet.isCartesianEquivalence_of_isIso _) hm⟩).symm

namespace ArrowClassColimitDescent

variable {K X : SSet.{u}} {S : Set ((Δ[1] : SSet.{u}) ⟶ X)}

/-- The actual arrow-class Cartesian fibration over the lifted ambient base. -/
abbrev liftedMarkedArrowClass [X.Quasicategory]
    (hp : IsCartesianFibration (arrowClassTarget S)) :
    MarkedSSetOver ((SSet.uliftFunctor.{max u v + 1, u}).obj X) :=
  MarkedSSetOver.mk (MarkedSSet.natural _ (isCartesianFibration_ulift hp))
    ((SSet.uliftFunctor.{max u v + 1, u}).map (arrowClassTarget S))

/-- The ambient classifier restricts to the naturally marked actual arrow
fibration over the lifted original cone. -/
theorem classifiedBy_liftedMarkedArrowClassOnCone [X.Quasicategory]
    (q : simplicialRightCone K ⟶ X)
    (hp : IsCartesianFibration (arrowClassTarget S))
    (f : (SSet.uliftFunctor.{max u v + 1, u}).obj X ⟶ catInfinity.{max u v}.op)
    (hf : CartesianFibrationClassifiedBy (liftedMarkedArrowClass hp) f) :
    CartesianFibrationClassifiedBy (liftedMarkedArrowClassOnCone q hp)
      (uliftRightConeDiagram.{u, max u v + 1} q ≫ f) :=
  hf.pullback (MarkedSSet.rlp_markedAnodyne_naturalHom (isCartesianFibration_ulift hp))
    (uliftRightConeDiagram.{u, max u v + 1} q)

set_option maxHeartbeats 1000000 in
/-- The categorical classifier sends the given cone to a colimit exactly
when the actual marked Cartesian section restriction is an equivalence. -/
theorem isColimitDiagram_categoricalClassifier_iff_markedRestriction [X.Quasicategory]
    (q : simplicialRightCone K ⟶ X)
    (hp : IsCartesianFibration (arrowClassTarget S))
    (f : (SSet.uliftFunctor.{max u v + 1, u}).obj X ⟶ catInfinity.{max u v}.op)
    (hf : CartesianFibrationClassifiedBy (liftedMarkedArrowClass hp) f) :
    IsColimitDiagram (uliftRightConeDiagram.{u, max u v + 1} q ≫ f) ↔
      categoricalEquivalences (MarkedSSet.flatMapOverPrecomp
        (markedDiagramRestriction (simplicialRightConeDiagram.app K) q) (markedArrowClass S hp)) := by
  let Z := liftedMarkedArrowClassOnCone q hp
  have hZ : MarkedSSet.markedAnodyne.rlp Z.hom :=
    MarkedSSet.markedAnodyne.rlp.pullback_snd _ _
      (MarkedSSet.rlp_markedAnodyne_naturalHom (isCartesianFibration_ulift hp))
  exact (isColimitDiagram_iff_cartesianSectionRestriction _ Z hZ
    (classifiedBy_liftedMarkedArrowClassOnCone q hp f hf)).trans
      ((categoricalEquivalences.arrow_mk_iso_iff (arrowClassSectionLiftComparison.{u, v} q hp)).symm.trans
        (categoricalEquivalences_uliftFunctor_map_iff _))

/-- **HTT Lemma 6.1.3.5.** For the supplied classifiers of Oˢ_X → X and
O⁽ˢ⁾_X → X, each classifier takes the given K-colimit cone to a colimit
exactly when the arrow class descends along it. The pullbacks, K-colimits
and their universality are the parts of the printed ambient hypotheses used
here. Descends S q tests the actual source and restriction of a
transformation with target q, and concludes with its original apex edge.
The shape K is arbitrary, so the same classifiers can be used at every
shape for HTT Lemma 6.1.3.7. -/
theorem tfae_of_original_classifiers [X.Quasicategory]
    (q : simplicialRightCone K ⟶ X) (hq : IsColimitDiagram q)
    (hS : IsPullbackStableArrowClass S)
    (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ c, IsInfinityLimit p c)
    (hColimits : ∀ d : K ⟶ X, ∃ c, IsInfinityColimit d c)
    (hUniversal : HasUniversalColimitsOfShape K X)
    (f : (SSet.uliftFunctor.{max u v + 1, u}).obj X ⟶ catInfinity.{max u v}.op)
    (f' : (SSet.uliftFunctor.{max u v + 1, u}).obj X ⟶ spaces.{max u v}.op)
    (hf : CartesianFibrationClassifiedBy
      (liftedMarkedArrowClass (isCartesianFibration_arrowClassTarget hS hX)) f)
    (hf' : RightFibrationClassifiedBy
      ((SSet.uliftFunctor.{max u v + 1, u}).map (arrowClassPullbackTarget S)) f') :
    List.TFAE [IsColimitDiagram (uliftRightConeDiagram.{u, max u v + 1} q ≫ f),
      IsColimitDiagram (uliftRightConeDiagram.{u, max u v + 1} q ≫ f'), Descends S q] := by
  tfae_have 1 ↔ 3 := (isColimitDiagram_categoricalClassifier_iff_markedRestriction q _ f hf).trans
    (categoricalEquivalences_markedRestriction_iff_descends q hq hS hX hColimits hUniversal)
  tfae_have 2 ↔ 3 := isColimitDiagram_rightClassifier_iff_descends
    q hq hS hX hColimits hUniversal f' hf'
  tfae_finish

/-- A presentable quasicategory admits the pullbacks used by the arrow-class target. -/
theorem exists_isInfinityLimit_horn_of_isPresentable {X : SSet.{u + 1}} [X.Quasicategory]
    (hPres : IsPresentableQuasicategory.{u, u + 1} X) :
    ∀ p : (Λ[2, 2] : SSet.{u + 1}) ⟶ X, ∃ c, IsInfinityLimit p c := by
  intro p
  have : FunctorToTypes.Small.{u} (Λ[2, 2] : SSet.{u + 1}) := fun _ ↦ inferInstance
  obtain ⟨c, hc, hlim⟩ := hPres.admitsSmallLimits p
  exact ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨c, hc⟩,
    (isInfinityLimit_iff_isLimitDiagram p _).2 (by simpa only [Equiv.apply_symm_apply] using hlim)⟩

/-- A presentable quasicategory admits colimits of every small shape. -/
theorem exists_isInfinityColimit_of_isPresentable {X K : SSet.{u + 1}} [X.Quasicategory]
    [FunctorToTypes.Small.{u} K] (hPres : IsPresentableQuasicategory.{u, u + 1} X) :
    ∀ d : K ⟶ X, ∃ c, IsInfinityColimit d c := by
  intro d
  obtain ⟨c, hc, hcolim⟩ := hPres.2 d
  exact ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨c, hc⟩,
    (isInfinityColimit_iff_isColimitDiagram d _).2
      (by simpa only [Equiv.apply_symm_apply] using hcolim)⟩

/-- **HTT Lemma 6.1.3.5**, with the printed hypotheses. `X` is a presentable
quasicategory whose small colimits are universal, `S` is stable under
pullback, `K` is small and `q` is a colimit diagram. The three conditions are
the colimit tests for the supplied classifiers of `Oˢ_X → X` and
`O⁽ˢ⁾_X → X` on `q`, and descent of `S` along `q`. -/
theorem tfae_of_isPresentable {X K : SSet.{u + 1}} [X.Quasicategory]
    [FunctorToTypes.Small.{u} K] {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)}
    (hPres : IsPresentableQuasicategory.{u, u + 1} X)
    (hUniversal : HasSmallUniversalColimits.{u + 1, u} X)
    (hS : IsPullbackStableArrowClass S)
    (q : simplicialRightCone K ⟶ X) (hq : IsColimitDiagram q)
    (f : (SSet.uliftFunctor.{max (u + 1) v + 1, u + 1}).obj X ⟶
      catInfinity.{max (u + 1) v}.op)
    (f' : (SSet.uliftFunctor.{max (u + 1) v + 1, u + 1}).obj X ⟶
      spaces.{max (u + 1) v}.op)
    (hf : CartesianFibrationClassifiedBy (liftedMarkedArrowClass.{u + 1, v}
      (isCartesianFibration_arrowClassTarget hS
        (exists_isInfinityLimit_horn_of_isPresentable hPres))) f)
    (hf' : RightFibrationClassifiedBy
      ((SSet.uliftFunctor.{max (u + 1) v + 1, u + 1}).map (arrowClassPullbackTarget S)) f') :
    List.TFAE [IsColimitDiagram (uliftRightConeDiagram.{u + 1, max (u + 1) v + 1} q ≫ f),
      IsColimitDiagram (uliftRightConeDiagram.{u + 1, max (u + 1) v + 1} q ≫ f'),
      Descends S q] :=
  tfae_of_original_classifiers q hq hS (exists_isInfinityLimit_horn_of_isPresentable hPres)
    (exists_isInfinityColimit_of_isPresentable hPres) (hUniversal K) f f' hf hf'

/-- Condition (3) of HTT Lemma 6.1.3.5 at every `w'`-small shape, in the form
`IsCartesianColimitStableArrowClass` used for local classes, is descent of `S`
along every small colimit cone. -/
theorem isCartesianColimitStableArrowClass_iff_forall_descends.{w'} :
    IsCartesianColimitStableArrowClass.{u, w'} S ↔
      ∀ (K : SSet.{u}) [FunctorToTypes.Small.{w'} K] (q : simplicialRightCone K ⟶ X),
        IsColimitDiagram q → Descends S q := by
  have hApex {L : SSet.{u}} (α : simplicialRightCone L ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
      apexComponent α =
        arrowVertexEquiv X (SSet.yonedaEquiv (simplicialRightConePoint.app L ≫ α)) := by
    rw [SSet.yonedaEquiv_comp]
    rfl
  constructor
  · intro h K _ q hq α hα1 hα0 hcart hmem
    obtain ⟨hc, hs⟩ := h K α hα0 (hα1 ▸ hq) hcart hmem
    exact ⟨hc, (hApex α) ▸ hs⟩
  · intro h K _ α h0 h1 hcart hmem
    obtain ⟨hc, hs⟩ := h K (α ≫ arrowEndpoint X 1) h1 α rfl h0 hcart hmem
    exact ⟨hc, (hApex α).symm ▸ hs⟩

end ArrowClassColimitDescent

end

end HigherToposTheory
