module

public import HigherToposTheory.Chapter3.MarkedStraighteningAnodyne
public import HigherToposTheory.Chapter3.CartesianFibrantCharacterization
public import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Restriction of marked coherent unstraightening

The two change-of-base isomorphisms for the original marked straightening
give a comparison on the original right adjoints and identify transposes
under restriction to any simplex of the base.
-/

public section

open CategoryTheory MorphismProperty SSet

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

universe u

noncomputable section

variable {S T : SSet.{u}} {B : SmallSimplicialCategory.{u}}
  (g : T ⟶ S) (φ : coherentRealization.obj S ⟶ B)

private abbrev labelRestriction := coherentRealization.map g ≫ φ

/-- Postcomposition over the base followed by marked straightening agrees with
identity-label straightening followed by enriched extension of the labels. -/
def coherentMarkedStraighteningRestriction :
    Over.map (MarkedSSet.sharp.map g) ⋙ coherentMarkedStraighteningFunctor φ ≅
      coherentMarkedStraighteningFunctor (𝟙 (coherentRealization.obj T)) ⋙
        extend (coherentRealization.map g ≫ φ) :=
  coherentMarkedStraighteningSourceChange g φ ≪≫
    eqToIso (congrArg coherentMarkedStraighteningFunctor (Category.id_comp _).symm) ≪≫
    coherentMarkedStraighteningTargetChange (𝟙 _) (labelRestriction g φ)

private abbrev postcomposeStraighteningAdjunction :=
  (Over.mapPullbackAdj (MarkedSSet.sharp.map g)).comp (coherentMarkedStraighteningAdjunction φ)

private abbrev extendStraighteningAdjunction :=
  (coherentMarkedStraighteningAdjunction (𝟙 (coherentRealization.obj T))).comp
    (extendAdjunction (labelRestriction g φ))

/-- Pulling back original marked unstraightening agrees with restriction of the
enriched diagram followed by original identity-label marked unstraightening. -/
def coherentMarkedUnstraighteningRestriction :
    coherentMarkedUnstraighteningFunctor φ ⋙ Over.pullback (MarkedSSet.sharp.map g) ≅
      restrict (coherentRealization.map g ≫ φ) ⋙
        coherentMarkedUnstraighteningFunctor (𝟙 (coherentRealization.obj T)) :=
  (conjugateIsoEquiv (postcomposeStraighteningAdjunction g φ)
    (extendStraighteningAdjunction g φ)) (coherentMarkedStraighteningRestriction g φ).symm

/-- The restriction comparison takes the original transpose to the transpose of
the change-of-base map. This formula applies before any fibrant replacement. -/
theorem coherentMarkedUnstraighteningRestriction_homEquiv
    (X : MarkedSSetOver T) (F : MarkedSimplicialPresheafDiagram B)
    (f : (coherentMarkedStraighteningFunctor φ).obj ((Over.map (sharp.map g)).obj X) ⟶ F) :
    ((Over.mapPullbackAdj (sharp.map g)).homEquiv X _
      ((coherentMarkedStraighteningAdjunction φ).homEquiv _ F f)) ≫
        (coherentMarkedUnstraighteningRestriction g φ).hom.app F =
    (coherentMarkedStraighteningAdjunction (𝟙 (coherentRealization.obj T))).homEquiv X _
      ((extendAdjunction (coherentRealization.map g ≫ φ)).homEquiv _ F
        ((coherentMarkedStraighteningRestriction g φ).inv.app X ≫ f)) := by
  let a := postcomposeStraighteningAdjunction g φ
  let b := extendStraighteningAdjunction g φ
  let e := coherentMarkedStraighteningRestriction g φ
  let θ := conjugateEquiv a b e.inv
  let f' : ((Over.map (sharp.map g)) ⋙ coherentMarkedStraighteningFunctor φ).obj X ⟶ F := f
  have h : a.homEquiv X F f' ≫ θ.app F = b.homEquiv X F (e.inv.app X ≫ f') := by
    rw [a.homEquiv_unit, b.homEquiv_unit, Category.assoc,
      (θ.naturality f'), ← Category.assoc]
    change (a.unit.app X ≫ (conjugateEquiv a b e.inv).app _) ≫ _ = _
    rw [unit_conjugateEquiv, Category.assoc, ← Functor.map_comp]
  rw [Adjunction.comp_homEquiv, Adjunction.comp_homEquiv] at h
  exact h

/-- Compare straightening the pullback to restriction of straightening. For a
vertex this is the map used in HTT §3.2.3, before evaluating at the unique
label of the point. -/
def coherentMarkedStraighteningPullbackComparison (X : MarkedSSetOver S) :
    (coherentMarkedStraighteningFunctor (𝟙 (coherentRealization.obj T))).obj
      ((Over.pullback (sharp.map g)).obj X) ⟶
    (restrict (coherentRealization.map g ≫ φ)).obj
      ((coherentMarkedStraighteningFunctor φ).obj X) :=
  (extendAdjunction (coherentRealization.map g ≫ φ)).homEquiv _ _
    ((coherentMarkedStraighteningRestriction g φ).inv.app _ ≫
      (coherentMarkedStraighteningFunctor φ).map
        ((Over.mapPullbackAdj (sharp.map g)).counit.app X))

/-- On the original adjunction, pulling back an adjoint map is exactly the
transpose of the comparison followed by restriction of the original map. -/
theorem coherentMarkedStraighteningPullbackComparison_homEquiv
    (X : MarkedSSetOver S) (F : MarkedSimplicialPresheafDiagram B)
    (f : (coherentMarkedStraighteningFunctor φ).obj X ⟶ F) :
    (Over.pullback (sharp.map g)).map ((coherentMarkedStraighteningAdjunction φ).homEquiv X F f) ≫
        (coherentMarkedUnstraighteningRestriction g φ).hom.app F =
      (coherentMarkedStraighteningAdjunction (𝟙 (coherentRealization.obj T))).homEquiv _ _
        (coherentMarkedStraighteningPullbackComparison g φ X ≫
          (restrict (coherentRealization.map g ≫ φ)).map f) := by
  let a := Over.mapPullbackAdj (sharp.map g)
  let b := coherentMarkedStraighteningAdjunction φ
  let c := extendAdjunction (coherentRealization.map g ≫ φ)
  let ε := a.counit.app X
  have h := coherentMarkedUnstraighteningRestriction_homEquiv g φ
    ((Over.pullback (sharp.map g)).obj X) F ((coherentMarkedStraighteningFunctor φ).map ε ≫ f)
  have hl : a.homEquiv _ _ (b.homEquiv _ F ((coherentMarkedStraighteningFunctor φ).map ε ≫ f)) =
      (Over.pullback (sharp.map g)).map (b.homEquiv X F f) := by
    rw [b.homEquiv_naturality_left, a.homEquiv_naturality_right]
    change a.homEquiv _ X (a.counit.app X) ≫ _ = _
    simp [Adjunction.homEquiv_unit]
  have hr : c.homEquiv _ F ((coherentMarkedStraighteningRestriction g φ).inv.app _ ≫
      ((coherentMarkedStraighteningFunctor φ).map ε ≫ f)) =
      coherentMarkedStraighteningPullbackComparison g φ X ≫
        (restrict (coherentRealization.map g ≫ φ)).map f := by
    rw [← Category.assoc, c.homEquiv_naturality_right]
    rfl
  rw [hl, hr] at h
  exact h

end

/-- The projective lifting test for the original right adjoint implies
marked-anodyne lifting on its underlying marked map. -/
theorem coherentMarkedUnstraightening_rlp_markedAnodyne
    {S : SSet.{u}} {B : SmallSimplicialCategory.{u}} (φ : coherentRealization.obj S ⟶ B)
    {F G : MarkedSimplicialPresheafDiagram B} (p : F ⟶ G) (hp : projectiveFibrations B p) :
    markedAnodyne.rlp ((coherentMarkedUnstraighteningFunctor φ).map p).left := by
  intro U V j hj
  constructor
  intro a b sq
  let R := coherentMarkedUnstraighteningFunctor φ
  let d := b.hom ≫ (R.obj G).hom.hom
  let i := sliceCell j d
  let a' : MarkedSSetOver.mk U (j.hom ≫ d) ⟶ R.obj F := Over.homMk a (by
    change a ≫ (R.obj F).hom = j ≫ (b ≫ (R.obj G).hom)
    rw [← Over.w (R.map p), ← Category.assoc, sq.w, Category.assoc])
  let b' : MarkedSSetOver.mk V d ⟶ R.obj G := Over.homMk b rfl
  have sq' : CommSq a' i (R.map p) b' := ⟨Over.OverMorphism.ext sq.w⟩
  let := ((coherentMarkedStraighteningAdjunction φ).hasLiftingProperty_iff i p).1
    (coherentMarkedStraightening_map_projectiveTrivialCofibration φ i hj p hp)
  exact CommSq.HasLift.mk' ⟨sq'.lift.left, congrArg Over.Hom.left sq'.fac_left,
    congrArg Over.Hom.left sq'.fac_right⟩

/-- Unstraightening takes a diagram fibrant in the projective lifting class to
a Cartesian fibrant object with its natural marking. -/
theorem coherentMarkedUnstraightening_isCartesianFibrant
    {S : SSet.{u}} {B : SmallSimplicialCategory.{u}} (φ : coherentRealization.obj S ⟶ B)
    {F G : MarkedSimplicialPresheafDiagram B} (hG : Limits.IsTerminal G)
    (hp : projectiveFibrations B (hG.from F)) :
    IsCartesianFibrant ((coherentMarkedUnstraighteningFunctor φ).obj F) := by
  let R := coherentMarkedUnstraighteningFunctor φ
  let h := coherentMarkedStraighteningAdjunction φ
  let := h.rightAdjoint_preservesLimits
  let t := hG.isTerminalObj R
  let hS : Limits.IsTerminal (Over.mk (𝟙 (sharp.obj S))) := Over.mkIdTerminal
  let e := t.uniqueUpToIso hS
  have he : (R.map (hG.from F)).left ≫ e.hom.left = (R.obj F).hom := by
    have hw := Over.w (R.map (hG.from F) ≫ e.hom)
    change ((R.map (hG.from F)).left ≫ e.hom.left) ≫ 𝟙 _ = (R.obj F).hom at hw
    rwa [Category.comp_id] at hw
  have hrlp := coherentMarkedUnstraightening_rlp_markedAnodyne φ (hG.from F) hp
  have hw : markedAnodyne.rlp (R.obj F).hom := by
    rw [← he]
    exact (markedAnodyne.rlp.cancel_right_of_respectsIso _ _).2 hrlp
  obtain ⟨hf, hm⟩ := (rlp_markedAnodyne_toSharp_iff_eq_natural _ _).1 hw
  apply (isCartesianFibrant_iff_exists_iso_natural _).2
  refine ⟨(R.obj F).left.obj, (R.obj F).hom.hom, hf, ⟨Over.isoMk (eqToIso hm) ?_⟩⟩
  apply MarkedSSet.hom_ext
  have hId : (eqToHom hm).hom = 𝟙 (R.obj F).left.obj := by
    change MarkedSSet.forget.map (eqToHom hm) = _
    rw [eqToHom_map]
    rfl
  exact (congrArg (· ≫ (R.obj F).hom.hom) hId).trans (Category.id_comp _)

end HigherToposTheory
