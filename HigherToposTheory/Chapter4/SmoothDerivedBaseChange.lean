module

public import HigherToposTheory.Chapter4.SmoothContravariantBaseChange
public import HigherToposTheory.Chapter4.RightAnodyneContravariantCofibration
public import Mathlib.CategoryTheory.Adjunction.Mates
import HigherToposTheory.Chapter4.SmoothMaps
import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived

/-!
# Derived base change for smooth maps

[HTT Proposition 4.1.2.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=250)
identifies smooth maps by their contravariant derived base-change mate.
The square of derived pullbacks is conjugate to the square of derived
postcomposition functors. The component equation for its mate compares the
derived map with strict pullback base change and also identifies the reverse
implication's test on the terminal object over the source of a right anodyne map.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty
open CategoryTheory.Functor

universe u

namespace HigherToposTheory
namespace SmoothDerivedBaseChange

noncomputable section

/-- The contravariant model structure used to form the slice homotopy category. -/
@[instance_reducible]
def sliceModel (S : SSet.{u}) : ModelCategory (Over S) :=
  (exists_contravariantModelCategory S).choose

attribute [local instance] sliceModel

/-- The chosen model structure has the printed contravariant cofibrations. -/
theorem sliceCofibrations (S : SSet.{u}) :
    cofibrations (Over S) = contravariantCofibrations S :=
  (exists_contravariantModelCategory S).choose_spec.1

/-- The chosen model structure has the printed contravariant equivalences. -/
theorem sliceWeakEquivalences (S : SSet.{u}) :
    weakEquivalences (Over S) = contravariantHEquivalences S :=
  (exists_contravariantModelCategory S).choose_spec.2.1

/-- The homotopy category of the contravariant model structure. -/
abbrev Ho (S : SSet.{u}) := (weakEquivalences (Over S)).Localization

/-- Localization at the contravariant weak equivalences. -/
abbrev Q (S : SSet.{u}) : Over S ⥤ Ho S := (weakEquivalences (Over S)).Q

variable {A B C D : SSet.{u}}

/-- Postcomposition and strict pullback induce an adjunction on the slice homotopy categories. -/
theorem quillen (j : A ⟶ B) : IsQuillenAdjunction (Over.mapPullbackAdj j) :=
  isQuillenAdjunction_contravariantBaseChange j
    (sliceCofibrations A) (sliceWeakEquivalences A)
    (sliceCofibrations B) (sliceWeakEquivalences B)

/-- Total left derived slice postcomposition. -/
abbrev map (j : A ⟶ B) : Ho A ⥤ Ho B :=
  (quillen j).leftDerived

/-- Total right derived slice pullback. -/
abbrev pullback (j : A ⟶ B) : Ho B ⥤ Ho A :=
  (quillen j).rightDerived

/-- The derived postcomposition and pullback adjunction. -/
abbrev adj (j : A ⟶ B) : map j ⊣ pullback j :=
  (quillen j).derivedAdjunction

private instance allCofibrant (Z : Over A) : IsCofibrant Z := by
  rw [isCofibrant_iff, cofibration_iff, sliceCofibrations, contravariantCofibrations_iff]
  exact (initialIsInitial.isInitialObj (Over.forget A)).mono_from _

private def mapComparison (j : A ⟶ B) : Q A ⋙ map j ≅ Over.map j ⋙ Q B :=
  letI : ∀ Z, IsIso ((quillen j).leftComparison.app Z) :=
    fun Z ↦ (quillen j).isIso_leftComparison Z
  letI := NatIso.isIso_of_isIso_app (quillen j).leftComparison
  asIso (quillen j).leftComparison

private abbrev pullbackComparison (j : A ⟶ B) :
    Over.pullback j ⋙ Q A ⟶ Q B ⋙ pullback j :=
  (quillen j).rightComparison

variable {g : A ⟶ B} {a : A ⟶ C} {b : B ⟶ D} {f : C ⟶ D}

private def strictSquare (w : g ≫ b = a ≫ f) :
    Over.map g ⋙ Over.map b ≅ Over.map a ⋙ Over.map f :=
  (Over.mapComp _ _).symm ≪≫ Over.mapCongr _ _ w ≪≫ Over.mapComp _ _

private def compComparison (g : A ⟶ B) (b : B ⟶ D) :
    Q A ⋙ (map g ⋙ map b) ≅ (Over.map g ⋙ Over.map b) ⋙ Q D :=
  (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (mapComparison g) _ ≪≫
    Functor.associator _ _ _ ≪≫ isoWhiskerLeft _ (mapComparison b) ≪≫
    (Functor.associator _ _ _).symm

private def leftSquare (w : g ≫ b = a ≫ f) : map g ⋙ map b ≅ map a ⋙ map f :=
  Localization.liftNatIso (Q A) (weakEquivalences (Over A))
    (Q A ⋙ (map g ⋙ map b)) (Q A ⋙ (map a ⋙ map f)) _ _
    (compComparison g b ≪≫ isoWhiskerRight (strictSquare w) (Q D) ≪≫
      (compComparison a f).symm)

/-- The comparison of the two composite derived pullbacks. -/
def rightSquare (w : g ≫ b = a ≫ f) :
    pullback f ⋙ pullback a ≅ pullback b ⋙ pullback g :=
  conjugateIsoEquiv ((adj a).comp (adj f)) ((adj g).comp (adj b)) (leftSquare w)

/-- The inverse mate of the derived pullback comparison. -/
def mate (w : g ≫ b = a ≫ f) : pullback a ⋙ map g ⟶ map f ⋙ pullback b :=
  (mateEquiv (adj f) (adj g)).symm (rightSquare w).hom

private theorem mate_eq (w : g ≫ b = a ≫ f) :
    mate w = mateEquiv (adj a) (adj b) (leftSquare w).hom := by
  apply (mateEquiv (adj f) (adj g)).injective
  rw [mate, Equiv.apply_symm_apply, iterated_mateEquiv_conjugateEquiv]
  rfl

private def strictMate (w : g ≫ b = a ≫ f) :
    Over.pullback a ⋙ Over.map g ⟶ Over.map f ⋙ Over.pullback b :=
  mateEquiv (Over.mapPullbackAdj a) (Over.mapPullbackAdj b) (strictSquare w).hom

private theorem strictSquare_app_left (w : g ≫ b = a ≫ f) (Z : Over A) :
    ((strictSquare w).hom.app Z).left = 𝟙 Z.left := by
  simp [strictSquare]

private theorem strictMate_app_isIso (sq : IsPullback g a b f) (Z : Over C) :
    IsIso ((strictMate sq.w).app Z) := by
  have hfst := congrArg Over.Hom.left
    (mateEquiv_counit (Over.mapPullbackAdj a) (Over.mapPullbackAdj b) (strictSquare sq.w).hom Z)
  change ((strictMate sq.w).app Z).left ≫ Limits.pullback.fst (Z.hom ≫ f) b =
    ((strictSquare sq.w).hom.app ((Over.pullback a).obj Z)).left ≫
      Limits.pullback.fst Z.hom a at hfst
  rw [strictSquare_app_left] at hfst
  change _ ≫ _ = 𝟙 (Limits.pullback Z.hom a) ≫ _ at hfst
  rw [Category.id_comp] at hfst
  have hsnd :
      ((strictMate sq.w).app Z).left ≫ Limits.pullback.snd (Z.hom ≫ f) b =
      Limits.pullback.snd Z.hom a ≫ g :=
    Over.w ((strictMate sq.w).app Z)
  have hpb := (IsPullback.of_hasPullback Z.hom a).paste_vert sq.flip
  have heq : ((strictMate sq.w).app Z).left = hpb.isoPullback.hom := by
    apply Limits.pullback.hom_ext
    · change _ ≫ Limits.pullback.fst (Z.hom ≫ f) b = _
      exact hfst.trans hpb.isoPullback_hom_fst.symm
    · change _ ≫ Limits.pullback.snd (Z.hom ≫ f) b = _
      exact hsnd.trans hpb.isoPullback_hom_snd.symm
  have : IsIso ((Over.forget B).map ((strictMate sq.w).app Z)) := by
    change IsIso ((strictMate sq.w).app Z).left
    rw [heq]
    infer_instance
  exact isIso_of_reflects_iso ((strictMate sq.w).app Z) (Over.forget B)

private theorem derivedCounit (j : A ⟶ B) (Z : Over B) :
    (map j).map ((pullbackComparison j).app Z) ≫ (adj j).counit.app ((Q B).obj Z) =
      (mapComparison j).hom.app ((Over.pullback j).obj Z) ≫
        (Q B).map ((Over.mapPullbackAdj j).counit.app Z) := by
  have hc : (Over.mapPullbackAdj j).homEquiv ((Over.pullback j).obj Z) Z
      ((Over.mapPullbackAdj j).counit.app Z) = 𝟙 _ := by
    apply ((Over.mapPullbackAdj j).homEquiv _ _).symm.injective
    rw [Equiv.symm_apply_apply, Adjunction.homEquiv_symm_id]
  have h := (quillen j).derived_homEquiv (Y := Z) ((Over.mapPullbackAdj j).counit.app Z)
  rw [hc] at h
  simp only [CategoryTheory.Functor.map_id, Category.id_comp] at h
  have hi := congrArg ((adj j).homEquiv _ _).symm h
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit] at hi
  exact hi.symm

@[reassoc]
private theorem leftSquare_app (w : g ≫ b = a ≫ f) (Z : Over A) :
    (leftSquare w).hom.app ((Q A).obj Z) ≫
      (map f).map ((mapComparison a).hom.app Z) ≫
      (mapComparison f).hom.app ((Over.map a).obj Z) =
    (map b).map ((mapComparison g).hom.app Z) ≫
      (mapComparison b).hom.app ((Over.map g).obj Z) ≫
        (Q D).map ((strictSquare w).hom.app Z) := by
  have h :
      (leftSquare w).hom.app ((Q A).obj Z) ≫ (compComparison a f).hom.app Z =
      (compComparison g b).hom.app Z ≫ (Q D).map ((strictSquare w).hom.app Z) := by
    simp [leftSquare, Category.assoc]
  simpa [compComparison, Category.assoc] using h

private theorem mate_app (w : g ≫ b = a ≫ f) (Z : Over C) :
    (map g).map ((pullbackComparison a).app Z) ≫ (mate w).app ((Q C).obj Z) ≫
      (pullback b).map ((mapComparison f).hom.app Z) =
    (mapComparison g).hom.app ((Over.pullback a).obj Z) ≫
      (Q B).map ((strictMate w).app Z) ≫
      (pullbackComparison b).app ((Over.map f).obj Z) := by
  -- Compare the transposes, using the strict and derived adjunction counits.
  apply ((adj b).homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
  rw [Adjunction.counit_naturality, mate_eq]
  simp only [Functor.comp_obj]
  rw [reassoc_of% (mateEquiv_counit (adj a) (adj b) (leftSquare w).hom ((Q C).obj Z))]
  rw [derivedCounit]
  have h := (leftSquare w).hom.naturality ((pullbackComparison a).app Z)
  change (map b).map ((map g).map ((pullbackComparison a).app Z)) ≫
      (leftSquare w).hom.app ((pullback a).obj ((Q C).obj Z)) =
    (leftSquare w).hom.app ((Q A).obj ((Over.pullback a).obj Z)) ≫
      (map f).map ((map a).map ((pullbackComparison a).app Z)) at h
  rw [reassoc_of% h]
  rw [← (map f).map_comp_assoc, derivedCounit, (map f).map_comp_assoc]
  have h' := (mapComparison f).hom.naturality ((Over.mapPullbackAdj a).counit.app Z)
  change (map f).map ((Q C).map ((Over.mapPullbackAdj a).counit.app Z)) ≫
      (mapComparison f).hom.app Z =
    (mapComparison f).hom.app ((Over.map a).obj ((Over.pullback a).obj Z)) ≫
      (Q D).map ((Over.map f).map ((Over.mapPullbackAdj a).counit.app Z)) at h'
  rw [h']
  rw [leftSquare_app_assoc]
  have hn := (mapComparison b).hom.naturality ((strictMate w).app Z)
  change (map b).map ((Q B).map ((strictMate w).app Z)) ≫
      (mapComparison b).hom.app ((Over.pullback b).obj ((Over.map f).obj Z)) =
    (mapComparison b).hom.app ((Over.map g).obj ((Over.pullback a).obj Z)) ≫
      (Q D).map ((Over.map b).map ((strictMate w).app Z)) at hn
  rw [reassoc_of% hn]
  simp only [← Functor.map_comp]
  rw [strictMate, mateEquiv_counit]

private theorem isIso_pullbackComparison_of_smooth (j : A ⟶ B) (hj : IsSmooth j) :
    IsIso (pullbackComparison j) := by
  apply Functor.isIso_of_isRightDerivedFunctor_of_inverts (W := weakEquivalences (Over B))
    (pullback j) (pullbackComparison j)
  intro U V k hk
  rw [sliceWeakEquivalences] at hk
  have sq : IsPullback (𝟙 A) j j (𝟙 B) := IsPullback.of_horiz_isIso ⟨by simp⟩
  have hs := (isSmooth_iff_preservesContravariantHEquivalences j).1 hj sq k hk
  apply Localization.inverts (Q A) (weakEquivalences (Over A))
  rw [sliceWeakEquivalences]
  exact hs

private theorem isIso_mate_of_smooth_verticals (sq : IsPullback g a b f)
    (ha : IsSmooth a) (hb : IsSmooth b) : IsIso (mate sq.w) := by
  have := isIso_pullbackComparison_of_smooth a ha
  have := isIso_pullbackComparison_of_smooth b hb
  rw [NatTrans.isIso_iff_isIso_app]
  intro W
  let := Localization.essSurj (Q C) (weakEquivalences (Over C))
  let Z := (Q C).objPreimage W
  rw [← NatTrans.isIso_app_iff_of_iso (mate sq.w) ((Q C).objObjPreimageIso W)]
  have := strictMate_app_isIso sq Z
  have hi :
      IsIso ((map g).map ((pullbackComparison a).app Z) ≫ (mate sq.w).app ((Q C).obj Z) ≫
        (pullback b).map ((mapComparison f).hom.app Z)) := by
    rw [mate_app]
    infer_instance
  exact (isIso_comp_right_iff _ _).1 ((isIso_comp_left_iff _ _).1 hi)

private instance isFibrant_mkId (S : SSet.{u}) : IsFibrant (Over.mk (𝟙 S)) :=
  (isFibrant_iff_of_isTerminal (𝟙 _) Over.mkIdTerminal).2 inferInstance

private def terminalPullbackIso (j : A ⟶ B) :
    (Over.pullback j).obj (Over.mk (𝟙 B)) ≅ Over.mk (𝟙 A) :=
  ((Over.mkIdTerminal (X := B)).isTerminalObj (Over.pullback j)).uniqueUpToIso Over.mkIdTerminal

private theorem isRightAnodyne_of_isIso_mate (sq : IsPullback g a b f)
    (hf : IsRightAnodyne f) (hmate : IsIso (mate sq.w)) : IsRightAnodyne g := by
  -- Both terminal slice objects are fibrant. The right anodyne map gives
  -- a weak equivalence from the postcomposition of Z to T.
  let Z : Over C := Over.mk (𝟙 C)
  let T : Over D := Over.mk (𝟙 D)
  let m : (Over.map f).obj Z ⟶ T := Over.mkIdTerminal.from _
  let e : (Over.map f).obj Z ≅ Over.mk f := Over.isoMk (Iso.refl _) (by simp [Z])
  let m₀ : Over.mk f ⟶ Over.mk (𝟙 D) := Over.homMk f (Category.comp_id f)
  have hm : m = e.hom ≫ m₀ :=
    Over.mkIdTerminal.hom_ext _ _
  have hft := (isRightAnodyne_iff_contravariantTrivialCofibration_over_target f).1 hf
  have : Mono f := (contravariantCofibrations_iff _).1 hft.1
  have hmf : IsIso ((Q D).map m) := by
    rw [hm, CategoryTheory.Functor.map_comp]
    have : IsIso ((Q D).map m₀) := by
      apply Localization.inverts (Q D) (weakEquivalences (Over D))
      rw [sliceWeakEquivalences]
      exact hft.2
    infer_instance
  have hZ : IsIso ((pullbackComparison a).app Z) :=
    (quillen a).isIso_rightComparison Z
  have hT : IsIso ((pullbackComparison b).app T) :=
    (quillen b).isIso_rightComparison T
  have : IsIso (mate sq.w) := hmate
  -- Invertibility of the mate makes the right comparison at the
  -- postcomposition invertible as well.
  have hbZ : IsIso ((pullbackComparison b).app ((Over.map f).obj Z)) := by
    have := strictMate_app_isIso sq Z
    have hi :
        IsIso ((mapComparison g).hom.app ((Over.pullback a).obj Z) ≫
          (Q B).map ((strictMate sq.w).app Z) ≫
          (pullbackComparison b).app ((Over.map f).obj Z)) := by
      rw [← mate_app]
      infer_instance
    exact (isIso_comp_left_iff _ _).1 ((isIso_comp_left_iff _ _).1 hi)
  have hmPullback : IsIso ((Q B).map ((Over.pullback b).map m)) := by
    have hh := (pullbackComparison b).naturality m
    change (Q B).map ((Over.pullback b).map m) ≫ (pullbackComparison b).app T =
      (pullbackComparison b).app ((Over.map f).obj Z) ≫ (pullback b).map ((Q D).map m) at hh
    refine (isIso_comp_right_iff _ ((pullbackComparison b).app T)).1 ?_
    rw [hh]
    infer_instance
  let e' : (Over.map g).obj (Over.mk (𝟙 A)) ≅ Over.mk g :=
    Over.isoMk (Iso.refl _) (by simp)
  have := strictMate_app_isIso sq Z
  let eZ : Over.mk g ≅ (Over.pullback b).obj ((Over.map f).obj Z) :=
    e'.symm ≪≫ (Over.map g).mapIso (terminalPullbackIso a).symm ≪≫
      asIso ((strictMate sq.w).app Z)
  have he : (Over.homMk g (Category.comp_id g) : Over.mk g ⟶ Over.mk (𝟙 B)) =
      eZ.hom ≫ (Over.pullback b).map m ≫ (terminalPullbackIso b).hom :=
    Over.mkIdTerminal.hom_ext _ _
  apply (isRightAnodyne_iff_contravariantTrivialCofibration_over_target g).2
  refine ⟨(contravariantCofibrations_iff _).2 (sq.mono_fst_of_mono), ?_⟩
  rw [← sliceWeakEquivalences, ← weakEquivalence_iff, weakEquivalence_iff_localization_isIso]
  rw [he]
  simp only [CategoryTheory.Functor.map_comp]
  infer_instance

end

end SmoothDerivedBaseChange

open SmoothDerivedBaseChange in
/-- HTT Proposition 4.1.2.11. Smoothness is equivalent to invertibility of the
derived Beck–Chevalley mate for every Cartesian rectangle over the map. -/
theorem isSmooth_iff_isIso_derivedBaseChangeMate {X Y : SSet.{u}} (p : X ⟶ Y) :
    IsSmooth p ↔
      ∀ ⦃A B C D : SSet.{u}⦄ ⦃g : A ⟶ B⦄ ⦃a : A ⟶ C⦄ ⦃b : B ⟶ D⦄ ⦃f : C ⟶ D⦄
        ⦃h : B ⟶ X⦄ ⦃k : D ⟶ Y⦄ (sq : IsPullback g a b f),
        IsPullback h b p k → IsIso (mate sq.w) := by
  refine ⟨fun hp _ _ _ _ _ _ _ _ _ _ sq sq' ↦
    isIso_mate_of_smooth_verticals sq (IsSmooth.of_isPullback (sq.paste_horiz sq') hp)
      (IsSmooth.of_isPullback sq' hp), ?_⟩
  intro hh A B i hi
  let g := ((Over.pullback p).map i).left
  have sq' := (IsPullback.of_hasPullback B.hom p).flip
  have hw : g ≫ Limits.pullback.fst B.hom p = Limits.pullback.fst A.hom p ≫ i.left := by
    simp [g]
  have hcomp : g ≫ Limits.pullback.snd B.hom p = Limits.pullback.snd A.hom p := by
    simp [g]
  have sq : IsPullback g (Limits.pullback.fst A.hom p) (Limits.pullback.fst B.hom p) i.left := by
    apply IsPullback.of_right _ hw sq'
    rw [hcomp, Over.w i]
    exact (IsPullback.of_hasPullback A.hom p).flip
  exact isRightAnodyne_of_isIso_mate sq hi (hh sq sq')

end HigherToposTheory
