module

public import HigherToposTheory.Chapter3.SmallLeftFibrationClassification
public import HigherToposTheory.Chapter4.ClassifiedLeftFibrationLimits
public import HigherToposTheory.Chapter4.SpacesLimitExistence
public import LeanFormalizations.Quasicategories.SectionSpaceLimits

import HigherToposTheory.Chapter2.CovariantPerfectness
import HigherToposTheory.Chapter2.CovariantQuillenBaseChange
import HigherToposTheory.Chapter4.GeometricUniverseLift
import all HigherToposTheory.Chapter4.ClassifiedLeftFibrationLimits
import LeanFormalizations.Quasicategories.FilteredUniverseJoin
import all LeanFormalizations.Quasicategories.CofinalComposition
import LeanFormalizations.Quasicategories.FilteredUniverse
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
import all LeanFormalizations.Quasicategories.KanHomotopyInverse
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import all LeanFormalizations.Quasicategories.OneSidedFibrationFiberwiseEquivalence
import Mathlib.Tactic.TFAE

/-!
# Relative covariant equivalences and restriction of limits

[HTT Lemma 5.1.5.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=344),
April 2017, printed p. 326. The fixed-base criterion uses sections
into left fibrations. The spaces test lifts the original shapes by
one universe, preserving their relative left cones and the actual
base and apex maps of a limiting cone. This is the covariant
statement used in dual form in Lemma 5.1.5.5.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories.KanHomotopyCategory (classOf classOf_comp classOf_eq_iff_homotopy
  isIso_classOf_iff_hasSimplicialHomotopyInverse)

universe u v

namespace HigherToposTheory.CovariantLimitRestriction

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The actual family of sections over a fixed base, as a contravariant
functor to the Kan homotopy category. -/
abbrev sectionClassFunctor {S E : SSet.{u}} (p : E ⟶ S) :=
  sectionSpaceFunctor p ⋙ toKanHomotopyCategory

/-- This test restricts sections along the supplied map of diagrams
over the same base. -/
def IsSectionEquivalence {S : SSet.{u}} {P Q : Over S} (f : P ⟶ Q) : Prop :=
  ∀ ⦃E : SSet.{u}⦄ (p : E ⟶ S), leftFibrations p → IsIso ((sectionClassFunctor p).map f.op)

private theorem isIso_sectionClassMap_iff {S E : SSet.{u}} (p : E ⟶ S) (hp : leftFibrations p)
    {P Q : Over S} (f : P ⟶ Q) :
    IsIso ((sectionClassFunctor p).map f.op) ↔
      HasSimplicialHomotopyInverse ((sectionSpaceFunctor p).map f.op) := by
  let : (sectionSpace p P.hom).KanComplex := kanComplex_sectionSpace_left hp _
  let : (sectionSpace p Q.hom).KanComplex := kanComplex_sectionSpace_left hp _
  exact isIso_toKanHomotopyCategory_map_iff_of_kan
    (X := sectionSpace p Q.hom) (Y := sectionSpace p P.hom) _

/-- On maps given as literal triangles, the test uses ordinary
restriction on the original section spaces. -/
theorem isSectionEquivalence_homMk_iff {A B S : SSet.{u}} (f : A ⟶ B) (b : B ⟶ S) :
    IsSectionEquivalence (Over.homMk f rfl : Over.mk (f ≫ b) ⟶ Over.mk b) ↔
      ∀ ⦃E : SSet.{u}⦄ (p : E ⟶ S), leftFibrations p →
        HasSimplicialHomotopyInverse (sectionSpaceRestriction f p b) := by
  have test {E : SSet.{u}} (p : E ⟶ S) (hp : leftFibrations p) :
      IsIso ((sectionClassFunctor p).map (Over.homMk f rfl :
        Over.mk (f ≫ b) ⟶ Over.mk b).op) ↔ HasSimplicialHomotopyInverse (sectionSpaceRestriction f p b) := by
    rw [isIso_sectionClassMap_iff p hp]
    change HasSimplicialHomotopyInverse (sectionSpaceRestriction f p b ≫ eqToHom _) ↔ _
    simp
  exact ⟨fun h E p hp ↦ (test p hp).1 (h p hp), fun h E p hp ↦ (test p hp).2 (h p hp)⟩

private theorem isSectionEquivalence_of_isLeftCofinal {S : SSet.{u}} {P Q : Over S}
    (f : P ⟶ Q) (hf : IsLeftCofinal f.left) : IsSectionEquivalence f := by
  intro E p hp
  rw [isIso_sectionClassMap_iff p hp]
  have h := hf.hasSimplicialHomotopyInverse_restriction hp Q.hom
  let e := eqToIso (congrArg (sectionSpace p) (Over.w f))
  change HasSimplicialHomotopyInverse (sectionSpaceRestriction f.left p Q.hom ≫ e.hom)
  let : (sectionSpace p (f.left ≫ Q.hom)).KanComplex := kanComplex_sectionSpace_left hp _
  let : (sectionSpace p Q.hom).KanComplex := kanComplex_sectionSpace_left hp _
  let : (sectionSpace p P.hom).KanComplex := kanComplex_sectionSpace_left hp _
  apply (isIso_toKanHomotopyCategory_map_iff_of_kan
    (X := sectionSpace p Q.hom) (Y := sectionSpace p P.hom) _).1
  let : IsIso (toKanHomotopyCategory.map (sectionSpaceRestriction f.left p Q.hom)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 h
  change IsIso (toKanHomotopyCategory.map
    (sectionSpaceRestriction f.left p Q.hom ≫ e.hom))
  rw [Functor.map_comp]
  infer_instance

private theorem sectionEquivalence_modelComparison {S : SSet.{u}} {P Q P' Q' : Over S}
    {f : P ⟶ Q} {f' : P' ⟶ Q'} {i : P ⟶ P'} {j : Q ⟶ Q'} (sq : i ≫ f' = f ≫ j)
    (hi : IsSectionEquivalence i) (hj : IsSectionEquivalence j) :
    IsSectionEquivalence f ↔ IsSectionEquivalence f' := by
  have test {E : SSet.{u}} (p : E ⟶ S) (hp : leftFibrations p) :
      IsIso ((sectionClassFunctor p).map f.op) ↔ IsIso ((sectionClassFunctor p).map f'.op) := by
    let L := sectionClassFunctor p
    let : IsIso (L.map i.op) := hi p hp
    let : IsIso (L.map j.op) := hj p hp
    have he : L.map f'.op ≫ L.map i.op = L.map j.op ≫ L.map f.op := by
      rw [← L.map_comp, ← L.map_comp, ← op_comp, ← op_comp, sq]
    constructor <;> intro h
    · let : IsIso (L.map f.op) := h
      have : IsIso (L.map f'.op ≫ L.map i.op) := he.symm ▸ IsIso.comp_isIso
      exact IsIso.of_isIso_comp_right _ (L.map i.op)
    · let : IsIso (L.map f'.op) := h
      have : IsIso (L.map j.op ≫ L.map f.op) := he ▸ IsIso.comp_isIso
      exact IsIso.of_isIso_comp_left (L.map j.op) _
  exact ⟨fun h E p hp ↦ (test p hp).1 (h p hp), fun h E p hp ↦ (test p hp).2 (h p hp)⟩

private theorem covariantEquivalence_modelComparison {S : SSet.{u}} {P Q P' Q' : Over S}
    {f : P ⟶ Q} {f' : P' ⟶ Q'} {i : P ⟶ P'} {j : Q ⟶ Q'} (sq : i ≫ f' = f ≫ j)
    (hi : covariantHEquivalences S i) (hj : covariantHEquivalences S j) :
    covariantHEquivalences S f ↔ covariantHEquivalences S f' := by
  let W := covariantHEquivalences S
  let : W.HasTwoOutOfThreeProperty := (isPerfectMorphismClass_covariantHEquivalences S).twoOutOfThree
  constructor <;> intro h
  · apply W.of_precomp _ _ hi
    rw [sq]
    exact W.comp_mem _ _ h hj
  · apply W.of_postcomp _ _ hj
    rw [← sq]
    exact W.comp_mem _ _ hi h

private theorem isSectionEquivalence_of_leftFibrations {S : SSet.{u}} {P Q : Over S}
    (f : P ⟶ Q) (hp : leftFibrations P.hom) (hq : leftFibrations Q.hom)
    (hf : covariantHEquivalences S f) : IsSectionEquivalence f := by
  have hv (v : (Δ[0] : SSet.{u}) ⟶ S) :
      IsIso (toKanHomotopyCategory.map ((Over.pullback v).map f).left) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      ((covariantHEquivalences_iff_geometric_vertexFibres f hp hq).1 hf v)
  obtain ⟨M, a, q, fac, _, ha, hq⟩ := factors_leftFibration_comparison f hp hq hv
  apply isSectionEquivalence_of_isLeftCofinal f
  rw [← fac, Over.comp_left]
  exact (isLeftCofinal_of_leftAnodyne ha).comp (isLeftCofinal_of_rlp_monomorphisms hq)

private theorem withLeftFibrationComparison {S : SSet.{u}} {P Q : Over S} (f : P ⟶ Q) :
    ∃ (P' Q' : Over S) (a : P ⟶ P') (b : Q ⟶ Q') (g : P' ⟶ Q'),
      leftFibrations P'.hom ∧ leftFibrations Q'.hom ∧ leftAnodyneExtensions a.left ∧
        leftAnodyneExtensions b.left ∧ a ≫ g = f ≫ b := by
  let D := functorialFactorizationData leftAnodyneExtensions.{u} leftFibrations.{u}
  let F := D.factorizationData P.hom
  let G := D.factorizationData Q.hom
  let P' := Over.mk F.p
  let Q' := Over.mk G.p
  let a : P ⟶ P' := Over.homMk F.i F.fac
  let b : Q ⟶ Q' := Over.homMk G.i G.fac
  let φ : Arrow.mk P.hom ⟶ Arrow.mk Q.hom := Arrow.homMk f.left (𝟙 S) (by simp)
  let g : P' ⟶ Q' := Over.homMk (D.mapZ φ) (by
    change D.mapZ φ ≫ G.p = F.p
    rw [FunctorialFactorizationData.mapZ_p]
    exact Category.comp_id _)
  exact ⟨P', Q', a, b, g, F.hp, G.hp, F.hi, G.hi, Over.OverMorphism.ext (D.i_mapZ φ)⟩

private theorem of_fibrantComparisons {S : SSet.{u}} {P Q : Over S} (f : P ⟶ Q)
    (h : ∀ {P' Q' : Over S} (g : P' ⟶ Q'), leftFibrations P'.hom → leftFibrations Q'.hom →
      (covariantHEquivalences S g ↔ IsSectionEquivalence g)) :
    covariantHEquivalences S f ↔ IsSectionEquivalence f := by
  obtain ⟨P', Q', a, b, g, hp, hq, ha', hb', natural⟩ := withLeftFibrationComparison f
  have ha := covariantHEquivalences_of_isLeftAnodyne a ((isLeftAnodyne_iff_leftAnodyneExtensions _).2 ha')
  have hb := covariantHEquivalences_of_isLeftAnodyne b ((isLeftAnodyne_iff_leftAnodyneExtensions _).2 hb')
  have has := isSectionEquivalence_of_isLeftCofinal a (isLeftCofinal_of_leftAnodyne ha')
  have hbs := isSectionEquivalence_of_isLeftCofinal b (isLeftCofinal_of_leftAnodyne hb')
  exact (covariantEquivalence_modelComparison natural ha hb).trans
    ((h g hp hq).trans (sectionEquivalence_modelComparison natural has hbs).symm)

private abbrev point : SSet.{u} := Δ[0]

private abbrev toPoint (A : SSet.{u}) : A ⟶ point.{u} :=
  stdSimplex.isTerminalObj₀.from A

private def pointFamilyEquiv {S : SSet.{u}} (P Q : Over S) :
    (P ⟶ Q) ≃ (point.{u} ⟶ sectionSpace Q.hom P.hom) where
  toFun f := (sectionSpaceHomEquiv Q.hom P.hom point).symm
    ⟨fst P.left point ≫ f.left, by rw [Category.assoc, f.w]⟩
  invFun a := Over.homMk
    (lift (𝟙 P.left) (toPoint P.left) ≫ (sectionSpaceHomEquiv Q.hom P.hom point a).val)
    (by rw [Category.assoc, (sectionSpaceHomEquiv Q.hom P.hom point a).property,
      CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp])
  left_inv f := by
    apply Over.OverMorphism.ext
    change lift (𝟙 P.left) (toPoint P.left) ≫
      (sectionSpaceHomEquiv Q.hom P.hom point _).val = f.left
    rw [Equiv.apply_symm_apply, ← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
  right_inv a := by
    apply (sectionSpaceHomEquiv Q.hom P.hom point).injective
    apply Subtype.ext
    dsimp only
    rw [Equiv.apply_symm_apply]
    change fst P.left point ≫ lift (𝟙 P.left) (toPoint P.left) ≫ _ = _
    rw [← Category.assoc]
    have h : fst P.left point ≫ lift (𝟙 P.left) (toPoint P.left) = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [h, Category.id_comp]

private theorem pointFamilyEquiv_precomp {S : SSet.{u}} {P Q R : Over S}
    (f : P ⟶ Q) (g : Q ⟶ R) :
    pointFamilyEquiv P R (f ≫ g) =
      pointFamilyEquiv Q R g ≫ (sectionSpaceFunctor R.hom).map f.op := by
  apply (sectionSpaceHomEquiv R.hom P.hom point).injective
  apply Subtype.ext
  rw [sectionSpaceHomEquiv_comp_map]
  simp only [pointFamilyEquiv, Equiv.coe_fn_mk, Equiv.apply_symm_apply, Over.comp_left,
    CartesianMonoidalCategory.whiskerRight_fst_assoc]

private theorem pointFamilyEquiv_postcomp {S : SSet.{u}} {P Q R : Over S}
    (f : P ⟶ Q) (g : Q ⟶ R) :
    pointFamilyEquiv P R (f ≫ g) =
      pointFamilyEquiv P Q f ≫ sectionSpacePostcompose Q.hom R.hom g.left g.w P.hom := by
  apply (sectionSpaceHomEquiv R.hom P.hom point).injective
  apply Subtype.ext
  rw [sectionSpaceHomEquiv_comp_postcompose]
  simp only [pointFamilyEquiv, Equiv.coe_fn_mk, Equiv.apply_symm_apply, Over.comp_left,
    Category.assoc]

private theorem homotopicOver_of_pointFamilyHomotopy {S : SSet.{u}} {P Q : Over S}
    {f g : P ⟶ Q} (h : SSet.Homotopy (pointFamilyEquiv P Q f) (pointFamilyEquiv P Q g)) :
    SimplicialHomotopicOver f g := by
  let t : Δ[1] ⟶ point.{u} ⊗ (Δ[1] : SSet.{u}) := lift (toPoint _) (𝟙 _)
  let k := t ≫ h.h
  have hδ (i : Fin 2) :
      stdSimplex.δ i ≫ t = (lift (𝟙 point.{u}) (stdSimplex.δ i)) := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp [t]
  have h₀ : stdSimplex.δ (1 : Fin 2) ≫ k = pointFamilyEquiv P Q f := by
    rw [← Category.assoc, hδ, stdSimplex.δ_one_eq_const]
    exact h.h₀
  have h₁ : stdSimplex.δ (0 : Fin 2) ≫ k = pointFamilyEquiv P Q g := by
    rw [← Category.assoc, hδ, stdSimplex.δ_zero_eq_const]
    exact h.h₁
  let H := sectionSpaceHomEquiv Q.hom P.hom Δ[1] k
  refine ⟨simplicialHomotopyOfCylinder H.val ?_ ?_, H.property⟩
  · have he := sectionSpaceHomEquiv_comp_parameter Q.hom P.hom k (stdSimplex.δ (1 : Fin 2))
    rw [h₀, whiskerLeft_δ_source] at he
    have he' := congrArg (lift (𝟙 P.left) (toPoint P.left) ≫ ·) he
    simpa only [pointFamilyEquiv, Equiv.coe_fn_mk, Equiv.apply_symm_apply, ← Category.assoc,
      CartesianMonoidalCategory.lift_fst, Category.id_comp, H] using he'.symm
  · have he := sectionSpaceHomEquiv_comp_parameter Q.hom P.hom k (stdSimplex.δ (0 : Fin 2))
    rw [h₁, whiskerLeft_δ_target] at he
    have he' := congrArg (lift (𝟙 P.left) (toPoint P.left) ≫ ·) he
    simpa only [pointFamilyEquiv, Equiv.coe_fn_mk, Equiv.apply_symm_apply, ← Category.assoc,
      CartesianMonoidalCategory.lift_fst, Category.id_comp, H] using he'.symm

private abbrev probeKan {S : SSet.{u}} (P Q : Over S) (hq : leftFibrations Q.hom) :
    KanHomotopyCategory.{u} := ⟨sectionSpace Q.hom P.hom, kanComplex_sectionSpace_left hq _⟩

private abbrev pointKan : KanHomotopyCategory.{u} :=
  ⟨point.{u}, kanComplex_standardPoint⟩

private abbrev familyClass {S : SSet.{u}} {P Q : Over S} (hq : leftFibrations Q.hom)
    (f : P ⟶ Q) : pointKan.{u} ⟶ probeKan P Q hq :=
  classOf (pointFamilyEquiv P Q f)

private theorem homotopicOver_of_familyClass_eq {S : SSet.{u}} {P Q : Over S} (hq : leftFibrations Q.hom)
    {f g : P ⟶ Q} (h : familyClass hq f = familyClass hq g) : SimplicialHomotopicOver f g := by
  obtain ⟨H⟩ := (classOf_eq_iff_homotopy _ _).1 h
  exact homotopicOver_of_pointFamilyHomotopy H

private theorem sliceInverse_of_isSectionEquivalence {S : SSet.{u}} {P Q : Over S}
    (f : P ⟶ Q) (hp : leftFibrations P.hom) (hq : leftFibrations Q.hom)
    (hPtest : IsIso ((sectionClassFunctor P.hom).map f.op))
    (hQtest : IsIso ((sectionClassFunctor Q.hom).map f.op)) : HasSimplicialHomotopyInverseOver f := by
  let l : probeKan Q P hp ⟶ probeKan P P hp := classOf ((sectionSpaceFunctor P.hom).map f.op)
  let m : probeKan Q Q hq ⟶ probeKan P Q hq := classOf ((sectionSpaceFunctor Q.hom).map f.op)
  let : IsIso l := (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
    ((isIso_sectionClassMap_iff P.hom hp f).1 hPtest)
  let : IsIso m := (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
    ((isIso_sectionClassMap_iff Q.hom hq f).1 hQtest)
  obtain ⟨s, hs⟩ := Quot.mk_surjective (familyClass hp (𝟙 P) ≫ inv l)
  let r := (pointFamilyEquiv Q P).symm s
  have hr : familyClass hp r = familyClass hp (𝟙 P) ≫ inv l := by
    change classOf (X := pointKan) (Y := probeKan Q P hp)
      (pointFamilyEquiv Q P ((pointFamilyEquiv Q P).symm s)) = _
    rw [Equiv.apply_symm_apply]
    exact hs
  have hP : familyClass hp (f ≫ r) = familyClass hp (𝟙 P) := by
    change classOf (X := pointKan) (Y := probeKan P P hp) (pointFamilyEquiv P P (f ≫ r)) = _
    rw [pointFamilyEquiv_precomp, classOf_comp (Y := probeKan Q P hp)]
    change familyClass hp r ≫ l = _
    rw [hr, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  refine ⟨r, homotopicOver_of_familyClass_eq hp hP, homotopicOver_of_familyClass_eq hq ?_⟩
  apply (cancel_mono m).1
  change classOf (X := pointKan) (Y := probeKan Q Q hq) (pointFamilyEquiv Q Q (r ≫ f)) ≫ m =
    classOf (X := pointKan) (Y := probeKan Q Q hq) (pointFamilyEquiv Q Q (𝟙 Q)) ≫ m
  rw [← classOf_comp, ← classOf_comp, ← pointFamilyEquiv_precomp, ← pointFamilyEquiv_precomp,
    Category.comp_id, ← Category.assoc]
  change familyClass hq ((f ≫ r) ≫ f) = familyClass hq f
  have post (k : P ⟶ P) : familyClass hq (k ≫ f) =
      familyClass hp k ≫ classOf (Y := probeKan P Q hq)
        (sectionSpacePostcompose P.hom Q.hom f.left f.w P.hom) := by
    change classOf (X := pointKan) (Y := probeKan P Q hq) (pointFamilyEquiv P Q (k ≫ f)) = _
    rw [pointFamilyEquiv_postcomp]
    exact classOf_comp (Y := probeKan P P hp) _ _
  conv_rhs => rw [← Category.id_comp f]
  rw [post, post, hP]

/-- A map over a fixed base is a covariant equivalence if and only if
precomposition induces an equivalence on the sections of every left
fibration over that base. -/
theorem covariantHEquivalences_iff_isSectionEquivalence {S : SSet.{u}} {P Q : Over S}
    (f : P ⟶ Q) : covariantHEquivalences S f ↔ IsSectionEquivalence f := by
  apply of_fibrantComparisons f
  intro P' Q' g hp hq
  refine ⟨isSectionEquivalence_of_leftFibrations g hp hq, fun h ↦ ?_⟩
  obtain ⟨r, hr, hs⟩ := sliceInverse_of_isSectionEquivalence g hp hq
    (h P'.hom hp) (h Q'.hom hq)
  refine (covariantHEquivalences_iff_geometric_vertexFibres g hp hq).2 fun v ↦ ?_
  apply simplicialGeometricWeakEquivalences_of_homotopyInverse
  obtain ⟨H, _⟩ := hr.baseChange v
  obtain ⟨K, _⟩ := hs.baseChange v
  have hP : (Over.pullback v).map (𝟙 P') = 𝟙 _ := (Over.pullback v).map_id _
  have hQ : (Over.pullback v).map (𝟙 Q') = 𝟙 _ := (Over.pullback v).map_id _
  rw [Functor.map_comp, Over.comp_left, hP, Over.id_left] at H
  rw [Functor.map_comp, Over.comp_left, hQ, Over.id_left] at K
  exact ⟨((Over.pullback v).map r).left, ⟨H⟩, ⟨K⟩⟩

/-- Restrict a cone along the supplied map of bases. The map of cones
is the identity on the cone point. -/
abbrev restrictLimitCone {A B C : SSet.{u}} (f : A ⟶ B)
    (q : simplicialLeftCone B ⟶ C) :=
  simplicialLeftConeFunctor.map f ≫ q

@[reassoc]
theorem restrictLimitCone_diagram {A B C : SSet.{u}} (f : A ⟶ B)
    (q : simplicialLeftCone B ⟶ C) :
    simplicialLeftConeDiagram.app A ≫ restrictLimitCone f q =
      f ≫ simplicialLeftConeDiagram.app B ≫ q := by
  rw [← Category.assoc, ← simplicialLeftConeDiagram.naturality f, Functor.id_map, Category.assoc]

@[reassoc]
theorem restrictLimitCone_apex {A B C : SSet.{u}} (f : A ⟶ B)
    (q : simplicialLeftCone B ⟶ C) :
    simplicialLeftConePoint.app A ≫ restrictLimitCone f q = simplicialLeftConePoint.app B ≫ q := by
  rw [← Category.assoc, ← simplicialLeftConePoint.naturality f]
  change ((𝟙 (Δ[0] : SSet.{u})) ≫ simplicialLeftConePoint.app B) ≫ q = _
  rw [Category.id_comp]

private theorem isLeftCofinal_leftConeMap {A B : SSet.{u}} (f : A ⟶ B) :
    IsLeftCofinal (simplicialLeftConeFunctor.map f) := by
  have h : leftAnodyneExtensions (simplicialLeftConePoint.app A) :=
    leftAnodyneExtensions_simplicialJoinInl_point A
  apply (isLeftCofinal_comp_iff_of_leftAnodyne h _).1
  rw [← simplicialLeftConePoint.naturality f]
  change IsLeftCofinal (𝟙 (Δ[0] : SSet.{u}) ≫ simplicialLeftConePoint.app B)
  rw [Category.id_comp]
  exact isLeftCofinal_of_leftAnodyne (leftAnodyneExtensions_simplicialJoinInl_point B)

private theorem isIso_sectionClassMap_iff_restriction {S E : SSet.{u}} (p : E ⟶ S)
    (hp : leftFibrations p) {P Q : Over S} (f : P ⟶ Q) :
    IsIso ((sectionClassFunctor p).map f.op) ↔
      HasSimplicialHomotopyInverse (sectionSpaceRestriction f.left p Q.hom) := by
  let e := eqToIso (congrArg (sectionSpace p) (Over.w f))
  change IsIso (toKanHomotopyCategory.map (sectionSpaceRestriction f.left p Q.hom ≫ e.hom)) ↔ _
  rw [Functor.map_comp, isIso_comp_right_iff]
  let : (sectionSpace p Q.hom).KanComplex := kanComplex_sectionSpace_left hp _
  let : (sectionSpace p (f.left ≫ Q.hom)).KanComplex := kanComplex_sectionSpace_left hp _
  exact isIso_toKanHomotopyCategory_map_iff_of_kan _

private theorem isIso_sectionClassMap_limit_iff {A B C : SSet.{u}}
    (f : A ⟶ B) (b : B ⟶ C) (q : simplicialLeftCone B ⟶ C)
    (h : simplicialLeftConeDiagram.app B ≫ q = b)
    (hf : covariantHEquivalences C (Over.homMk f rfl : Over.mk (f ≫ b) ⟶ Over.mk b))
    {E : SSet.{u}} (p : E ⟶ C) (hp : leftFibrations p) :
    HasSimplicialHomotopyInverse (sectionSpaceRestriction (simplicialLeftConeDiagram.app B) p q) ↔
      HasSimplicialHomotopyInverse
        (sectionSpaceRestriction (simplicialLeftConeDiagram.app A) p (restrictLimitCone f q)) := by
  let X := Over.mk (f ≫ b)
  let Y := Over.mk b
  let X' := Over.mk (restrictLimitCone f q)
  let Y' := Over.mk q
  let i : X ⟶ X' := Over.homMk (simplicialLeftConeDiagram.app A) (by
    change simplicialLeftConeDiagram.app A ≫ restrictLimitCone f q = f ≫ b
    rw [restrictLimitCone_diagram, h])
  let j : Y ⟶ Y' := Over.homMk (simplicialLeftConeDiagram.app B) h
  let g : X ⟶ Y := Over.homMk f rfl
  let g' : X' ⟶ Y' := Over.homMk (simplicialLeftConeFunctor.map f) rfl
  have sq : i ≫ g' = g ≫ j := by
    apply Over.OverMorphism.ext
    exact (simplicialLeftConeDiagram.naturality f).symm
  let L := sectionClassFunctor p
  let : IsIso (L.map g.op) := (covariantHEquivalences_iff_isSectionEquivalence g).1 hf p hp
  let : IsIso (L.map g'.op) := isSectionEquivalence_of_isLeftCofinal g'
    (isLeftCofinal_leftConeMap f) p hp
  have he : L.map g'.op ≫ L.map i.op = L.map j.op ≫ L.map g.op := by
    rw [← L.map_comp, ← L.map_comp, ← op_comp, ← op_comp, sq]
  have test : IsIso (L.map j.op) ↔ IsIso (L.map i.op) := by
    rw [← isIso_comp_left_iff (L.map g'.op), he, isIso_comp_right_iff]
  exact (isIso_sectionClassMap_iff_restriction p hp j).symm.trans
    (test.trans (isIso_sectionClassMap_iff_restriction p hp i))

/-- A covariant equivalence over the original base preserves the
original limiting cone into every quasicategory. -/
theorem isLimitDiagram_restrict_of_covariantHEquivalences {A B S C : SSet.{u}} [C.Quasicategory]
    (f : A ⟶ B) (b : B ⟶ S) (p : S ⟶ C)
    (hf : covariantHEquivalences S (Over.homMk f rfl : Over.mk (f ≫ b) ⟶ Over.mk b))
    (q : simplicialLeftCone B ⟶ C)
    (h : simplicialLeftConeDiagram.app B ≫ q = b ≫ p) (hq : IsLimitDiagram q) :
    IsLimitDiagram (restrictLimitCone f q) := by
  have hmap : covariantHEquivalences C
      (Over.homMk f rfl : Over.mk (f ≫ (b ≫ p)) ⟶ Over.mk (b ≫ p)) := by
    let e : (Over.map p).obj (Over.mk (f ≫ b)) ≅ Over.mk (f ≫ (b ≫ p)) :=
      Over.isoMk (Iso.refl _) (by simp [Category.assoc])
    let j := (Over.map p).map (Over.homMk f rfl : Over.mk (f ≫ b) ⟶ Over.mk b)
    have hj := covariantHEquivalences_over_map p _ hf
    have eq : e.hom ≫ (Over.homMk f rfl : Over.mk (f ≫ (b ≫ p)) ⟶ Over.mk (b ≫ p)) = j := by
      apply Over.OverMorphism.ext
      exact Category.id_comp _
    let W := covariantHEquivalences C
    let : W.HasTwoOutOfThreeProperty := (isPerfectMorphismClass_covariantHEquivalences C).twoOutOfThree
    have hiso : W e.hom := covariantHEquivalences_of_rlp_monomorphisms e.hom (rlp_of_isIso _ _)
    apply W.of_precomp _ _ hiso
    rwa [eq]
  apply (isLimitDiagram_iff_representableSectionRestriction _).2
  intro y
  let r := simplicialUndercategoryProjection (SSet.const y : Δ[0] ⟶ C)
  have hr : leftFibrations r := (isLeftFibration_iff_leftFibrations r).1
    (isLeftFibration_simplicialUndercategoryProjection _)
  exact (isIso_sectionClassMap_limit_iff f (b ≫ p) q h hmap r hr).1
    ((isLimitDiagram_iff_representableSectionRestriction q).1 hq y)

private abbrev U : SSet.{u} ⥤ SSet.{max u v} := SSet.uliftFunctor.{v,u}

private instance : PreservesColimitsOfSize.{0,0} U.{u,v} := by
  unfold U SSet.uliftFunctor
  infer_instance

private instance : PreservesFiniteLimits U.{u,v} := by
  unfold U SSet.uliftFunctor SimplicialObject.whiskering
  infer_instance

/-- The lift of a left cone is the left cone on the lifted
diagram. Its base comparison is the one used for the relative cones. -/
private def leftConeLiftIso (A : SSet.{u}) :
    U.{u,v}.obj (simplicialJoin (Δ[0] : SSet.{u}) A) ≅ simplicialJoin Δ[0] (U.{u,v}.obj A) :=
  uliftJoinIso _ _ ≪≫ simplicialJoinBifunctor.mapIso ((uliftStdIso ⦋0⦌).prod (Iso.refl _))

private theorem leftConeLiftIso_diagram (A : SSet.{u}) :
    U.{u,v}.map (simplicialJoinInr (Δ[0] : SSet.{u}) A) ≫ (leftConeLiftIso.{u,v} A).hom =
      simplicialJoinInr Δ[0] (U.{u,v}.obj A) := by
  rw [leftConeLiftIso, Iso.trans_hom, ← Category.assoc]
  change (U.{u,v}.map (LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] A) ≫
    (uliftJoinIso.{u,v} Δ[0] A).hom) ≫ _ = _
  rw [uliftJoinIso_inr]
  exact (simplicialJoinInr_naturality (uliftStdIso ⦋0⦌).hom (𝟙 _)).trans (Category.id_comp _)

private theorem leftConeLiftIso_naturality {A B : SSet.{u}} (f : A ⟶ B) :
    U.{u,v}.map (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ f)) ≫
        (leftConeLiftIso.{u,v} B).hom =
      (leftConeLiftIso.{u,v} A).hom ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{max u v}) ×ₘ U.{u,v}.map f) := by
  let J := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.{max u v}
  let j := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.{u}
  let e := (uliftStdIso.{u,v} ⦋0⦌).hom
  change U.{u,v}.map (j.map (𝟙 Δ[0] ×ₘ f)) ≫ (uliftJoinIso.{u,v} Δ[0] B).hom ≫
      J.map (e ×ₘ 𝟙 (U.{u,v}.obj B)) =
    ((uliftJoinIso.{u,v} Δ[0] A).hom ≫ J.map (e ×ₘ 𝟙 (U.{u,v}.obj A))) ≫
      J.map (𝟙 Δ[0] ×ₘ U.{u,v}.map f)
  have hn := uliftJoinIso_naturality.{u,v} (𝟙 (Δ[0] : SSet.{u})) f
  change _ ≫ _ = (uliftJoinIso.{u,v} Δ[0] A).hom ≫
    J.map (U.{u,v}.map (𝟙 Δ[0]) ×ₘ U.{u,v}.map f) at hn
  rw [← Category.assoc, hn, Category.assoc, Category.assoc,
    ← J.map_comp, ← J.map_comp, prod_comp, prod_comp]
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

private theorem liftedCone_isPushout {A S : SSet.{u}} (b : A ⟶ S) :
    IsPushout (simplicialJoinInr Δ[0] (U.{u,v}.obj A)) (U.{u,v}.map b)
      ((leftConeLiftIso.{u,v} A).inv ≫ U.{u,v}.map (simplicialRelativeLeftConeLeg b))
      (U.{u,v}.map (simplicialRelativeLeftConeBase b)) := by
  let h := (IsPushout.of_hasPushout (simplicialJoinInr (Δ[0] : SSet.{u}) A) b).map U.{u,v}
  refine h.of_iso (Iso.refl _) (leftConeLiftIso.{u,v} A) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simpa only [Iso.refl_hom, Category.id_comp] using leftConeLiftIso_diagram.{u,v} A
  · simp
  · change U.{u,v}.map (simplicialRelativeLeftConeLeg b) ≫ 𝟙 _ =
      (leftConeLiftIso.{u,v} A).hom ≫ (leftConeLiftIso.{u,v} A).inv ≫ _
    simp
  · simp

/-- The specified relative left cones are preserved, together with the
original diagram and base legs. -/
private def relativeConeLiftComparison (S : SSet.{u}) :
    simplicialRelativeLeftConeFunctor S ⋙ U.{u,v} ≅
      Over.post (X := S) U.{u,v} ⋙ simplicialRelativeLeftConeFunctor (U.{u,v}.obj S) := by
  refine NatIso.ofComponents (fun P ↦ (liftedCone_isPushout.{u,v} P.hom).isoPushout) ?_
  intro P Q f
  let LJ := U.{u,v}
  let eP := (liftedCone_isPushout.{u,v} P.hom)
  let eQ := (liftedCone_isPushout.{u,v} Q.hom)
  change LJ.map (simplicialRelativeLeftConeMap f.left f.w) ≫ eQ.isoPushout.hom =
    eP.isoPushout.hom ≫ simplicialRelativeLeftConeMap (LJ.map f.left) (by rw [← LJ.map_comp, f.w])
  let h := (IsPushout.of_hasPushout (simplicialJoinInr (Δ[0] : SSet.{u}) P.left) P.hom).map LJ
  apply h.hom_ext
  · change LJ.map (simplicialRelativeLeftConeLeg P.hom) ≫ _ =
      LJ.map (simplicialRelativeLeftConeLeg P.hom) ≫ _
    have hP : LJ.map (simplicialRelativeLeftConeLeg P.hom) ≫ eP.isoPushout.hom =
        (leftConeLiftIso.{u,v} P.left).hom ≫ simplicialRelativeLeftConeLeg (LJ.map P.hom) := by
      simpa only [Category.assoc, Iso.hom_inv_id_assoc] using
        congrArg ((leftConeLiftIso.{u,v} P.left).hom ≫ ·) eP.inl_isoPushout_hom
    have hQ : LJ.map (simplicialRelativeLeftConeLeg Q.hom) ≫ eQ.isoPushout.hom =
        (leftConeLiftIso.{u,v} Q.left).hom ≫ simplicialRelativeLeftConeLeg (LJ.map Q.hom) := by
      simpa only [Category.assoc, Iso.hom_inv_id_assoc] using
        congrArg ((leftConeLiftIso.{u,v} Q.left).hom ≫ ·) eQ.inl_isoPushout_hom
    rw [← Category.assoc, ← LJ.map_comp, simplicialRelativeLeftConeLeg_map,
      LJ.map_comp, Category.assoc, hQ, ← Category.assoc, leftConeLiftIso_naturality,
      Category.assoc, ← Category.assoc (LJ.map (simplicialRelativeLeftConeLeg P.hom)), hP,
      Category.assoc, simplicialRelativeLeftConeLeg_map]
  · change LJ.map (simplicialRelativeLeftConeBase P.hom) ≫ _ =
      LJ.map (simplicialRelativeLeftConeBase P.hom) ≫ _
    rw [← Category.assoc, ← LJ.map_comp, simplicialRelativeLeftConeBase_map,
      eQ.inr_isoPushout_hom, ← Category.assoc, eP.inr_isoPushout_hom, simplicialRelativeLeftConeBase_map]

private theorem covariantHEquivalences_lift {S : SSet.{u}} {P Q : Over S} (f : P ⟶ Q)
    (hf : covariantHEquivalences S f) :
    covariantHEquivalences (U.{u,v}.obj S) ((Over.post (X := S) U.{u,v}).map f) := by
  let L := simplicialRelativeLeftConeFunctor S ⋙ U.{u,v}
  let R := Over.post (X := S) U.{u,v} ⋙ simplicialRelativeLeftConeFunctor (U.{u,v}.obj S)
  let e : L ≅ R := relativeConeLiftComparison S
  have hL : SSet.categoricalEquivalences (L.map f) :=
    categoricalEquivalences_uliftFunctor_map
      ((covariantHEquivalences_iff f).1 hf).categoricalEquivalences
  rw [covariantHEquivalences_iff, ← simplicialRelativeLeftConeFunctor_map]
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  change SSet.categoricalEquivalences (R.map f)
  rw [← SSet.categoricalEquivalences.cancel_left_of_respectsIso (e.hom.app P)]
  rw [← e.hom.naturality]
  exact SSet.categoricalEquivalences.comp_mem _ _ hL (SSet.categoricalEquivalences.of_isIso _)

private theorem leftFibrations_lift {A B : SSet.{u}} {f : A ⟶ B} (hf : leftFibrations f) :
    leftFibrations (U.{u,v}.map f) := by
  apply (leftFibrations_iff_op_rightFibrations _).2
  change rightFibrations (U.{u,v}.map (SSet.opFunctor.map f))
  exact rightFibrations_ulift ((leftFibrations_iff_op_rightFibrations f).1 hf)

private abbrev liftedVertex {S : SSet.{u}} (a : (Δ[0] : SSet.{u}) ⟶ S) :
    (Δ[0] : SSet.{max u v}) ⟶ U.{u,v}.obj S :=
  (uliftStdIso ⦋0⦌).inv ≫ U.{u,v}.map a

private theorem liftedStrictFiber_isPullback {A S : SSet.{u}} (p : A ⟶ S)
    (a : (Δ[0] : SSet.{u}) ⟶ S) :
    IsPullback (U.{u,v}.map (pullback.fst p a))
      (U.{u,v}.map (pullback.snd p a) ≫ (uliftStdIso ⦋0⦌).hom)
      (U.{u,v}.map p) (liftedVertex.{u,v} a) := by
  refine ((IsPullback.of_hasPullback p a).map U.{u,v}).of_iso (Iso.refl _)
    (Iso.refl _) (uliftStdIso ⦋0⦌) (Iso.refl _) ?_ ?_ ?_ ?_
  all_goals simp [liftedVertex]

private theorem geometric_of_lifted_vertexFibres {S : SSet.{u}} {P Q : Over S} (f : P ⟶ Q)
    (h : covariantHEquivalences (U.{u,v}.obj S) ((Over.post (X := S) U.{u,v}).map f))
    (hp : leftFibrations P.hom) (hq : leftFibrations Q.hom) :
    covariantHEquivalences S f := by
  apply (covariantHEquivalences_iff_geometric_vertexFibres f hp hq).2
  intro a
  let a' := liftedVertex.{u,v} a
  let AL := Over.post (X := S) U.{u,v}
  let hP := liftedStrictFiber_isPullback.{u,v} P.hom a
  let hQ := liftedStrictFiber_isPullback.{u,v} Q.hom a
  let eP := hP.isoPullback
  let eQ := hQ.isoPullback
  let g := ((Over.pullback a).map f).left
  let g' := ((Over.pullback a').map (AL.map f)).left
  have hPfst : eP.hom ≫ pullback.fst _ _ = U.{u,v}.map (pullback.fst P.hom a) :=
    hP.isoPullback_hom_fst
  have hQfst : eQ.hom ≫ pullback.fst _ _ = U.{u,v}.map (pullback.fst Q.hom a) :=
    hQ.isoPullback_hom_fst
  have hPsnd : eP.hom ≫ pullback.snd _ _ =
      U.{u,v}.map (pullback.snd P.hom a) ≫ (uliftStdIso ⦋0⦌).hom := hP.isoPullback_hom_snd
  have hQsnd : eQ.hom ≫ pullback.snd _ _ =
      U.{u,v}.map (pullback.snd Q.hom a) ≫ (uliftStdIso ⦋0⦌).hom := hQ.isoPullback_hom_snd
  have comm : U.{u,v}.map g ≫ eQ.hom = eP.hom ≫ g' := by
    apply pullback.hom_ext
    · have hg : g ≫ pullback.fst _ _ = pullback.fst _ _ ≫ f.left := pullback.lift_fst _ _ _
      have hg' : g' ≫ pullback.fst (U.{u,v}.map Q.hom) (liftedVertex.{u,v} a) =
        pullback.fst (U.{u,v}.map P.hom) (liftedVertex.{u,v} a) ≫ U.{u,v}.map f.left := pullback.lift_fst _ _ _
      rw [Category.assoc, Category.assoc, hQfst, hg', ← U.map_comp, hg, U.map_comp, ← Category.assoc, hPfst]
    · have hg : g ≫ pullback.snd _ _ = pullback.snd P.hom a := pullback.lift_snd _ _ _
      have hg' : g' ≫ pullback.snd (U.{u,v}.map Q.hom) (liftedVertex.{u,v} a) =
        pullback.snd (U.{u,v}.map P.hom) (liftedVertex.{u,v} a) := pullback.lift_snd _ _ _
      rw [Category.assoc, Category.assoc, hQsnd, hg', hPsnd, ← Category.assoc, ← U.map_comp, hg]
  apply (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff g).1
  exact (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff (Arrow.isoMk eP eQ comm.symm : Arrow.mk (U.{u,v}.map g) ≅ Arrow.mk g')).2
    ((covariantHEquivalences_iff_geometric_vertexFibres (AL.map f)
      (leftFibrations_lift.{u,v} hp) (leftFibrations_lift.{u,v} hq)).1 h a')

/-- Every limiting cone for a diagram obtained from the fixed base
restricts to a limiting cone along the given map. -/
def PreservesLimitRestriction {A B S : SSet.{u}} (f : A ⟶ B) (b : B ⟶ S) : Prop :=
  ∀ ⦃C : SSet.{u}⦄ [C.Quasicategory] (p : S ⟶ C) (q : simplicialLeftCone B ⟶ C),
    simplicialLeftConeDiagram.app B ≫ q = b ≫ p →
      IsLimitDiagram q → IsLimitDiagram (restrictLimitCone f q)

/-- The spaces test is in the universe of small spaces for the given base.
The cone and the restriction are on the lifts of the original shapes. -/
def PreservesSpacesLimitRestriction {A B S : SSet.{u}} (f : A ⟶ B) (b : B ⟶ S) : Prop :=
  ∀ (p : SSet.uliftFunctor.{u+1,u}.obj S ⟶ spaces.{u}) (q : simplicialLeftCone (SSet.uliftFunctor.{u+1,u}.obj B) ⟶ spaces.{u}),
    simplicialLeftConeDiagram.app (SSet.uliftFunctor.{u+1,u}.obj B) ≫ q = SSet.uliftFunctor.{u+1,u}.map b ≫ p →
      IsLimitDiagram q → IsLimitDiagram (restrictLimitCone (SSet.uliftFunctor.{u+1,u}.map f) q)

/-- Covariant equivalences preserve limit restriction into an arbitrary
quasicategory after raising the universe of the diagram and the base. -/
theorem preservesLiftedLimits_of_covariantHEquivalences {A B S : SSet.{u}}
    (f : A ⟶ B) (b : B ⟶ S)
    (hf : covariantHEquivalences S (Over.homMk f rfl : Over.mk (f ≫ b) ⟶ Over.mk b)) :
    PreservesLimitRestriction (SSet.uliftFunctor.{v,u}.map f) (SSet.uliftFunctor.{v,u}.map b) := by
  let e : (Over.post (X := S) U.{u,v}).obj (Over.mk (f ≫ b)) ≅
      Over.mk (U.{u,v}.map f ≫ U.{u,v}.map b) :=
    Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ (U.{u,v}.map f ≫ U.{u,v}.map b) = U.{u,v}.map (f ≫ b)
      rw [Category.id_comp, CategoryTheory.Functor.map_comp])
  let g : Over.mk (U.{u,v}.map f ≫ U.{u,v}.map b) ⟶ Over.mk (U.{u,v}.map b) :=
    Over.homMk (U.{u,v}.map f) rfl
  have he : e.hom ≫ g = (Over.post (X := S) U.{u,v}).map
      (Over.homMk f rfl : Over.mk (f ≫ b) ⟶ Over.mk b) :=
    Over.OverMorphism.ext (Category.id_comp _)
  let W := covariantHEquivalences (U.{u,v}.obj S)
  let : W.HasTwoOutOfThreeProperty :=
    (isPerfectMorphismClass_covariantHEquivalences _).twoOutOfThree
  have hg : W g := by
    apply W.of_precomp _ _ (covariantHEquivalences_of_rlp_monomorphisms e.hom (rlp_of_isIso _ _))
    rw [he]
    exact covariantHEquivalences_lift _ hf
  intro C hC p q hq hqLim
  exact isLimitDiagram_restrict_of_covariantHEquivalences _ _ p hg q hq hqLim

private theorem sectionRestriction_of_spaceLimits {A B : SSet.{u+1}}
    (f : A ⟶ B) (q : simplicialLeftCone B ⟶ spaces.{u})
    (h : IsLimitDiagram q) (h' : IsLimitDiagram (restrictLimitCone f q)) :
    HasSimplicialHomotopyInverse
      (sectionSpaceRestriction f pointedSpacesProjection (simplicialLeftConeDiagram.app B ≫ q)) := by
  let a := simplicialLeftConeDiagram.app A
  let b := simplicialLeftConeDiagram.app B
  let q' := restrictLimitCone f q
  let P := Over.mk (f ≫ b ≫ q)
  let Q := Over.mk (b ≫ q)
  let P' := Over.mk q'
  let Q' := Over.mk q
  let i : P ⟶ P' := Over.homMk a (restrictLimitCone_diagram f q)
  let j : Q ⟶ Q' := Over.homMk b rfl
  let u : P ⟶ Q := Over.homMk f rfl
  let v : P' ⟶ Q' := Over.homMk (simplicialLeftConeFunctor.map f) rfl
  have sq : i ≫ v = u ≫ j := Over.OverMorphism.ext
    (simplicialLeftConeDiagram.naturality f).symm
  let p := pointedSpacesProjection.{u}
  let hp := leftFibrations_pointedSpacesProjection.{u}
  let L := sectionClassFunctor p
  let : IsIso (L.map i.op) := (isIso_sectionClassMap_iff_restriction p hp i).2
    ((isLimitDiagram_iff_pointedSectionRestriction q').1 h')
  let : IsIso (L.map j.op) := (isIso_sectionClassMap_iff_restriction p hp j).2
    ((isLimitDiagram_iff_pointedSectionRestriction q).1 h)
  let : IsIso (L.map v.op) := isSectionEquivalence_of_isLeftCofinal v
    (isLeftCofinal_leftConeMap f) p hp
  have he : L.map v.op ≫ L.map i.op = L.map j.op ≫ L.map u.op := by
    rw [← L.map_comp, ← L.map_comp, ← op_comp, ← op_comp, sq]
  let : IsIso (L.map j.op ≫ L.map u.op) := he ▸ IsIso.comp_isIso
  exact (isIso_sectionClassMap_iff_restriction p hp u).1 (IsIso.of_isIso_comp_left (L.map j.op) _)

private theorem sectionRestriction_baseChange_general {A B E S T : SSet.{u}} (f : A ⟶ B)
    (p : E ⟶ T) (g : S ⟶ T) (b : B ⟶ S) :
    sectionSpaceRestriction f p (b ≫ g) ≫
      sectionSpaceBaseChange p g (f ≫ b) (f ≫ b ≫ g) (Category.assoc _ _ _) =
    sectionSpaceBaseChange p g b (b ≫ g) rfl ≫
      sectionSpaceRestriction f (pullback.snd p g) b := by
  apply sectionSpace_hom_ext
  rw [sectionSpaceBaseChange_val, sectionSpaceHomEquiv_comp_restriction, sectionSpaceBaseChange_unit]
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, ← Category.id_comp
      (sectionSpaceRestriction f p (b ≫ g)), sectionSpaceHomEquiv_comp_restriction]
  · simp

private theorem sectionRestriction_of_lifted_spacesTest {A B S E : SSet.{u}}
    (f : A ⟶ B) (b : B ⟶ S) (p : E ⟶ S) (hp : leftFibrations p)
    (H : PreservesSpacesLimitRestriction f b) :
    HasSimplicialHomotopyInverse
      (sectionSpaceRestriction (U.{u,u+1}.map f) (U.{u,u+1}.map p) (U.{u,u+1}.map b)) := by
  let g := smallLeftFibrationDiagram p
  let t := U.{u,u+1}.map b
  let i := U.{u,u+1}.map f
  let : FunctorToTypes.Small.{u} (U.{u,u+1}.obj B) := fun _ ↦ small_of_injective ULift.down_injective
  obtain ⟨q, hq, _, hl⟩ := exists_limitDiagram_spaces (t ≫ g)
  have hl' := H g q hq hl
  have hr := sectionRestriction_of_spaceLimits i q hl hl'
  rw [hq] at hr
  let Z := pointedSpacesProjection.{u}
  let Z' := pullback.snd Z g
  have hz := leftFibrations_pointedSpacesProjection.{u}
  have hz' := leftFibrations.of_isPullback (IsPullback.of_hasPullback Z g) hz
  let : (sectionSpace Z (t ≫ g)).KanComplex := kanComplex_sectionSpace_left hz _
  let : (sectionSpace Z (i ≫ t ≫ g)).KanComplex := kanComplex_sectionSpace_left hz _
  let : (sectionSpace Z' t).KanComplex := kanComplex_sectionSpace_left hz' _
  let : (sectionSpace Z' (i ≫ t)).KanComplex := kanComplex_sectionSpace_left hz' _
  have ht := hasSimplicialHomotopyInverse_of_iso_square _ _
    (sectionSpaceBaseChange Z g t (t ≫ g) rfl)
    (sectionSpaceBaseChange Z g (i ≫ t) (i ≫ t ≫ g) (Category.assoc _ _ _))
    (sectionRestriction_baseChange_general i Z g t) hr
  exact ((smallLeftFibration_classification p hp).sectionRestriction_iff t i).2 ht

private theorem covariantHEquivalences_of_spacesTest {A B S : SSet.{u}} (f : A ⟶ B) (b : B ⟶ S)
    (H : PreservesSpacesLimitRestriction f b) :
    covariantHEquivalences S (Over.homMk f rfl : Over.mk (f ≫ b) ⟶ Over.mk b) := by
  let P := Over.mk (f ≫ b)
  let Q := Over.mk b
  let m : P ⟶ Q := Over.homMk f rfl
  let L := Over.post (X := S) U.{u,u+1}
  obtain ⟨P', Q', a, d, n, hp, hq, ha, hd, sq⟩ := withLeftFibrationComparison m
  have ha' := covariantHEquivalences_of_isLeftAnodyne a ((isLeftAnodyne_iff_leftAnodyneExtensions _).2 ha)
  have hd' := covariantHEquivalences_of_isLeftAnodyne d ((isLeftAnodyne_iff_leftAnodyneExtensions _).2 hd)
  apply (covariantEquivalence_modelComparison sq ha' hd').2
  apply geometric_of_lifted_vertexFibres.{u,u+1} n _ hp hq
  have tests {E : SSet.{u}} (p : E ⟶ S) (hP : leftFibrations p) :
      IsIso ((sectionClassFunctor (U.{u,u+1}.map p)).map (L.map n).op) := by
    let F := sectionClassFunctor (U.{u,u+1}.map p)
    have hpLift := leftFibrations_lift.{u,u+1} hP
    have hm' : IsIso (F.map (L.map m).op) := by
      apply (isIso_sectionClassMap_iff_restriction _ hpLift _).2
      exact sectionRestriction_of_lifted_spacesTest f b p hP H
    let : IsIso (F.map (L.map m).op) := hm'
    let : IsIso (F.map (L.map a).op) := (covariantHEquivalences_iff_isSectionEquivalence _).1
      (covariantHEquivalences_lift a ha') _ hpLift
    let : IsIso (F.map (L.map d).op) := (covariantHEquivalences_iff_isSectionEquivalence _).1
      (covariantHEquivalences_lift d hd') _ hpLift
    have he : F.map (L.map n).op ≫ F.map (L.map a).op =
        F.map (L.map d).op ≫ F.map (L.map m).op := by
      rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, ← L.map_comp, ← L.map_comp, sq]
    have : IsIso (F.map (L.map n).op ≫ F.map (L.map a).op) := he.symm ▸ IsIso.comp_isIso
    exact IsIso.of_isIso_comp_right _ (F.map (L.map a).op)
  have hp' := leftFibrations_lift.{u,u+1} hp
  have hq' := leftFibrations_lift.{u,u+1} hq
  obtain ⟨r, hr, hs⟩ := sliceInverse_of_isSectionEquivalence (L.map n) hp' hq'
    (tests P'.hom hp) (tests Q'.hom hq)
  refine (covariantHEquivalences_iff_geometric_vertexFibres _ hp' hq').2 fun v ↦ ?_
  apply simplicialGeometricWeakEquivalences_of_homotopyInverse
  obtain ⟨H₀, _⟩ := hr.baseChange v
  obtain ⟨H₁, _⟩ := hs.baseChange v
  have hP : (Over.pullback v).map (𝟙 (L.obj P')) = 𝟙 _ := (Over.pullback v).map_id _
  have hQ : (Over.pullback v).map (𝟙 (L.obj Q')) = 𝟙 _ := (Over.pullback v).map_id _
  rw [CategoryTheory.Functor.map_comp, Over.comp_left, hP, Over.id_left] at H₀
  rw [CategoryTheory.Functor.map_comp, Over.comp_left, hQ, Over.id_left] at H₁
  exact ⟨((Over.pullback v).map r).left, ⟨H₀⟩, ⟨H₁⟩⟩

/-- **HTT Lemma 5.1.5.4.** The relative covariant equivalence of the
specified map over its original base is equivalent to preserving the
limiting cones under restriction, either into general quasicategories
or into the quasicategory of spaces. -/
theorem covariantHEquivalence_tfae {A B S : SSet.{u}} (f : A ⟶ B) (b : B ⟶ S) :
    List.TFAE
      [ covariantHEquivalences S (Over.homMk f rfl : Over.mk (f ≫ b) ⟶ Over.mk b)
      , PreservesLimitRestriction (SSet.uliftFunctor.{u+1,u}.map f) (SSet.uliftFunctor.{u+1,u}.map b)
      , PreservesSpacesLimitRestriction f b ] := by
  tfae_have 1 → 2 := preservesLiftedLimits_of_covariantHEquivalences f b
  tfae_have 2 → 3 := fun h p q hq hlim ↦ h p q hq hlim
  tfae_have 3 → 1 := covariantHEquivalences_of_spacesTest f b
  tfae_finish

end

end HigherToposTheory.CovariantLimitRestriction
