module

public import HigherToposTheory.Chapter5.SliceAdjunction
import all HigherToposTheory.Chapter5.SliceAdjunction
import all HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
public import HigherToposTheory.Chapter5.AdjunctionIntervalMappingProjection
import all HigherToposTheory.Chapter5.AdjunctionIntervalMappingProjection
public import HigherToposTheory.Chapter5.CocartesianParametrizedOvercategories
import all HigherToposTheory.Chapter5.CocartesianParametrizedOvercategories
import all HigherToposTheory.Chapter5.AssociatedRelativeOvercategory
import all HigherToposTheory.Chapter5.CartesianParametrizedOvercategories
public import HigherToposTheory.Chapter5.ParametrizedFatOvercategoryBaseChange
import all HigherToposTheory.Chapter5.ParametrizedFatOvercategoryBaseChange
public import HigherToposTheory.Chapter5.ArrowLimits
public import HigherToposTheory.Chapter2.SliceEquivalences
import HigherToposTheory.Chapter5.CocartesianCylinderComposition
import HigherToposTheory.Chapter3.CocartesianSliceExponentials
import LeanFormalizations.Quasicategories.CategoricalInverses
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import all HigherToposTheory.Chapter2.CategoricalEquivalenceComparison

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-!
# Adjoints on slices of diagrams

[HTT Lemma 5.2.5.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=372),
printed p. 354, with proof on pp. 358–359.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  MorphismProperty SSet
open LeanFormalizations.Quasicategories (arrowEndpoint curry_arrowEndpoint simplicialHomotopyOfCylinder
  leftAnodyneExtensions_simplicialJoinInl_point)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.DiagramSliceAdjunction

open IntervalCorrespondence (intervalFace)
open Chapter5.ArrowLimits (sJoin sJoinInl sJoinInr)

noncomputable section


/-- A choice of the mate of the supplied homotopy. The triangle specifies its
relation to the original homotopy and to the unit on the entire diagram. -/
structure Mate {K C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) {p₀ : K ⟶ C} {p₁ : K ⟶ D}
    (h : SSet.Homotopy (p₀ ≫ f) p₁) where
  triangle : K ⊗ (Δ[2] : SSet.{u}) ⟶ C
  unit : (K ◁ stdSimplex.δ (2 : Fin 3)) ≫ triangle = (p₀ ▷ (Δ[1] : SSet.{u})) ≫ η.h
  original : (K ◁ stdSimplex.δ (0 : Fin 3)) ≫ triangle = h.h ≫ g

/-- The long edge of the mate triangle. -/
def Mate.hom {K C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    {η : AdjunctionUnitTransformation f g} {p₀ : K ⟶ C} {p₁ : K ⟶ D}
    {h : SSet.Homotopy (p₀ ≫ f) p₁} (m : Mate η h) : K ⊗ (Δ[1] : SSet.{u}) ⟶ C :=
  (K ◁ stdSimplex.δ (1 : Fin 3)) ≫ m.triangle

@[reassoc]
private theorem face_whiskerRight {A B : SSet.{u}} (k : A ⟶ B) (i : Fin 2) :
    intervalFace A i ≫ (k ▷ (Δ[1] : SSet.{u})) = k ≫ intervalFace B i := by
  simp [intervalFace, lift_whiskerRight, comp_lift, SSet.comp_const]

private theorem initial_longFace (K : SSet.{u}) :
    intervalFace K 0 ≫ (K ◁ stdSimplex.δ (1 : Fin 3)) =
      intervalFace K 0 ≫ (K ◁ stdSimplex.δ (2 : Fin 3)) := by
  rw [intervalFace, lift_whiskerLeft, lift_whiskerLeft]
  congr 1

private theorem final_longFace (K : SSet.{u}) :
    intervalFace K 1 ≫ (K ◁ stdSimplex.δ (1 : Fin 3)) =
      intervalFace K 1 ≫ (K ◁ stdSimplex.δ (0 : Fin 3)) := by
  rw [intervalFace, lift_whiskerLeft, lift_whiskerLeft]
  congr 1

/-- The mate starts at the original source diagram. -/
@[reassoc]
theorem Mate.source {K C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    {η : AdjunctionUnitTransformation f g} {p₀ : K ⟶ C} {p₁ : K ⟶ D}
    {h : SSet.Homotopy (p₀ ≫ f) p₁} (m : Mate η h) :
    intervalFace K 0 ≫ m.hom = p₀ := by
  rw [Mate.hom, ← Category.assoc, initial_longFace, Category.assoc, m.unit,
    ← Category.assoc, face_whiskerRight, Category.assoc]
  change p₀ ≫ (SSet.ι₀ ≫ η.h) = p₀
  rw [η.h₀, Category.comp_id]

/-- The mate ends at the original target diagram postcomposed by the right adjoint. -/
@[reassoc]
theorem Mate.target {K C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    {η : AdjunctionUnitTransformation f g} {p₀ : K ⟶ C} {p₁ : K ⟶ D}
    {h : SSet.Homotopy (p₀ ≫ f) p₁} (m : Mate η h) :
    intervalFace K 1 ≫ m.hom = p₁ ≫ g := by
  rw [Mate.hom, ← Category.assoc, final_longFace, Category.assoc, m.original, ← Category.assoc]
  exact congrArg (· ≫ g) h.h₁

/-- The natural transformation given by the long edge of the mate triangle. -/
@[expose]
def Mate.transformation {K C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    {η : AdjunctionUnitTransformation f g} {p₀ : K ⟶ C} {p₁ : K ⟶ D}
    {h : SSet.Homotopy (p₀ ≫ f) p₁} (m : Mate η h) :
    SSet.Homotopy p₀ (p₁ ≫ g) :=
  simplicialHomotopyOfCylinder m.hom m.source m.target

/-- The underlying cylinder of the mate transformation is the long face. -/
@[simp]
theorem Mate.transformation_h {K C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    {η : AdjunctionUnitTransformation f g} {p₀ : K ⟶ C} {p₁ : K ⟶ D}
    {h : SSet.Homotopy (p₀ ≫ f) p₁} (m : Mate η h) : m.transformation.h = m.hom := by
  rfl

/-- A mate exists for the specified unit and the specified natural transformation. -/
theorem exists_mate {K C D : SSet.{u}} [C.Quasicategory] {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) {p₀ : K ⟶ C} {p₁ : K ⟶ D}
    (h : SSet.Homotopy (p₀ ≫ f) p₁) : Nonempty (Mate η h) := by
  let t := terminal.from C
  let : InnerFibration t := (quasicategory_iff_innerFibration C).1 inferInstance
  have hj : intervalFace K 1 ≫ ((p₀ ▷ (Δ[1] : SSet.{u})) ≫ η.h) = intervalFace K 0 ≫ (h.h ≫ g) := by
    rw [← Category.assoc, face_whiskerRight, Category.assoc, ← Category.assoc]
    change p₀ ≫ (SSet.ι₁ ≫ η.h) = (SSet.ι₀ ≫ h.h) ≫ g
    rw [η.h₁, h.h₀, Category.assoc]
  obtain ⟨T, _, h₂, h₀⟩ := IntervalCorrespondence.exists_triangleCylinder t (terminal.from _)
    ((p₀ ▷ (Δ[1] : SSet.{u})) ≫ η.h) (h.h ≫ g) hj (terminalIsTerminal.hom_ext _ _)
    (terminalIsTerminal.hom_ext _ _)
  exact ⟨⟨T, h₂, h₀⟩⟩

/-- The hypothesis that the source admits limits indexed by the original simplicial set. -/
abbrev HasDiagramLimits (K C : SSet.{u}) :=
  ∀ (p : K ⟶ C), ∃ c : sJoin (Δ[0] : SSet.{u}) K ⟶ C,
    sJoinInr (Δ[0] : SSet.{u}) K ≫ c = p ∧ IsLimitDiagram (c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C)

/-- A single cylinder extending the actual mate and giving limiting cones at
both endpoints. Its apex edge is the induced map of limits. -/
structure LimitingCylinder {K C : SSet.{u}} (b : K ⊗ (Δ[1] : SSet.{u}) ⟶ C) where
  cylinder : sJoin (Δ[0] : SSet.{u}) K ⊗ (Δ[1] : SSet.{u}) ⟶ C
  diagram : (sJoinInr (Δ[0] : SSet.{u}) K ▷ (Δ[1] : SSet.{u})) ≫ cylinder = b
  isLimit : ∀ i : Fin 2,
    IsLimitDiagram (intervalFace (sJoin (Δ[0] : SSet.{u}) K) i ≫ cylinder : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C)

/-- Pointwise limits in the arrow quasicategory extend the given map of diagrams
to one coherent map of limiting cones. -/
theorem exists_limitingCylinder {K C : SSet.{u}} [C.Quasicategory]
    (hLim : HasDiagramLimits K C) (b : K ⊗ (Δ[1] : SSet.{u}) ⟶ C) : Nonempty (LimitingCylinder b) := by
  let toArrow {X : SSet.{u}} (w : X ⊗ (Δ[1] : SSet.{u}) ⟶ C) : X ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    curry ((β_ (Δ[1] : SSet.{u}) X).hom ≫ w)
  obtain ⟨q, hq, hq₀, hq₁, _⟩ :=
    Chapter5.ArrowLimits.exists_pointwiseLimitDiagram_arrow hLim (toArrow b)
  let v := (β_ (sJoin (Δ[0] : SSet.{u}) K) (Δ[1] : SSet.{u})).hom ≫ uncurry q
  refine ⟨⟨v, ?_, ?_⟩⟩
  · change (sJoinInr (Δ[0] : SSet.{u}) K ▷ (Δ[1] : SSet.{u})) ≫ (β_ (sJoin (Δ[0] : SSet.{u}) K) (Δ[1] : SSet.{u})).hom ≫ uncurry q = b
    rw [BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left, hq,
      uncurry_curry, SymmetricCategory.symmetry_assoc]
  · intro i
    have hi : toArrow v = q := by
      dsimp only [toArrow, v]
      rw [SymmetricCategory.symmetry_assoc, curry_uncurry]
    have hv : q ≫ arrowEndpoint C i = intervalFace (sJoin (Δ[0] : SSet.{u}) K) i ≫ v := by
      rw [← hi]
      dsimp only [toArrow]
      rw [curry_arrowEndpoint, ← Category.assoc]
      congr 1
    rw [← hv]
    fin_cases i
    · exact hq₀
    · exact hq₁


/-- Composition with the given diagram homotopy uses a section to the source
restriction, followed by the actual target restriction. -/
structure Postcomposition {K C : SSet.{u}} {p q : K ⟶ C} (h : SSet.Homotopy p q) where
  sectionMap : simplicialOvercategory p ⟶ simplicialOvercategory h.h
  section_source : sectionMap ≫ simplicialOvercategoryRestrict (intervalFace K 0) h.h₀ = 𝟙 _

/-- The map of the original join slices induced by the diagram homotopy. -/
def Postcomposition.functor {K C : SSet.{u}} {p q : K ⟶ C} {h : SSet.Homotopy p q}
    (t : Postcomposition h) : simplicialOvercategory p ⟶ simplicialOvercategory q :=
  t.sectionMap ≫ simplicialOvercategoryRestrict (intervalFace K 1) h.h₁

theorem Postcomposition.functor_eq {K C : SSet.{u}} {p q : K ⟶ C}
    {h : SSet.Homotopy p q} (t : Postcomposition h) :
    t.functor = t.sectionMap ≫ simplicialOvercategoryRestrict (intervalFace K 1) h.h₁ := by
  unfold Postcomposition.functor
  rfl

theorem Postcomposition.sectionMap_projection {K C : SSet.{u}} {p q : K ⟶ C}
    {h : SSet.Homotopy p q} (t : Postcomposition h) :
    t.sectionMap ≫ simplicialOvercategoryProjection h.h = simplicialOvercategoryProjection p := by
  have hs := congrArg (· ≫ simplicialOvercategoryProjection p) t.section_source
  rw [Category.assoc, simplicialOvercategoryRestrict_projection, Category.id_comp] at hs
  exact hs

/-- Postcomposition changes the fixed diagram and preserves the cone's apex. -/
@[reassoc]
theorem Postcomposition.functor_projection {K C : SSet.{u}} {p q : K ⟶ C}
    {h : SSet.Homotopy p q} (t : Postcomposition h) :
    t.functor ≫ simplicialOvercategoryProjection q = simplicialOvercategoryProjection p := by
  rw [t.functor_eq, Category.assoc, simplicialOvercategoryRestrict_projection, t.sectionMap_projection]

/-- There is a postcomposition functor for every actual diagram homotopy. -/
theorem exists_postcomposition {K C : SSet.{u}} [C.Quasicategory]
    {p q : K ⟶ C} (h : SSet.Homotopy p q) : Nonempty (Postcomposition h) := by
  have hr := Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
    (intervalFace K 0)
    (LeanFormalizations.Quasicategories.leftAnodyneExtensions_initialCylinderEndpoint K) h.h₀
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hr
  obtain ⟨s, hs⟩ := exists_section_of_rlp_monomorphisms hr
  exact ⟨⟨s, hs⟩⟩

private theorem restriction_comp {A B E C : SSet.{u}} {c : E ⟶ C} {b : B ⟶ C}
    {a : A ⟶ C} (i : A ⟶ B) (j : B ⟶ E) (hi : i ≫ b = a) (hj : j ≫ c = b) :
    simplicialOvercategoryRestrict j hj ≫ simplicialOvercategoryRestrict i hi =
      simplicialOvercategoryRestrict (i ≫ j) (by rw [Category.assoc, hj, hi]) := by
  let T := simplicialOvercategory c
  apply (simplicialOvercategoryHomEquiv a T).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_restrict]
  have h₁ := simplicialOvercategoryHomEquiv_restrict j hj (𝟙 T)
  have h₂ := simplicialOvercategoryHomEquiv_restrict (i ≫ j)
    (p := c) (r := a) (by rw [Category.assoc, hj, hi]) (𝟙 T)
  rw [Category.id_comp] at h₁ h₂
  rw [h₁, h₂, ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp]

/-- Postcomposing cones by a diagram cylinder commutes up to coherent homotopy
with restricting that cylinder along a map of indexing simplicial sets. -/
theorem Postcomposition.restrict_natural {A B C : SSet.{u}} [C.Quasicategory]
    (i : A ⟶ B) {a₀ a₁ : A ⟶ C} {b₀ b₁ : B ⟶ C}
    {a : SSet.Homotopy a₀ a₁} {b : SSet.Homotopy b₀ b₁}
    (hi : (i ▷ (Δ[1] : SSet.{u})) ≫ b.h = a.h)
    (h₀ : i ≫ b₀ = a₀) (h₁ : i ≫ b₁ = a₁)
    (t : Postcomposition b) (s : Postcomposition a) :
    AreHomotopic (t.functor ≫ simplicialOvercategoryRestrict i h₁)
      (simplicialOvercategoryRestrict i h₀ ≫ s.functor) := by
  let r := simplicialOvercategoryRestrict (i ▷ (Δ[1] : SSet.{u})) hi
  have hface (j : Fin 2) {ap : A ⟶ C} {bp : B ⟶ C}
      (ha : intervalFace A j ≫ a.h = ap) (hb : intervalFace B j ≫ b.h = bp)
      (hp : i ≫ bp = ap) :
      r ≫ simplicialOvercategoryRestrict (intervalFace A j) ha =
        simplicialOvercategoryRestrict (intervalFace B j) hb ≫ simplicialOvercategoryRestrict i hp := by
    dsimp only [r]
    rw [restriction_comp, restriction_comp]
    have congr_map {j₀ j₁ : A ⟶ B ⊗ (Δ[1] : SSet.{u})}
        (e : j₀ = j₁) (he₀ : j₀ ≫ b.h = ap) (he₁ : j₁ ≫ b.h = ap) :
        simplicialOvercategoryRestrict j₀ he₀ = simplicialOvercategoryRestrict j₁ he₁ := by
      subst j₁
      rfl
    exact congr_map (face_whiskerRight i j) _ _
  have hr0 := Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
    (intervalFace A 0)
    (LeanFormalizations.Quasicategories.leftAnodyneExtensions_initialCylinderEndpoint A) a.h₀
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hr0
  have ht : (t.sectionMap ≫ r) ≫ simplicialOvercategoryRestrict (intervalFace A 0) a.h₀ =
      simplicialOvercategoryRestrict i h₀ := by
    rw [Category.assoc, hface 0 a.h₀ b.h₀ h₀, ← Category.assoc, t.section_source, Category.id_comp]
  have hs : (simplicialOvercategoryRestrict i h₀ ≫ s.sectionMap) ≫
      simplicialOvercategoryRestrict (intervalFace A 0) a.h₀ = simplicialOvercategoryRestrict i h₀ := by
    rw [Category.assoc, s.section_source, Category.comp_id]
  obtain ⟨H, hH₀, hH₁, _⟩ := SSet.exists_coherentHomotopy_over_of_rlp_monomorphisms hr0 ht hs
  have hf : t.functor ≫ simplicialOvercategoryRestrict i h₁ =
      (t.sectionMap ≫ r) ≫ simplicialOvercategoryRestrict (intervalFace A 1) a.h₁ := by
    rw [Postcomposition.functor, Category.assoc, ← hface 1 a.h₁ b.h₁ h₁, Category.assoc]
  let : (SSet.coherentIso.{u}).KanComplex := coherentIso_kanComplex
  let : (simplicialOvercategory a₁).Quasicategory := quasicategory_simplicialOvercategory a₁
  rw [hf, areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁]
  refine ⟨H ≫ simplicialOvercategoryRestrict (intervalFace A 1) a.h₁, ?_, ?_⟩
  · rw [← Category.assoc, hH₀]
  · rw [← Category.assoc, hH₁, Category.assoc]
    rfl

/-- The edge between the apices of the two limiting cones. -/
@[expose]
def LimitingCylinder.apexEdge {K C : SSet.{u}} {b : K ⊗ (Δ[1] : SSet.{u}) ⟶ C}
    (l : LimitingCylinder b) : (Δ[1] : SSet.{u}) ⟶ C :=
  lift (stdSimplex.isTerminalObj₀.from _ ≫ sJoinInl (Δ[0] : SSet.{u}) K) (𝟙 (Δ[1] : SSet.{u})) ≫
    l.cylinder

/-- A comparison from a diagram slice to the arrow slice at its limiting apex,
using the two restrictions of the same limiting cone. -/
structure LimitSliceComparison {K C : SSet.{u}} {p : K ⟶ C} (c : sJoin (Δ[0] : SSet.{u}) K ⟶ C)
    (hc : sJoinInr (Δ[0] : SSet.{u}) K ≫ c = p) where
  liftCone : simplicialOvercategory p ⟶ simplicialOvercategory c
  section_spec : liftCone ≫ simplicialOvercategoryRestrict (sJoinInr (Δ[0] : SSet.{u}) K) hc = 𝟙 _
  equivalence : categoricalEquivalences
    (liftCone ≫ simplicialOvercategoryRestrict (sJoinInl (Δ[0] : SSet.{u}) K) rfl ≫
      SliceAdjunction.toArrowSlice (sJoinInl (Δ[0] : SSet.{u}) K ≫ c))

/-- The comparison functor sends cones to their arrows to the limiting apex. -/
def LimitSliceComparison.functor {K C : SSet.{u}} {p : K ⟶ C} {c : sJoin (Δ[0] : SSet.{u}) K ⟶ C}
    {hc : sJoinInr (Δ[0] : SSet.{u}) K ≫ c = p} (k : LimitSliceComparison c hc) :
    simplicialOvercategory p ⟶ SliceAdjunction.ArrowSlice (sJoinInl (Δ[0] : SSet.{u}) K ≫ c) :=
  k.liftCone ≫ simplicialOvercategoryRestrict (sJoinInl (Δ[0] : SSet.{u}) K) rfl ≫ SliceAdjunction.toArrowSlice _

/-- Both restrictions of a limiting cone induce equivalences. -/
theorem exists_limitSliceComparison {K C : SSet.{u}} [C.Quasicategory]
    {p : K ⟶ C} (c : sJoin (Δ[0] : SSet.{u}) K ⟶ C) (hc : sJoinInr (Δ[0] : SSet.{u}) K ≫ c = p)
    (hlim : IsLimitDiagram (c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C)) :
    Nonempty (LimitSliceComparison c hc) := by
  subst p
  have hr := (Chapter5.ArrowLimits.isLimitDiagram_iff_trivialKanFibrations_restrict c).1 hlim
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hr
  obtain ⟨s, hs⟩ := exists_section_of_rlp_monomorphisms hr
  have hA := Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
    (sJoinInl (Δ[0] : SSet.{u}) K) (leftAnodyneExtensions_simplicialJoinInl_point K) (p := c) rfl
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hA
  refine ⟨⟨s, hs, categoricalEquivalences.comp_mem _ _ ?_
    (categoricalEquivalences.comp_mem _ _ (categoricalEquivalence_of_rlp_monomorphisms hA)
      (SliceAdjunction.categoricalEquivalences_toArrowSlice _))⟩⟩
  apply categoricalEquivalences.of_postcomp s _ (categoricalEquivalence_of_rlp_monomorphisms hr)
  rw [hs]
  exact categoricalEquivalences.id_mem _

/-- The endpoints of the limiting cylinder over its original diagram. -/
theorem LimitingCylinder.endpoint_diagram {K C : SSet.{u}} {b : K ⊗ (Δ[1] : SSet.{u}) ⟶ C}
    (l : LimitingCylinder b) (i : Fin 2) :
    sJoinInr (Δ[0] : SSet.{u}) K ≫ intervalFace (sJoin (Δ[0] : SSet.{u}) K) i ≫ l.cylinder = intervalFace K i ≫ b := by
  rw [← face_whiskerRight_assoc]
  exact congrArg (intervalFace K i ≫ ·) l.diagram

/-- The apex of each limiting cone is the corresponding endpoint of the apex edge. -/
theorem LimitingCylinder.endpoint_apex {K C : SSet.{u}} {b : K ⊗ (Δ[1] : SSet.{u}) ⟶ C}
    (l : LimitingCylinder b) (i : Fin 2) :
    SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ l.apexEdge =
      sJoinInl (Δ[0] : SSet.{u}) K ≫ intervalFace (sJoin (Δ[0] : SSet.{u}) K) i ≫ l.cylinder := by
  rw [LimitingCylinder.apexEdge, ← Category.assoc, ← Category.assoc, comp_lift, intervalFace,
    comp_lift]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [lift_fst, Category.comp_id]
    rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _), Category.id_comp]
  · simp


/-- Pullback on diagram slices, computed by the family of limiting squares at
the apex edge of a limiting extension of the given natural transformation. -/
structure PullbackAlong {K C : SSet.{u}} {p q : K ⟶ C} (b : SSet.Homotopy p q) where
  limits : LimitingCylinder b.h
  sourceComparison : LimitSliceComparison
    (intervalFace (sJoin (Δ[0] : SSet.{u}) K) 0 ≫ limits.cylinder)
    ((limits.endpoint_diagram 0).trans b.h₀)
  targetComparison : LimitSliceComparison
    (intervalFace (sJoin (Δ[0] : SSet.{u}) K) 1 ≫ limits.cylinder)
    ((limits.endpoint_diagram 1).trans b.h₁)
  arrowPullback : SliceAdjunction.ArrowSlice
      (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ limits.apexEdge) ⟶
    SliceAdjunction.ArrowSlice
      (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ limits.apexEdge)
  squares : SliceAdjunction.PullbackAlong limits.apexEdge arrowPullback
  functor : simplicialOvercategory q ⟶ simplicialOvercategory p
  comparison : AreHomotopic (functor ≫ sourceComparison.functor)
    (targetComparison.functor ≫
      eqToHom (congrArg SliceAdjunction.ArrowSlice (limits.endpoint_apex 1).symm) ≫
      arrowPullback ≫ eqToHom (congrArg SliceAdjunction.ArrowSlice (limits.endpoint_apex 0)))

/-- A specified limiting cylinder and cospan limits supply the coherent
pullback family on the original diagram slices. -/
theorem LimitingCylinder.exists_pullbackAlong {K C : SSet.{u}} [C.Quasicategory] {p q : K ⟶ C}
    {b : SSet.Homotopy p q} (l : LimitingCylinder b.h)
    (hPB : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit p c) :
    ∃ B : PullbackAlong b, B.limits = l := by
  obtain ⟨c₀⟩ := exists_limitSliceComparison _ ((l.endpoint_diagram 0).trans b.h₀) (l.isLimit 0)
  obtain ⟨c₁⟩ := exists_limitSliceComparison _ ((l.endpoint_diagram 1).trans b.h₁) (l.isLimit 1)
  obtain ⟨r, ⟨hr⟩⟩ := SliceAdjunction.exists_pullbackAlong hPB l.apexEdge
  let c := sJoinInl (Δ[0] : SSet.{u}) K ≫ intervalFace (sJoin (Δ[0] : SSet.{u}) K) 0 ≫ l.cylinder
  let : InnerFibration (pullback.snd (arrowEndpoint C 1) c) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback (arrowEndpoint C 1) c)
      (isCartesianFibration_arrowTarget_iff_cospanLimits.2 hPB)).innerFibration
  let : (SliceAdjunction.ArrowSlice c).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd _ c)
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  have he : categoricalEquivalences c₀.functor := c₀.equivalence
  obtain ⟨v, _, hv⟩ := (categoricalEquivalences_iff_exists_inverse c₀.functor).1 he
  let a := c₁.functor ≫
    eqToHom (congrArg SliceAdjunction.ArrowSlice (l.endpoint_apex 1).symm) ≫
    r ≫ eqToHom (congrArg SliceAdjunction.ArrowSlice (l.endpoint_apex 0))
  refine ⟨⟨l, c₀, c₁, r, hr, a ≫ v, ?_⟩, rfl⟩
  have h := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hv).comp_left a
  simpa only [Category.assoc, Category.comp_id] using h


/-- The source's two limit hypotheses supply the coherent pullback family on
the original diagram slices. -/
theorem exists_pullbackAlong {K C : SSet.{u}} [C.Quasicategory] {p q : K ⟶ C}
    (hPB : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit p c)
    (hLim : HasDiagramLimits K C) (b : SSet.Homotopy p q) : Nonempty (PullbackAlong b) := by
  obtain ⟨l⟩ := exists_limitingCylinder hLim b.h
  obtain ⟨B, _⟩ := l.exists_pullbackAlong hPB
  exact ⟨B⟩

/-- The thin-to-fat comparison commutes with restricting a cone to a smaller
diagram shape. -/
theorem restrictShape_fatOvercategoryComparison {K L C : SSet.{u}}
    (i : K ⟶ L) (p : L ⟶ C) :
    simplicialOvercategoryRestrict i (p := p) rfl ≫ fatOvercategoryComparison (i ≫ p) =
      fatOvercategoryComparison p ≫ fatOvercategoryChange p i (𝟙 C) (by rw [Category.comp_id]) := by
  let T := simplicialOvercategory p
  apply (fatOvercategoryHomEquiv _ T).injective
  apply Subtype.ext
  rw [fatOvercategoryHomEquiv_comparison, fatOvercategoryHomEquiv_change, Category.comp_id]
  have hc := fatOvercategoryHomEquiv_comparison p (𝟙 T)
  rw [Category.id_comp] at hc
  have hr := simplicialOvercategoryHomEquiv_restrict i (p := p) rfl (𝟙 T)
  rw [Category.id_comp] at hr
  rw [hr, hc, fatJoinComparison_naturality_assoc]

/-- Thin and fat cone restriction detect the same categorical equivalence. -/
theorem categoricalEquivalences_fatOvercategoryRestrict_iff {K L C : SSet.{u}} [C.Quasicategory]
    (i : K ⟶ L) (p : L ⟶ C) :
    categoricalEquivalences (fatOvercategoryChange (r := i ≫ p) p i (𝟙 C) (by rw [Category.comp_id])) ↔
      categoricalEquivalences (simplicialOvercategoryRestrict i (p := p) rfl) := by
  constructor
  · intro h
    apply categoricalEquivalences.of_postcomp _ _ (categoricalEquivalences_fatOvercategoryComparison _)
    rw [restrictShape_fatOvercategoryComparison]
    exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_fatOvercategoryComparison p) h
  · intro h
    apply categoricalEquivalences.of_precomp _ _ (categoricalEquivalences_fatOvercategoryComparison p)
    rw [← restrictShape_fatOvercategoryComparison]
    exact categoricalEquivalences.comp_mem _ _ h (categoricalEquivalences_fatOvercategoryComparison _)

/-- Restriction from each chosen limiting cone to the original diagram is a
categorical equivalence on fat slices. -/
theorem LimitingCylinder.categoricalEquivalences_restrictFat_diagram {K C : SSet.{u}} [C.Quasicategory]
    {b : K ⊗ (Δ[1] : SSet.{u}) ⟶ C} (l : LimitingCylinder b) (j : Fin 2) :
    let p := intervalFace (sJoin Δ[0] K) j ≫ l.cylinder
    categoricalEquivalences (fatOvercategoryChange
      (r := sJoinInr Δ[0] K ≫ p) p (sJoinInr Δ[0] K) (𝟙 C) (by rw [Category.comp_id])) := by
  dsimp only
  apply (categoricalEquivalences_fatOvercategoryRestrict_iff _ _).2
  apply categoricalEquivalence_of_rlp_monomorphisms
  rw [← trivialKanFibrations_eq_rlp_monomorphisms]
  exact (Chapter5.ArrowLimits.isLimitDiagram_iff_trivialKanFibrations_restrict _).1 (l.isLimit j)

/-- Restriction from each chosen limiting cone to its actual apex is a
categorical equivalence on fat slices. -/
theorem LimitingCylinder.categoricalEquivalences_restrictFat_apex {K C : SSet.{u}} [C.Quasicategory]
    {b : K ⊗ (Δ[1] : SSet.{u}) ⟶ C} (l : LimitingCylinder b) (j : Fin 2) :
    let p := intervalFace (sJoin Δ[0] K) j ≫ l.cylinder
    categoricalEquivalences (fatOvercategoryChange
      (r := sJoinInl Δ[0] K ≫ p) p (sJoinInl Δ[0] K) (𝟙 C) (by rw [Category.comp_id])) := by
  dsimp only
  apply (categoricalEquivalences_fatOvercategoryRestrict_iff _ _).2
  apply categoricalEquivalence_of_rlp_monomorphisms
  rw [← trivialKanFibrations_eq_rlp_monomorphisms]
  exact Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
    (sJoinInl Δ[0] K) (leftAnodyneExtensions_simplicialJoinInl_point K) rfl

/-- The fat-join comparison commutes with restricting the given diagram
homotopy at either endpoint. -/
theorem postcomposition_restrict_comparison {K C : SSet.{u}}
    (b : K ⊗ (Δ[1] : SSet.{u}) ⟶ C) (i : Fin 2) :
    simplicialOvercategoryRestrict (intervalFace K i) (p := b) rfl ≫ fatOvercategoryComparison _ =
      fatOvercategoryComparison b ≫ CocartesianParametrizedOvercategories.productRestriction b i :=
  restrictShape_fatOvercategoryComparison _ _

section ProductTransport

open CocartesianParametrizedOvercategories (productCylinder productCylinder_cocartesian
  productCylinder_endpoint productCylinder_over productDiagram productEndpointSliceIso
  productRestriction)
open AssociatedRelativeOvercategory (endpointIso)
open IntervalCorrespondence (intervalEdge)

variable {K C : SSet.{u}} {p q : K ⟶ C} {b : SSet.Homotopy p q}

/-- The inclusion of a given thin endpoint slice into the relative fat slice
of the original homotopy in the product correspondence. -/
def productSliceEndpoint (i : Fin 2) {x : K ⟶ C} (hx : intervalFace K i ≫ b.h = x) :
    simplicialOvercategory x ⟶ ParametrizedFatOvercategory.obj (snd C Δ[1]) (productDiagram b.h) :=
  fatOvercategoryComparison x ≫ eqToHom (congrArg fatOvercategory hx.symm) ≫
    (productEndpointSliceIso b.h i).inv ≫
    (endpointIso (productDiagram b.h) (lift_snd _ _) i).inv ≫ pullback.fst _ _

private theorem restrict_productSliceEndpoint (i : Fin 2) {x : K ⟶ C}
    (hx : intervalFace K i ≫ b.h = x) :
    simplicialOvercategoryRestrict (intervalFace K i) hx ≫ productSliceEndpoint (b := b) i hx =
      fatOvercategoryComparison b.h ≫ intervalFace _ i ≫ productCylinder b.h := by
  subst x
  rw [productSliceEndpoint, eqToHom_refl, Category.id_comp, ← Category.assoc,
    postcomposition_restrict_comparison, Category.assoc]
  exact congrArg (fatOvercategoryComparison b.h ≫ ·) (productCylinder_endpoint b.h i).symm

private theorem productSliceEndpoint_extension (i : Fin 2) {x : K ⟶ C}
    (hx : intervalFace K i ≫ b.h = x) :
    (fatOvercategoryHomEquiv _ (simplicialOvercategory x)
      (fatOvercategoryComparison x ≫ eqToHom (congrArg fatOvercategory hx.symm) ≫
        (productEndpointSliceIso b.h i).inv)).val =
      fatJoinComparison _ K ≫ (simplicialOvercategoryHomEquiv x _ (𝟙 _)).val ≫
        (CocartesianParametrizedOvercategories.productFiberIso C i).inv := by
  subst x
  rw [eqToHom_refl, Category.id_comp, CocartesianParametrizedOvercategories.productEndpointSliceIso,
    fatOvercategoryHomEquiv_change,
    fatJoin.map_id, Category.id_comp, ← Category.id_comp (fatOvercategoryComparison _),
    fatOvercategoryHomEquiv_comparison, Category.assoc]

/-- The product coCartesian cylinder obtained from the very section defining `h_!`. -/
def Postcomposition.productCylinder (t : Postcomposition b) :
    simplicialOvercategory p ⊗ Δ[1] ⟶
      ParametrizedFatOvercategory.obj (snd C Δ[1]) (productDiagram b.h) :=
  ((t.sectionMap ≫ fatOvercategoryComparison b.h) ▷ Δ[1]) ≫
    CocartesianParametrizedOvercategories.productCylinder b.h

/-- The cylinder follows the original interval coordinate. -/
theorem Postcomposition.productCylinder_over (t : Postcomposition b) :
    t.productCylinder ≫ AssociatedRelativeOvercategory.projection (snd C Δ[1])
        (productDiagram b.h) = snd _ _ := by
  rw [Postcomposition.productCylinder, Category.assoc,
    CocartesianParametrizedOvercategories.productCylinder_over, whiskerRight_snd]

/-- The exact initial inclusion occurs as the initial face of the cylinder. -/
theorem Postcomposition.productCylinder_source (t : Postcomposition b) :
    intervalFace _ 0 ≫ t.productCylinder = productSliceEndpoint (b := b) 0 b.h₀ := by
  rw [Postcomposition.productCylinder, face_whiskerRight_assoc, Category.assoc,
    ← restrict_productSliceEndpoint 0 b.h₀, ← Category.assoc, t.section_source, Category.id_comp]

/-- The final face exhibits the given thin map `h_!` exactly. -/
theorem Postcomposition.productCylinder_target (t : Postcomposition b) :
    intervalFace _ 1 ≫ t.productCylinder = t.functor ≫ productSliceEndpoint (b := b) 1 b.h₁ := by
  rw [Postcomposition.productCylinder, face_whiskerRight_assoc, Category.assoc,
    ← restrict_productSliceEndpoint 1 b.h₁, ← Category.assoc, Postcomposition.functor]

/-- Each edge of the specified cylinder is coCartesian. -/
theorem Postcomposition.productCylinder_cocartesian [C.Quasicategory] (t : Postcomposition b)
    (x : (simplicialOvercategory p) _⦋0⦌) :
    IsCocartesianEdge (AssociatedRelativeOvercategory.projection (snd C Δ[1]) (productDiagram b.h))
      (intervalEdge x ≫ t.productCylinder) := by
  rw [Postcomposition.productCylinder, ← Category.assoc, intervalEdge,
    lift_whiskerRight, SSet.const_comp]
  exact CocartesianParametrizedOvercategories.productCylinder_cocartesian b.h _

end ProductTransport

/-- The map induced on join slices agrees with the transport of the original
diagram homotopy from HTT Lemma 5.2.5.3(3), under the thin-to-fat comparison. -/
theorem Postcomposition.compare_fatTransport {K C : SSet.{u}} [C.Quasicategory]
    {p q : K ⟶ C} {b : SSet.Homotopy p q} (t : Postcomposition b) :
    ∃ (k : fatOvercategory p ⟶ fatOvercategory b.h),
      k ≫ CocartesianParametrizedOvercategories.productRestriction b.h 0 ≫
        eqToHom (congrArg fatOvercategory b.h₀) = 𝟙 _ ∧
      AreHomotopic (t.functor ≫ fatOvercategoryComparison q)
        (fatOvercategoryComparison p ≫ k ≫
          CocartesianParametrizedOvercategories.productRestriction b.h 1 ≫
          eqToHom (congrArg fatOvercategory b.h₁)) := by
  let B := b.h
  let hb := CocartesianParametrizedOvercategories.productRestriction_zero_rlp B
  obtain ⟨k, hk⟩ := exists_section_of_rlp_monomorphisms hb
  let s := eqToHom (congrArg fatOvercategory b.h₀.symm) ≫ k
  refine ⟨s, ?_, ?_⟩
  · change (eqToHom (congrArg fatOvercategory b.h₀.symm) ≫ k) ≫
        CocartesianParametrizedOvercategories.productRestriction B 0 ≫
        eqToHom (congrArg fatOvercategory b.h₀) = _
    rw [Category.assoc, reassoc_of% hk, eqToHom_trans, eqToHom_refl]
  have hres (i : Fin 2) {x : K ⟶ C} (hx : intervalFace K i ≫ B = x) :
      simplicialOvercategoryRestrict (intervalFace K i) hx ≫ fatOvercategoryComparison x =
        fatOvercategoryComparison B ≫ CocartesianParametrizedOvercategories.productRestriction B i ≫
          eqToHom (congrArg fatOvercategory hx) := by
    subst x
    rw [eqToHom_refl, Category.comp_id]
    exact postcomposition_restrict_comparison B i
  let r := CocartesianParametrizedOvercategories.productRestriction B 0
  have h₀ : (t.sectionMap ≫ fatOvercategoryComparison B) ≫ r =
      fatOvercategoryComparison p ≫ eqToHom (congrArg fatOvercategory b.h₀.symm) := by
    rw [← cancel_mono (eqToHom (congrArg fatOvercategory b.h₀))]
    change (t.sectionMap ≫ fatOvercategoryComparison B) ≫
        CocartesianParametrizedOvercategories.productRestriction B 0 ≫
        eqToHom (congrArg fatOvercategory b.h₀) = _
    rw [Category.assoc, ← hres 0 b.h₀, ← Category.assoc, t.section_source, Category.id_comp,
      Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have h₁ : (fatOvercategoryComparison p ≫ s) ≫ r =
      fatOvercategoryComparison p ≫ eqToHom (congrArg fatOvercategory b.h₀.symm) := by
    have hkr : k ≫ r = 𝟙 _ := hk
    change (fatOvercategoryComparison p ≫ (eqToHom (congrArg fatOvercategory b.h₀.symm) ≫ k)) ≫ r = _
    rw [Category.assoc, Category.assoc, hkr]
    exact congrArg (fatOvercategoryComparison p ≫ ·) (Category.comp_id _)
  obtain ⟨H, hH₀, hH₁, _⟩ := SSet.exists_coherentHomotopy_over_of_rlp_monomorphisms hb h₀ h₁
  let d := CocartesianParametrizedOvercategories.productRestriction B 1 ≫
    eqToHom (congrArg fatOvercategory b.h₁)
  have hc : t.functor ≫ fatOvercategoryComparison q = (t.sectionMap ≫ fatOvercategoryComparison B) ≫ d := by
    rw [Postcomposition.functor, Category.assoc, hres 1 b.h₁]
    simp only [d, Category.assoc]
  let : (SSet.coherentIso.{u}).KanComplex := coherentIso_kanComplex
  let : (fatOvercategory q).Quasicategory := quasicategory_fatOvercategory q
  rw [hc, areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁]
  exact ⟨H ≫ d, by rw [← Category.assoc, hH₀],
    by rw [← Category.assoc, hH₁]; simp only [d, Category.assoc]; rfl⟩


/-- The square comparing the original transformation with its mate begins
with a triangle in the strict correspondence of the original right adjoint.
The first edge comes from the specified unit and the second from the given
transformation in the target fiber. -/
structure MixedDiagram {K C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) {p₀ : K ⟶ C} {p₁ : K ⟶ D}
    (h : SSet.Homotopy (p₀ ≫ f) p₁) where
  left : (CartesianIntervalCorrespondence.correspondence g).Cylinder
    (CartesianIntervalCorrespondence.correspondence g).sourceInclusion
    (f ≫ (CartesianIntervalCorrespondence.correspondence g).targetInclusion)
  left_unit : left.hom ≫ CartesianIntervalCorrespondence.sourceCoordinate g = η.h
  left_cocartesian : ∀ x, IsCocartesianEdge (CartesianIntervalCorrespondence.correspondence g).projection
    (IntervalCorrespondence.intervalEdge x ≫ left.hom)
  triangle : K ⊗ (Δ[2] : SSet.{u}) ⟶ (CartesianIntervalCorrespondence.correspondence g).total
  triangle_over : triangle ≫ (CartesianIntervalCorrespondence.correspondence g).projection =
    snd K Δ[2] ≫ stdSimplex.σ (1 : Fin 2)
  first : (K ◁ stdSimplex.δ (2 : Fin 3)) ≫ triangle = (p₀ ▷ (Δ[1] : SSet.{u})) ≫ left.hom
  last : (K ◁ stdSimplex.δ (0 : Fin 3)) ≫ triangle =
    h.h ≫ (CartesianIntervalCorrespondence.correspondence g).targetInclusion

/-- Projection of the actual triangle gives the mate of the same transformation. -/
def MixedDiagram.mate {K C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    {η : AdjunctionUnitTransformation f g} {p₀ : K ⟶ C} {p₁ : K ⟶ D}
    {h : SSet.Homotopy (p₀ ≫ f) p₁} (d : MixedDiagram η h) : Mate η h where
  triangle := d.triangle ≫ CartesianIntervalCorrespondence.sourceCoordinate g
  unit := by rw [← Category.assoc, d.first, Category.assoc, d.left_unit]
  original := by
    rw [← Category.assoc, d.last, Category.assoc,
      CartesianIntervalCorrespondence.targetInclusion_sourceCoordinate]

/-- The mixed diagram over the interval is the long side of the actual triangle. -/
def MixedDiagram.hom {K C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    {η : AdjunctionUnitTransformation f g} {p₀ : K ⟶ C} {p₁ : K ⟶ D}
    {h : SSet.Homotopy (p₀ ≫ f) p₁} (d : MixedDiagram η h) :
    K ⊗ (Δ[1] : SSet.{u}) ⟶ (CartesianIntervalCorrespondence.correspondence g).total :=
  (K ◁ stdSimplex.δ (1 : Fin 3)) ≫ d.triangle

/-- The long side is over the whole interval. -/
theorem MixedDiagram.over {K C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    {η : AdjunctionUnitTransformation f g} {p₀ : K ⟶ C} {p₁ : K ⟶ D}
    {h : SSet.Homotopy (p₀ ≫ f) p₁} (d : MixedDiagram η h) :
    d.hom ≫ (CartesianIntervalCorrespondence.correspondence g).projection =
      snd K (Δ[1] : SSet.{u}) := by
  have hδ : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) :=
    CosimplicialObject.δ_comp_σ_self' SSet.stdSimplex rfl
  rw [MixedDiagram.hom, Category.assoc, d.triangle_over, whiskerLeft_snd_assoc, hδ,
    Category.comp_id]

/-- The mixed cylinder has the supplied source, in the literal source fiber. -/
theorem MixedDiagram.source {K C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    {η : AdjunctionUnitTransformation f g} {p₀ : K ⟶ C} {p₁ : K ⟶ D}
    {h : SSet.Homotopy (p₀ ≫ f) p₁} (d : MixedDiagram η h) :
    intervalFace K 0 ≫ d.hom = p₀ ≫ (CartesianIntervalCorrespondence.correspondence g).sourceInclusion := by
  rw [MixedDiagram.hom, ← Category.assoc, initial_longFace, Category.assoc, d.first,
    ← Category.assoc, face_whiskerRight, Category.assoc, d.left.atSource]

/-- The mixed cylinder has the supplied target, in the literal target fiber. -/
theorem MixedDiagram.target {K C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    {η : AdjunctionUnitTransformation f g} {p₀ : K ⟶ C} {p₁ : K ⟶ D}
    {h : SSet.Homotopy (p₀ ≫ f) p₁} (d : MixedDiagram η h) :
    intervalFace K 1 ≫ d.hom = p₁ ≫ (CartesianIntervalCorrespondence.correspondence g).targetInclusion := by
  rw [MixedDiagram.hom, ← Category.assoc, final_longFace, Category.assoc, d.last, ← Category.assoc]
  exact congrArg (· ≫ (CartesianIntervalCorrespondence.correspondence g).targetInclusion) h.h₁

/-- The same mixed cylinder projects to the mate of the original transformation. -/
theorem MixedDiagram.sourceCoordinate {K C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    {η : AdjunctionUnitTransformation f g} {p₀ : K ⟶ C} {p₁ : K ⟶ D}
    {h : SSet.Homotopy (p₀ ≫ f) p₁} (d : MixedDiagram η h) :
    d.hom ≫ CartesianIntervalCorrespondence.sourceCoordinate g = d.mate.hom :=
  Category.assoc _ _ _

/-- The displayed mixed diagram exists in the very correspondence used for
HTT Proposition 5.2.5.1. -/
theorem exists_mixedDiagram {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} (η : AdjunctionUnitTransformation f g) (hη : η.IsUnit)
    {p₀ : K ⟶ C} {p₁ : K ⟶ D} (h : SSet.Homotopy (p₀ ≫ f) p₁) :
    Nonempty (MixedDiagram η h) := by
  let M := CartesianIntervalCorrespondence.correspondence g
  let σ := stdSimplex.σ (1 : Fin 2)
  let : InnerFibration M.projection :=
    (CartesianIntervalCorrespondence.isCartesianFibration_correspondence g).innerFibration
  obtain ⟨F, hF, hFC⟩ := SliceAdjunction.exists_strictLeftCylinder η hη
  let L := (p₀ ▷ (Δ[1] : SSet.{u})) ≫ F.hom
  let R := h.h ≫ M.targetInclusion
  have hLR : intervalFace K 1 ≫ L = intervalFace K 0 ≫ R := by
    dsimp only [L, R]
    rw [← Category.assoc, face_whiskerRight, Category.assoc, F.atTarget, ← Category.assoc]
    change p₀ ≫ f ≫ M.targetInclusion = (SSet.ι₀ ≫ h.h) ≫ M.targetInclusion
    rw [h.h₀, Category.assoc]
  have hL : L ≫ M.projection = snd K Δ[1] ≫ stdSimplex.δ (2 : Fin 3) ≫ σ := by
    have hδ : stdSimplex.δ (2 : Fin 3) ≫ σ = 𝟙 (Δ[1] : SSet.{u}) :=
      CosimplicialObject.δ_comp_σ_succ' SSet.stdSimplex rfl
    dsimp only [L]
    rw [Category.assoc, F.over, whiskerRight_snd, hδ, Category.comp_id]
  have hR : R ≫ M.projection = snd K Δ[1] ≫ stdSimplex.δ (0 : Fin 3) ≫ σ := by
    have hδ : stdSimplex.δ (0 : Fin 3) ≫ σ =
        SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
      rw [show stdSimplex.δ (0 : Fin 3) ≫ σ = stdSimplex.σ (0 : Fin 1) ≫
          stdSimplex.δ (0 : Fin 2) from
        CosimplicialObject.δ_comp_σ_of_le SSet.stdSimplex (i := 0) (j := 1) (by decide),
        stdSimplex.δ_zero_eq_const, SSet.comp_const]
    have hp : M.targetInclusion ≫ M.projection =
        SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
      change (M.target ≫ pullback.fst _ _) ≫ M.projection = _
      rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]
    dsimp only [R]
    rw [Category.assoc, hp, hδ, SSet.comp_const, SSet.comp_const]
  obtain ⟨T, hT, hT₂, hT₀⟩ := IntervalCorrespondence.exists_triangleCylinder M.projection σ L R hLR hL hR
  exact ⟨⟨F, hF, hFC, T, hT, hT₂, hT₀⟩⟩

/-- The original mixed relative overcategory is coCartesian, with edges
detected by its actual free vertex. -/
theorem MixedDiagram.isCocartesianFibration {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} {η : AdjunctionUnitTransformation f g} {p₀ : K ⟶ C} {p₁ : K ⟶ D}
    {h : SSet.Homotopy (p₀ ≫ f) p₁} (d : MixedDiagram η h) :
    IsCocartesianFibration
      (AssociatedRelativeOvercategory.projection (CartesianIntervalCorrespondence.correspondence g).projection
        d.hom) := by
  let M := CartesianIntervalCorrespondence.correspondence g
  let : InnerFibration M.projection :=
    (CartesianIntervalCorrespondence.isCartesianFibration_correspondence g).innerFibration
  have hM := M.isCocartesianFibration_of_associatedLeft ⟨d.left, d.left_cocartesian⟩
  exact (CocartesianParametrizedOvercategories.isCocartesianFibration_projection hM d.hom d.over).1

/-- The source diagram of the original long parameter in the strict source fiber. -/
theorem MixedDiagram.hom_source_diagram {K C D : SSet.{u}}
    {f : C ⟶ D} {g : D ⟶ C} {η : AdjunctionUnitTransformation f g} {p₀ : K ⟶ C} {p₁ : K ⟶ D}
    {h : SSet.Homotopy (p₀ ≫ f) p₁} (d : MixedDiagram η h) :
    p₀ ≫ (CartesianIntervalCorrespondence.correspondence g).source =
      AssociatedRelativeOvercategory.endpointDiagram d.hom d.over 0 := by
  apply pullback.hom_ext
  · rw [Category.assoc, AssociatedRelativeOvercategory.endpointDiagram_fst]
    exact d.source.symm
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The target diagram of the original long parameter in the strict target fiber. -/
theorem MixedDiagram.hom_target_diagram {K C D : SSet.{u}}
    {f : C ⟶ D} {g : D ⟶ C} {η : AdjunctionUnitTransformation f g} {p₀ : K ⟶ C} {p₁ : K ⟶ D}
    {h : SSet.Homotopy (p₀ ≫ f) p₁} (d : MixedDiagram η h) :
    p₁ ≫ (CartesianIntervalCorrespondence.correspondence g).target =
      AssociatedRelativeOvercategory.endpointDiagram d.hom d.over 1 := by
  apply pullback.hom_ext
  · rw [Category.assoc, AssociatedRelativeOvercategory.endpointDiagram_fst]
    exact d.target.symm
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The literal fibers of the mixed relative overcategory, presented by the
original thin join slices. -/
@[expose]
def MixedDiagram.joinCorrespondence {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} {η : AdjunctionUnitTransformation f g} {p₀ : K ⟶ C} {p₁ : K ⟶ D}
    {h : SSet.Homotopy (p₀ ≫ f) p₁} (d : MixedDiagram η h) :
    IntervalCorrespondence (simplicialOvercategory p₀) (simplicialOvercategory p₁) := by
  let M := CartesianIntervalCorrespondence.correspondence g
  let N := CocartesianParametrizedOvercategories.intervalCorrespondence d.hom d.over
  let E := AssociatedRelativeOvercategory.endpointDiagram d.hom d.over
  have hs : p₀ ≫ M.source = E 0 := d.hom_source_diagram
  have ht : p₁ ≫ M.target = E 1 := d.hom_target_diagram
  let S (i : Fin 2) := correspondenceFiber M.projection i
  let : InnerFibration M.projection :=
    (CartesianIntervalCorrespondence.isCartesianFibration_correspondence g).innerFibration
  let inst (i : Fin 2) : (S i).Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  let L := simplicialOvercategoryPostcomp p₀ M.source ≫
    eqToHom (congrArg simplicialOvercategory hs) ≫ fatOvercategoryComparison (E 0)
  let R := simplicialOvercategoryPostcomp p₁ M.target ≫
    eqToHom (congrArg simplicialOvercategory ht) ≫ fatOvercategoryComparison (E 1)
  have hL : categoricalEquivalences L := by
    let : (S 0).Quasicategory := inst 0
    exact categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_simplicialOvercategoryPostcomp p₀ M.source M.sourceEquivalence)
      (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
        (categoricalEquivalences_fatOvercategoryComparison _))
  have hR : categoricalEquivalences R := by
    let : (S 1).Quasicategory := inst 1
    exact categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_simplicialOvercategoryPostcomp p₁ M.target M.targetEquivalence)
      (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
        (categoricalEquivalences_fatOvercategoryComparison _))
  exact
    { total := N.total
      projection := N.projection
      source := L ≫ N.source
      target := R ≫ N.target
      sourceEquivalence := categoricalEquivalences.comp_mem _ _ hL N.sourceEquivalence
      targetEquivalence := categoricalEquivalences.comp_mem _ _ hR N.targetEquivalence }

section MixedFaces

variable {K C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
  {η : AdjunctionUnitTransformation f g} {p₀ : K ⟶ C} {p₁ : K ⟶ D}
  {h : SSet.Homotopy (p₀ ≫ f) p₁} (d : MixedDiagram η h)

/-- The ambient projection used for the mixed diagram. -/
abbrev mixedProjection (g : D ⟶ C) :=
  (CartesianIntervalCorrespondence.correspondence g).projection

/-- The original base triangle has two final vertices at the target. -/
abbrev mixedBaseTriangle : (Δ[2] : SSet.{u}) ⟶ Δ[1] :=
  stdSimplex.σ (1 : Fin 2)

/-- The restriction of the original base triangle to a face. -/
abbrev mixedBaseFace (i : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[1] :=
  stdSimplex.δ i ≫ mixedBaseTriangle

private theorem mixedBaseFace_first : mixedBaseFace 2 = 𝟙 (Δ[1] : SSet.{u}) :=
  CosimplicialObject.δ_comp_σ_succ' SSet.stdSimplex rfl

private theorem mixedBaseFace_long : mixedBaseFace 1 = 𝟙 (Δ[1] : SSet.{u}) :=
  CosimplicialObject.δ_comp_σ_self' SSet.stdSimplex rfl

private theorem mixedBaseFace_last : mixedBaseFace 0 =
    SliceAdjunction.pointMap (Δ[1] : SSet.{u}) ≫ SliceAdjunction.endpoint 1 := by
  rw [mixedBaseFace, show stdSimplex.δ (0 : Fin 3) ≫ mixedBaseTriangle =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) from
    CosimplicialObject.δ_comp_σ_of_le SSet.stdSimplex (i := 0) (j := 1) (by decide),
    stdSimplex.δ_zero_eq_const, SSet.comp_const, SSet.comp_const]

private theorem isPullback_product_point (A B : SSet.{u}) :
    IsPullback (fst A B) (snd A B) (SliceAdjunction.pointMap A) (SliceAdjunction.pointMap B) := by
  let w := stdSimplex.isTerminalObj₀.hom_ext
    (fst A B ≫ SliceAdjunction.pointMap A) (snd A B ≫ SliceAdjunction.pointMap B)
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w (fun s ↦ lift s.fst s.snd)
    (fun _ ↦ lift_fst ..) (fun _ ↦ lift_snd ..) (fun _ _ h₁ h₂ ↦ ?_)⟩⟩
  exact CartesianMonoidalCategory.hom_ext _ _ (h₁.trans (lift_fst ..).symm)
    (h₂.trans (lift_snd ..).symm)

/-- The original mixed triangle as a diagram over its full triangular base. -/
def MixedDiagram.triangleParameter :
    K ⊗ (Δ[2] : SSet.{u}) ⟶ pullback (mixedProjection g) mixedBaseTriangle :=
  pullback.lift d.triangle (snd K Δ[2]) d.triangle_over

@[reassoc (attr := simp)]
theorem MixedDiagram.triangleParameter_fst :
    d.triangleParameter ≫ pullback.fst (mixedProjection g) mixedBaseTriangle = d.triangle :=
  pullback.lift_fst ..

@[reassoc (attr := simp)]
theorem MixedDiagram.triangleParameter_snd :
    d.triangleParameter ≫ pullback.snd (mixedProjection g) mixedBaseTriangle = snd K Δ[2] :=
  pullback.lift_snd ..

/-- The original restricted diagram on the literal ambient pullback for face `i`. -/
def MixedDiagram.faceParameter (i : Fin 3) :
    K ⊗ (Δ[1] : SSet.{u}) ⟶ pullback (mixedProjection g) (mixedBaseFace i) :=
  pullback.lift ((K ◁ stdSimplex.δ i) ≫ d.triangle) (snd K Δ[1]) (by
    rw [Category.assoc, d.triangle_over, whiskerLeft_snd_assoc])

@[reassoc (attr := simp)]
theorem MixedDiagram.faceParameter_fst (i : Fin 3) :
    d.faceParameter i ≫ pullback.fst (mixedProjection g) (mixedBaseFace i) =
      (K ◁ stdSimplex.δ i) ≫ d.triangle :=
  pullback.lift_fst ..

@[reassoc (attr := simp)]
theorem MixedDiagram.faceParameter_snd (i : Fin 3) :
    d.faceParameter i ≫ pullback.snd (mixedProjection g) (mixedBaseFace i) = snd K Δ[1] :=
  pullback.lift_snd ..

/-- The short face at the source retains exactly the supplied unit cylinder. -/
theorem MixedDiagram.faceParameter_first :
    d.faceParameter 2 ≫ pullback.fst (mixedProjection g) (mixedBaseFace 2) =
      (p₀ ▷ (Δ[1] : SSet.{u})) ≫ d.left.hom :=
  (d.faceParameter_fst _).trans d.first

/-- The long face retains exactly the mixed homotopy. -/
theorem MixedDiagram.faceParameter_long :
    d.faceParameter 1 ≫ pullback.fst (mixedProjection g) (mixedBaseFace 1) = d.hom :=
  d.faceParameter_fst _

/-- The short face at the target retains the originally supplied transformation. -/
theorem MixedDiagram.faceParameter_last :
    d.faceParameter 0 ≫ pullback.fst (mixedProjection g) (mixedBaseFace 0) =
      h.h ≫ (CartesianIntervalCorrespondence.correspondence g).targetInclusion :=
  (d.faceParameter_fst _).trans d.last

section FirstTransport

open AssociatedRelativeOvercategory (endpointDiagram endpointDiagram_fst endpointIso
  relativeCone relativeCone_over relativeConeAt relativeConeAt_eq relativeConeAt_fst
  relativeCone_projection)
open IntervalCorrespondence (intervalEdge)

/-- The first parameter in the original ambient adjunction correspondence. -/
abbrev MixedDiagram.firstParameter : K ⊗ (Δ[1] : SSet.{u}) ⟶
    (CartesianIntervalCorrespondence.correspondence g).total :=
  (p₀ ▷ Δ[1]) ≫ d.left.hom

@[reassoc]
private theorem MixedDiagram.firstParameter_over :
    d.firstParameter ≫ mixedProjection g = snd K Δ[1] := by
  rw [MixedDiagram.firstParameter, Category.assoc, d.left.over, whiskerRight_snd]

private theorem MixedDiagram.firstParameter_source :
    p₀ ≫ (CartesianIntervalCorrespondence.correspondence g).source =
      endpointDiagram d.firstParameter d.firstParameter_over 0 := by
  apply pullback.hom_ext
  · rw [Category.assoc, endpointDiagram_fst, MixedDiagram.firstParameter,
      face_whiskerRight_assoc, d.left.atSource]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem MixedDiagram.firstParameter_target :
    (p₀ ≫ f) ≫ (CartesianIntervalCorrespondence.correspondence g).target =
      endpointDiagram d.firstParameter d.firstParameter_over 1 := by
  apply pullback.hom_ext
  · rw [Category.assoc, endpointDiagram_fst, MixedDiagram.firstParameter,
      face_whiskerRight_assoc, d.left.atTarget, Category.assoc]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private abbrev thinSliceToFat {A B L : SSet.{u}} {a : L ⟶ A} {b : L ⟶ B}
    (j : A ⟶ B) (w : a ≫ j = b) : simplicialOvercategory a ⟶ fatOvercategory b :=
  simplicialOvercategoryPostcomp a j ≫ eqToHom (congrArg simplicialOvercategory w) ≫
    fatOvercategoryComparison b

private theorem thinSliceToFat_extension {A B L T : SSet.{u}} {a : L ⟶ A} {b : L ⟶ B}
    (j : A ⟶ B) (w : a ≫ j = b) (k : T ⟶ simplicialOvercategory a) :
    (fatOvercategoryHomEquiv b T (k ≫ thinSliceToFat j w)).val =
      fatJoinComparison T L ≫ (simplicialOvercategoryHomEquiv a T k).val ≫ j := by
  subst b
  rw [thinSliceToFat, eqToHom_refl, Category.id_comp, ← Category.assoc,
    fatOvercategoryHomEquiv_comparison, simplicialOvercategoryHomEquiv_postcomp]

/-- The initial thin slice included into the first parameter's relative slice. -/
def MixedDiagram.firstSource : simplicialOvercategory p₀ ⟶
    ParametrizedFatOvercategory.obj (mixedProjection g) d.firstParameter :=
  thinSliceToFat _ d.firstParameter_source ≫
    (endpointIso d.firstParameter d.firstParameter_over 0).inv ≫ pullback.fst _ _

/-- The intermediate thin slice included into the first parameter's relative slice. -/
def MixedDiagram.firstTarget : simplicialOvercategory (p₀ ≫ f) ⟶
    ParametrizedFatOvercategory.obj (mixedProjection g) d.firstParameter :=
  thinSliceToFat _ d.firstParameter_target ≫
    (endpointIso d.firstParameter d.firstParameter_over 1).inv ≫ pullback.fst _ _

private abbrev firstCone := (fatOvercategoryHomEquiv p₀ (simplicialOvercategory p₀)
  (fatOvercategoryComparison p₀)).val

private theorem firstCone_extension : firstCone (p₀ := p₀) =
    fatJoinComparison (simplicialOvercategory p₀) K ≫
      (simplicialOvercategoryHomEquiv p₀ _ (𝟙 _)).val := by
  simpa only [Category.id_comp] using fatOvercategoryHomEquiv_comparison p₀ (𝟙 _)

private theorem firstCone_over : (firstCone (p₀ := p₀) ▷ Δ[1] ≫ d.left.hom) ≫
    mixedProjection g = snd _ Δ[1] := by
  rw [Category.assoc, d.left.over, whiskerRight_snd]

private theorem firstCone_fixed : fatJoinInr (simplicialOvercategory p₀) K ▷ Δ[1] ≫
    (firstCone (p₀ := p₀) ▷ Δ[1] ≫ d.left.hom) = d.firstParameter := by
  rw [← comp_whiskerRight_assoc]
  exact congrArg (fun v ↦ (v ▷ (Δ[1] : SSet.{u})) ≫ d.left.hom)
    (fatOvercategoryHomEquiv p₀ _ (fatOvercategoryComparison p₀)).property

/-- A cone on the source is carried along the actual unit cylinder, giving
strict coCartesian transport on the original first parameter. -/
def MixedDiagram.firstCylinder : simplicialOvercategory p₀ ⊗ Δ[1] ⟶
    ParametrizedFatOvercategory.obj (mixedProjection g) d.firstParameter :=
  relativeCone d.firstParameter d.firstParameter_over _ (firstCone_over d) (firstCone_fixed d)

/-- The first cylinder follows the original interval coordinate. -/
theorem MixedDiagram.firstCylinder_over :
    d.firstCylinder ≫ AssociatedRelativeOvercategory.projection (mixedProjection g)
      d.firstParameter = snd _ Δ[1] := relativeCone_over ..

/-- The first cylinder starts at the original source inclusion. -/
theorem MixedDiagram.firstCylinder_source : intervalFace _ 0 ≫ d.firstCylinder = d.firstSource := by
  unfold MixedDiagram.firstCylinder MixedDiagram.firstSource
  rw [← relativeConeAt_fst]
  have h := relativeConeAt_eq d.firstParameter d.firstParameter_over _ (firstCone_over d)
    (firstCone_fixed d) 0 (thinSliceToFat _ d.firstParameter_source) (by
      rw [face_whiskerRight_assoc, d.left.atSource,
        ← Category.id_comp (thinSliceToFat _ d.firstParameter_source), thinSliceToFat_extension,
        firstCone_extension]
      simp only [Category.assoc])
  rw [← h, Category.assoc, Iso.hom_inv_id_assoc]

/-- The first cylinder exhibits the literal postcomposition map `F_*`. -/
theorem MixedDiagram.firstCylinder_target : intervalFace _ 1 ≫ d.firstCylinder =
    simplicialOvercategoryPostcomp p₀ f ≫ d.firstTarget := by
  unfold MixedDiagram.firstCylinder MixedDiagram.firstTarget
  rw [← relativeConeAt_fst, ← Category.assoc (simplicialOvercategoryPostcomp p₀ f)]
  have h := relativeConeAt_eq d.firstParameter d.firstParameter_over _ (firstCone_over d)
    (firstCone_fixed d) 1 (simplicialOvercategoryPostcomp p₀ f ≫ thinSliceToFat _ d.firstParameter_target) (by
      rw [face_whiskerRight_assoc, d.left.atTarget, thinSliceToFat_extension,
        ← Category.id_comp (simplicialOvercategoryPostcomp p₀ f), simplicialOvercategoryHomEquiv_postcomp,
        firstCone_extension]
      simp only [Category.assoc])
  rw [← h, Category.assoc, Iso.hom_inv_id_assoc]

private theorem MixedDiagram.firstCylinder_cocartesian [C.Quasicategory] [D.Quasicategory]
    (x : (simplicialOvercategory p₀) _⦋0⦌) :
    IsCocartesianEdge (AssociatedRelativeOvercategory.projection (mixedProjection g) d.firstParameter)
      (intervalEdge x ≫ d.firstCylinder) := by
  let M := CartesianIntervalCorrespondence.correspondence g
  let : InnerFibration M.projection :=
    (CartesianIntervalCorrespondence.isCartesianFibration_correspondence g).innerFibration
  have hM := M.isCocartesianFibration_of_associatedLeft ⟨d.left, d.left_cocartesian⟩
  apply ((CocartesianParametrizedOvercategories.isCocartesianFibration_projection hM
    d.firstParameter d.firstParameter_over).2 _).2
  rw [Category.assoc, MixedDiagram.firstCylinder, relativeCone_projection, ← comp_whiskerRight_assoc,
    ← Category.assoc, intervalEdge, lift_whiskerRight, SSet.const_comp]
  exact d.left_cocartesian _

end FirstTransport

section EndpointCompatibility

open AssociatedRelativeOvercategory (absoluteExtension_fst constantColor cylinder_endpointJoin_assoc
  endpointDiagram endpointHomEquiv endpointHomEquiv_precomp endpointIso endpointJoin endpointDiagram_fst fiberPairsIso
  fiberPairsIso_inv_first_assoc fiberPairsIso_inv_second_assoc inl_endpointJoin_assoc overProbeEquiv)
open ParametrizedFatOvercategory (changeBaseMap changeBaseMap_path changeBaseMap_projection cylinderIso
  cylinderIso_fst cylinderIso_snd_fst cylinderIso_snd_snd homEquiv homEquiv_inl homEquiv_middle_left
  obj_hom_ext overObj path pathCylinderEquiv projection restrictShape restrictShape_path
  restrictShape_projection)

private def coneCylinderCoordinates (Z K : SSet.{u}) :
    (Z ⊗ K) ⊗ Δ[1] ⟶ K ⊗ ((Δ[1] : SSet.{u}) ⊗ Z) :=
  lift (fst _ _ ≫ snd Z K) (lift (snd _ _) (fst _ _ ≫ fst Z K))

private theorem endpointCylinder_coordinates (Z K : SSet.{u}) (i : Fin 2) :
    (fiberPairsIso Z K i).inv ▷ Δ[1] ≫ (cylinderIso K (constantColor Z i)).hom =
      coneCylinderCoordinates Z K := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [coneCylinderCoordinates, Category.assoc, cylinderIso_fst, whiskerRight_fst_assoc,
      fiberPairsIso_inv_second_assoc, lift_fst, Category.comp_id]
  · apply CartesianMonoidalCategory.hom_ext
    · simp only [coneCylinderCoordinates, Category.assoc, cylinderIso_snd_fst, whiskerRight_snd,
        lift_snd_assoc, lift_fst]
    · simp only [coneCylinderCoordinates, Category.assoc, cylinderIso_snd_snd, whiskerRight_fst_assoc,
        lift_snd]
      exact congrArg (fst (Z ⊗ K) Δ[1] ≫ ·) (AssociatedRelativeOvercategory.fiberPairsIso_inv_first Z K i)

private def endpointConeMap {L M Z : SSet.{u}} {q : M ⟶ Δ[1]}
    (p : L ⊗ Δ[1] ⟶ M) (hp : p ≫ q = snd L Δ[1]) (i : Fin 2)
    (a : Z ⟶ fatOvercategory (endpointDiagram p hp i)) :
    Over.mk (constantColor Z i) ⟶ overObj q p :=
  overProbeEquiv (AssociatedRelativeOvercategory.projection q p) i (a ≫ (endpointIso p hp i).inv)

private theorem endpointConeMap_left {L M Z : SSet.{u}} {q : M ⟶ Δ[1]}
    (p : L ⊗ Δ[1] ⟶ M) (hp : p ≫ q = snd L Δ[1]) (i : Fin 2)
    (a : Z ⟶ fatOvercategory (endpointDiagram p hp i)) :
    (endpointConeMap p hp i a).left = a ≫ (endpointIso p hp i).inv ≫ pullback.fst _ _ :=
  (Category.assoc ..)

private theorem endpointConeMap_cone {L M Z : SSet.{u}} {q : M ⟶ Δ[1]}
    (p : L ⊗ Δ[1] ⟶ M) (hp : p ≫ q = snd L Δ[1]) (i : Fin 2)
    (a : Z ⟶ fatOvercategory (endpointDiagram p hp i)) :
    (fatOvercategoryHomEquiv _ Z a).val ≫ pullback.fst _ _ =
      endpointJoin Z L i ≫ (homEquiv (constantColor Z i) q p hp (endpointConeMap p hp i a)).val.left := by
  have h : endpointHomEquiv p hp i Z (a ≫ (endpointIso p hp i).inv) = a := by
    rw [endpointHomEquiv_precomp, show endpointHomEquiv p hp i _ (endpointIso p hp i).inv = 𝟙 _
      from Equiv.apply_symm_apply _ _, Category.comp_id]
  conv_lhs => rw [← h]
  simp only [endpointHomEquiv, Equiv.trans_apply, Equiv.apply_symm_apply,
    AssociatedRelativeOvercategory.extensionEquiv, Equiv.coe_fn_mk]
  exact absoluteExtension_fst ..

@[reassoc]
private theorem endpointConeMap_projection {L M Z : SSet.{u}} {q : M ⟶ Δ[1]}
    (p : L ⊗ Δ[1] ⟶ M) (hp : p ≫ q = snd L Δ[1]) (i : Fin 2)
    (a : Z ⟶ fatOvercategory (endpointDiagram p hp i)) :
    (endpointConeMap p hp i a).left ≫ projection q p =
      fatJoinInl Z L ≫ (fatOvercategoryHomEquiv _ Z a).val ≫ pullback.fst _ _ := by
  rw [endpointConeMap_cone, inl_endpointJoin_assoc]
  exact (congrArg Over.Hom.left (homEquiv_inl _ q p hp (endpointConeMap p hp i a))).symm

private theorem endpointConeMap_path {L M Z : SSet.{u}} {q : M ⟶ Δ[1]}
    (p : L ⊗ Δ[1] ⟶ M) (hp : p ≫ q = snd L Δ[1]) (i : Fin 2)
    (a : Z ⟶ fatOvercategory (endpointDiagram p hp i)) :
    coneCylinderCoordinates Z L ≫ uncurry (uncurry ((endpointConeMap p hp i a).left ≫ path q p)) =
      fatJoinCylinder Z L ≫ (fatOvercategoryHomEquiv _ Z a).val ≫ pullback.fst _ _ := by
  rw [endpointConeMap_cone, cylinder_endpointJoin_assoc, ← endpointCylinder_coordinates,
    Category.assoc]
  exact congrArg ((fiberPairsIso Z L i).inv ▷ Δ[1] ≫ ·) (homEquiv_middle_left _ _ _ _ _).symm

private theorem changeBaseMap_endpoint_eq {L M M' Z X S : SSet.{u}}
    {q : M ⟶ Δ[1]} {q' : M' ⟶ Δ[1]} {r : X ⟶ S} {α β : Δ[1] ⟶ S}
    {u : M ⟶ X} {v : M' ⟶ X} {P : L ⊗ S ⟶ X}
    {p : L ⊗ Δ[1] ⟶ M} {p' : L ⊗ Δ[1] ⟶ M'}
    (hp : p ≫ q = snd L Δ[1]) (hp' : p' ≫ q' = snd L Δ[1])
    (wu : u ≫ r = q ≫ α) (wv : v ≫ r = q' ≫ β)
    (hu : p ≫ u = (L ◁ α) ≫ P) (hv : p' ≫ v = (L ◁ β) ≫ P)
    (i j : Fin 2) (a : Z ⟶ fatOvercategory (endpointDiagram p hp i))
    (b : Z ⟶ fatOvercategory (endpointDiagram p' hp' j))
    (w : (fatOvercategoryHomEquiv _ Z a).val ≫ pullback.fst _ _ ≫ u =
      (fatOvercategoryHomEquiv _ Z b).val ≫ pullback.fst _ _ ≫ v) :
    (endpointConeMap p hp i a).left ≫ changeBaseMap wu hu =
      (endpointConeMap p' hp' j b).left ≫ changeBaseMap wv hv := by
  apply obj_hom_ext
  · simp only [Category.assoc, changeBaseMap_projection, endpointConeMap_projection_assoc]
    exact congrArg (fatJoinInl Z L ≫ ·) w
  · rw [Category.assoc, changeBaseMap_path, ← Category.assoc (endpointConeMap p hp i a).left,
      Category.assoc (endpointConeMap p' hp' j b).left, changeBaseMap_path,
      ← Category.assoc (endpointConeMap p' hp' j b).left]
    apply uncurry_injective
    apply uncurry_injective
    have : IsIso (coneCylinderCoordinates Z L) := by
      rw [← endpointCylinder_coordinates Z L i]
      infer_instance
    rw [← cancel_epi (coneCylinderCoordinates Z L)]
    simp only [ParametrizedFatOvercategory.paths, Functor.comp_map, uncurry_natural_right,
      ← Category.assoc, endpointConeMap_path]
    simpa only [Category.assoc] using congrArg (fatJoinCylinder Z L ≫ ·) w

/-- Restricting a parametrized diagram and taking its endpoint commute. -/
theorem endpointDiagram_restrictShape {K L M : SSet.{u}} {q : M ⟶ Δ[1]}
    (i : K ⟶ L) (p : L ⊗ Δ[1] ⟶ M) (hp : p ≫ q = snd L Δ[1]) (j : Fin 2) :
    i ≫ endpointDiagram p hp j =
      endpointDiagram ((i ▷ Δ[1]) ≫ p) (by rw [Category.assoc, hp, whiskerRight_snd]) j := by
  apply pullback.hom_ext
  · rw [Category.assoc, endpointDiagram_fst, endpointDiagram_fst,
      ← Category.assoc, face_whiskerRight_assoc, Category.assoc]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem coneCylinderCoordinates_restrictShape {K L Z : SSet.{u}} (i : K ⟶ L) :
    coneCylinderCoordinates Z K ≫ (i ▷ ((Δ[1] : SSet.{u}) ⊗ Z)) =
      ((Z ◁ i) ▷ Δ[1]) ≫ coneCylinderCoordinates Z L := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [coneCylinderCoordinates, Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst,
      whiskerRight_fst_assoc]
    rw [whiskerLeft_snd]
  · apply CartesianMonoidalCategory.hom_ext
    · simp only [coneCylinderCoordinates, Category.assoc,
        lift_snd_assoc, lift_fst, whiskerRight_snd]
    · simp only [coneCylinderCoordinates, Category.assoc, whiskerRight_snd_assoc,
        lift_snd_assoc, lift_snd, whiskerRight_fst_assoc, whiskerLeft_fst]

/-- Restricting the diagram shape commutes with the strict endpoint inclusions. -/
theorem restrictShape_endpoint {K L M Z : SSet.{u}} {q : M ⟶ Δ[1]}
    (i : K ⟶ L) (p : L ⊗ Δ[1] ⟶ M) (hp : p ≫ q = snd L Δ[1]) (j : Fin 2)
    (a : Z ⟶ fatOvercategory (endpointDiagram p hp j)) :
    let p' := (i ▷ (Δ[1] : SSet.{u})) ≫ p
    let hp' : p' ≫ q = snd K Δ[1] := by rw [Category.assoc, hp, whiskerRight_snd]
    let b := a ≫ fatOvercategoryChange (r := endpointDiagram p' hp' j) (endpointDiagram p hp j) i (𝟙 _)
      ((Category.comp_id _).trans (endpointDiagram_restrictShape i p hp j))
    (a ≫ (endpointIso p hp j).inv ≫ pullback.fst _ _) ≫ restrictShape i q p =
      b ≫ (endpointIso p' hp' j).inv ≫ pullback.fst _ _ := by
  let p' := (i ▷ (Δ[1] : SSet.{u})) ≫ p
  have hp' : p' ≫ q = snd K Δ[1] := by rw [Category.assoc, hp, whiskerRight_snd]
  let b := a ≫ fatOvercategoryChange (r := endpointDiagram p' hp' j) (endpointDiagram p hp j) i (𝟙 _)
    ((Category.comp_id _).trans (endpointDiagram_restrictShape i p hp j))
  have hb : (fatOvercategoryHomEquiv (endpointDiagram p' hp' j) Z b).val =
      fatJoin.map (𝟙 Z) i ≫ (fatOvercategoryHomEquiv (endpointDiagram p hp j) Z a).val := by
    rw [fatOvercategoryHomEquiv_change, Category.comp_id]
  change (endpointConeMap p hp j a).left ≫ restrictShape i q p = (endpointConeMap p' hp' j b).left
  apply obj_hom_ext
  · rw [Category.assoc, restrictShape_projection, endpointConeMap_projection, endpointConeMap_projection,
      hb, ← Category.assoc, ← Category.assoc, fatJoin.inl_map_assoc, Category.id_comp]
  · rw [Category.assoc, restrictShape_path, ← Category.assoc (endpointConeMap p hp j a).left]
    apply uncurry_injective
    apply uncurry_injective
    have : IsIso (coneCylinderCoordinates Z K) := by
      rw [← endpointCylinder_coordinates Z K j]
      infer_instance
    rw [← cancel_epi (coneCylinderCoordinates Z K), uncurry_natural_right, uncurry_pre_app,
      ← Category.assoc]
    change (coneCylinderCoordinates Z K ≫ (i ▷ ((Δ[1] : SSet.{u}) ⊗ Z))) ≫ _ =
      coneCylinderCoordinates Z K ≫ uncurry (uncurry ((endpointConeMap p' hp' j b).left ≫ path q p'))
    rw [coneCylinderCoordinates_restrictShape, Category.assoc, endpointConeMap_path, endpointConeMap_path, hb]
    simp only [Category.assoc, fatJoin.cylinder_map_assoc, id_tensorHom]


end EndpointCompatibility

/-- On either edge projecting to the whole interval, the original ambient
correspondence includes into the triangular pullback. -/
def mixedIntervalInclusion (g : D ⟶ C) (i : Fin 3) (hi : mixedBaseFace i = 𝟙 _) :
    (CartesianIntervalCorrespondence.correspondence g).total ⟶
      pullback (mixedProjection g) mixedBaseTriangle :=
  pullback.lift (𝟙 _) (mixedProjection g ≫ stdSimplex.δ i) (by
    rw [Category.id_comp, Category.assoc, show stdSimplex.δ i ≫ mixedBaseTriangle = _ from hi,
      Category.comp_id])

private theorem mixedIntervalInclusion_fst (g : D ⟶ C) (i : Fin 3) (hi : mixedBaseFace i = 𝟙 _) :
    mixedIntervalInclusion g i hi ≫ pullback.fst _ mixedBaseTriangle = 𝟙 _ := pullback.lift_fst ..

private theorem mixedIntervalInclusion_over (g : D ⟶ C) (i : Fin 3) (hi : mixedBaseFace i = 𝟙 _) :
    mixedIntervalInclusion g i hi ≫ pullback.snd _ mixedBaseTriangle =
      mixedProjection g ≫ stdSimplex.δ i := pullback.lift_snd ..

private theorem isPullback_mixedIntervalInclusion (g : D ⟶ C) (i : Fin 3)
    (hi : mixedBaseFace i = 𝟙 _) :
    IsPullback (mixedIntervalInclusion g i hi) (mixedProjection g)
      (pullback.snd _ mixedBaseTriangle) (stdSimplex.δ i) := by
  apply IsPullback.of_right _ (mixedIntervalInclusion_over g i hi)
    (IsPullback.of_hasPullback (mixedProjection g) mixedBaseTriangle)
  rw [mixedIntervalInclusion_fst, show stdSimplex.δ i ≫ mixedBaseTriangle = _ from hi]
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

private theorem MixedDiagram.firstParameter_restrict :
    d.firstParameter ≫ mixedIntervalInclusion g 2 mixedBaseFace_first =
      (K ◁ stdSimplex.δ (2 : Fin 3)) ≫ d.triangleParameter := by
  apply pullback.hom_ext
  · simp only [Category.assoc, mixedIntervalInclusion_fst, Category.comp_id,
      d.triangleParameter_fst, d.first, MixedDiagram.firstParameter]
  · simp only [Category.assoc, mixedIntervalInclusion_over, d.firstParameter_over_assoc,
      d.triangleParameter_snd, whiskerLeft_snd]

private theorem MixedDiagram.hom_restrict_long :
    d.hom ≫ mixedIntervalInclusion g 1 mixedBaseFace_long =
      (K ◁ stdSimplex.δ (1 : Fin 3)) ≫ d.triangleParameter := by
  apply pullback.hom_ext
  · simp only [Category.assoc, mixedIntervalInclusion_fst, Category.comp_id,
      d.triangleParameter_fst, MixedDiagram.hom]
  · simp only [Category.assoc, mixedIntervalInclusion_over, reassoc_of% d.over,
      d.triangleParameter_snd, whiskerLeft_snd]

open CocartesianParametrizedOvercategories (productDiagram)

/-- The target product lies in the mixed triangle along the original last face. -/
def mixedLastProductInclusion (g : D ⟶ C) :
    D ⊗ (Δ[1] : SSet.{u}) ⟶ pullback (mixedProjection g) mixedBaseTriangle :=
  (IsPullback.of_hasPullback (mixedProjection g) mixedBaseTriangle).lift
    (fst D Δ[1] ≫ (CartesianIntervalCorrespondence.correspondence g).targetInclusion)
    (snd D Δ[1] ≫ stdSimplex.δ (0 : Fin 3)) (by
      have hw := ((isPullback_product_point D Δ[1]).paste_horiz
        (SliceAdjunction.isPullback_endpointInclusion g).2).w
      change (_ ≫ _) ≫ mixedProjection g = (snd D Δ[1] ≫ _) ≫ mixedBaseTriangle
      rw [Category.assoc (snd D Δ[1]), show stdSimplex.δ (0 : Fin 3) ≫ mixedBaseTriangle = _
        from mixedBaseFace_last]
      exact hw)

private theorem mixedLastProductInclusion_fst (g : D ⟶ C) :
    mixedLastProductInclusion g ≫ pullback.fst _ mixedBaseTriangle =
      fst D Δ[1] ≫ (CartesianIntervalCorrespondence.correspondence g).targetInclusion :=
  IsPullback.lift_fst ..

private theorem mixedLastProductInclusion_over (g : D ⟶ C) :
    mixedLastProductInclusion g ≫ pullback.snd _ mixedBaseTriangle =
      snd D Δ[1] ≫ stdSimplex.δ (0 : Fin 3) := IsPullback.lift_snd ..

/-- The product presentation is a pullback over the actual last face of the mixed triangle. -/
theorem isPullback_mixedLastProductInclusion (g : D ⟶ C) :
    IsPullback (mixedLastProductInclusion g) (snd D Δ[1]) (pullback.snd _ mixedBaseTriangle)
      (stdSimplex.δ (0 : Fin 3)) := by
  apply IsPullback.of_right _ (mixedLastProductInclusion_over g)
    (IsPullback.of_hasPullback (mixedProjection g) mixedBaseTriangle)
  rw [mixedLastProductInclusion_fst, show stdSimplex.δ (0 : Fin 3) ≫ mixedBaseTriangle = _
    from mixedBaseFace_last]
  exact (isPullback_product_point D Δ[1]).paste_horiz (SliceAdjunction.isPullback_endpointInclusion g).2

private theorem MixedDiagram.productDiagram_restrict_last :
    productDiagram h.h ≫ mixedLastProductInclusion g =
      (K ◁ stdSimplex.δ (0 : Fin 3)) ≫ d.triangleParameter := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, d.triangleParameter_fst, d.last]
    rw [mixedLastProductInclusion_fst]
    exact lift_fst_assoc ..
  · rw [Category.assoc, Category.assoc, d.triangleParameter_snd, mixedLastProductInclusion_over,
      whiskerLeft_snd]
    exact lift_snd_assoc ..

/-- The actual ambient map from a mixed face to the mixed triangle. -/
def mixedFaceInclusion (g : D ⟶ C) (i : Fin 3) :
    pullback (mixedProjection g) (mixedBaseFace i) ⟶
      pullback (mixedProjection g) mixedBaseTriangle :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ stdSimplex.δ i) (by
    rw [Category.assoc]
    exact pullback.condition)

private theorem mixedFaceInclusion_over (g : D ⟶ C) (i : Fin 3) :
    mixedFaceInclusion g i ≫ pullback.snd _ mixedBaseTriangle =
      pullback.snd _ (mixedBaseFace i) ≫ stdSimplex.δ i :=
  pullback.lift_snd ..

private theorem isPullback_mixedFaceInclusion (g : D ⟶ C) (i : Fin 3) :
    IsPullback (mixedFaceInclusion g i) (pullback.snd _ (mixedBaseFace i))
      (pullback.snd _ mixedBaseTriangle) (stdSimplex.δ i) := by
  apply IsPullback.of_right _ (mixedFaceInclusion_over g i)
    (IsPullback.of_hasPullback (mixedProjection g) mixedBaseTriangle)
  change IsPullback (mixedFaceInclusion g i ≫ pullback.fst _ _)
    (pullback.snd _ _) (mixedProjection g) (mixedBaseFace i)
  rw [show mixedFaceInclusion g i ≫ pullback.fst _ _ = pullback.fst _ (mixedBaseFace i)
    from pullback.lift_fst ..]
  exact IsPullback.of_hasPullback _ _

private theorem faceParameter_restrict (i : Fin 3) :
    d.faceParameter i ≫ mixedFaceInclusion g i =
      (K ◁ stdSimplex.δ i) ≫ d.triangleParameter := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, d.triangleParameter_fst,
      show mixedFaceInclusion g i ≫ pullback.fst _ _ = pullback.fst _ (mixedBaseFace i)
      from pullback.lift_fst .., d.faceParameter_fst]
  · rw [Category.assoc, Category.assoc, d.triangleParameter_snd, mixedFaceInclusion_over,
      d.faceParameter_snd_assoc, whiskerLeft_snd]

section ShortTransport

open ParametrizedFatOvercategory

/-- Include the slice of the original first parameter into the triangle slice. -/
def MixedDiagram.firstSliceMap : obj (mixedProjection g) d.firstParameter ⟶
    obj (pullback.snd _ mixedBaseTriangle) d.triangleParameter :=
  changeBaseMap (mixedIntervalInclusion_over g 2 mixedBaseFace_first) d.firstParameter_restrict

/-- The first parameter presents the pullback of the triangle slice to its first face. -/
theorem MixedDiagram.isPullback_firstSliceMap :
    IsPullback d.firstSliceMap
      (AssociatedRelativeOvercategory.projection (mixedProjection g) d.firstParameter)
      (projection (pullback.snd _ mixedBaseTriangle) d.triangleParameter ≫
        pullback.snd _ mixedBaseTriangle)
      (stdSimplex.δ (2 : Fin 3)) :=
  isPullback_changeBaseMap_over (isPullback_mixedIntervalInclusion g 2 mixedBaseFace_first)
    d.firstParameter_restrict d.firstParameter_over

/-- Include the original long-face relative slice into the triangle slice. -/
def MixedDiagram.longSliceMap : obj (mixedProjection g) d.hom ⟶
    obj (pullback.snd _ mixedBaseTriangle) d.triangleParameter :=
  changeBaseMap (mixedIntervalInclusion_over g 1 mixedBaseFace_long) d.hom_restrict_long

/-- The long-face correspondence is the pullback of the triangle slice along
the original long edge. -/
theorem MixedDiagram.isPullback_longSliceMap :
    IsPullback d.longSliceMap
      (AssociatedRelativeOvercategory.projection (mixedProjection g) d.hom)
      (projection (pullback.snd _ mixedBaseTriangle) d.triangleParameter ≫
        pullback.snd _ mixedBaseTriangle)
      (stdSimplex.δ (1 : Fin 3)) :=
  isPullback_changeBaseMap_over (isPullback_mixedIntervalInclusion g 1 mixedBaseFace_long)
    d.hom_restrict_long d.over

/-- The product slice cylinder maps into the original mixed triangle over its last face. -/
def MixedDiagram.lastProductSliceMap :
    obj (snd D Δ[1]) (productDiagram h.h) ⟶
      obj (pullback.snd _ mixedBaseTriangle) d.triangleParameter :=
  changeBaseMap (mixedLastProductInclusion_over g) d.productDiagram_restrict_last

/-- The product presentation cuts out the pullback of the triangle slice to its last face. -/
theorem MixedDiagram.isPullback_lastProductSliceMap :
    IsPullback d.lastProductSliceMap
      (AssociatedRelativeOvercategory.projection (snd D Δ[1]) (productDiagram h.h))
      (projection (pullback.snd _ mixedBaseTriangle) d.triangleParameter ≫
        pullback.snd _ mixedBaseTriangle)
      (stdSimplex.δ (0 : Fin 3)) :=
  isPullback_changeBaseMap_over (isPullback_mixedLastProductInclusion g)
    d.productDiagram_restrict_last (lift_snd _ _)

/-- The cylinder on the original section defining `h_!`, on the actual last face
of the triangle. -/
def MixedDiagram.lastCylinder (t : Postcomposition h) :
    simplicialOvercategory (p₀ ≫ f) ⊗ Δ[1] ⟶
      obj (pullback.snd _ mixedBaseTriangle) d.triangleParameter :=
  t.productCylinder ≫ d.lastProductSliceMap

/-- The initial inclusion of the last cylinder is the supplied intermediate diagram. -/
theorem MixedDiagram.lastCylinder_source (t : Postcomposition h) :
    intervalFace _ 0 ≫ d.lastCylinder t =
      productSliceEndpoint (b := h) 0 h.h₀ ≫ d.lastProductSliceMap := by
  rw [MixedDiagram.lastCylinder, ← Category.assoc, t.productCylinder_source]

/-- The final inclusion of the last cylinder is the exact `h_!` of the original section. -/
theorem MixedDiagram.lastCylinder_target (t : Postcomposition h) :
    intervalFace _ 1 ≫ d.lastCylinder t =
      t.functor ≫ productSliceEndpoint (b := h) 1 h.h₁ ≫ d.lastProductSliceMap := by
  rw [MixedDiagram.lastCylinder, ← Category.assoc, t.productCylinder_target, Category.assoc]

/-- The last cylinder follows the actual last edge of the triangular base. -/
theorem MixedDiagram.lastCylinder_over (t : Postcomposition h) :
    d.lastCylinder t ≫ projection (pullback.snd _ mixedBaseTriangle) d.triangleParameter ≫
        pullback.snd _ mixedBaseTriangle = snd _ Δ[1] ≫ stdSimplex.δ (0 : Fin 3) := by
  rw [MixedDiagram.lastCylinder, Category.assoc, d.isPullback_lastProductSliceMap.w,
    ← Category.assoc, t.productCylinder_over]

open AssociatedRelativeOvercategory (constantColor) in
/-- The first and last cylinder use the same inclusion of the intermediate
thin slice, on the actual middle vertex of the original triangle. -/
theorem MixedDiagram.shortCylinders_middle :
    d.firstTarget ≫ d.firstSliceMap =
      productSliceEndpoint (b := h) 0 h.h₀ ≫ d.lastProductSliceMap := by
  let a := thinSliceToFat _ d.firstParameter_target
  let b := fatOvercategoryComparison (p₀ ≫ f) ≫
    eqToHom (congrArg fatOvercategory h.h₀.symm) ≫
    (CocartesianParametrizedOvercategories.productEndpointSliceIso h.h 0).inv
  change (a ≫ _ ≫ _) ≫ _ = _
  rw [← endpointConeMap_left d.firstParameter d.firstParameter_over 1 a]
  change _ = (b ≫ _ ≫ _) ≫ _
  rw [← endpointConeMap_left (productDiagram h.h) (lift_snd _ _) 0 b]
  apply changeBaseMap_endpoint_eq
  apply pullback.hom_ext
  · simp only [Category.assoc, mixedIntervalInclusion_fst, mixedLastProductInclusion_fst,
      Category.comp_id]
    have ha := thinSliceToFat_extension _ d.firstParameter_target (𝟙 _)
    rw [Category.id_comp] at ha
    rw [show (fatOvercategoryHomEquiv _ _ a).val = _ from ha, show
      (fatOvercategoryHomEquiv _ _ b).val = _ from productSliceEndpoint_extension (b := h) 0 h.h₀]
    simp only [Category.assoc]
    have he := (CocartesianParametrizedOvercategories.productFiberIso D 0).inv_hom_id_assoc
      (CartesianIntervalCorrespondence.correspondence g).targetInclusion
    simpa only [CocartesianParametrizedOvercategories.productFiberIso, Category.assoc]
      using congrArg (fun k ↦ fatJoinComparison (simplicialOvercategory (p₀ ≫ f)) K ≫
        (simplicialOvercategoryHomEquiv (p₀ ≫ f) _ (𝟙 _)).val ≫ k) he.symm
  · simp only [Category.assoc, mixedIntervalInclusion_over, mixedLastProductInclusion_over,
      pullback.condition_assoc, SSet.comp_const, SSet.const_comp]
    rfl

open AssociatedRelativeOvercategory (constantColor) in
private theorem MixedDiagram.longSliceMap_source [C.Quasicategory] [D.Quasicategory] :
    d.joinCorrespondence.sourceInclusion ≫ d.longSliceMap = d.firstSource ≫ d.firstSliceMap := by
  let a := thinSliceToFat _ d.hom_source_diagram
  let b := thinSliceToFat _ d.firstParameter_source
  change (a ≫ (AssociatedRelativeOvercategory.endpointIso d.hom d.over 0).inv ≫ pullback.fst _ _) ≫
      d.longSliceMap = (b ≫ _ ≫ _) ≫ d.firstSliceMap
  rw [← endpointConeMap_left d.hom d.over 0 a,
    ← endpointConeMap_left d.firstParameter d.firstParameter_over 0 b]
  apply changeBaseMap_endpoint_eq
  apply pullback.hom_ext
  · simp only [Category.assoc, mixedIntervalInclusion_fst, Category.comp_id]
    have ha := thinSliceToFat_extension _ d.hom_source_diagram (𝟙 _)
    have hb := thinSliceToFat_extension _ d.firstParameter_source (𝟙 _)
    rw [Category.id_comp] at ha hb
    rw [show (fatOvercategoryHomEquiv _ _ a).val = _ from ha,
      show (fatOvercategoryHomEquiv _ _ b).val = _ from hb]
  · simp only [Category.assoc, mixedIntervalInclusion_over, pullback.condition_assoc,
      SSet.comp_const, SSet.const_comp]
    rfl

open AssociatedRelativeOvercategory (constantColor) in
private theorem MixedDiagram.longSliceMap_target [C.Quasicategory] [D.Quasicategory] :
    d.joinCorrespondence.targetInclusion ≫ d.longSliceMap =
      productSliceEndpoint (b := h) 1 h.h₁ ≫ d.lastProductSliceMap := by
  let a := thinSliceToFat _ d.hom_target_diagram
  let b := fatOvercategoryComparison p₁ ≫ eqToHom (congrArg fatOvercategory h.h₁.symm) ≫
    (CocartesianParametrizedOvercategories.productEndpointSliceIso h.h 1).inv
  change (a ≫ (AssociatedRelativeOvercategory.endpointIso d.hom d.over 1).inv ≫ pullback.fst _ _) ≫
      d.longSliceMap = (b ≫ _ ≫ _) ≫ d.lastProductSliceMap
  rw [← endpointConeMap_left d.hom d.over 1 a,
    ← endpointConeMap_left (productDiagram h.h) (lift_snd _ _) 1 b]
  apply changeBaseMap_endpoint_eq
  apply pullback.hom_ext
  · simp only [Category.assoc, mixedIntervalInclusion_fst, mixedLastProductInclusion_fst,
      Category.comp_id]
    have ha := thinSliceToFat_extension _ d.hom_target_diagram (𝟙 _)
    rw [Category.id_comp] at ha
    rw [show (fatOvercategoryHomEquiv _ _ a).val = _ from ha, show
      (fatOvercategoryHomEquiv _ _ b).val = _ from productSliceEndpoint_extension (b := h) 1 h.h₁]
    simp only [Category.assoc]
    have he := (CocartesianParametrizedOvercategories.productFiberIso D 1).inv_hom_id_assoc
      (CartesianIntervalCorrespondence.correspondence g).targetInclusion
    simpa only [CocartesianParametrizedOvercategories.productFiberIso, Category.assoc]
      using congrArg (fun k ↦ fatJoinComparison (simplicialOvercategory p₁) K ≫
        (simplicialOvercategoryHomEquiv p₁ _ (𝟙 _)).val ≫ k) he.symm
  · simp only [Category.assoc, mixedIntervalInclusion_over, mixedLastProductInclusion_over,
      pullback.condition_assoc, SSet.comp_const, SSet.const_comp]
    rfl

end ShortTransport

open ParametrizedFatOvercategory in
/-- The actual parametrized fat overcategory of a face maps to the actual
fat overcategory over the triangle, without altering its parameter. -/
def MixedDiagram.faceSliceMap (i : Fin 3) :
    obj (pullback.snd _ (mixedBaseFace i)) (d.faceParameter i) ⟶
      obj (pullback.snd _ mixedBaseTriangle) d.triangleParameter :=
  changeBaseMap (mixedFaceInclusion_over g i) (faceParameter_restrict d i)

open ParametrizedFatOvercategory in
/-- The face comparison preserves the original free-vertex map into the ambient pullback. -/
@[reassoc (attr := simp)]
theorem MixedDiagram.faceSliceMap_projection (i : Fin 3) :
    d.faceSliceMap i ≫ projection (pullback.snd _ mixedBaseTriangle) d.triangleParameter =
      projection (pullback.snd _ (mixedBaseFace i)) (d.faceParameter i) ≫ mixedFaceInclusion g i :=
  changeBaseMap_projection _ _

open ParametrizedFatOvercategory in
/-- Restricting the mixed triangle's actual fat slice to any actual face gives a
pullback, using the original parameter on that face. -/
theorem MixedDiagram.isPullback_faceSliceMap (i : Fin 3) :
    IsPullback (d.faceSliceMap i)
      (projection (pullback.snd _ (mixedBaseFace i)) (d.faceParameter i) ≫ pullback.snd _ _)
      (projection (pullback.snd _ mixedBaseTriangle) d.triangleParameter ≫ pullback.snd _ _)
      (stdSimplex.δ i) :=
  isPullback_changeBaseMap_over (isPullback_mixedFaceInclusion g i)
    (faceParameter_restrict d i) (d.faceParameter_snd i)


open ParametrizedFatOvercategory in
/-- The total fat overcategory of the actual mixed triangle is coCartesian
over that original triangle of base changes. -/
theorem MixedDiagram.isCocartesianFibration_triangleSlice
    [C.Quasicategory] [D.Quasicategory] :
    IsCocartesianFibration
      (projection (pullback.snd _ mixedBaseTriangle) d.triangleParameter ≫
        pullback.snd (mixedProjection g) mixedBaseTriangle) := by
  let M := CartesianIntervalCorrespondence.correspondence g
  let : InnerFibration M.projection :=
    (CartesianIntervalCorrespondence.isCartesianFibration_correspondence g).innerFibration
  have hM := M.isCocartesianFibration_of_associatedLeft ⟨d.left, d.left_cocartesian⟩
  have hP := isCartesianFibration_of_isPullback
    (SSet.opEquivalence.{u}.functor.map_isPullback
      (IsPullback.of_hasPullback (mixedProjection g) mixedBaseTriangle)) hM
  exact (CocartesianParametrizedOvercategories.isCocartesianFibration_projection hP
    d.triangleParameter d.triangleParameter_snd).1

open ParametrizedFatOvercategory in
/-- A coCartesian edge in the actual slice of a face is detected by the
same edge in the fat overcategory of the original mixed triangle. -/
theorem MixedDiagram.isCocartesianEdge_faceSliceMap_iff
    [C.Quasicategory] [D.Quasicategory] (i : Fin 3)
    (e : (Δ[1] : SSet.{u}) ⟶ obj (pullback.snd _ (mixedBaseFace i)) (d.faceParameter i)) :
    IsCocartesianEdge
      (projection (pullback.snd _ (mixedBaseFace i)) (d.faceParameter i) ≫
        pullback.snd (mixedProjection g) (mixedBaseFace i)) e ↔
    IsCocartesianEdge
      (projection (pullback.snd _ mixedBaseTriangle) d.triangleParameter ≫
        pullback.snd (mixedProjection g) mixedBaseTriangle) (e ≫ d.faceSliceMap i) :=
  CocartesianSliceExponentials.isCocartesianEdge_iff_of_isPullback
    d.isCocartesianFibration_triangleSlice (d.isPullback_faceSliceMap i) e

open ParametrizedFatOvercategory in
/-- The last cylinder has coCartesian edges in the relative slice of the original mixed triangle. -/
theorem MixedDiagram.lastCylinder_cocartesian [C.Quasicategory] [D.Quasicategory]
    (t : Postcomposition h) (x : (simplicialOvercategory (p₀ ≫ f)) _⦋0⦌) :
    IsCocartesianEdge
      (projection (pullback.snd _ mixedBaseTriangle) d.triangleParameter ≫
        pullback.snd _ mixedBaseTriangle)
      (IntervalCorrespondence.intervalEdge x ≫ d.lastCylinder t) := by
  rw [MixedDiagram.lastCylinder, ← Category.assoc]
  exact (CocartesianSliceExponentials.isCocartesianEdge_iff_of_isPullback
    d.isCocartesianFibration_triangleSlice d.isPullback_lastProductSliceMap _).1
      (t.productCylinder_cocartesian x)

open ParametrizedFatOvercategory in
/-- The coCartesian long cylinder in the original mixed triangle exhibits
the literal composite of `F_*` followed by the specified `h_!`. -/
theorem MixedDiagram.exists_longCylinder [C.Quasicategory] [D.Quasicategory]
    (t : Postcomposition h) :
    let π := projection (pullback.snd _ mixedBaseTriangle) d.triangleParameter ≫
      pullback.snd _ mixedBaseTriangle
    ∃ H : simplicialOvercategory p₀ ⊗ Δ[1] ⟶ obj (pullback.snd _ mixedBaseTriangle) d.triangleParameter,
      H ≫ π = snd _ Δ[1] ≫ stdSimplex.δ (1 : Fin 3) ∧
      intervalFace _ 0 ≫ H = d.firstSource ≫ d.firstSliceMap ∧
      intervalFace _ 1 ≫ H = (simplicialOvercategoryPostcomp p₀ f ≫ t.functor) ≫
        productSliceEndpoint (b := h) 1 h.h₁ ≫ d.lastProductSliceMap ∧
      ∀ x, IsCocartesianEdge π (IntervalCorrespondence.intervalEdge x ≫ H) := by
  let π := projection (pullback.snd _ mixedBaseTriangle) d.triangleParameter ≫
    pullback.snd _ mixedBaseTriangle
  let : InnerFibration π := (isCocartesianFibration_iff_exists_isCocartesianEdge _).1
    d.isCocartesianFibration_triangleSlice |>.1
  let F := d.firstCylinder ≫ d.firstSliceMap
  let G := d.lastCylinder t
  have hFp : F ≫ π = snd _ Δ[1] ≫ stdSimplex.δ (2 : Fin 3) := by
    rw [show F ≫ π = d.firstCylinder ≫ d.firstSliceMap ≫ π from Category.assoc ..,
      d.isPullback_firstSliceMap.w, ← Category.assoc, d.firstCylinder_over]
  have hF0 : intervalFace _ 0 ≫ F = d.firstSource ≫ d.firstSliceMap := by
    rw [← Category.assoc, d.firstCylinder_source]
  have hF1 : intervalFace _ 1 ≫ F = simplicialOvercategoryPostcomp p₀ f ≫
      productSliceEndpoint (b := h) 0 h.h₀ ≫ d.lastProductSliceMap := by
    rw [← Category.assoc, d.firstCylinder_target, Category.assoc, d.shortCylinders_middle]
  have hF : ∀ x, IsCocartesianEdge π (IntervalCorrespondence.intervalEdge x ≫ F) := by
    intro x
    rw [← Category.assoc]
    exact (CocartesianSliceExponentials.isCocartesianEdge_iff_of_isPullback
      d.isCocartesianFibration_triangleSlice d.isPullback_firstSliceMap _).1 (d.firstCylinder_cocartesian x)
  simpa only [Category.comp_id] using IntervalCorrespondence.exists_cocartesianCylinder_of_composable
    π (𝟙 (Δ[2] : SSet.{u})) (d.firstSource ≫ d.firstSliceMap)
    (productSliceEndpoint (b := h) 0 h.h₀ ≫ d.lastProductSliceMap)
    (productSliceEndpoint (b := h) 1 h.h₁ ≫ d.lastProductSliceMap)
    (simplicialOvercategoryPostcomp p₀ f) t.functor F G
    (by simpa only [Category.comp_id] using hFp)
    (by simpa only [Category.comp_id] using d.lastCylinder_over t)
    hF0 hF1 (d.lastCylinder_source t) (d.lastCylinder_target t) hF (d.lastCylinder_cocartesian t)

/-- The coCartesian functor of the original mixed relative overcategory is
`F_*` followed by the specified `h_!`. -/
theorem MixedDiagram.isAssociatedLeft_postcomposition [C.Quasicategory] [D.Quasicategory]
    (t : Postcomposition h) :
    d.joinCorrespondence.IsAssociatedLeft (simplicialOvercategoryPostcomp p₀ f ≫ t.functor) := by
  obtain ⟨H, hH, hs, ht, hc⟩ := d.exists_longCylinder t
  let pb := d.isPullback_longSliceMap
  let c := pb.lift H (snd (simplicialOvercategory p₀) Δ[1]) hH
  have hc₁ : c ≫ d.longSliceMap = H := IsPullback.lift_fst ..
  have hc₂ : c ≫ d.joinCorrespondence.projection = snd _ Δ[1] := IsPullback.lift_snd ..
  refine ⟨⟨c, hc₂, ?_, ?_⟩, ?_⟩
  · apply pb.hom_ext
    · rw [Category.assoc, hc₁, hs, d.longSliceMap_source]
    · change (intervalFace _ 0 ≫ c) ≫ d.joinCorrespondence.projection = _ ≫ d.joinCorrespondence.projection
      rw [Category.assoc, hc₂, lift_snd]
      simp only [IntervalCorrespondence.sourceInclusion, Category.assoc, pullback.condition, SSet.comp_const]
  · apply pb.hom_ext
    · rw [Category.assoc, hc₁, ht, Category.assoc (simplicialOvercategoryPostcomp p₀ f ≫ t.functor)
        d.joinCorrespondence.targetInclusion, d.longSliceMap_target]
    · change (intervalFace _ 1 ≫ c) ≫ d.joinCorrespondence.projection = _ ≫ d.joinCorrespondence.projection
      rw [Category.assoc, hc₂, lift_snd]
      simp only [IntervalCorrespondence.targetInclusion, Category.assoc, pullback.condition, SSet.comp_const]
  · intro x
    apply (CocartesianSliceExponentials.isCocartesianEdge_iff_of_isPullback
      d.isCocartesianFibration_triangleSlice pb _).2
    rw [Category.assoc, hc₁]
    exact hc x

end MixedFaces

section UpperTransport

open CartesianIntervalCorrespondence (associatedRightCylinder colored coloredMap coloredMap_ι_assoc constantProbe
  constantProbeMap correspondence cylinderOver cylinderOver_base cylinderOver_label final prism
  probeEquiv probeEquiv_base_eq_comp_sourceCoordinate probeEquiv_ext probeEquiv_precomp_base
  probeEquiv_precomp_label probeEquiv_targetOver sourceCoordinate targetOver)
open SliceAdjunction (labeledCylinder labeledCylinder_base labeledCylinder_label
  labeledCylinder_restrict probe_label upperFace)

private theorem yoneda_id_final (i : Fin 2) :
    SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) i = 1 → i = Fin.last 1 := by
  intro hi
  rw [show (𝟙 (Δ[1] : SSet.{u})) = SSet.stdSimplex.map (𝟙 ⦋1⦌) from
    (CategoryTheory.Functor.map_id SSet.stdSimplex.{u} ⦋1⦌).symm, SSet.yonedaEquiv_map] at hi
  exact hi

private def finalFaceOver (K : SSet.{u}) : constantProbe K 1 ⟶ Over.mk (snd K Δ[1] ≫ 𝟙 _) :=
  Over.homMk (intervalFace K 1) (by
    change intervalFace K 1 ≫ snd K Δ[1] ≫ 𝟙 _ = SSet.const _
    rw [Category.comp_id, lift_snd])

private theorem epi_coloredMap_finalFaceOver (K : SSet.{u}) : Epi (coloredMap (finalFaceOver K)) := by
  refine ⟨fun a b h ↦ ?_⟩
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  let N : SimplexCategoryᵒᵖ := Opposite.op ⦋n⦌
  apply ConcreteCategory.hom_ext
  intro x
  have hx := x.property
  change x.val.2 ∈ (final : (Δ[1] : SSet.{u}).Subcomplex).obj N at hx
  let y : (colored (constantProbe K 1) : SSet.{u}).obj N :=
    ⟨x.val.1, by rw [CartesianIntervalCorrespondence.colored_one]; trivial⟩
  have he : (coloredMap (finalFaceOver K)).app N y = x := by
    apply Subtype.ext
    change (x.val.1, (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : K ⟶ Δ[1]).app N x.val.1) = x.val
    refine Prod.ext (x := (x.val.1, _)) (y := x.val) rfl ?_
    apply stdSimplex.ext
    intro k
    exact (Finset.mem_singleton.1 ((stdSimplex.mem_face_iff _ _).1 hx k)).symm
  have hh := congrArg (fun t ↦ t.app N y) h
  change a.app N ((coloredMap (finalFaceOver K)).app N y) =
    b.app N ((coloredMap (finalFaceOver K)).app N y) at hh
  exact he ▸ hh

private theorem eq_labeledCylinder {K C D : SSet.{u}} (g : D ⟶ C)
    (U : K ⊗ Δ[1] ⟶ (correspondence g).total) (hU : U ≫ (correspondence g).projection = snd K Δ[1])
    (p : K ⟶ D) (hp : intervalFace K 1 ≫ U = p ≫ (correspondence g).targetInclusion) :
    U = (labeledCylinder g (𝟙 Δ[1]) yoneda_id_final.{u} (U ≫ sourceCoordinate g) p
      (by
        change intervalFace K 1 ≫ (U ≫ sourceCoordinate g) = p ≫ g
        rw [← Category.assoc, hp, Category.assoc,
          CartesianIntervalCorrespondence.targetInclusion_sourceCoordinate])).left := by
  let W : Over.mk (snd K Δ[1] ≫ 𝟙 _) ⟶ CartesianIntervalCorrespondence.totalOver g :=
    Over.homMk U (hU.trans (Category.comp_id _).symm)
  let Y := labeledCylinder g (𝟙 Δ[1]) yoneda_id_final.{u} (U ≫ sourceCoordinate g) p
    (by
      change intervalFace K 1 ≫ (U ≫ sourceCoordinate g) = p ≫ g
      rw [← Category.assoc, hp, Category.assoc,
        CartesianIntervalCorrespondence.targetInclusion_sourceCoordinate])
  have he : finalFaceOver K ≫ W = constantProbeMap p 1 ≫ targetOver g :=
    Over.OverMorphism.ext hp
  have e : W = Y := by
    apply probeEquiv_ext g
    · rw [probeEquiv_base_eq_comp_sourceCoordinate, probeEquiv_base_eq_comp_sourceCoordinate]
      exact (labeledCylinder_base ..).symm
    · have : Epi (coloredMap (finalFaceOver K)) := epi_coloredMap_finalFaceOver K
      apply (cancel_epi (coloredMap (finalFaceOver K))).1
      rw [← probeEquiv_precomp_label, he, probeEquiv_precomp_label, probeEquiv_targetOver]
      rw [probe_label, (labeledCylinder_label ..), coloredMap_ι_assoc]
      change coloredMap (constantProbeMap p 1) ≫ (colored (constantProbe D 1)).ι ≫ 𝟙 D =
        _ ≫ intervalFace K 1 ≫ fst K Δ[1] ≫ p
      rw [coloredMap_ι_assoc (constantProbeMap p 1)]
      change (colored (constantProbe K 1)).ι ≫ p ≫ 𝟙 D =
        (colored (constantProbe K 1)).ι ≫ intervalFace K 1 ≫ fst K Δ[1] ≫ p
      rw [lift_fst_assoc, Category.comp_id]
      exact congrArg ((colored (constantProbe K 1)).ι ≫ ·) (Category.id_comp p).symm
  exact congrArg Over.Hom.left e

variable {K C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
  {η : AdjunctionUnitTransformation f g} {p₀ : K ⟶ C} {p₁ : K ⟶ D}
  {h : SSet.Homotopy (p₀ ≫ f) p₁}

/-- The upper triangle has the original mixed homotopy as its long edge, and
the chosen mate and the strict Cartesian right cylinder as its short edges. -/
structure MixedDiagram.UpperTriangle (d : MixedDiagram η h) where
  triangle : K ⊗ (Δ[2] : SSet.{u}) ⟶ (correspondence g).total
  over : triangle ≫ (correspondence g).projection = snd K Δ[2] ≫ stdSimplex.σ (0 : Fin 2)
  first : (K ◁ stdSimplex.δ (2 : Fin 3)) ≫ triangle = d.mate.hom ≫ (correspondence g).sourceInclusion
  last : (K ◁ stdSimplex.δ (0 : Fin 3)) ≫ triangle = (p₁ ▷ Δ[1]) ≫ (associatedRightCylinder g).hom
  long : (K ◁ stdSimplex.δ (1 : Fin 3)) ≫ triangle = d.hom

private theorem upperFace_two_whisker_σ (K : SSet.{u}) :
    upperFace K 2 ≫ (K ◁ stdSimplex.σ (1 : Fin 2)) = upperFace K 1 := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [upperFace]
  · simp only [upperFace, Category.assoc, whiskerLeft_snd, lift_snd_assoc, lift_snd, SSet.const_comp]
    rfl

private theorem yoneda_σ_zero_final (i : Fin 3) :
    SSet.yonedaEquiv (stdSimplex.σ (0 : Fin 2) : (Δ[2] : SSet.{u}) ⟶ Δ[1]) i = 1 →
      i = Fin.last 2 := by
  intro hi
  change SSet.yonedaEquiv (SSet.stdSimplex.{u}.map (SimplexCategory.σ (0 : Fin 2))) i = _ at hi
  rw [SSet.yonedaEquiv_map] at hi
  fin_cases i
  · exact False.elim ((by decide : (0 : Fin 2) ≠ 1) hi)
  · exact False.elim ((by decide : (0 : Fin 2) ≠ 1) hi)
  · rfl

/-- The actual mate and mixed homotopy form the upper triangle of the same diagram. -/
def MixedDiagram.upperTriangle (d : MixedDiagram η h) : d.UpperTriangle := by
  let σ : (Δ[2] : SSet.{u}) ⟶ Δ[1] := stdSimplex.σ 0
  let τ : (Δ[2] : SSet.{u}) ⟶ Δ[1] := stdSimplex.σ 1
  let B := (K ◁ τ) ≫ d.mate.hom
  have hB : upperFace K 2 ≫ B = p₁ ≫ g := by
    rw [← Category.assoc, upperFace_two_whisker_σ]
    exact d.mate.target
  let U : Over.mk (snd K Δ[2] ≫ σ) ⟶ CartesianIntervalCorrespondence.totalOver g :=
    labeledCylinder g σ yoneda_σ_zero_final.{u} B p₁ hB
  have hU : U.left ≫ CartesianIntervalCorrespondence.sourceCoordinate g = B :=
    labeledCylinder_base g σ yoneda_σ_zero_final.{u} B p₁ hB
  refine ⟨U.left, Over.w U, ?_, ?_, ?_⟩
  · let a : constantProbe (K ⊗ Δ[1]) 0 ⟶ Over.mk (snd K Δ[2] ≫ σ) :=
      Over.homMk (K ◁ stdSimplex.δ (2 : Fin 3)) (by
        change (K ◁ stdSimplex.δ (2 : Fin 3)) ≫ snd K Δ[2] ≫ σ = SSet.const _
        rw [whiskerLeft_snd_assoc, show stdSimplex.δ (2 : Fin 3) ≫ σ = _
            from stdSimplex_δ_two_comp_σ_zero, stdSimplex.δ_one_eq_const, SSet.comp_const]
        rfl)
    have he := SliceAdjunction.eq_of_zeroColor g (x := a ≫ U)
      (y := constantProbeMap d.mate.hom 0 ≫ CartesianIntervalCorrespondence.sourceOver g) (by
        change ((_ ≫ U.left) ≫ CartesianIntervalCorrespondence.sourceCoordinate g) =
          (_ ≫ (correspondence g).sourceInclusion) ≫ CartesianIntervalCorrespondence.sourceCoordinate g
        rw [Category.assoc, Category.assoc, CartesianIntervalCorrespondence.sourceInclusion_sourceCoordinate,
          Category.comp_id, hU]
        change (K ◁ stdSimplex.δ (2 : Fin 3)) ≫ (K ◁ τ) ≫ d.mate.hom = d.mate.hom
        rw [← whiskerLeft_comp_assoc, show stdSimplex.δ (2 : Fin 3) ≫ τ = 𝟙 Δ[1]
          from CosimplicialObject.δ_comp_σ_succ' SSet.stdSimplex rfl, whiskerLeft_id, Category.id_comp])
    exact congrArg Over.Hom.left he
  · let a : Over.mk (snd K Δ[1] ≫ 𝟙 _) ⟶ Over.mk (snd K Δ[2] ≫ σ) :=
      Over.homMk (K ◁ stdSimplex.δ (0 : Fin 3)) (by
        change (K ◁ stdSimplex.δ (0 : Fin 3)) ≫ snd K Δ[2] ≫ σ = snd K Δ[1] ≫ 𝟙 _
        rw [whiskerLeft_snd_assoc, show stdSimplex.δ (0 : Fin 3) ≫ σ = _
          from stdSimplex_δ_zero_comp_σ_zero])
    let b : Over.mk (snd K Δ[1] ≫ 𝟙 _) ⟶ prism D := Over.homMk (p₁ ▷ Δ[1]) (by simp)
    have he : a ≫ U = b ≫ cylinderOver g := by
      apply probeEquiv_ext g
      · rw [probeEquiv_precomp_base, probeEquiv_precomp_base, probeEquiv_base_eq_comp_sourceCoordinate,
          hU, cylinderOver_base]
        change (K ◁ stdSimplex.δ (0 : Fin 3)) ≫ (K ◁ τ) ≫ d.mate.hom = (p₁ ▷ Δ[1]) ≫ fst D Δ[1] ≫ g
        rw [← whiskerLeft_comp_assoc, show stdSimplex.δ (0 : Fin 3) ≫ τ = SSet.const
            (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) from by
          rw [show stdSimplex.δ (0 : Fin 3) ≫ τ = stdSimplex.σ (0 : Fin 1) ≫
              stdSimplex.δ (0 : Fin 2) from CosimplicialObject.δ_comp_σ_of_le SSet.stdSimplex
                (i := 0) (j := 1) (by decide), stdSimplex.δ_zero_eq_const, SSet.comp_const],
          whiskerRight_fst_assoc]
        have hf : K ◁ SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
            fst K Δ[1] ≫ intervalFace K 1 := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [intervalFace]
        rw [hf, Category.assoc, d.mate.target]
      · rw [probeEquiv_precomp_label, probeEquiv_precomp_label, probe_label,
          show coloredMap U ≫ _ = _ from labeledCylinder_label .., cylinderOver_label,
          coloredMap_ι_assoc, coloredMap_ι_assoc]
        change _ ≫ (K ◁ stdSimplex.δ (0 : Fin 3)) ≫ fst K Δ[2] ≫ p₁ = _ ≫ (p₁ ▷ Δ[1]) ≫ fst D Δ[1]
        simp only [whiskerLeft_fst_assoc, whiskerRight_fst]
    exact congrArg Over.Hom.left he
  · change (K ◁ stdSimplex.δ (1 : Fin 3)) ≫ U.left = d.hom
    have hl : (K ◁ stdSimplex.δ (1 : Fin 3)) ≫ B = d.mate.hom := by
      change (K ◁ stdSimplex.δ (1 : Fin 3)) ≫ (K ◁ τ) ≫ d.mate.hom = d.mate.hom
      rw [← whiskerLeft_comp_assoc, show stdSimplex.δ (1 : Fin 3) ≫ τ = 𝟙 Δ[1]
        from CosimplicialObject.δ_comp_σ_self' SSet.stdSimplex rfl, whiskerLeft_id, Category.id_comp]
    have hEnd : upperFace K 1 ≫ ((K ◁ stdSimplex.δ (1 : Fin 3)) ≫ B) = p₁ ≫ g :=
      (congrArg (upperFace K 1 ≫ ·) hl).trans d.mate.target
    have he : (K ◁ stdSimplex.δ (1 : Fin 3)) ≫ U.left =
        (labeledCylinder g (𝟙 (Δ[1] : SSet.{u})) yoneda_id_final.{u}
          ((K ◁ stdSimplex.δ (1 : Fin 3)) ≫ B) p₁ hEnd).left :=
      labeledCylinder_restrict g (stdSimplex.δ (1 : Fin 3)) σ (𝟙 (Δ[1] : SSet.{u}))
        stdSimplex_δ_one_comp_σ_zero yoneda_σ_zero_final.{u} yoneda_id_final.{u} B p₁ hB hEnd
    rw [he, eq_labeledCylinder g d.hom d.over p₁ d.target]
    apply congrArg Over.Hom.left
    apply (probeEquiv g _).injective
    simp only [labeledCylinder, Equiv.apply_symm_apply]
    apply CartesianIntervalCorrespondence.Probe.ext
    · exact hl.trans d.sourceCoordinate.symm
    · rfl


section RightTransport

open AssociatedRelativeOvercategory (endpointDiagram endpointDiagram_fst endpointIso
  relativeCone relativeCone_over relativeConeAt relativeConeAt_eq relativeConeAt_fst
  relativeCone_projection)
open IntervalCorrespondence (intervalEdge)

variable (g : D ⟶ C) (p₁ : K ⟶ D)

/-- The Cartesian parameter with target the given original diagram. -/
abbrev rightParameter : K ⊗ (Δ[1] : SSet.{u}) ⟶ (correspondence g).total :=
  (p₁ ▷ Δ[1]) ≫ (associatedRightCylinder g).hom

private theorem rightParameter_over : rightParameter g p₁ ≫ (correspondence g).projection = snd K Δ[1] := by
  rw [rightParameter, Category.assoc, (associatedRightCylinder g).over, whiskerRight_snd]

private theorem rightParameter_source :
    (p₁ ≫ g) ≫ (correspondence g).source = endpointDiagram (rightParameter g p₁) (rightParameter_over g p₁) 0 := by
  apply pullback.hom_ext
  · rw [Category.assoc, endpointDiagram_fst, rightParameter,
      face_whiskerRight_assoc, (associatedRightCylinder g).atSource, Category.assoc]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem rightParameter_target :
    p₁ ≫ (correspondence g).target = endpointDiagram (rightParameter g p₁) (rightParameter_over g p₁) 1 := by
  apply pullback.hom_ext
  · rw [Category.assoc, endpointDiagram_fst, rightParameter,
      face_whiskerRight_assoc, (associatedRightCylinder g).atTarget]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem rightParameter_cartesian [C.Quasicategory] (k : K _⦋0⦌) :
    IsCartesianEdge (correspondence g).projection (intervalEdge k ≫ rightParameter g p₁) := by
  rw [rightParameter, ← Category.assoc, intervalEdge, lift_whiskerRight, SSet.const_comp]
  exact CartesianIntervalCorrespondence.associatedRightCylinder_edge_isCartesian g _

/-- The source thin slice included into the right parameter's relative slice. -/
def rightParameterSource : simplicialOvercategory (p₁ ≫ g) ⟶
    ParametrizedFatOvercategory.obj ((correspondence g).projection) (rightParameter g p₁) :=
  thinSliceToFat _ (rightParameter_source g p₁) ≫
    (endpointIso (rightParameter g p₁) (rightParameter_over g p₁) 0).inv ≫ pullback.fst _ _

/-- The target thin slice included into the right parameter's relative slice. -/
def rightParameterTarget : simplicialOvercategory p₁ ⟶
    ParametrizedFatOvercategory.obj ((correspondence g).projection) (rightParameter g p₁) :=
  thinSliceToFat _ (rightParameter_target g p₁) ≫
    (endpointIso (rightParameter g p₁) (rightParameter_over g p₁) 1).inv ≫ pullback.fst _ _

private abbrev rightCone := (fatOvercategoryHomEquiv p₁ (simplicialOvercategory p₁)
  (fatOvercategoryComparison p₁)).val

private theorem rightCone_extension : rightCone p₁ =
    fatJoinComparison (simplicialOvercategory p₁) K ≫
      (simplicialOvercategoryHomEquiv p₁ _ (𝟙 _)).val := by
  simpa only [Category.id_comp] using fatOvercategoryHomEquiv_comparison p₁ (𝟙 _)

private theorem rightCone_over : (rightCone p₁ ▷ Δ[1] ≫ (associatedRightCylinder g).hom) ≫
    (correspondence g).projection = snd _ Δ[1] := by
  rw [Category.assoc, (associatedRightCylinder g).over, whiskerRight_snd]

private theorem rightCone_fixed : fatJoinInr (simplicialOvercategory p₁) K ▷ Δ[1] ≫
    (rightCone p₁ ▷ Δ[1] ≫ (associatedRightCylinder g).hom) = rightParameter g p₁ := by
  rw [← comp_whiskerRight_assoc]
  exact congrArg (fun v ↦ (v ▷ (Δ[1] : SSet.{u})) ≫ (associatedRightCylinder g).hom)
    (fatOvercategoryHomEquiv p₁ _ (fatOvercategoryComparison p₁)).property

/-- Carry a cone along the strict Cartesian right cylinder. -/
def rightParameterCylinder : simplicialOvercategory p₁ ⊗ Δ[1] ⟶
    ParametrizedFatOvercategory.obj ((correspondence g).projection) (rightParameter g p₁) :=
  relativeCone (rightParameter g p₁) (rightParameter_over g p₁) _
    (rightCone_over g p₁) (rightCone_fixed g p₁)

/-- The right cylinder follows the original interval coordinate. -/
theorem rightParameterCylinder_over :
    rightParameterCylinder g p₁ ≫ AssociatedRelativeOvercategory.projection (correspondence g).projection
      (rightParameter g p₁) = snd _ Δ[1] := relativeCone_over ..

/-- The initial face exhibits the original map `G_*`. -/
theorem rightParameterCylinder_source : intervalFace _ 0 ≫ rightParameterCylinder g p₁ =
    simplicialOvercategoryPostcomp p₁ g ≫ rightParameterSource g p₁ := by
  unfold rightParameterCylinder rightParameterSource
  rw [← relativeConeAt_fst, ← Category.assoc (simplicialOvercategoryPostcomp p₁ g)]
  have h := relativeConeAt_eq (rightParameter g p₁) (rightParameter_over g p₁) _
    (rightCone_over g p₁) (rightCone_fixed g p₁) 0
    (simplicialOvercategoryPostcomp p₁ g ≫ thinSliceToFat _ (rightParameter_source g p₁)) (by
      rw [face_whiskerRight_assoc, (associatedRightCylinder g).atSource, thinSliceToFat_extension,
        ← Category.id_comp (simplicialOvercategoryPostcomp p₁ g), simplicialOvercategoryHomEquiv_postcomp,
        rightCone_extension]
      simp only [Category.assoc])
  rw [← h, Category.assoc, Iso.hom_inv_id_assoc]

/-- The final face comes from the original target inclusion. -/
theorem rightParameterCylinder_target : intervalFace _ 1 ≫ rightParameterCylinder g p₁ = rightParameterTarget g p₁ := by
  unfold rightParameterCylinder rightParameterTarget
  rw [← relativeConeAt_fst]
  have h := relativeConeAt_eq (rightParameter g p₁) (rightParameter_over g p₁) _
    (rightCone_over g p₁) (rightCone_fixed g p₁) 1 (thinSliceToFat _ (rightParameter_target g p₁)) (by
      rw [face_whiskerRight_assoc, (associatedRightCylinder g).atTarget,
        ← Category.id_comp (thinSliceToFat _ (rightParameter_target g p₁)), thinSliceToFat_extension,
        rightCone_extension]
      simp only [Category.assoc])
  rw [← h, Category.assoc, Iso.hom_inv_id_assoc]

/-- Each component of the cylinder on the original right parameter is Cartesian. -/
theorem rightParameterCylinder_cartesian [C.Quasicategory] [D.Quasicategory]
    (y : (simplicialOvercategory p₁) _⦋0⦌) :
    IsCartesianEdge (AssociatedRelativeOvercategory.projection (correspondence g).projection
      (rightParameter g p₁)) (intervalEdge y ≫ rightParameterCylinder g p₁) := by
  apply ((AssociatedRelativeOvercategory.isCartesianFibration_projection
    (CartesianIntervalCorrespondence.isCartesianFibration_correspondence g) (rightParameter g p₁)
    (rightParameter_over g p₁) (rightParameter_cartesian g p₁)).2 _).2
  rw [Category.assoc, rightParameterCylinder, relativeCone_projection, ← comp_whiskerRight_assoc,
    ← Category.assoc, intervalEdge, lift_whiskerRight, SSet.const_comp]
  exact CartesianIntervalCorrespondence.associatedRightCylinder_edge_isCartesian g _

end RightTransport

end UpperTransport

end
end HigherToposTheory.DiagramSliceAdjunction

namespace HigherToposTheory.CocartesianParametrizedOvercategories

/-- Restricting the fixed diagram shape preserves and detects coCartesian edges. -/
theorem isCocartesianEdge_restrictShape_iff {K L M S : SSet.{u}} {q : M ⟶ S}
    (hq : IsCocartesianFibration q) (i : K ⟶ L) (p : L ⊗ S ⟶ M)
    (hp : p ≫ q = snd L S) (e : Δ[1] ⟶ ParametrizedFatOvercategory.obj q p) :
    IsCocartesianEdge (ParametrizedFatOvercategory.projection q ((i ▷ S) ≫ p) ≫ q)
      (e ≫ ParametrizedFatOvercategory.restrictShape i q p) ↔
    IsCocartesianEdge (ParametrizedFatOvercategory.projection q p ≫ q) e := by
  have hi : ((i ▷ S) ≫ p) ≫ q = snd K S := by rw [Category.assoc, hp, whiskerRight_snd]
  rw [(isCocartesianFibration_projection hq _ hi).2,
    (isCocartesianFibration_projection hq p hp).2, Category.assoc,
    ParametrizedFatOvercategory.restrictShape_projection]

end HigherToposTheory.CocartesianParametrizedOvercategories
