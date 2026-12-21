module

public import HigherToposTheory.Chapter3.RelativeNerve
public import HigherToposTheory.Chapter4.SectionSpaceGluing
public import HigherToposTheory.Chapter4.PushoutPasting
public import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
public import LeanFormalizations.Quasicategories.TriangleSectionFamilies
public import LeanFormalizations.Quasicategories.KanPullbackCospans
public import LeanFormalizations.Quasicategories.Cofinality
public import HigherToposTheory.Chapter2.HomotopyCartesianSquares
import all HigherToposTheory.Chapter3.RelativeNerve
import all HigherToposTheory.Chapter4.PushoutPasting
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import LeanFormalizations.Quasicategories.LeftAnodyneCartesianProduct
import LeanFormalizations.Quasicategories.OneSidedFibrationsKanBase

/-!
# Sections of the relative nerve of a strict square

Let `H` be a strict diagram of simplicial sets on a poset. A simplex of a value `H(a)`
defines a section of the relative nerve (HTT Definition 3.2.5.2) over any simplicial set whose
chains lie above `a`: every value is the image of the given simplex under the maps of `H`.
These strict sections commute with restriction of shapes and with the maps of `H`, and over a
vertex they identify `H(a)` with the space of sections.

For a strict pullback square of Kan complexes on the square poset whose right leg is a Kan
fibration, the restriction of sections of the relative nerve from the left cone on `Λ²₂` to
`Λ²₂` is a simplicial homotopy equivalence
(`hasSimplicialHomotopyInverse_relativeNerve_squareConeRestriction`). The proof compares the
strict sections with the actual ones. Over the cone, the strict section from the apex value is
a homotopy equivalence because the apex inclusion is left anodyne. Over `Λ²₂` the sections are
the strict pullback of the sections over the two edges
(`isPullback_sectionSpaceRestriction_of_isPushout`). Restriction to the common vertex is a Kan
fibration, so the strict sections give a map of cospans of Kan complexes with a Kan fibration
leg, by homotopy equivalences, and the map of strict pullbacks is a homotopy equivalence. This
is the section-space computation behind the `Λ²₂` case of
[HTT Theorem 4.2.4.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=275) for spaces.

Book-local copies, recorded as consolidation debt:
* `cospanPosetInclusion`, `squareConeChart_apex` and `squareConeChart_base` repeat the private
  `cospanInSquare`, `bookPullbackChart_apex` and `bookPullbackChart_base` of
  `Chapter6/LeftExactLocalizations/Forward.lean`, which could use these public versions;
* `pointSectionSpaceIso_family` repeats the private lemma of the same name in
  `Chapter4/SpacesLimitExistence.lean`;
* the two-out-of-three helpers for simplicial homotopy equivalences between Kan complexes
  repeat private helpers of `Chapter5/TruncatedMorphisms.lean` and other modules.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

namespace RelativeNerve

variable {C : Type u} [Preorder C] (H : C ⥤ SSet.{u})

/-- The relative simplex over a chain lying above `a`, whose values are the images of a
single simplex of `H.obj a`. -/
private def coneSimplex (a : C) {n : ℕ} (σ : ComposableArrows C n) (hσ : ∀ j, a ≤ σ.obj j)
    (w : (Δ[n] : SSet.{u}) ⟶ H.obj a) : Simplex H n where
  base := σ
  value j := SSet.stdSimplex.map (prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫ w ≫
    H.map (homOfLE (hσ j))
  compatible {i j} h := by
    rw [← Category.assoc, ← Functor.map_comp, prefixInclusion_comp, Category.assoc,
      Category.assoc, ← H.map_comp]
    rfl

private theorem coneSimplex_restrict (a : C) {d e : SimplexCategory} (g : d ⟶ e)
    (σ : ComposableArrows C e.len) (hσ : ∀ j, a ≤ σ.obj j) (w : (Δ[e.len] : SSet.{u}) ⟶ H.obj a) :
    (coneSimplex H a σ hσ w).restrict g =
      coneSimplex H a ((nerve C).map g.op σ) (fun _ ↦ hσ _) (SSet.stdSimplex.map g ≫ w) := by
  refine Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
  change SSet.stdSimplex.map (prefixRestriction g j) ≫ SSet.stdSimplex.map (prefixInclusion _) ≫ w ≫
      H.map (homOfLE (hσ _)) =
    SSet.stdSimplex.map (prefixInclusion _) ≫ (SSet.stdSimplex.map g ≫ w) ≫
      H.map (homOfLE (hσ _))
  rw [← Category.assoc, ← Functor.map_comp, prefixRestriction_comp_inclusion, Functor.map_comp,
    Category.assoc, Category.assoc]

private theorem coneSimplex_congr (a : C) {n : ℕ} {σ σ' : ComposableArrows C n} (h : σ = σ')
    (hσ : ∀ j, a ≤ σ.obj j) (hσ' : ∀ j, a ≤ σ'.obj j) {w w' : (Δ[n] : SSet.{u}) ⟶ H.obj a}
    (hw : w = w') : coneSimplex H a σ hσ w = coneSimplex H a σ' hσ' w' := by
  subst h hw
  rfl

/-- Every vertex of every chain of `b` lies above `a`. -/
def LiesAbove (a : C) {B : SSet.{u}} (b : B ⟶ nerve C) : Prop :=
  ∀ ⦃d : SimplexCategoryᵒᵖ⦄ (x : B.obj d) (j : Fin (d.unop.len + 1)),
    a ≤ (show ComposableArrows C d.unop.len from b.app d x).obj j

/-- The map `B ⊗ H(a) ⟶ N_H(C)` over `b` sending a pair of simplices to the relative simplex
over the image chain whose values are images of the given simplex. -/
private def coneMap (a : C) {B : SSet.{u}} (b : B ⟶ nerve C) (hb : LiesAbove a b) :
    B ⊗ H.obj a ⟶ relativeNerve H where
  app d := ↾fun xw ↦ coneSimplex H a (b.app d xw.1) (hb xw.1) (SSet.yonedaEquiv.symm xw.2)
  naturality {d e} g := by
    apply ConcreteCategory.hom_ext
    rintro ⟨x, w⟩
    change coneSimplex H a (b.app e (B.map g x)) (hb _)
        (SSet.yonedaEquiv.symm ((H.obj a).map g w)) =
      (coneSimplex H a (b.app d x) (hb x) (SSet.yonedaEquiv.symm w)).restrict g.unop
    exact (coneSimplex_congr H a (NatTrans.naturality_apply b g x) _ _
      (SSet.yonedaEquiv_symm_naturality_left g.unop w).symm).trans
      (coneSimplex_restrict H a g.unop _ _ _).symm

private theorem coneMap_projection (a : C) {B : SSet.{u}} (b : B ⟶ nerve C) (hb : LiesAbove a b) :
    coneMap H a b hb ≫ relativeNerveProjection H = CartesianMonoidalCategory.fst B (H.obj a) ≫ b :=
  rfl

/-- Restricting along a map of shapes preserves the condition. -/
theorem LiesAbove.comp {a : C} {A B : SSet.{u}} {b : B ⟶ nerve C} (hb : LiesAbove a b) (k : A ⟶ B) :
    LiesAbove a (k ≫ b) :=
  fun _ x j ↦ hb (k.app _ x) j

/-- A lower vertex also lies below the chains. -/
theorem LiesAbove.of_le {a a' : C} {B : SSet.{u}} {b : B ⟶ nerve C} (hb : LiesAbove a b)
    (h : a' ≤ a) : LiesAbove a' b :=
  fun _ x j ↦ h.trans (hb x j)

/-- The strict section of the relative nerve over `b` given by the cone of a simplex of `H(a)`
under the chains of `b`. -/
def strictSection (a : C) {B : SSet.{u}} (b : B ⟶ nerve C) (hb : LiesAbove a b) :
    H.obj a ⟶ sectionSpace (relativeNerveProjection H) b :=
  (sectionSpaceHomEquiv (relativeNerveProjection H) b (H.obj a)).symm
    ⟨coneMap H a b hb, coneMap_projection H a b hb⟩

private theorem strictSection_val (a : C) {B : SSet.{u}} (b : B ⟶ nerve C) (hb : LiesAbove a b) :
    (sectionSpaceHomEquiv (relativeNerveProjection H) b (H.obj a) (strictSection H a b hb)).val =
      coneMap H a b hb := by
  rw [strictSection, Equiv.apply_symm_apply]

/-- Restricting a strict section along a map of shapes gives the strict section of the
restricted diagram. -/
theorem strictSection_restriction (a : C) {A B : SSet.{u}} (b : B ⟶ nerve C) (hb : LiesAbove a b)
    (k : A ⟶ B) :
    strictSection H a b hb ≫ sectionSpaceRestriction k (relativeNerveProjection H) b =
      strictSection H a (k ≫ b) (hb.comp k) := by
  apply sectionSpace_hom_ext
  rw [sectionSpaceHomEquiv_comp_restriction, strictSection_val, strictSection_val]
  rfl

/-- Strict sections are natural in the vertex of the cone. -/
theorem map_strictSection {a a' : C} (h : a' ≤ a) {B : SSet.{u}} (b : B ⟶ nerve C)
    (hb : LiesAbove a b) :
    H.map (homOfLE h) ≫ strictSection H a b hb = strictSection H a' b (hb.of_le h) := by
  apply sectionSpace_hom_ext
  rw [sectionSpaceHomEquiv_comp_parameter, strictSection_val, strictSection_val]
  ext d ⟨x, w⟩
  refine Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
  change SSet.stdSimplex.map (prefixInclusion _) ≫
      SSet.yonedaEquiv.symm ((H.map (homOfLE h)).app d w) ≫
      H.map (homOfLE (hb x j)) =
    SSet.stdSimplex.map (prefixInclusion _) ≫ SSet.yonedaEquiv.symm w ≫ H.map (homOfLE _)
  rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, ← H.map_comp]
  rfl

private theorem pointSectionSpaceIso_family {E S T : SSet.{u}} (p : E ⟶ S) (x : Δ[0] ⟶ S)
    (g : T ⟶ sectionSpace p x) :
    g ≫ (pointSectionSpaceIso p x).hom ≫ pullback.fst p x =
      CartesianMonoidalCategory.lift (SSet.stdSimplex.isTerminalObj₀.from T) (𝟙 T) ≫
        (sectionSpaceHomEquiv p x T g).val := by
  rw [pointSectionSpaceIso_hom_fst, pointCotensorNatIso_hom_app]
  change _ = _ ≫ MonoidalClosed.uncurry
    (g ≫ pullback.fst ((ihom Δ[0]).map p) (functionSpaceDiagramPoint x))
  rw [MonoidalClosed.uncurry_eq]
  simp only [← Category.assoc]
  apply congrArg (· ≫ (ihom.ev Δ[0]).app E)
  apply CartesianMonoidalCategory.hom_ext
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
      CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.lift_snd,
      Category.id_comp, Category.comp_id]

private theorem liesAbove_const (a : C) :
    LiesAbove a (SSet.const (nerveEquiv.symm a) : (Δ[0] : SSet.{u}) ⟶ nerve C) :=
  fun _ _ _ ↦ le_rfl

private theorem strictSection_const_pointSectionSpaceIso (a : C) :
    strictSection H a _ (liesAbove_const a) ≫
        (pointSectionSpaceIso (relativeNerveProjection H) _).hom =
      (relativeNerveFiberIso H a).inv := by
  apply pullback.hom_ext
  · rw [Category.assoc, pointSectionSpaceIso_family, strictSection_val, relativeNerveFiberIso,
      Iso.symm_inv, IsPullback.isoPullback_hom_fst]
    ext d w
    refine Simplex.ext_value rfl fun j ↦ heq_of_eq ?_
    change SSet.stdSimplex.map (prefixInclusion _) ≫ SSet.yonedaEquiv.symm w ≫ H.map (homOfLE _) =
      SSet.stdSimplex.map (prefixInclusion _) ≫ SSet.yonedaEquiv.symm w
    rw [show (homOfLE (le_refl a) : a ⟶ a) = 𝟙 a from Subsingleton.elim _ _, H.map_id,
      Category.comp_id]
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Over a vertex of the indexing nerve, the strict section at that vertex is an isomorphism
onto the space of sections. -/
theorem isIso_strictSection_point (a : C) (v : (Δ[0] : SSet.{u}) ⟶ nerve C)
    (hv : v = SSet.const (nerveEquiv.symm a)) (hb : LiesAbove a v) :
    IsIso (strictSection H a v hb) := by
  subst hv
  have h := strictSection_const_pointSectionSpaceIso H a
  rw [← Iso.eq_comp_inv] at h
  rw [h]
  infer_instance

end RelativeNerve

open RelativeNerve

/-! ### Homotopy equivalences between Kan complexes -/

private theorem hasSimplicialHomotopyInverse_iff_isIso {A B : SSet.{u}} [A.KanComplex]
    [B.KanComplex] (f : A ⟶ B) :
    HasSimplicialHomotopyInverse f ↔ IsIso (toKanHomotopyCategory.map f) :=
  (isIso_toKanHomotopyCategory_map_iff_of_kan f).symm

private theorem hasSimplicialHomotopyInverse_of_comp_right' {A B D : SSet.{u}} [A.KanComplex]
    [B.KanComplex] [D.KanComplex] {f : A ⟶ B} {g : B ⟶ D} (hg : HasSimplicialHomotopyInverse g)
    (hfg : HasSimplicialHomotopyInverse (f ≫ g)) : HasSimplicialHomotopyInverse f := by
  rw [hasSimplicialHomotopyInverse_iff_isIso] at hg hfg ⊢
  rw [Functor.map_comp] at hfg
  exact IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map g)

private theorem hasSimplicialHomotopyInverse_of_comp_left' {A B D : SSet.{u}} [A.KanComplex]
    [B.KanComplex] [D.KanComplex] {f : A ⟶ B} {g : B ⟶ D} (hf : HasSimplicialHomotopyInverse f)
    (hfg : HasSimplicialHomotopyInverse (f ≫ g)) : HasSimplicialHomotopyInverse g := by
  rw [hasSimplicialHomotopyInverse_iff_isIso] at hf hfg ⊢
  rw [Functor.map_comp] at hfg
  exact IsIso.of_isIso_comp_left (toKanHomotopyCategory.map f) _

/-- Restriction of sections of a left fibration along a monomorphism of shapes is a Kan
fibration. This is the left-fibration counterpart of `fibration_sectionSpaceRestriction`. -/
private theorem fibration_sectionSpaceRestriction_of_leftFibrations {A B X Y : SSet.{u}}
    {p : X ⟶ Y} (hp : leftFibrations p) (k : A ⟶ B) [Mono k] (g : B ⟶ Y) :
    Fibration (sectionSpaceRestriction k p g) := by
  let : KanComplex (sectionSpace p (k ≫ g)) := kanComplex_sectionSpace_left hp _
  apply fibration_of_leftFibrations_of_kanComplex
  obtain ⟨_, -, -, hpb⟩ := isPullback_sectionSpaceRestriction k p g
    (Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom k p)
  exact leftFibrations.of_isPullback hpb (leftFibrations_internalHomComparison hp _)

/-! ### The square poset -/

/-- The inclusion of the cospan poset into the square poset. -/
@[expose]
def cospanPosetInclusion : CospanPoset.{u} ⥤ SquarePoset.{u} where
  obj p := ⟨p.down.1⟩
  map h := homOfLE (show (⟨_⟩ : SquarePoset.{u}) ≤ ⟨_⟩ from leOfHom h)

/-- The chart of the square on the left cone of `Λ²₂`, sending the cone point to `(0, 0)`. -/
abbrev squareConeChart : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ nerve SquarePoset.{u} :=
  horn22LeftConeIsoSquare.hom ≫ squareIsoNerve.hom

set_option backward.isDefEq.respectTransparency false in
/-- The chart sends the cone point to `(0, 0)`. -/
theorem squareConeChart_apex :
    simplicialLeftConePoint.app (Λ[2, 2] : SSet.{u}) ≫ squareConeChart =
      SSet.const (nerveEquiv.symm (⟨(0, 0)⟩ : SquarePoset.{u})) := by
  change simplicialJoinInl (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫ _ = _
  apply nerve_poset_hom_ext
  intro y
  dsimp only [squareConeChart, horn22LeftConeIsoSquare, joinCospanNerveIsoSquare,
    joinRemoveBotNerveIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [Iso.prod_hom, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, ← Category.assoc, ← Category.assoc, simplicialJoinInl_naturality,
    Category.assoc, Category.assoc, ← Category.assoc (simplicialJoinInl _ _), nerveJoinIso_inl',
    nerveMap_comp']
  refine CategoryTheory.Functor.ext (fun _ ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- On `Λ²₂` the chart is the inclusion of the cospan, with `0 ↦ (1, 0)`, `1 ↦ (0, 1)` and
`2 ↦ (1, 1)`. -/
theorem squareConeChart_base :
    simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u}) ≫ squareConeChart =
      horn22IsoNerveCospan.hom ≫ nerveMap cospanPosetInclusion := by
  change simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫ _ = _
  dsimp only [squareConeChart, horn22LeftConeIsoSquare, joinCospanNerveIsoSquare,
    joinRemoveBotNerveIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [Iso.prod_hom, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, ← Category.assoc, ← Category.assoc, simplicialJoinInr_naturality,
    Category.assoc, Category.assoc, ← Category.assoc (simplicialJoinInr _ _), nerveJoinIso_inr',
    nerveMap_comp']
  rfl


/-- It suffices to check that the vertices of `b` lie above `a`. -/
theorem RelativeNerve.liesAbove_of_vertices {C : Type u} [Preorder C] {a : C} {B : SSet.{u}}
    {b : B ⟶ nerve C}
    (h : ∀ v : B _⦋0⦌, a ≤ (show ComposableArrows C 0 from b.app (op ⦋0⦌) v).obj 0) :
    LiesAbove a b := by
  intro d x j
  let ι : ⦋0⦌ ⟶ d.unop := SimplexCategory.const ⦋0⦌ d.unop j
  have hb := congrArg (fun F : ComposableArrows C 0 ↦ F.obj 0) (NatTrans.naturality_apply b ι.op x)
  have := h (B.map ι.op x)
  exact (congrArg (a ≤ ·) hb).mp this

private theorem sq_le {p q : Fin 2 × Fin 2} (h : p ≤ q) : (⟨p⟩ : SquarePoset.{u}) ≤ ⟨q⟩ :=
  ULift.up_le.2 h

private abbrev sq00 : SquarePoset.{u} := ⟨(0, 0)⟩
private abbrev sq10 : SquarePoset.{u} := ⟨(1, 0)⟩
private abbrev sq01 : SquarePoset.{u} := ⟨(0, 1)⟩
private abbrev sq11 : SquarePoset.{u} := ⟨(1, 1)⟩

private theorem liesAbove_edge₀₂ :
    LiesAbove sq10.{u}
      (horn₂₂.ι₀₂ ≫ simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u}) ≫ squareConeChart) := by
  rw [squareConeChart_base]
  apply liesAbove_of_vertices
  intro v
  obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  fin_cases k
  · exact (sq_le (by decide) : sq10.{u} ≤ ⟨(1, 0)⟩)
  · exact (sq_le (by decide) : sq10.{u} ≤ ⟨(1, 1)⟩)

private theorem liesAbove_edge₁₂ :
    LiesAbove sq01.{u}
      (horn₂₂.ι₁₂ ≫ simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u}) ≫ squareConeChart) := by
  rw [squareConeChart_base]
  apply liesAbove_of_vertices
  intro v
  obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  fin_cases k
  · exact (sq_le (by decide) : sq01.{u} ≤ ⟨(0, 1)⟩)
  · exact (sq_le (by decide) : sq01.{u} ≤ ⟨(1, 1)⟩)

private theorem squareChart_vertex {p : Fin 2 × Fin 2} (v : (Δ[0] : SSet.{u}) ⟶ Δ[1])
    (e : (Δ[1] : SSet.{u}) ⟶ (Λ[2, 2] : SSet.{u}))
    (h : ∀ y : (Δ[0] : SSet.{u}) _⦋0⦌,
      (show ComposableArrows SquarePoset.{u} 0 from
        (v ≫ e ≫ horn22IsoNerveCospan.hom ≫ nerveMap cospanPosetInclusion).app (op ⦋0⦌) y).obj 0 =
        ⟨p⟩) :
    v ≫ e ≫ simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u}) ≫ squareConeChart =
      SSet.const (nerveEquiv.symm (⟨p⟩ : SquarePoset.{u})) := by
  rw [squareConeChart_base]
  apply nerve_poset_hom_ext
  intro y
  refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  fin_cases k
  exact h y

private theorem edge₀₂_source :
    stdSimplex.δ (1 : Fin 2) ≫ horn₂₂.ι₀₂ ≫ simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u}) ≫
      squareConeChart = SSet.const (nerveEquiv.symm sq10.{u}) := by
  apply squareChart_vertex
  intro y
  obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
  fin_cases k
  rfl

private theorem edge₁₂_source :
    stdSimplex.δ (1 : Fin 2) ≫ horn₂₂.ι₁₂ ≫ simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u}) ≫
      squareConeChart = SSet.const (nerveEquiv.symm sq01.{u}) := by
  apply squareChart_vertex
  intro y
  obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
  fin_cases k
  rfl

private theorem edge₀₂_target :
    stdSimplex.δ (0 : Fin 2) ≫ horn₂₂.ι₀₂ ≫ simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u}) ≫
      squareConeChart = SSet.const (nerveEquiv.symm sq11.{u}) := by
  apply squareChart_vertex
  intro y
  obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
  fin_cases k
  rfl

private theorem strictSection_eqToHom {C : Type u} [Preorder C] (H : C ⥤ SSet.{u}) (a : C)
    {B : SSet.{u}} {b b' : B ⟶ nerve C} (hb : LiesAbove a b) (hb' : LiesAbove a b') (h : b = b')
    (e : sectionSpace (relativeNerveProjection H) b = sectionSpace (relativeNerveProjection H) b') :
    strictSection H a b hb ≫ eqToHom e = strictSection H a b' hb' := by
  subst h
  simp

/-- Restriction of the sections of the relative nerve of a strict pullback square of Kan
complexes, along the base `Λ²₂` of the left cone, is a simplicial homotopy equivalence when one
of the two legs into `(1, 1)` is a Kan fibration. -/
theorem hasSimplicialHomotopyInverse_relativeNerve_squareConeRestriction
    (H : SquarePoset.{u} ⥤ SSet.{u}) (hH : ∀ a, (H.obj a).KanComplex)
    (f₁ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 0)⟩) (f₂ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(0, 1)⟩)
    (g₁ : (⟨(1, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩) (g₂ : (⟨(0, 1)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩)
    (hpb : IsPullback (H.map f₁) (H.map f₂) (H.map g₁) (H.map g₂))
    (hfib : Fibration (H.map g₁) ∨ Fibration (H.map g₂)) :
    HasSimplicialHomotopyInverse (sectionSpaceRestriction
      (simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u})) (relativeNerveProjection H)
      squareConeChart) := by
  let P := relativeNerveProjection H
  have hP : leftFibrations P := leftFibrations_relativeNerveProjection H hH
  have hK : ∀ {B : SSet.{u}} (b : B ⟶ nerve SquarePoset.{u}), (sectionSpace P b).KanComplex :=
    fun b ↦ kanComplex_sectionSpace_left hP b
  have hHK : ∀ a, (H.obj a).KanComplex := hH
  let κ := squareConeChart.{u}
  let i := simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u})
  let β := i ≫ κ
  let e₁ := horn₂₂.ι₀₂ ≫ β
  let e₂ := horn₂₂.ι₁₂ ≫ β
  -- the strict section over the whole cone
  have hC : LiesAbove sq00.{u} κ := fun _ _ _ ↦ ⟨Fin.zero_le _, Fin.zero_le _⟩
  let sC := strictSection H sq00 κ hC
  have hsC : HasSimplicialHomotopyInverse sC := by
    let a := simplicialLeftConePoint.app (Λ[2, 2] : SSet.{u})
    have ha : leftAnodyneExtensions a := leftAnodyneExtensions_simplicialJoinInl_point _
    have hr := (isLeftCofinal_of_leftAnodyne ha).hasSimplicialHomotopyInverse_restriction hP κ
    refine hasSimplicialHomotopyInverse_of_comp_right' hr ?_
    rw [strictSection_restriction]
    have := isIso_strictSection_point H sq00 _ squareConeChart_apex (hC.comp _)
    exact hasSimplicialHomotopyInverse_of_isIso _
  -- strict sections over the two edges and their common vertex
  let s₁ := strictSection H sq10 e₁ liesAbove_edge₀₂
  let s₂ := strictSection H sq01 e₂ liesAbove_edge₁₂
  have hc : LiesAbove sq11.{u} (stdSimplex.δ (0 : Fin 2) ≫ e₁) := by
    change LiesAbove sq11.{u} (stdSimplex.δ (0 : Fin 2) ≫ horn₂₂.ι₀₂ ≫
      simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u}) ≫ squareConeChart)
    rw [edge₀₂_target]
    exact liesAbove_const _
  let sc := strictSection H sq11 (stdSimplex.δ (0 : Fin 2) ≫ e₁) hc
  have hs₁ : HasSimplicialHomotopyInverse s₁ := by
    have hr := (isLeftCofinal_of_leftAnodyne leftAnodyneExtensions_initialEndpoint
      ).hasSimplicialHomotopyInverse_restriction hP e₁
    refine hasSimplicialHomotopyInverse_of_comp_right' hr ?_
    rw [strictSection_restriction]
    have := isIso_strictSection_point H sq10 _ edge₀₂_source (liesAbove_edge₀₂.comp _)
    exact hasSimplicialHomotopyInverse_of_isIso _
  have hs₂ : HasSimplicialHomotopyInverse s₂ := by
    have hr := (isLeftCofinal_of_leftAnodyne leftAnodyneExtensions_initialEndpoint
      ).hasSimplicialHomotopyInverse_restriction hP e₂
    refine hasSimplicialHomotopyInverse_of_comp_right' hr ?_
    rw [strictSection_restriction]
    have := isIso_strictSection_point H sq01 _ edge₁₂_source (liesAbove_edge₁₂.comp _)
    exact hasSimplicialHomotopyInverse_of_isIso _
  have hsc : HasSimplicialHomotopyInverse sc := by
    have := isIso_strictSection_point H sq11 _ edge₀₂_target hc
    exact hasSimplicialHomotopyInverse_of_isIso _
  -- gluing the sections over `Λ²₂` from the two edges
  have hglue := isPullback_sectionSpaceRestriction_of_isPushout horn₂₂.isPushout P β
  let ρ₁ := sectionSpaceRestriction (stdSimplex.δ (0 : Fin 2)) P e₁
  have hρ₁ : Fibration ρ₁ := fibration_sectionSpaceRestriction_of_leftFibrations hP _ _
  let ρ₂ := sectionSpaceRestriction (stdSimplex.δ (0 : Fin 2)) P e₂ ≫
    eqToHom (congrArg (sectionSpace P) (horn₂₂.isPushout.w_assoc β).symm)
  have hb : s₁ ≫ ρ₁ = H.map g₁ ≫ sc := by
    rw [strictSection_restriction, show g₁ = homOfLE (sq_le (by decide)) from
      Subsingleton.elim _ _, map_strictSection]
  have ha : s₂ ≫ ρ₂ = H.map g₂ ≫ sc := by
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [strictSection_restriction, strictSection_eqToHom H sq01 _ (hc.of_le
      (sq_le (by decide))) (horn₂₂.isPushout.w_assoc β).symm, show g₂ = homOfLE
      (sq_le (by decide)) from Subsingleton.elim _ _, map_strictSection]
  have h₁ : (sC ≫ sectionSpaceRestriction i P κ) ≫ sectionSpaceRestriction horn₂₂.ι₀₂ P β =
      H.map f₁ ≫ s₁ := by
    rw [strictSection_restriction, strictSection_restriction, show f₁ = homOfLE
      (sq_le (by decide)) from Subsingleton.elim _ _, map_strictSection]
  have h₂ : (sC ≫ sectionSpaceRestriction i P κ) ≫ sectionSpaceRestriction horn₂₂.ι₁₂ P β =
      H.map f₂ ≫ s₂ := by
    rw [strictSection_restriction, strictSection_restriction, show f₂ = homOfLE
      (sq_le (by decide)) from Subsingleton.elim _ _, map_strictSection]
  refine hasSimplicialHomotopyInverse_of_comp_left' hsC ?_
  rcases hfib with hfib | hfib
  · have hpm := hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans (p := H.map g₁)
      (t := H.map g₂) (p' := ρ₁) (t' := ρ₂) s₂ s₁ sc ha hb hs₂ hs₁ hsc
    have : Fibration (pullback.snd (H.map g₁) (H.map g₂)) := kanFibration_pullback_snd _ _
    have : (pullback (H.map g₁) (H.map g₂)).KanComplex := isFibrant_of_fibration (pullback.snd _ _)
    have : Fibration (pullback.snd ρ₁ ρ₂) := kanFibration_pullback_snd _ _
    have : (pullback ρ₁ ρ₂).KanComplex := isFibrant_of_fibration (pullback.snd _ _)
    have hsq : pullback.map (H.map g₁) (H.map g₂) ρ₁ ρ₂ s₁ s₂ sc hb.symm ha.symm ≫
        hglue.isoPullback.inv = hpb.isoPullback.inv ≫ (sC ≫ sectionSpaceRestriction i P κ) := by
      rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, Iso.eq_inv_comp]
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.map, pullback.lift_fst,
          IsPullback.isoPullback_hom_fst_assoc] at h₁ ⊢
        exact h₁.symm.trans (congrArg (fun x ↦ sC ≫ sectionSpaceRestriction i P κ ≫ x)
          hglue.isoPullback_hom_fst.symm)
      · simp only [Category.assoc, pullback.map, pullback.lift_snd,
          IsPullback.isoPullback_hom_snd_assoc] at h₂ ⊢
        exact h₂.symm.trans (congrArg (fun x ↦ sC ≫ sectionSpaceRestriction i P κ ≫ x)
          hglue.isoPullback_hom_snd.symm)
    exact hasSimplicialHomotopyInverse_of_iso_square _ _ _ _ hsq hpm
  · have : Fibration ρ₂ := by
      have : Fibration (sectionSpaceRestriction (stdSimplex.δ (0 : Fin 2)) P e₂) :=
        fibration_sectionSpaceRestriction_of_leftFibrations hP _ _
      infer_instance
    have hpm := hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans (p := H.map g₂)
      (t := H.map g₁) (p' := ρ₂) (t' := ρ₁) s₁ s₂ sc hb ha hs₁ hs₂ hsc
    have : Fibration (pullback.snd (H.map g₂) (H.map g₁)) := kanFibration_pullback_snd _ _
    have : (pullback (H.map g₂) (H.map g₁)).KanComplex := isFibrant_of_fibration (pullback.snd _ _)
    have : Fibration (pullback.snd ρ₂ ρ₁) := kanFibration_pullback_snd _ _
    have : (pullback ρ₂ ρ₁).KanComplex := isFibrant_of_fibration (pullback.snd _ _)
    have hsq : pullback.map (H.map g₂) (H.map g₁) ρ₂ ρ₁ s₂ s₁ sc ha.symm hb.symm ≫
        hglue.flip.isoPullback.inv =
          hpb.flip.isoPullback.inv ≫ (sC ≫ sectionSpaceRestriction i P κ) := by
      rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, Iso.eq_inv_comp]
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.map, pullback.lift_fst,
          IsPullback.isoPullback_hom_fst_assoc] at h₂ ⊢
        exact h₂.symm.trans (congrArg (fun x ↦ sC ≫ sectionSpaceRestriction i P κ ≫ x)
          hglue.flip.isoPullback_hom_fst.symm)
      · simp only [Category.assoc, pullback.map, pullback.lift_snd,
          IsPullback.isoPullback_hom_snd_assoc] at h₁ ⊢
        exact h₁.symm.trans (congrArg (fun x ↦ sC ≫ sectionSpaceRestriction i P κ ≫ x)
          hglue.flip.isoPullback_hom_snd.symm)
    exact hasSimplicialHomotopyInverse_of_iso_square _ _ _ _ hsq hpm
end

end HigherToposTheory
