module

public import HigherToposTheory.Chapter4.PointwiseKanExtensionBoundaryLocal
public import HigherToposTheory.Chapter2.FullSubcategoryBoundarySections
import all HigherToposTheory.Chapter4.PointwiseKanExtensionBoundary

/-!
# Restriction of pointwise relative left Kan extensions

[HTT Proposition 4.3.2.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=302)
(printed p. 284) concerns full subcategories of the
strict section spaces over a prescribed base diagram. Relative comma colimits
supply the vertex lifts. An ambient positive-dimensional lift factors through
the full subcategory because its entire vertex set lies in the boundary.
HTT Lemma 4.3.2.12 supplies the positive-dimensional ambient lifts.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
  (boundaryFirstVertex sectionSpace sectionSpaceHomEquiv sectionSpaceRestriction)
open scoped Simplicial

universe u

namespace HigherToposTheory.PointwiseKanExtension

noncomputable section

variable {A B D E : SSet.{u}}

private abbrev toPoint (B : SSet.{u}) : B ⟶ (Δ[0] : SSet.{u}) :=
  SSet.stdSimplex.isTerminalObj₀.from B

private def pointProdSection (B : SSet.{u}) : B ⟶ B ⊗ Δ[0] := lift (𝟙 B) (toPoint B)

private theorem fst_pointProdSection (B : SSet.{u}) : fst B Δ[0] ≫ pointProdSection B = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [pointProdSection]
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

private def pointFamilyEquiv (p : D ⟶ E) (G : B ⟶ E) :
    { F : B ⊗ Δ[0] ⟶ D // F ≫ p = fst B Δ[0] ≫ G } ≃
      { F : B ⟶ D // F ≫ p = G } where
  toFun F := ⟨pointProdSection B ≫ F.val, by
    rw [Category.assoc, F.property, pointProdSection, CartesianMonoidalCategory.lift_fst_assoc,
      Category.id_comp]⟩
  invFun F := ⟨fst B Δ[0] ≫ F.val, by rw [Category.assoc, F.property]⟩
  left_inv F := Subtype.ext (by
    change fst B Δ[0] ≫ pointProdSection B ≫ F.val = F.val
    rw [← Category.assoc, fst_pointProdSection, Category.id_comp])
  right_inv F := Subtype.ext (by
    change pointProdSection B ≫ fst B Δ[0] ≫ F.val = F.val
    rw [← Category.assoc, pointProdSection, CartesianMonoidalCategory.lift_fst, Category.id_comp])

/-- A vertex of the strict section space is a functor over the actual base map. -/
def strictSectionVertexEquiv (p : D ⟶ E) (G : B ⟶ E) :
    (sectionSpace p G) _⦋0⦌ ≃ { F : B ⟶ D // F ≫ p = G } :=
  SSet.yonedaEquiv.symm.trans ((sectionSpaceHomEquiv p G Δ[0]).trans (pointFamilyEquiv p G))

private theorem strictSectionVertexEquiv_eq (p : D ⟶ E) (G : B ⟶ E) (x : (sectionSpace p G) _⦋0⦌) :
    (strictSectionVertexEquiv p G x).val =
      lift (toPoint B) (𝟙 B) ≫ sectionSpaceParameterFamily p G (SSet.yonedaEquiv.symm x) := by
  change pointProdSection B ≫ (sectionSpaceHomEquiv p G Δ[0] (SSet.yonedaEquiv.symm x)).val = _
  rw [sectionSpaceParameterFamily, ← Category.assoc]
  congr 1

/-- At a parameter vertex, the family represents its actual restricted functor. -/
theorem strictSectionVertexEquiv_parameter {K : SSet.{u}} (p : D ⟶ E) (G : B ⟶ E)
    (f : K ⟶ sectionSpace p G) (v : K _⦋0⦌) :
    (strictSectionVertexEquiv p G (f.app (op ⦋0⦌) v)).val =
      lift (SSet.const v) (𝟙 B) ≫ sectionSpaceParameterFamily p G f := by
  have hv : SSet.yonedaEquiv.symm (f.app (op ⦋0⦌) v) = SSet.const v ≫ f := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
  rw [strictSectionVertexEquiv_eq, hv, sectionSpaceParameterFamily_parameter, ← Category.assoc]
  congr 1

/-- Evaluating the strict restriction map on vertices precomposes their
represented functors with the same inclusion. -/
theorem strictSectionVertexEquiv_restriction (p : D ⟶ E) (G : B ⟶ E) (i : A ⟶ B)
    (x : (sectionSpace p G) _⦋0⦌) :
    (strictSectionVertexEquiv p (i ≫ G) ((sectionSpaceRestriction i p G).app (op ⦋0⦌) x)).val =
      i ≫ (strictSectionVertexEquiv p G x).val := by
  have h : SSet.yonedaEquiv.symm ((sectionSpaceRestriction i p G).app (op ⦋0⦌) x) =
      SSet.yonedaEquiv.symm x ≫ sectionSpaceRestriction i p G := by
    apply SSet.yonedaEquiv.injective
    simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [strictSectionVertexEquiv_eq, h, sectionSpaceParameterFamily_restriction,
    strictSectionVertexEquiv_eq, ← Category.assoc, ← Category.assoc]
  congr 1

variable (P : ObjectProperty B.HomotopyCategory) (p : D ⟶ E) (G : B ⟶ E)

/-- The vertices that represent pointwise relative left Kan extensions
over the fixed base. -/
def pointwiseExtensionObjects : ObjectProperty (sectionSpace p G).HomotopyCategory :=
  fun x ↦
    let F := (strictSectionVertexEquiv p G (SSet.HomotopyCategory.objEquiv x)).val
    IsPointwiseRelativeLeftKanExtension P ((fullSubcategory B P).ι ≫ F) p G F

/-- The vertices that represent diagrams admitting relative colimits on
every actual comma simplicial set over the fixed base. -/
def commaColimitObjects :
    ObjectProperty (sectionSpace p ((fullSubcategory B P).ι ≫ G)).HomotopyCategory :=
  fun x ↦ HasRelativeCommaColimits P
    (strictSectionVertexEquiv p ((fullSubcategory B P).ι ≫ G) (SSet.HomotopyCategory.objEquiv x)).val p G

/-- The full simplicial subcategory of strict pointwise extensions. -/
abbrev pointwiseExtensions : (sectionSpace p G).Subcomplex :=
  fullSubcategory (sectionSpace p G) (pointwiseExtensionObjects P p G)

/-- The full simplicial subcategory of strict diagrams admitting relative comma colimits. -/
abbrev commaColimitDiagrams : (sectionSpace p ((fullSubcategory B P).ι ≫ G)).Subcomplex :=
  fullSubcategory _ (commaColimitObjects P p G)

theorem mem_pointwiseExtensions_vertex (x : (sectionSpace p G) _⦋0⦌) :
    x ∈ (pointwiseExtensions P p G).obj (op ⦋0⦌) ↔
      IsPointwiseRelativeLeftKanExtension P ((fullSubcategory B P).ι ≫ (strictSectionVertexEquiv p G x).val)
        p G (strictSectionVertexEquiv p G x).val := by
  rw [mem_fullSubcategory_obj_zero]
  rfl

theorem mem_commaColimitDiagrams_vertex (x : (sectionSpace p ((fullSubcategory B P).ι ≫ G)) _⦋0⦌) :
    x ∈ (commaColimitDiagrams P p G).obj (op ⦋0⦌) ↔
      HasRelativeCommaColimits P (strictSectionVertexEquiv p ((fullSubcategory B P).ι ≫ G) x).val p G := by
  rw [mem_fullSubcategory_obj_zero]
  rfl

private theorem pointwiseRestriction_range :
    SSet.Subcomplex.range ((pointwiseExtensions P p G).ι ≫
      sectionSpaceRestriction (fullSubcategory B P).ι p G) ≤ commaColimitDiagrams P p G := by
  refine range_le_fullSubcategory_of_vertices (commaColimitObjects P p G)
    ((pointwiseExtensions P p G).ι ≫ sectionSpaceRestriction (fullSubcategory B P).ι p G) ?_
  intro x
  change HasRelativeCommaColimits P
    (strictSectionVertexEquiv p ((fullSubcategory B P).ι ≫ G)
      ((sectionSpaceRestriction (fullSubcategory B P).ι p G).app (op ⦋0⦌) x.val)).val p G
  rw [strictSectionVertexEquiv_restriction]
  exact ((mem_pointwiseExtensions_vertex P p G _).1 x.property).hasRelativeCommaColimits

/-- The actual strict restriction, with domain and codomain restricted to
the specified full simplicial subcategories. -/
def pointwiseRestriction :
    (pointwiseExtensions P p G : SSet.{u}) ⟶ (commaColimitDiagrams P p G : SSet.{u}) :=
  SSet.Subcomplex.lift _ (pointwiseRestriction_range P p G)

@[reassoc]
theorem pointwiseRestriction_ι :
    pointwiseRestriction P p G ≫ (commaColimitDiagrams P p G).ι =
      (pointwiseExtensions P p G).ι ≫ sectionSpaceRestriction (fullSubcategory B P).ι p G :=
  SSet.Subcomplex.lift_ι _ _

/-- The degree-zero part of HTT Proposition 4.3.2.15 is precisely the
existence direction of the relative comma-colimit criterion. -/
theorem pointwiseRestriction_surjective_vertices [B.Quasicategory] [E.Quasicategory]
    (hp : SSet.categoricalFibrations p) :
    Function.Surjective ((pointwiseRestriction P p G).app (op ⦋0⦌)) := by
  intro y
  let i := (fullSubcategory B P).ι
  let F₀ := strictSectionVertexEquiv p (i ≫ G) y.val
  have h₀ : HasRelativeCommaColimits P F₀.val p G :=
    (mem_commaColimitDiagrams_vertex P p G y.val).1 y.property
  obtain ⟨F, hF⟩ := (exists_pointwiseRelativeLeftKanExtension_iff P F₀.val p G hp F₀.property).2 h₀
  let x := (strictSectionVertexEquiv p G).symm ⟨F, hF.base_eq⟩
  have hx : strictSectionVertexEquiv p G x = ⟨F, hF.base_eq⟩ := Equiv.apply_symm_apply _ _
  have hxFull : x ∈ (pointwiseExtensions P p G).obj (op ⦋0⦌) := by
    rw [mem_pointwiseExtensions_vertex, hx, hF.prefix_eq]
    exact hF
  refine ⟨⟨x, hxFull⟩, ?_⟩
  apply Subtype.ext
  apply (strictSectionVertexEquiv p (i ≫ G)).injective
  apply Subtype.ext
  have h := ConcreteCategory.congr_hom (congr_app (pointwiseRestriction_ι P p G) (op ⦋0⦌))
    (⟨x, hxFull⟩ : (pointwiseExtensions P p G : SSet.{u}) _⦋0⦌)
  change ((pointwiseRestriction P p G).app (op ⦋0⦌) ⟨x, hxFull⟩).val =
    (sectionSpaceRestriction i p G).app (op ⦋0⦌) x at h
  rw [h, strictSectionVertexEquiv_restriction, hx]
  exact hF.prefix_eq

private theorem boundaryFirstVertex_pointwise (n : ℕ)
    (f : (∂Δ[n + 1] : SSet.{u}) ⟶ (pointwiseExtensions P p G : SSet.{u})) :
    let F := boundaryFamilyFirstVertex n
      (sectionSpaceParameterFamily p G (f ≫ (pointwiseExtensions P p G).ι))
    IsPointwiseRelativeLeftKanExtension P ((fullSubcategory B P).ι ≫ F) p G F := by
  have hf := strictSectionVertexEquiv_parameter p G (f ≫ (pointwiseExtensions P p G).ι)
    (boundaryFirstVertex n)
  rw [← boundaryFamilyFirstVertex_eq] at hf
  rw [← hf]
  exact (mem_pointwiseExtensions_vertex P p G _).1
    (f.app (op ⦋0⦌) (boundaryFirstVertex n)).property

/-- To lift a positive-dimensional boundary against the restricted map it
suffices to fill the corresponding square of strict section spaces. The
entire boundary ensures the filler belongs to the full source. -/
theorem hasLift_pointwiseRestriction_of_ambient (n : ℕ)
    {f : (∂Δ[n + 1] : SSet.{u}) ⟶ (pointwiseExtensions P p G : SSet.{u})}
    {g : (Δ[n + 1] : SSet.{u}) ⟶ (commaColimitDiagrams P p G : SSet.{u})}
    (sq : CommSq f (SSet.boundary (n + 1)).ι (pointwiseRestriction P p G) g)
    (ambient : CommSq (f ≫ (pointwiseExtensions P p G).ι) (SSet.boundary (n + 1)).ι
      (sectionSpaceRestriction (fullSubcategory B P).ι p G) (g ≫ (commaColimitDiagrams P p G).ι))
    (h : ambient.HasLift) : sq.HasLift := by
  obtain ⟨l⟩ := h.exists_lift
  obtain ⟨l', hl, hl', _⟩ := exists_fullSubcategoryBoundaryLift_of_ambient
    (sectionSpaceRestriction (fullSubcategory B P).ι p G)
    (pointwiseExtensionObjects P p G) f l.l l.fac_left l.fac_right
  refine CommSq.HasLift.mk' ⟨l', hl, (cancel_mono (commaColimitDiagrams P p G).ι).1 ?_⟩
  rw [Category.assoc, pointwiseRestriction_ι, hl']

/-- The positive-dimensional step from HTT Lemma 4.3.2.12 together with
surjectivity on vertices suffices for the trivial Kan fibration of
HTT Proposition 4.3.2.15. -/
theorem trivialKanFibrations_pointwiseRestriction_of_ambientBoundaryLifts
    [B.Quasicategory] [E.Quasicategory] (hp : SSet.categoricalFibrations p)
    (hPos : ∀ n {f : (∂Δ[n + 1] : SSet.{u}) ⟶ (pointwiseExtensions P p G : SSet.{u})}
      {g : (Δ[n + 1] : SSet.{u}) ⟶ (commaColimitDiagrams P p G : SSet.{u})},
      ∀ sq : CommSq (f ≫ (pointwiseExtensions P p G).ι) (SSet.boundary (n + 1)).ι
        (sectionSpaceRestriction (fullSubcategory B P).ι p G) (g ≫ (commaColimitDiagrams P p G).ι),
      sq.HasLift) :
    trivialKanFibrations (pointwiseRestriction P p G) := by
  apply (trivialKanFibrations_iff _).2
  intro n
  cases n with
  | zero =>
    exact hasLiftingProperty_boundary_zero_of_surjective_vertices _
      (pointwiseRestriction_surjective_vertices P p G hp)
  | succ n =>
    constructor
    intro f g sq
    let ambient : CommSq (f ≫ (pointwiseExtensions P p G).ι) (SSet.boundary (n + 1)).ι
        (sectionSpaceRestriction (fullSubcategory B P).ι p G) (g ≫ (commaColimitDiagrams P p G).ι) :=
      ⟨by rw [Category.assoc, ← pointwiseRestriction_ι, ← Category.assoc, sq.w, Category.assoc]⟩
    exact hasLift_pointwiseRestriction_of_ambient P p G n sq ambient (hPos n ambient)

/-- **HTT Proposition 4.3.2.15.** Over the prescribed base diagram,
restriction from pointwise relative left Kan extensions to diagrams
admitting relative comma colimits is a trivial Kan fibration. -/
theorem trivialKanFibrations_pointwiseRestriction
    [B.Quasicategory] [D.Quasicategory] [E.Quasicategory] (hp : SSet.categoricalFibrations p) :
    trivialKanFibrations (pointwiseRestriction P p G) := by
  apply trivialKanFibrations_pointwiseRestriction_of_ambientBoundaryLifts P p G hp
  intro n f g sq
  exact hasLift_sectionSpaceRestriction P n p G hp sq (boundaryFirstVertex_pointwise P p G n f)

end

end HigherToposTheory.PointwiseKanExtension
