module

public import HigherToposTheory.Chapter2.ArrowBifibrations
public import HigherToposTheory.Chapter2.CocartesianEdges

import HigherToposTheory.Chapter1.EdgeHomotopyCategoryComparison
import HigherToposTheory.Chapter2.BifibrationOpposite
import HigherToposTheory.Chapter2.Bifibrations
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Whiskering

/-!
# Left adjointable squares and the correspondence criterion

Formalization of **HTT Definition 7.3.1.1**, **HTT Definition 7.3.1.2**, and
**HTT Remark 7.3.1.3**
([April 9, 2017, PDF pp. 768–769](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=768),
printed pp. 750–751).

## Main definitions and results

* **HTT Definition 7.3.1.1 (ordinary categories)**:
  - `pushPullTransformation`: given adjunctions `q'^* ⊣ q'_*`, `q^* ⊣ q_*` and a commuting natural
    isomorphism `η : q'_* ⋙ p_* ≅ p'_* ⋙ q_*`, builds the Beck–Chevalley / push-pull mate
    `p_* ⋙ q^* ⟶ q'^* ⋙ p'_*`.
  - `isIso_pushPullTransformation_iff_of_adjunctions`: invertibility of the push-pull
    transformation does not depend on the chosen left adjoints.
  - `IsLeftAdjointable`: existence of left adjoints `q'^* ⊣ q'_*` and `q^* ⊣ q_*` whose push-pull
    transformation is a natural isomorphism, together with horizontal and vertical pasting
    (`isLeftAdjointable_horizontalComp`, `isLeftAdjointable_verticalComp`) and invariance under
    equivalences (`isLeftAdjointable_of_isEquivalence`).
* **HTT Definition 7.3.1.2 (∞-categories)**:
  - `IsLeftAdjointableSquare`: left adjointability of a square of quasicategories commuting up to a
    specified natural isomorphism on homotopy categories.
  - `homotopyCategoryNatTransOfHomotopy` and `homotopyCategoryNatIsoOfEquivalenceHomotopy`: the
    natural transformation (and isomorphism, when vertex edges are equivalences) on homotopy
    categories induced by an `SSet.Homotopy`, yielding `IsLeftAdjointableHomotopySquare`.
* **HTT Remark 7.3.1.3 (Cartesian/coCartesian correspondence criterion)**:
  - For simplicial maps `M' ⟶[P] M ⟶[f] Δ¹` with `f` and `P ≫ f` Cartesian fibrations,
    `cartesianFunctor` constructs the associated functors on homotopy categories between the
    endpoint fibers, and `correspondenceComparison` constructs the canonical natural transformation
    `α : q'_* ⋙ h(p_*) ⟶ h(p'_*) ⋙ q_*`.
  - `isIso_correspondenceComparison_iff_preserves_cartesian`: `α` is a natural isomorphism if and
    only if `P` maps `(P ≫ f)`-Cartesian edges to `f`-Cartesian edges.
  - When `f` and `P ≫ f` are also coCartesian fibrations, `correspondenceAdjunction` constructs the
    homotopy-category adjunctions `q^* ⊣ q_*` and `q'^* ⊣ q'_*`, and
    `isLeftAdjointable_correspondenceNatIso_iff_preserves_cocartesian` shows that left
    adjointability of the commuting square holds precisely when `P` preserves coCartesian edges.
-/

public section

open CategoryTheory CategoryTheory.Functor Limits Opposite SSet
open scoped Simplicial

universe u v w

namespace HigherToposTheory.LeftAdjointableSquares

noncomputable section

/-! ### Section 1: Left adjointable squares of ordinary categories (HTT Definition 7.3.1.1) -/

section Ordinary

variable {C' C D' D : Type*} [Category C'] [Category C] [Category D'] [Category D]
variable {q'_ : C' ⥤ D'} {q_ : C ⥤ D} {p'_ : C' ⥤ C} {p_ : D' ⥤ D}

/-- The push-pull (Beck–Chevalley mate) natural transformation `p_* ⋙ q^* ⟶ q'^* ⋙ p'_*`
associated to adjunctions `q'^* ⊣ q'_*`, `q^* ⊣ q_*` and a natural isomorphism
`η : q'_* ⋙ p_* ≅ p'_* ⋙ q_*`. -/
@[expose] def pushPullTransformation
    {q'L : D' ⥤ C'} {qL : D ⥤ C} (adj' : q'L ⊣ q'_) (adj : qL ⊣ q_)
    (η : q'_ ⋙ p_ ≅ p'_ ⋙ q_) : p_ ⋙ qL ⟶ q'L ⋙ p'_ where
  app X :=
    qL.map (p_.map (adj'.unit.app X)) ≫
      qL.map (η.hom.app (q'L.obj X)) ≫
      adj.counit.app (p'_.obj (q'L.obj X))
  naturality X Y f := by
    dsimp only [Functor.comp_obj, Functor.comp_map]
    calc
      qL.map (p_.map f) ≫ qL.map (p_.map (adj'.unit.app Y)) ≫
          qL.map (η.hom.app (q'L.obj Y)) ≫ adj.counit.app (p'_.obj (q'L.obj Y))
        = qL.map (p_.map (f ≫ adj'.unit.app Y)) ≫
          qL.map (η.hom.app (q'L.obj Y)) ≫ adj.counit.app (p'_.obj (q'L.obj Y)) := by
            rw [← Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
      _ = qL.map (p_.map (adj'.unit.app X ≫ q'_.map (q'L.map f))) ≫
          qL.map (η.hom.app (q'L.obj Y)) ≫ adj.counit.app (p'_.obj (q'L.obj Y)) := by
            have hNat : f ≫ adj'.unit.app Y = adj'.unit.app X ≫ q'_.map (q'L.map f) := by
              simpa only [Functor.id_map, Functor.comp_map] using adj'.unit.naturality f
            rw [hNat]
      _ = qL.map (p_.map (adj'.unit.app X)) ≫
          qL.map ((q'_ ⋙ p_).map (q'L.map f) ≫ η.hom.app (q'L.obj Y)) ≫
          adj.counit.app (p'_.obj (q'L.obj Y)) := by
            rw [Functor.map_comp, Functor.map_comp, Category.assoc]
            congr 1
            rw [← Category.assoc, ← Functor.map_comp]
            rfl
      _ = qL.map (p_.map (adj'.unit.app X)) ≫
          qL.map (η.hom.app (q'L.obj X) ≫ (p'_ ⋙ q_).map (q'L.map f)) ≫
          adj.counit.app (p'_.obj (q'L.obj Y)) := by
            rw [η.hom.naturality]
      _ = qL.map (p_.map (adj'.unit.app X)) ≫ qL.map (η.hom.app (q'L.obj X)) ≫
          (qL.map (q_.map (p'_.map (q'L.map f))) ≫ adj.counit.app (p'_.obj (q'L.obj Y))) := by
            rw [Functor.map_comp, Category.assoc]
            rfl
      _ = (qL.map (p_.map (adj'.unit.app X)) ≫ qL.map (η.hom.app (q'L.obj X)) ≫
          adj.counit.app (p'_.obj (q'L.obj X))) ≫ p'_.map (q'L.map f) := by
            have hCounit :
                qL.map (q_.map (p'_.map (q'L.map f))) ≫ adj.counit.app (p'_.obj (q'L.obj Y)) =
                  adj.counit.app (p'_.obj (q'L.obj X)) ≫ p'_.map (q'L.map f) := by
              simpa only [Functor.comp_map, Functor.id_map] using
                adj.counit.naturality (p'_.map (q'L.map f))
            rw [hCounit, Category.assoc, Category.assoc]

@[simp]
theorem pushPullTransformation_app
    {q'L : D' ⥤ C'} {qL : D ⥤ C} (adj' : q'L ⊣ q'_) (adj : qL ⊣ q_)
    (η : q'_ ⋙ p_ ≅ p'_ ⋙ q_) (X : D') :
    (pushPullTransformation adj' adj η).app X =
      qL.map (p_.map (adj'.unit.app X)) ≫
        qL.map (η.hom.app (q'L.obj X)) ≫
        adj.counit.app (p'_.obj (q'L.obj X)) :=
  rfl

/-- Changing the chosen left adjoints conjugates `pushPullTransformation` by the canonical
uniqueness isomorphisms. -/
private theorem pushPullTransformation_change_adjunctions
    {q'L₁ q'L₂ : D' ⥤ C'} {qL₁ qL₂ : D ⥤ C}
    (adj₁' : q'L₁ ⊣ q'_) (adj₂' : q'L₂ ⊣ q'_)
    (adj₁ : qL₁ ⊣ q_) (adj₂ : qL₂ ⊣ q_)
    (η : q'_ ⋙ p_ ≅ p'_ ⋙ q_) :
    whiskerLeft p_ (adj₁.leftAdjointUniq adj₂).hom ≫
        pushPullTransformation adj₂' adj₂ η =
      pushPullTransformation adj₁' adj₁ η ≫
        whiskerRight (adj₁'.leftAdjointUniq adj₂').hom p'_ := by
  ext X
  dsimp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, pushPullTransformation_app]
  have hL :
      qL₁.map (p_.map (adj₂'.unit.app X) ≫ η.hom.app (q'L₂.obj X)) ≫
          (adj₁.leftAdjointUniq adj₂).hom.app (q_.obj (p'_.obj (q'L₂.obj X))) =
        (adj₁.leftAdjointUniq adj₂).hom.app (p_.obj X) ≫
          qL₂.map (p_.map (adj₂'.unit.app X) ≫ η.hom.app (q'L₂.obj X)) := by
    simpa only [Functor.id_obj, Functor.comp_obj] using
      (adj₁.leftAdjointUniq adj₂).hom.naturality
        (p_.map (adj₂'.unit.app X) ≫ η.hom.app (q'L₂.obj X))
  have hCounit : ∀ Y : C,
      (adj₁.leftAdjointUniq adj₂).hom.app (q_.obj Y) ≫ adj₂.counit.app Y =
        adj₁.counit.app Y := fun Y ↦ Adjunction.leftAdjointUniq_hom_app_counit adj₁ adj₂ Y
  have hUnit : adj₁'.unit.app X ≫ q'_.map ((adj₁'.leftAdjointUniq adj₂').hom.app X) =
      adj₂'.unit.app X := Adjunction.unit_leftAdjointUniq_hom_app adj₁' adj₂' X
  calc
    (adj₁.leftAdjointUniq adj₂).hom.app (p_.obj X) ≫
        qL₂.map (p_.map (adj₂'.unit.app X)) ≫ qL₂.map (η.hom.app (q'L₂.obj X)) ≫
        adj₂.counit.app (p'_.obj (q'L₂.obj X))
      = ((adj₁.leftAdjointUniq adj₂).hom.app (p_.obj X) ≫
          qL₂.map (p_.map (adj₂'.unit.app X) ≫ η.hom.app (q'L₂.obj X))) ≫
          adj₂.counit.app (p'_.obj (q'L₂.obj X)) := by
            rw [Functor.map_comp, Category.assoc, Category.assoc]
    _ = (qL₁.map (p_.map (adj₂'.unit.app X) ≫ η.hom.app (q'L₂.obj X)) ≫
          (adj₁.leftAdjointUniq adj₂).hom.app (q_.obj (p'_.obj (q'L₂.obj X)))) ≫
          adj₂.counit.app (p'_.obj (q'L₂.obj X)) := by
            rw [← hL]
    _ = qL₁.map (p_.map (adj₂'.unit.app X) ≫ η.hom.app (q'L₂.obj X)) ≫
          adj₁.counit.app (p'_.obj (q'L₂.obj X)) := by
            rw [Category.assoc, hCounit]
    _ = qL₁.map (p_.map (adj₁'.unit.app X)) ≫
          qL₁.map ((q'_ ⋙ p_).map ((adj₁'.leftAdjointUniq adj₂').hom.app X) ≫
            η.hom.app (q'L₂.obj X)) ≫
          adj₁.counit.app (p'_.obj (q'L₂.obj X)) := by
            have h' : p_.map (adj₂'.unit.app X) ≫ η.hom.app (q'L₂.obj X) =
                p_.map (adj₁'.unit.app X) ≫
                  ((q'_ ⋙ p_).map ((adj₁'.leftAdjointUniq adj₂').hom.app X) ≫
                    η.hom.app (q'L₂.obj X)) := by
              rw [← hUnit, Functor.map_comp, Category.assoc]
              rfl
            rw [h', Functor.map_comp, Category.assoc]
    _ = qL₁.map (p_.map (adj₁'.unit.app X)) ≫
          qL₁.map (η.hom.app (q'L₁.obj X) ≫
            (p'_ ⋙ q_).map ((adj₁'.leftAdjointUniq adj₂').hom.app X)) ≫
          adj₁.counit.app (p'_.obj (q'L₂.obj X)) := by
            rw [η.hom.naturality]
    _ = qL₁.map (p_.map (adj₁'.unit.app X)) ≫ qL₁.map (η.hom.app (q'L₁.obj X)) ≫
          (qL₁.map (q_.map (p'_.map ((adj₁'.leftAdjointUniq adj₂').hom.app X))) ≫
            adj₁.counit.app (p'_.obj (q'L₂.obj X))) := by
            rw [Functor.map_comp, Category.assoc]
            rfl
    _ = (qL₁.map (p_.map (adj₁'.unit.app X)) ≫ qL₁.map (η.hom.app (q'L₁.obj X)) ≫
          adj₁.counit.app (p'_.obj (q'L₁.obj X))) ≫
          p'_.map ((adj₁'.leftAdjointUniq adj₂').hom.app X) := by
            have hc :
                qL₁.map (q_.map (p'_.map ((adj₁'.leftAdjointUniq adj₂').hom.app X))) ≫
                    adj₁.counit.app (p'_.obj (q'L₂.obj X)) =
                  adj₁.counit.app (p'_.obj (q'L₁.obj X)) ≫
                    p'_.map ((adj₁'.leftAdjointUniq adj₂').hom.app X) := by
              simpa only [Functor.comp_map, Functor.id_map] using
                adj₁.counit.naturality (p'_.map ((adj₁'.leftAdjointUniq adj₂').hom.app X))
            rw [hc, Category.assoc, Category.assoc]

/-- Whether the push-pull transformation is an isomorphism does not depend on the choice of left
adjoints. -/
theorem isIso_pushPullTransformation_iff_of_adjunctions
    {q'L₁ q'L₂ : D' ⥤ C'} {qL₁ qL₂ : D ⥤ C}
    (adj₁' : q'L₁ ⊣ q'_) (adj₂' : q'L₂ ⊣ q'_)
    (adj₁ : qL₁ ⊣ q_) (adj₂ : qL₂ ⊣ q_)
    (η : q'_ ⋙ p_ ≅ p'_ ⋙ q_) :
    IsIso (pushPullTransformation adj₁' adj₁ η) ↔
      IsIso (pushPullTransformation adj₂' adj₂ η) := by
  have h := pushPullTransformation_change_adjunctions adj₁' adj₂' adj₁ adj₂ η
  have h1 : IsIso (whiskerLeft p_ (adj₁.leftAdjointUniq adj₂).hom) :=
    inferInstanceAs (IsIso (isoWhiskerLeft p_ (adj₁.leftAdjointUniq adj₂)).hom)
  have h2 : IsIso (whiskerRight (adj₁'.leftAdjointUniq adj₂').hom p'_) :=
    inferInstanceAs (IsIso (isoWhiskerRight (adj₁'.leftAdjointUniq adj₂') p'_).hom)
  constructor
  · intro hIso
    have hComp : IsIso (whiskerLeft p_ (adj₁.leftAdjointUniq adj₂).hom ≫
        pushPullTransformation adj₂' adj₂ η) := h ▸ inferInstance
    exact IsIso.of_isIso_comp_left (whiskerLeft p_ (adj₁.leftAdjointUniq adj₂).hom) _
  · intro hIso
    have hComp : IsIso (pushPullTransformation adj₁' adj₁ η ≫
        whiskerRight (adj₁'.leftAdjointUniq adj₂').hom p'_) := h.symm ▸ inferInstance
    exact IsIso.of_isIso_comp_right _ (whiskerRight (adj₁'.leftAdjointUniq adj₂').hom p'_)

/-- **HTT Definition 7.3.1.1.** A square of categories commuting via a specified natural
isomorphism `η : q'_* ⋙ p_* ≅ p'_* ⋙ q_*` is left adjointable when `q'_*` and `q_*` admit left
adjoints and the associated push-pull transformation is an isomorphism of functors. -/
@[expose] def IsLeftAdjointable (η : q'_ ⋙ p_ ≅ p'_ ⋙ q_) : Prop :=
  ∃ (q'L : D' ⥤ C') (qL : D ⥤ C) (adj' : q'L ⊣ q'_) (adj : qL ⊣ q_),
    IsIso (pushPullTransformation adj' adj η)

/-- Given explicit left adjoints `adj' : q'L ⊣ q'_*` and `adj : qL ⊣ q_*`, left adjointability
is equivalent to invertibility of their push-pull transformation. -/
theorem isLeftAdjointable_iff_isIso_pushPullTransformation
    {q'L : D' ⥤ C'} {qL : D ⥤ C} (adj' : q'L ⊣ q'_) (adj : qL ⊣ q_)
    (η : q'_ ⋙ p_ ≅ p'_ ⋙ q_) :
    IsLeftAdjointable η ↔ IsIso (pushPullTransformation adj' adj η) := by
  constructor
  · rintro ⟨_, _, adj₁', adj₁, hIso⟩
    exact (isIso_pushPullTransformation_iff_of_adjunctions adj₁' adj' adj₁ adj η).1 hIso
  · intro hIso
    exact ⟨q'L, qL, adj', adj, hIso⟩

/-- A square with identity vertical functors is left adjointable whenever the horizontal functor
has a left adjoint. -/
theorem isLeftAdjointable_refl {qL : D ⥤ C} (adj : qL ⊣ q_) :
    IsLeftAdjointable ((Functor.rightUnitor q_).trans (Functor.leftUnitor q_).symm) := by
  refine ⟨qL, qL, adj, adj, ?_⟩
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  have hApp : (pushPullTransformation adj adj
      ((Functor.rightUnitor q_).trans (Functor.leftUnitor q_).symm)).app X = 𝟙 (qL.obj X) := by
    simp [pushPullTransformation_app, Adjunction.left_triangle_components]
  rw [hApp]
  exact IsIso.id (qL.obj X)

/-- Any commuting square whose horizontal functors are equivalences is left adjointable. -/
theorem isLeftAdjointable_of_isEquivalence [q'_.IsEquivalence] [q_.IsEquivalence]
    (η : q'_ ⋙ p_ ≅ p'_ ⋙ q_) : IsLeftAdjointable η := by
  refine ⟨q'_.inv, q_.inv, q'_.asEquivalence.symm.toAdjunction, q_.asEquivalence.symm.toAdjunction,
    ?_⟩
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  dsimp only [pushPullTransformation_app]
  have : IsIso (q'_.asEquivalence.symm.toAdjunction.unit.app X) := by
    change IsIso (q'_.asEquivalence.counitInv.app X)
    infer_instance
  have : IsIso (q_.asEquivalence.symm.toAdjunction.counit.app (p'_.obj (q'_.inv.obj X))) := by
    change IsIso (q_.asEquivalence.unitInv.app (p'_.obj (q'_.inv.obj X)))
    infer_instance
  infer_instance

/-- Horizontal pasting of two left-adjointable squares is left adjointable. -/
theorem isLeftAdjointable_horizontalComp
    {E' E : Type*} [Category E'] [Category E]
    {r'_ : D' ⥤ E'} {r_ : D ⥤ E} {p''_ : E' ⥤ E}
    {η₁ : q'_ ⋙ p_ ≅ p'_ ⋙ q_} {η₂ : r'_ ⋙ p''_ ≅ p_ ⋙ r_}
    (h₁ : IsLeftAdjointable η₁) (h₂ : IsLeftAdjointable η₂) :
    IsLeftAdjointable
      ((Functor.associator q'_ r'_ p''_).trans
        ((isoWhiskerLeft q'_ η₂).trans
          ((Functor.associator q'_ p_ r_).symm.trans
            ((isoWhiskerRight η₁ r_).trans (Functor.associator p'_ q_ r_))))) := by
  rcases h₁ with ⟨q'L, qL, adj'₁, adj₁, hIso₁⟩
  rcases h₂ with ⟨r'L, rL, adj'₂, adj₂, hIso₂⟩
  refine ⟨r'L ⋙ q'L, rL ⋙ qL, adj'₂.comp adj'₁, adj₂.comp adj₁, ?_⟩
  let ηComp :=
    (Functor.associator q'_ r'_ p''_).trans
      ((isoWhiskerLeft q'_ η₂).trans
        ((Functor.associator q'_ p_ r_).symm.trans
          ((isoWhiskerRight η₁ r_).trans (Functor.associator p'_ q_ r_))))
  have hFactor :
      pushPullTransformation (adj'₂.comp adj'₁) (adj₂.comp adj₁) ηComp =
        (Functor.associator p''_ rL qL).inv ≫
          whiskerRight (pushPullTransformation adj'₂ adj₂ η₂) qL ≫
          (Functor.associator r'L p_ qL).hom ≫
          whiskerLeft r'L (pushPullTransformation adj'₁ adj₁ η₁) ≫
          (Functor.associator r'L q'L p'_).inv := by
    ext X
    dsimp only [NatTrans.comp_app, Functor.associator, Iso.inv_hom_id, Iso.symm_hom,
      whiskerLeft_app, whiskerRight_app, pushPullTransformation_app, ηComp, Iso.trans_hom,
      isoWhiskerLeft_hom, isoWhiskerRight_hom, Functor.comp_obj, Functor.comp_map]
    rw [Adjunction.comp_unit_app, Adjunction.comp_counit_app]
    simp only [Category.id_comp, Category.comp_id, Functor.map_comp, Category.assoc]
    have hNat1 :
        qL.map (rL.map (p''_.map (r'_.map (adj'₁.unit.app (r'L.obj X))))) ≫
            qL.map (rL.map (η₂.hom.app (q'_.obj (q'L.obj (r'L.obj X))))) =
          qL.map (rL.map (η₂.hom.app (r'L.obj X))) ≫
            qL.map (rL.map (r_.map (p_.map (adj'₁.unit.app (r'L.obj X))))) := by
      rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
      congr 2
      exact η₂.hom.naturality (adj'₁.unit.app (r'L.obj X))
    have hNat2 :
        qL.map (rL.map (r_.map (p_.map (adj'₁.unit.app (r'L.obj X))))) ≫
            qL.map (rL.map (r_.map (η₁.hom.app (q'L.obj (r'L.obj X))))) ≫
            qL.map (adj₂.counit.app (q_.obj (p'_.obj (q'L.obj (r'L.obj X))))) =
          qL.map (adj₂.counit.app (p_.obj (r'L.obj X))) ≫
            qL.map (p_.map (adj'₁.unit.app (r'L.obj X))) ≫
            qL.map (η₁.hom.app (q'L.obj (r'L.obj X))) := by
      rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
      congr 1
      rw [← Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
      have hc := adj₂.counit.naturality
        (p_.map (adj'₁.unit.app (r'L.obj X)) ≫ η₁.hom.app (q'L.obj (r'L.obj X)))
      simpa only [Functor.comp_obj, Functor.id_obj, Functor.comp_map, Functor.id_map,
        Category.assoc] using hc
    calc
      qL.map (rL.map (p''_.map (adj'₂.unit.app X))) ≫
          qL.map (rL.map (p''_.map (r'_.map (adj'₁.unit.app (r'L.obj X))))) ≫
          qL.map (rL.map (η₂.hom.app (q'_.obj (q'L.obj (r'L.obj X))))) ≫
          qL.map (rL.map (r_.map (η₁.hom.app (q'L.obj (r'L.obj X))))) ≫
          qL.map (adj₂.counit.app (q_.obj (p'_.obj (q'L.obj (r'L.obj X))))) ≫
          adj₁.counit.app (p'_.obj (q'L.obj (r'L.obj X)))
        = qL.map (rL.map (p''_.map (adj'₂.unit.app X))) ≫
          (qL.map (rL.map (p''_.map (r'_.map (adj'₁.unit.app (r'L.obj X))))) ≫
            qL.map (rL.map (η₂.hom.app (q'_.obj (q'L.obj (r'L.obj X)))))) ≫
          qL.map (rL.map (r_.map (η₁.hom.app (q'L.obj (r'L.obj X))))) ≫
          qL.map (adj₂.counit.app (q_.obj (p'_.obj (q'L.obj (r'L.obj X))))) ≫
          adj₁.counit.app (p'_.obj (q'L.obj (r'L.obj X))) := by simp only [Category.assoc]
      _ = qL.map (rL.map (p''_.map (adj'₂.unit.app X))) ≫
          qL.map (rL.map (η₂.hom.app (r'L.obj X))) ≫
          (qL.map (rL.map (r_.map (p_.map (adj'₁.unit.app (r'L.obj X))))) ≫
            qL.map (rL.map (r_.map (η₁.hom.app (q'L.obj (r'L.obj X))))) ≫
            qL.map (adj₂.counit.app (q_.obj (p'_.obj (q'L.obj (r'L.obj X)))))) ≫
          adj₁.counit.app (p'_.obj (q'L.obj (r'L.obj X))) := by
            rw [hNat1]; simp only [Category.assoc]
      _ = qL.map (rL.map (p''_.map (adj'₂.unit.app X))) ≫
          qL.map (rL.map (η₂.hom.app (r'L.obj X))) ≫
          qL.map (adj₂.counit.app (p_.obj (r'L.obj X))) ≫
          qL.map (p_.map (adj'₁.unit.app (r'L.obj X))) ≫
          qL.map (η₁.hom.app (q'L.obj (r'L.obj X))) ≫
          adj₁.counit.app (p'_.obj (q'L.obj (r'L.obj X))) := by
            rw [hNat2]; simp only [Category.assoc]
  rw [hFactor]
  have : IsIso (whiskerRight (pushPullTransformation adj'₂ adj₂ η₂) qL) :=
    inferInstanceAs (IsIso (isoWhiskerRight (asIso (pushPullTransformation adj'₂ adj₂ η₂)) qL).hom)
  have : IsIso (whiskerLeft r'L (pushPullTransformation adj'₁ adj₁ η₁)) :=
    inferInstanceAs (IsIso (isoWhiskerLeft r'L (asIso (pushPullTransformation adj'₁ adj₁ η₁))).hom)
  infer_instance

/-- Vertical pasting of two left-adjointable squares is left adjointable. -/
theorem isLeftAdjointable_verticalComp
    {C'' D'' : Type*} [Category C''] [Category D'']
    {q''_ : C'' ⥤ D''} {r'_ : C'' ⥤ C'} {r_ : D'' ⥤ D'}
    {η₁ : q''_ ⋙ r_ ≅ r'_ ⋙ q'_} {η₂ : q'_ ⋙ p_ ≅ p'_ ⋙ q_}
    (h₁ : IsLeftAdjointable η₁) (h₂ : IsLeftAdjointable η₂) :
    IsLeftAdjointable
      ((Functor.associator q''_ r_ p_).symm.trans
        ((isoWhiskerRight η₁ p_).trans
          ((Functor.associator r'_ q'_ p_).trans
            ((isoWhiskerLeft r'_ η₂).trans (Functor.associator r'_ p'_ q_).symm)))) := by
  rcases h₁ with ⟨q''L, q'L₁, adj'', adj'₁, hIso₁⟩
  rcases h₂ with ⟨q'L₂, qL, adj'₂, adj, hIso₂⟩
  have hIso₁' : IsIso (pushPullTransformation adj'' adj'₂ η₁) :=
    (isIso_pushPullTransformation_iff_of_adjunctions adj'' adj'' adj'₁ adj'₂ η₁).1 hIso₁
  refine ⟨q''L, qL, adj'', adj, ?_⟩
  let ηComp :=
    (Functor.associator q''_ r_ p_).symm.trans
      ((isoWhiskerRight η₁ p_).trans
        ((Functor.associator r'_ q'_ p_).trans
          ((isoWhiskerLeft r'_ η₂).trans (Functor.associator r'_ p'_ q_).symm)))
  have hFactor :
      pushPullTransformation adj'' adj ηComp =
        (Functor.associator r_ p_ qL).hom ≫
          whiskerLeft r_ (pushPullTransformation adj'₂ adj η₂) ≫
          (Functor.associator r_ q'L₂ p'_).symm.hom ≫
          whiskerRight (pushPullTransformation adj'' adj'₂ η₁) p'_ ≫
          (Functor.associator q''L r'_ p'_).hom := by
    ext X
    dsimp only [NatTrans.comp_app, Functor.associator, Iso.symm_hom, whiskerLeft_app,
      whiskerRight_app, pushPullTransformation_app, ηComp, Iso.trans_hom, isoWhiskerLeft_hom,
      isoWhiskerRight_hom, Functor.comp_obj, Functor.comp_map]
    simp only [Category.id_comp, Category.comp_id, Functor.map_comp, Category.assoc]
    have hNat :
        qL.map (p_.map (adj'₂.unit.app (r_.obj X))) ≫
            qL.map (p_.map (q'_.map (q'L₂.map (r_.map (adj''.unit.app X))))) ≫
            qL.map (p_.map (q'_.map (q'L₂.map (η₁.hom.app (q''L.obj X))))) ≫
            qL.map (p_.map (q'_.map (adj'₂.counit.app (r'_.obj (q''L.obj X))))) =
          qL.map (p_.map (r_.map (adj''.unit.app X))) ≫
            qL.map (p_.map (η₁.hom.app (q''L.obj X))) := by
      have hu1 : r_.map (adj''.unit.app X) ≫ adj'₂.unit.app (r_.obj (q''_.obj (q''L.obj X))) =
          adj'₂.unit.app (r_.obj X) ≫ q'_.map (q'L₂.map (r_.map (adj''.unit.app X))) := by
        simpa only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map] using
          adj'₂.unit.naturality (r_.map (adj''.unit.app X))
      have hu2 : η₁.hom.app (q''L.obj X) ≫ adj'₂.unit.app (q'_.obj (r'_.obj (q''L.obj X))) =
          adj'₂.unit.app (r_.obj (q''_.obj (q''L.obj X))) ≫
            q'_.map (q'L₂.map (η₁.hom.app (q''L.obj X))) := by
        simpa only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map] using
          adj'₂.unit.naturality (η₁.hom.app (q''L.obj X))
      have hTri := adj'₂.right_triangle_components (r'_.obj (q''L.obj X))
      have hInner :
          adj'₂.unit.app (r_.obj X) ≫
              q'_.map (q'L₂.map (r_.map (adj''.unit.app X))) ≫
              q'_.map (q'L₂.map (η₁.hom.app (q''L.obj X))) ≫
              q'_.map (adj'₂.counit.app (r'_.obj (q''L.obj X))) =
            r_.map (adj''.unit.app X) ≫ η₁.hom.app (q''L.obj X) :=
        calc
          adj'₂.unit.app (r_.obj X) ≫
              q'_.map (q'L₂.map (r_.map (adj''.unit.app X))) ≫
              q'_.map (q'L₂.map (η₁.hom.app (q''L.obj X))) ≫
              q'_.map (adj'₂.counit.app (r'_.obj (q''L.obj X)))
            = (adj'₂.unit.app (r_.obj X) ≫ q'_.map (q'L₂.map (r_.map (adj''.unit.app X)))) ≫
              q'_.map (q'L₂.map (η₁.hom.app (q''L.obj X))) ≫
              q'_.map (adj'₂.counit.app (r'_.obj (q''L.obj X))) := by simp only [Category.assoc]
          _ = r_.map (adj''.unit.app X) ≫
              (adj'₂.unit.app (r_.obj (q''_.obj (q''L.obj X))) ≫
                q'_.map (q'L₂.map (η₁.hom.app (q''L.obj X)))) ≫
              q'_.map (adj'₂.counit.app (r'_.obj (q''L.obj X))) := by
                rw [← hu1]; simp only [Category.assoc]
          _ = r_.map (adj''.unit.app X) ≫ η₁.hom.app (q''L.obj X) ≫
              (adj'₂.unit.app (q'_.obj (r'_.obj (q''L.obj X))) ≫
                q'_.map (adj'₂.counit.app (r'_.obj (q''L.obj X)))) := by
                rw [← hu2]; simp only [Category.assoc]
          _ = r_.map (adj''.unit.app X) ≫ η₁.hom.app (q''L.obj X) := by
                rw [hTri]
                exact congrArg (_ ≫ ·) (Category.comp_id (η₁.hom.app (q''L.obj X)))
      have hOuter := congrArg (fun k ↦ qL.map (p_.map k)) hInner
      simpa only [Functor.map_comp, Category.assoc] using hOuter
    have hNatEta :
        qL.map (η₂.hom.app (q'L₂.obj (r_.obj X))) ≫
            adj.counit.app (p'_.obj (q'L₂.obj (r_.obj X))) ≫
            p'_.map (q'L₂.map (r_.map (adj''.unit.app X))) ≫
            p'_.map (q'L₂.map (η₁.hom.app (q''L.obj X))) ≫
            p'_.map (adj'₂.counit.app (r'_.obj (q''L.obj X))) =
          qL.map (p_.map (q'_.map (q'L₂.map (r_.map (adj''.unit.app X))))) ≫
            qL.map (p_.map (q'_.map (q'L₂.map (η₁.hom.app (q''L.obj X))))) ≫
            qL.map (p_.map (q'_.map (adj'₂.counit.app (r'_.obj (q''L.obj X))))) ≫
            qL.map (η₂.hom.app (r'_.obj (q''L.obj X))) ≫
            adj.counit.app (p'_.obj (r'_.obj (q''L.obj X))) := by
      let m : q'L₂.obj (r_.obj X) ⟶ r'_.obj (q''L.obj X) :=
        q'L₂.map (r_.map (adj''.unit.app X)) ≫ q'L₂.map (η₁.hom.app (q''L.obj X)) ≫
          adj'₂.counit.app (r'_.obj (q''L.obj X))
      have hm1 : p'_.map m =
          p'_.map (q'L₂.map (r_.map (adj''.unit.app X))) ≫
            p'_.map (q'L₂.map (η₁.hom.app (q''L.obj X))) ≫
            p'_.map (adj'₂.counit.app (r'_.obj (q''L.obj X))) := by
        simp [m]
      have hm2 : qL.map (p_.map (q'_.map m)) =
          qL.map (p_.map (q'_.map (q'L₂.map (r_.map (adj''.unit.app X))))) ≫
            qL.map (p_.map (q'_.map (q'L₂.map (η₁.hom.app (q''L.obj X))))) ≫
            qL.map (p_.map (q'_.map (adj'₂.counit.app (r'_.obj (q''L.obj X))))) := by
        simp [m]
      have hc : qL.map (q_.map (p'_.map m)) ≫ adj.counit.app (p'_.obj (r'_.obj (q''L.obj X))) =
          adj.counit.app (p'_.obj (q'L₂.obj (r_.obj X))) ≫ p'_.map m := by
        simpa only [Functor.comp_map, Functor.id_map] using adj.counit.naturality (p'_.map m)
      calc
        qL.map (η₂.hom.app (q'L₂.obj (r_.obj X))) ≫
            adj.counit.app (p'_.obj (q'L₂.obj (r_.obj X))) ≫
            p'_.map (q'L₂.map (r_.map (adj''.unit.app X))) ≫
            p'_.map (q'L₂.map (η₁.hom.app (q''L.obj X))) ≫
            p'_.map (adj'₂.counit.app (r'_.obj (q''L.obj X)))
          = qL.map (η₂.hom.app (q'L₂.obj (r_.obj X))) ≫
            (adj.counit.app (p'_.obj (q'L₂.obj (r_.obj X))) ≫ p'_.map m) := by
              rw [← hm1]
        _ = qL.map (η₂.hom.app (q'L₂.obj (r_.obj X)) ≫ (p'_ ⋙ q_).map m) ≫
            adj.counit.app (p'_.obj (r'_.obj (q''L.obj X))) := by
              rw [← hc, ← Category.assoc, ← Functor.map_comp]; rfl
        _ = qL.map ((q'_ ⋙ p_).map m ≫ η₂.hom.app (r'_.obj (q''L.obj X))) ≫
            adj.counit.app (p'_.obj (r'_.obj (q''L.obj X))) := by
              rw [η₂.hom.naturality m]
        _ = qL.map (p_.map (q'_.map m)) ≫
            qL.map (η₂.hom.app (r'_.obj (q''L.obj X))) ≫
            adj.counit.app (p'_.obj (r'_.obj (q''L.obj X))) := by
              rw [Functor.map_comp, Category.assoc]; rfl
        _ = qL.map (p_.map (q'_.map (q'L₂.map (r_.map (adj''.unit.app X))))) ≫
            qL.map (p_.map (q'_.map (q'L₂.map (η₁.hom.app (q''L.obj X))))) ≫
            qL.map (p_.map (q'_.map (adj'₂.counit.app (r'_.obj (q''L.obj X))))) ≫
            qL.map (η₂.hom.app (r'_.obj (q''L.obj X))) ≫
            adj.counit.app (p'_.obj (r'_.obj (q''L.obj X))) := by
              rw [hm2]; simp only [Category.assoc]
    calc
      qL.map (p_.map (r_.map (adj''.unit.app X))) ≫
          qL.map (p_.map (η₁.hom.app (q''L.obj X))) ≫
          qL.map (η₂.hom.app (r'_.obj (q''L.obj X))) ≫
          adj.counit.app (p'_.obj (r'_.obj (q''L.obj X)))
        = (qL.map (p_.map (r_.map (adj''.unit.app X))) ≫
            qL.map (p_.map (η₁.hom.app (q''L.obj X)))) ≫
          qL.map (η₂.hom.app (r'_.obj (q''L.obj X))) ≫
          adj.counit.app (p'_.obj (r'_.obj (q''L.obj X))) := by simp only [Category.assoc]
      _ = qL.map (p_.map (adj'₂.unit.app (r_.obj X))) ≫
          (qL.map (p_.map (q'_.map (q'L₂.map (r_.map (adj''.unit.app X))))) ≫
            qL.map (p_.map (q'_.map (q'L₂.map (η₁.hom.app (q''L.obj X))))) ≫
            qL.map (p_.map (q'_.map (adj'₂.counit.app (r'_.obj (q''L.obj X))))) ≫
            qL.map (η₂.hom.app (r'_.obj (q''L.obj X))) ≫
            adj.counit.app (p'_.obj (r'_.obj (q''L.obj X)))) := by
            rw [← hNat]; simp only [Category.assoc]
      _ = qL.map (p_.map (adj'₂.unit.app (r_.obj X))) ≫
          qL.map (η₂.hom.app (q'L₂.obj (r_.obj X))) ≫
          adj.counit.app (p'_.obj (q'L₂.obj (r_.obj X))) ≫
          p'_.map (q'L₂.map (r_.map (adj''.unit.app X))) ≫
          p'_.map (q'L₂.map (η₁.hom.app (q''L.obj X))) ≫
          p'_.map (adj'₂.counit.app (r'_.obj (q''L.obj X))) := by
            rw [← hNatEta]
  rw [hFactor]
  have : IsIso (whiskerLeft r_ (pushPullTransformation adj'₂ adj η₂)) :=
    inferInstanceAs (IsIso (isoWhiskerLeft r_ (asIso (pushPullTransformation adj'₂ adj η₂))).hom)
  have : IsIso (whiskerRight (pushPullTransformation adj'' adj'₂ η₁) p'_) :=
    inferInstanceAs (IsIso (isoWhiskerRight (asIso (pushPullTransformation adj'' adj'₂ η₁)) p'_).hom)
  infer_instance

end Ordinary

/-! ### Section 2: Left adjointable squares of ∞-categories (HTT Definition 7.3.1.2) -/

section InfinityCategories

open MonoidalCategory CartesianMonoidalCategory

theorem mapHomotopyCategory_comp_eq {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    SSet.mapHomotopyCategory (f ≫ g) =
      SSet.mapHomotopyCategory f ⋙ SSet.mapHomotopyCategory g :=
  congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp f g)

private theorem yonedaEquiv_symm_app_zero {X : SSet.{u}} (v : X _⦋0⦌) :
    (SSet.yonedaEquiv.symm v).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = v := by
  have h0 : stdSimplex.obj₀Equiv.symm (0 : Fin 1) =
      stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := by
    ext i; fin_cases i; rfl
  rw [h0]
  exact SSet.yonedaEquiv.apply_symm_apply v

private theorem isIso_homMk_iff_of_edge_eq {Z : SSet.{u}} {x y x' y' : Z _⦋0⦌}
    (e : Z.Edge x y) (e' : Z.Edge x' y') (h : e.edge = e'.edge) :
    IsIso (SSet.HomotopyCategory.homMk e) ↔ IsIso (SSet.HomotopyCategory.homMk e') := by
  have hx : x = x' := by rw [← e.src_eq, h, e'.src_eq]
  have hy : y = y' := by rw [← e.tgt_eq, h, e'.tgt_eq]
  subst hx; subst hy
  cases SSet.Edge.ext h
  rfl

private theorem yonedaEquiv_stdSimplex_δ_zero :
    SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      stdSimplex.obj₀Equiv.symm 1 := by
  ext i
  fin_cases i
  rfl

private theorem yonedaEquiv_stdSimplex_δ_one :
    SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      stdSimplex.obj₀Equiv.symm 0 := by
  ext i
  fin_cases i
  rfl

private theorem stdSimplex_δ_comp_δ_01 :
    (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  congr 1; ext i : 3; fin_cases i; decide

private theorem stdSimplex_δ_comp_δ_02 :
    (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  congr 1

private theorem stdSimplex_δ_comp_δ_03 :
    (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  congr 1; ext i : 3; fin_cases i; rfl

private theorem yonedaEquiv_stdSimplex_const {n : ℕ} (i : Fin 2) :
    stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋1⦌ i) =
      (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[n] : SSet.{u}) ⟶ Δ[1]) := by
  apply SSet.yonedaEquiv.injective
  ext j
  rfl

/-- **HTT Definition 7.3.1.2.** A square of ∞-categories commuting up to a specified natural
isomorphism on homotopy categories is left adjointable if the homotopy-category square is left
adjointable in the sense of Definition 7.3.1.1. -/
@[expose] def IsLeftAdjointableSquare {C' C D' D : SSet.{u}}
    {q'_ : C' ⟶ D'} {q_ : C ⟶ D} {p'_ : C' ⟶ C} {p_ : D' ⟶ D}
    (η : SSet.mapHomotopyCategory q'_ ⋙ SSet.mapHomotopyCategory p_ ≅
      SSet.mapHomotopyCategory p'_ ⋙ SSet.mapHomotopyCategory q_) : Prop :=
  IsLeftAdjointable η

private abbrev intervalEdge {K : SSet.{u}} (x : K _⦋0⦌) : (Δ[1] : SSet.{u}) ⟶ K ⊗ Δ[1] :=
  lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u}))

/-- The edge `f(x) ⟶ g(x)` in `B` obtained by restricting a simplicial homotopy `H : SSet.Homotopy f g`
to `{x} × Δ¹`. -/
def homotopyVertexEdge {A B : SSet.{u}} {f g : A ⟶ B}
    (H : SSet.Homotopy f g) (x : A _⦋0⦌) :
    B.Edge (f.app (op ⦋0⦌) x) (g.app (op ⦋0⦌) x) :=
  SSet.Edge.mk (SSet.yonedaEquiv (intervalEdge x ≫ H.h))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have hLift : stdSimplex.δ (1 : Fin 2) ≫ intervalEdge x = SSet.yonedaEquiv.symm x ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [intervalEdge, Category.assoc, lift_fst, SSet.ι₀_fst, Category.comp_id]
          rw [SSet.comp_const, SSet.yonedaEquiv_symm_zero]
        · simp only [intervalEdge, Category.assoc, lift_snd, Category.comp_id, SSet.ι₀_snd,
            SSet.comp_const]
          apply SSet.yonedaEquiv.injective
          exact yonedaEquiv_stdSimplex_δ_one
      rw [hLift, Category.assoc, H.h₀, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
      have hLift : stdSimplex.δ (0 : Fin 2) ≫ intervalEdge x = SSet.yonedaEquiv.symm x ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [intervalEdge, Category.assoc, lift_fst, SSet.ι₁_fst, Category.comp_id]
          rw [SSet.comp_const, SSet.yonedaEquiv_symm_zero]
        · simp only [intervalEdge, Category.assoc, lift_snd, Category.comp_id, SSet.ι₁_snd,
            SSet.comp_const]
          apply SSet.yonedaEquiv.injective
          exact yonedaEquiv_stdSimplex_δ_zero
      rw [hLift, Category.assoc, H.h₁, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])

/-- The underlying `1`-simplex of `homotopyVertexEdge H x`. -/
theorem homotopyVertexEdge_edge {A B : SSet.{u}} {f g : A ⟶ B}
    (H : SSet.Homotopy f g) (x : A _⦋0⦌) :
    (homotopyVertexEdge H x).edge =
      SSet.yonedaEquiv
        (CartesianMonoidalCategory.lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ H.h) := by
  rfl

private theorem homotopy_nat_square {A B : SSet.{u}} [B.Quasicategory] {f g : A ⟶ B}
    (H : SSet.Homotopy f g) {x y : A _⦋0⦌} (e : A.Edge x y) :
    SSet.HomotopyCategory.homMk (e.map f) ≫
        SSet.HomotopyCategory.homMk (homotopyVertexEdge H y) =
      SSet.HomotopyCategory.homMk (homotopyVertexEdge H x) ≫
        SSet.HomotopyCategory.homMk (e.map g) := by
  let m01 : (⦋2⦌ : SimplexCategory) ⟶ ⦋1⦌ :=
    SimplexCategory.Hom.mk ⟨fun i ↦ if i = 0 then 0 else 1, by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all⟩
  let m12 : (⦋2⦌ : SimplexCategory) ⟶ ⦋1⦌ :=
    SimplexCategory.Hom.mk ⟨fun i ↦ if i = 2 then 1 else 0, by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all⟩
  let s₁ : (Δ[2] : SSet.{u}) ⟶ A ⊗ Δ[1] :=
    lift (stdSimplex.map m01 ≫ SSet.yonedaEquiv.symm e.edge) (stdSimplex.map m12)
  let s₂ : (Δ[2] : SSet.{u}) ⟶ A ⊗ Δ[1] :=
    lift (stdSimplex.map m12 ≫ SSet.yonedaEquiv.symm e.edge) (stdSimplex.map m01)
  let diag : (Δ[1] : SSet.{u}) ⟶ A ⊗ Δ[1] := lift (SSet.yonedaEquiv.symm e.edge) (𝟙 _)
  have h1_d2 : stdSimplex.δ (2 : Fin 3) ≫ s₁ ≫ H.h = SSet.yonedaEquiv.symm (e.map f).edge := by
    rw [← Category.assoc]
    have hLift : stdSimplex.δ (2 : Fin 3) ≫ s₁ = SSet.yonedaEquiv.symm e.edge ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [s₁, Category.assoc, lift_fst, SSet.ι₀_fst, Category.comp_id]
        rw [← Category.assoc]
        change (stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ stdSimplex.map m01) ≫ _ = _
        rw [← CategoryTheory.Functor.map_comp]
        have hId : SimplexCategory.δ (2 : Fin 3) ≫ m01 = 𝟙 ⦋1⦌ := by
          ext i : 3; fin_cases i <;> decide
        rw [hId, CategoryTheory.Functor.map_id, Category.id_comp]
      · simp only [s₁, Category.assoc, lift_snd, SSet.ι₀_snd, SSet.comp_const]
        change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ stdSimplex.map m12 = _
        rw [← CategoryTheory.Functor.map_comp]
        have hC : SimplexCategory.δ (2 : Fin 3) ≫ m12 = SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 := by
          ext i : 3; fin_cases i <;> decide
        rw [hC]
        exact yonedaEquiv_stdSimplex_const 0
    rw [hLift, Category.assoc, H.h₀]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have h1_d0 : stdSimplex.δ (0 : Fin 3) ≫ s₁ ≫ H.h =
      SSet.yonedaEquiv.symm (homotopyVertexEdge H y).edge := by
    rw [← Category.assoc]
    have hLift : stdSimplex.δ (0 : Fin 3) ≫ s₁ = intervalEdge y := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [s₁, intervalEdge, Category.assoc, lift_fst]
        rw [← Category.assoc]
        change (stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ stdSimplex.map m01) ≫ _ = _
        rw [← CategoryTheory.Functor.map_comp]
        have hC : SimplexCategory.δ (0 : Fin 3) ≫ m01 =
            SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2) := by
          ext i : 3; fin_cases i <;> decide
        rw [hC, CategoryTheory.Functor.map_comp, Category.assoc]
        change stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge = _
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
      · simp only [s₁, intervalEdge, Category.assoc, lift_snd]
        change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ stdSimplex.map m12 = _
        rw [← CategoryTheory.Functor.map_comp]
        have hId : SimplexCategory.δ (0 : Fin 3) ≫ m12 = 𝟙 ⦋1⦌ := by
          ext i : 3; fin_cases i <;> decide
        rw [hId, CategoryTheory.Functor.map_id]
    rw [hLift]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  have h1_d1 : stdSimplex.δ (1 : Fin 3) ≫ s₁ ≫ H.h = diag ≫ H.h := by
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [s₁, diag, Category.assoc, lift_fst]
      rw [← Category.assoc]
      change (stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ stdSimplex.map m01) ≫ _ = _
      rw [← CategoryTheory.Functor.map_comp]
      have hId : SimplexCategory.δ (1 : Fin 3) ≫ m01 = 𝟙 ⦋1⦌ := by
        ext i : 3; fin_cases i <;> decide
      rw [hId, CategoryTheory.Functor.map_id, Category.id_comp]
    · simp only [s₁, diag, Category.assoc, lift_snd]
      change stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ stdSimplex.map m12 = _
      rw [← CategoryTheory.Functor.map_comp]
      have hId : SimplexCategory.δ (1 : Fin 3) ≫ m12 = 𝟙 ⦋1⦌ := by
        ext i : 3; fin_cases i <;> decide
      rw [hId, CategoryTheory.Functor.map_id]
  have h2_d2 : stdSimplex.δ (2 : Fin 3) ≫ s₂ ≫ H.h =
      SSet.yonedaEquiv.symm (homotopyVertexEdge H x).edge := by
    rw [← Category.assoc]
    have hLift : stdSimplex.δ (2 : Fin 3) ≫ s₂ = intervalEdge x := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [s₂, intervalEdge, Category.assoc, lift_fst]
        rw [← Category.assoc]
        change (stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ stdSimplex.map m12) ≫ _ = _
        rw [← CategoryTheory.Functor.map_comp]
        have hC : SimplexCategory.δ (2 : Fin 3) ≫ m12 =
            SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2) := by
          ext i : 3; fin_cases i <;> decide
        rw [hC, CategoryTheory.Functor.map_comp, Category.assoc]
        change stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge = _
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
      · simp only [s₂, intervalEdge, Category.assoc, lift_snd]
        change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ stdSimplex.map m01 = _
        rw [← CategoryTheory.Functor.map_comp]
        have hId : SimplexCategory.δ (2 : Fin 3) ≫ m01 = 𝟙 ⦋1⦌ := by
          ext i : 3; fin_cases i <;> decide
        rw [hId, CategoryTheory.Functor.map_id]
    rw [hLift]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  have h2_d0 : stdSimplex.δ (0 : Fin 3) ≫ s₂ ≫ H.h = SSet.yonedaEquiv.symm (e.map g).edge := by
    rw [← Category.assoc]
    have hLift : stdSimplex.δ (0 : Fin 3) ≫ s₂ = SSet.yonedaEquiv.symm e.edge ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [s₂, Category.assoc, lift_fst, SSet.ι₁_fst, Category.comp_id]
        rw [← Category.assoc]
        change (stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ stdSimplex.map m12) ≫ _ = _
        rw [← CategoryTheory.Functor.map_comp]
        have hId : SimplexCategory.δ (0 : Fin 3) ≫ m12 = 𝟙 ⦋1⦌ := by
          ext i : 3; fin_cases i <;> decide
        rw [hId, CategoryTheory.Functor.map_id, Category.id_comp]
      · simp only [s₂, Category.assoc, lift_snd, SSet.ι₁_snd, SSet.comp_const]
        change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫ stdSimplex.map m01 = _
        rw [← CategoryTheory.Functor.map_comp]
        have hC : SimplexCategory.δ (0 : Fin 3) ≫ m01 = SimplexCategory.const ⦋1⦌ ⦋1⦌ 1 := by
          ext i : 3; fin_cases i <;> decide
        rw [hC]
        exact yonedaEquiv_stdSimplex_const 1
    rw [hLift, Category.assoc, H.h₁]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have h2_d1 : stdSimplex.δ (1 : Fin 3) ≫ s₂ ≫ H.h = diag ≫ H.h := by
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [s₂, diag, Category.assoc, lift_fst]
      rw [← Category.assoc]
      change (stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ stdSimplex.map m12) ≫ _ = _
      rw [← CategoryTheory.Functor.map_comp]
      have hId : SimplexCategory.δ (1 : Fin 3) ≫ m12 = 𝟙 ⦋1⦌ := by
        ext i : 3; fin_cases i <;> decide
      rw [hId, CategoryTheory.Functor.map_id, Category.id_comp]
    · simp only [s₂, diag, Category.assoc, lift_snd]
      change stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ stdSimplex.map m01 = _
      rw [← CategoryTheory.Functor.map_comp]
      have hId : SimplexCategory.δ (1 : Fin 3) ≫ m01 = 𝟙 ⦋1⦌ := by
        ext i : 3; fin_cases i <;> decide
      rw [hId, CategoryTheory.Functor.map_id]
  let dEdge : B.Edge (f.app (op ⦋0⦌) x) (g.app (op ⦋0⦌) y) :=
    SSet.Edge.mk (SSet.yonedaEquiv (diag ≫ H.h))
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← h1_d1, ← Category.assoc, stdSimplex_δ_comp_δ_01,
          Category.assoc, h1_d2, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
        exact (e.map f).src_eq)
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← h1_d1, ← Category.assoc, stdSimplex_δ_comp_δ_02,
          Category.assoc, h1_d0, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
        exact (homotopyVertexEdge H y).tgt_eq)
  have c₁ : SSet.Edge.CompStruct (e.map f) (homotopyVertexEdge H y) dEdge :=
    { simplex := SSet.yonedaEquiv (s₁ ≫ H.h)
      d₂ := by change B.δ 2 _ = _; rw [← stdSimplex.yonedaEquiv_δ_comp, h1_d2, Equiv.apply_symm_apply]; rfl
      d₀ := by change B.δ 0 _ = _; rw [← stdSimplex.yonedaEquiv_δ_comp, h1_d0, Equiv.apply_symm_apply]; rfl
      d₁ := by change B.δ 1 _ = _; rw [← stdSimplex.yonedaEquiv_δ_comp, h1_d1]; rfl }
  have c₂ : SSet.Edge.CompStruct (homotopyVertexEdge H x) (e.map g) dEdge :=
    { simplex := SSet.yonedaEquiv (s₂ ≫ H.h)
      d₂ := by change B.δ 2 _ = _; rw [← stdSimplex.yonedaEquiv_δ_comp, h2_d2, Equiv.apply_symm_apply]; rfl
      d₀ := by change B.δ 0 _ = _; rw [← stdSimplex.yonedaEquiv_δ_comp, h2_d0, Equiv.apply_symm_apply]; rfl
      d₁ := by change B.δ 1 _ = _; rw [← stdSimplex.yonedaEquiv_δ_comp, h2_d1]; rfl }
  rw [SSet.HomotopyCategory.homMk_comp_homMk c₁, SSet.HomotopyCategory.homMk_comp_homMk c₂]

private theorem exists_homMk {X : SSet.{u}} [X.Quasicategory]
    {x y : X _⦋0⦌} (u : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y) :
    ∃ e : X.Edge x y, SSet.HomotopyCategory.homMk e = u := by
  let E := (homotopyCategoryIsoEdgeHomotopyCategory X).hom.toFunctor
  obtain ⟨g₀, hg₀⟩ := SSet.Truncated.HomotopyCategory₂.homMk_surjective (E.map u)
  let g : X.Edge x y := SSet.Edge.ofTruncated g₀
  refine ⟨g, ?_⟩
  apply (Cat.equivOfIso (homotopyCategoryIsoEdgeHomotopyCategory X)).functor.map_injective
  change E.map (SSet.HomotopyCategory.homMk g) = E.map u
  rw [homotopyCategoryIsoEdgeHomotopyCategory_hom_map]
  exact hg₀

private theorem exists_compStruct_of_homMk_comp {X : SSet.{u}} [X.Quasicategory]
    {x y z : X _⦋0⦌} (a : X.Edge x y) (b : X.Edge y z) (c : X.Edge x z)
    (h : SSet.HomotopyCategory.homMk a ≫ SSet.HomotopyCategory.homMk b =
      SSet.HomotopyCategory.homMk c) :
    Nonempty (SSet.Edge.CompStruct a b c) := by
  have eq := congrArg (homotopyCategoryIsoEdgeHomotopyCategory X).hom.toFunctor.map h
  rw [CategoryTheory.Functor.map_comp, homotopyCategoryIsoEdgeHomotopyCategory_hom_map,
    homotopyCategoryIsoEdgeHomotopyCategory_hom_map,
    homotopyCategoryIsoEdgeHomotopyCategory_hom_map] at eq
  exact ⟨SSet.Edge.CompStruct.ofTruncated
    (SSet.Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac eq)⟩

/-- A simplicial homotopy `H : SSet.Homotopy f g` into a quasicategory induces a natural
transformation `mapHomotopyCategory f ⟶ mapHomotopyCategory g`. -/
def homotopyCategoryNatTransOfHomotopy {A B : SSet.{u}} [B.Quasicategory]
    {f g : A ⟶ B} (H : SSet.Homotopy f g) :
    SSet.mapHomotopyCategory f ⟶ SSet.mapHomotopyCategory g where
  app x := SSet.HomotopyCategory.homMk (homotopyVertexEdge H (SSet.HomotopyCategory.objEquiv x))
  naturality x y u := by
    induction u using SSet.HomotopyCategory.hom_rec with
    | homMk e => exact homotopy_nat_square H e
    | comp u₁ u₂ hu₁ hu₂ =>
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
        exact (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) hu₂).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ _) hu₁).trans (Category.assoc _ _ _))))

/-- When every vertex component of `H : SSet.Homotopy f g` is an equivalence in `B`, the induced
natural transformation on homotopy categories is a natural isomorphism. -/
def homotopyCategoryNatIsoOfEquivalenceHomotopy {A B : SSet.{u}}
    [B.Quasicategory] {f g : A ⟶ B} (H : SSet.Homotopy f g)
    (hIso : ∀ x : A _⦋0⦌, IsIso (SSet.HomotopyCategory.homMk (homotopyVertexEdge H x))) :
    SSet.mapHomotopyCategory f ≅ SSet.mapHomotopyCategory g :=
  @asIso _ _ _ _ (homotopyCategoryNatTransOfHomotopy H)
    ((NatTrans.isIso_iff_isIso_app _).2 fun x ↦ hIso (SSet.HomotopyCategory.objEquiv x))

/-- **HTT Definition 7.3.1.2** for a square of quasicategories commuting via a simplicial homotopy
whose vertex components are equivalences. -/
@[expose] def IsLeftAdjointableHomotopySquare {C' C D' D : SSet.{u}}
    [D.Quasicategory]
    {q'_ : C' ⟶ D'} {q_ : C ⟶ D} {p'_ : C' ⟶ C} {p_ : D' ⟶ D}
    (H : SSet.Homotopy (q'_ ≫ p_) (p'_ ≫ q_))
    (hIso : ∀ x : C' _⦋0⦌, IsIso (SSet.HomotopyCategory.homMk (homotopyVertexEdge H x))) : Prop :=
  IsLeftAdjointableSquare
    ((eqToIso (mapHomotopyCategory_comp_eq q'_ p_)).symm.trans
      ((homotopyCategoryNatIsoOfEquivalenceHomotopy H hIso).trans
        (eqToIso (mapHomotopyCategory_comp_eq p'_ q_))))

end InfinityCategories

/-! ### Section 3: Cartesian/coCartesian correspondence criterion (HTT Remark 7.3.1.3) -/

section CorrespondenceCriterion

variable {M' M : SSet.{u}}

/-- The inclusion of the fiber `correspondenceFiber f i` into `M`. -/
abbrev fiberIncl (f : M ⟶ (Δ[1] : SSet.{u})) (i : Fin 2) :
    correspondenceFiber f i ⟶ M :=
  pullback.fst f (SSet.const (stdSimplex.obj₀Equiv.symm i))

/-- The induced map between fibers over `i : Fin 2` for `P : M' ⟶ M` and `f : M ⟶ Δ[1]`. -/
@[expose] def fiberMap (f : M ⟶ (Δ[1] : SSet.{u})) (P : M' ⟶ M) (i : Fin 2) :
    correspondenceFiber (P ≫ f) i ⟶ correspondenceFiber f i :=
  pullback.lift (fiberIncl (P ≫ f) i ≫ P) (pullback.snd (P ≫ f) _) (by
    rw [Category.assoc, pullback.condition])

@[reassoc (attr := simp)]
theorem fiberMap_comp_fst (f : M ⟶ (Δ[1] : SSet.{u})) (P : M' ⟶ M) (i : Fin 2) :
    fiberMap f P i ≫ fiberIncl f i = fiberIncl (P ≫ f) i ≫ P :=
  pullback.lift_fst _ _ _

private theorem stdSimplex1_hom_eq_const_of_vertices {n : ℕ}
    (g : (Δ[n] : SSet.{u}) ⟶ Δ[1]) (i : Fin 2)
    (hv : ∀ j : Fin (n + 1),
      g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) = stdSimplex.obj₀Equiv.symm i) :
    g = SSet.const (stdSimplex.obj₀Equiv.symm i) := by
  let d := stdSimplex.fullyFaithful.preimage g
  have hd : stdSimplex.map d = g := stdSimplex.fullyFaithful.map_preimage g
  rw [← hd]
  have hConst : d = SimplexCategory.const ⦋n⦌ ⦋1⦌ i := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext j
    have hj := hv j
    rw [← hd] at hj
    exact stdSimplex.obj₀Equiv.symm.injective hj
  rw [hConst]
  exact yonedaEquiv_stdSimplex_const i

private theorem stdSimplex1_edge_cases (g : (Δ[1] : SSet.{u}) ⟶ Δ[1]) :
    g = 𝟙 _ ∨ ∃ i : Fin 2, g = SSet.const (stdSimplex.obj₀Equiv.symm i) := by
  let d := stdSimplex.fullyFaithful.preimage g
  have hd : stdSimplex.map d = g := stdSimplex.fullyFaithful.map_preimage g
  have hFin : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  have hm : d.toOrderHom 0 ≤ d.toOrderHom 1 := d.toOrderHom.monotone (by decide)
  rcases hFin (d.toOrderHom 0) with h0 | h0 <;> rcases hFin (d.toOrderHom 1) with h1 | h1
  · right; refine ⟨0, stdSimplex1_hom_eq_const_of_vertices g 0 fun j ↦ ?_⟩
    rw [← hd]; fin_cases j
    · exact congrArg stdSimplex.obj₀Equiv.symm h0
    · exact congrArg stdSimplex.obj₀Equiv.symm h1
  · left
    have hId : d = 𝟙 ⦋1⦌ := by
      ext j : 3; fin_cases j
      · exact h0
      · exact h1
    rw [← hd, hId, CategoryTheory.Functor.map_id]
  · rw [h0, h1] at hm
    exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) hm)
  · right; refine ⟨1, stdSimplex1_hom_eq_const_of_vertices g 1 fun j ↦ ?_⟩
    rw [← hd]; fin_cases j
    · exact congrArg stdSimplex.obj₀Equiv.symm h0
    · exact congrArg stdSimplex.obj₀Equiv.symm h1

private theorem fiberIncl_app_proj (f : M ⟶ (Δ[1] : SSet.{u})) (i : Fin 2)
    (x : (correspondenceFiber f i) _⦋0⦌) :
    f.app (op ⦋0⦌) ((fiberIncl f i).app (op ⦋0⦌) x) = stdSimplex.obj₀Equiv.symm i := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.condition (f := f) (g := SSet.const (stdSimplex.obj₀Equiv.symm i))) (op ⦋0⦌)) x
  exact h

private theorem fiberIncl_edge_over_const (f : M ⟶ (Δ[1] : SSet.{u})) (i : Fin 2)
    {x y : (correspondenceFiber f i) _⦋0⦌}
    (e : M.Edge ((fiberIncl f i).app (op ⦋0⦌) x) ((fiberIncl f i).app (op ⦋0⦌) y)) :
    SSet.yonedaEquiv.symm e.edge ≫ f = SSet.const (stdSimplex.obj₀Equiv.symm i) := by
  apply stdSimplex1_hom_eq_const_of_vertices
  intro j
  fin_cases j
  · have hsrc : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        (fiberIncl f i).app (op ⦋0⦌) x := by
      have h0 : (stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
          stdSimplex.obj₀Equiv.symm 0 := rfl
      rw [← h0]
      change ((stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌)) _ = _
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq]
      exact yonedaEquiv_symm_app_zero _
    change f.app (op ⦋0⦌) ((SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0)) = _
    rw [hsrc]
    exact fiberIncl_app_proj f i x
  · have htgt : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
        (fiberIncl f i).app (op ⦋0⦌) y := by
      have h1 : (stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
          stdSimplex.obj₀Equiv.symm 1 := rfl
      rw [← h1]
      change ((stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌)) _ = _
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq]
      exact yonedaEquiv_symm_app_zero _
    change f.app (op ⦋0⦌) ((SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 1)) = _
    rw [htgt]
    exact fiberIncl_app_proj f i y

private theorem lift_edge_to_fiber (f : M ⟶ (Δ[1] : SSet.{u})) (i : Fin 2)
    {x y : (correspondenceFiber f i) _⦋0⦌}
    (e : M.Edge ((fiberIncl f i).app (op ⦋0⦌) x) ((fiberIncl f i).app (op ⦋0⦌) y)) :
    ∃ e' : (correspondenceFiber f i).Edge x y, e'.map (fiberIncl f i) = e := by
  have hProj := fiberIncl_edge_over_const f i e
  let m : (Δ[1] : SSet.{u}) ⟶ correspondenceFiber f i :=
    pullback.lift (SSet.yonedaEquiv.symm e.edge) (stdSimplex.isTerminalObj₀.from _)
      (by rw [hProj, SSet.comp_const])
  have hm : m ≫ fiberIncl f i = SSet.yonedaEquiv.symm e.edge := pullback.lift_fst _ _ _
  have hMono : Function.Injective ((fiberIncl f i).app (op ⦋0⦌)) := by
    intro a b hab
    have hEq : (SSet.yonedaEquiv.symm a : (Δ[0] : SSet.{u}) ⟶ correspondenceFiber f i) =
        SSet.yonedaEquiv.symm b := by
      apply pullback.hom_ext
      · apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply, hab]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    exact SSet.yonedaEquiv.symm.injective hEq
  let e' : (correspondenceFiber f i).Edge x y :=
    SSet.Edge.mk (SSet.yonedaEquiv m)
      (hMono (by
        rw [SSet.δ_naturality_apply, ← SSet.yonedaEquiv_comp, hm, Equiv.apply_symm_apply,
          e.src_eq]))
      (hMono (by
        rw [SSet.δ_naturality_apply, ← SSet.yonedaEquiv_comp, hm, Equiv.apply_symm_apply,
          e.tgt_eq]))
  refine ⟨e', SSet.Edge.ext ?_⟩
  change (fiberIncl f i).app (op ⦋1⦌) (SSet.yonedaEquiv m) = e.edge
  rw [← SSet.yonedaEquiv_comp, hm, Equiv.apply_symm_apply]

private theorem fiberIncl_mapHomotopyCategory_full_faithful
    (f : M ⟶ (Δ[1] : SSet.{u})) [InnerFibration f] (i : Fin 2) :
    (SSet.mapHomotopyCategory (fiberIncl f i)).Full ∧
      (SSet.mapHomotopyCategory (fiberIncl f i)).Faithful := by
  let : M.Quasicategory := quasicategory_of_innerFibration f
  let : (correspondenceFiber f i).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd f (SSet.const (stdSimplex.obj₀Equiv.symm i)))
  have hFull : ∀ (x y : (correspondenceFiber f i).HomotopyCategory)
      (u : (SSet.mapHomotopyCategory (fiberIncl f i)).obj x ⟶
        (SSet.mapHomotopyCategory (fiberIncl f i)).obj y),
      ∃ v : x ⟶ y, (SSet.mapHomotopyCategory (fiberIncl f i)).map v = u := by
    intro x y u
    cases x using SSet.HomotopyCategory.rec with
    | mk x =>
      cases y using SSet.HomotopyCategory.rec with
      | mk y =>
        change SSet.HomotopyCategory.mk ((fiberIncl f i).app (op ⦋0⦌) x) ⟶
          SSet.HomotopyCategory.mk ((fiberIncl f i).app (op ⦋0⦌) y) at u
        obtain ⟨e, rfl⟩ := exists_homMk u
        obtain ⟨e', he'⟩ := lift_edge_to_fiber f i e
        refine ⟨SSet.HomotopyCategory.homMk e', ?_⟩
        rw [SSet.mapHomotopyCategory_map_homMk, he']
  have hFaith : ∀ (x y : (correspondenceFiber f i).HomotopyCategory) (v₁ v₂ : x ⟶ y),
      (SSet.mapHomotopyCategory (fiberIncl f i)).map v₁ =
        (SSet.mapHomotopyCategory (fiberIncl f i)).map v₂ → v₁ = v₂ := by
    intro x y v₁ v₂ hEq
    cases x using SSet.HomotopyCategory.rec with
    | mk x =>
      cases y using SSet.HomotopyCategory.rec with
      | mk y =>
        obtain ⟨e₁, rfl⟩ := exists_homMk v₁
        obtain ⟨e₂, rfl⟩ := exists_homMk v₂
        rw [SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk] at hEq
        have hComp : SSet.HomotopyCategory.homMk (e₁.map (fiberIncl f i)) ≫
            SSet.HomotopyCategory.homMk (SSet.Edge.id _) =
            SSet.HomotopyCategory.homMk (e₂.map (fiberIncl f i)) := by
          rw [SSet.HomotopyCategory.homMk_id, Category.comp_id, hEq]
        obtain ⟨σ⟩ := exists_compStruct_of_homMk_comp (e₁.map (fiberIncl f i))
          (SSet.Edge.id _) (e₂.map (fiberIncl f i)) hComp
        have hProj : SSet.yonedaEquiv.symm σ.simplex ≫ f =
            SSet.const (stdSimplex.obj₀Equiv.symm i) := by
          apply stdSimplex1_hom_eq_const_of_vertices
          intro j
          fin_cases j
          · have h0 : (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3)).app (op ⦋0⦌)
                (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm 0 := rfl
            change f.app (op ⦋0⦌) ((SSet.yonedaEquiv.symm σ.simplex).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0)) = _
            rw [← h0]
            change f.app (op ⦋0⦌) (((stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3)) ≫
              SSet.yonedaEquiv.symm σ.simplex).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
            rw [Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₂,
              stdSimplex.δ_comp_yonedaEquiv_symm, (e₁.map (fiberIncl f i)).src_eq]
            have hy0 : (SSet.yonedaEquiv.symm ((fiberIncl f i).app (op ⦋0⦌) x)).app (op ⦋0⦌)
                (stdSimplex.obj₀Equiv.symm 0) = (fiberIncl f i).app (op ⦋0⦌) x :=
              yonedaEquiv_symm_app_zero _
            rw [hy0]
            exact fiberIncl_app_proj f i x
          · have h1 : (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3)).app (op ⦋0⦌)
                (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm 1 := rfl
            change f.app (op ⦋0⦌) ((SSet.yonedaEquiv.symm σ.simplex).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 1)) = _
            rw [← h1]
            change f.app (op ⦋0⦌) (((stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3)) ≫
              SSet.yonedaEquiv.symm σ.simplex).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
            rw [Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₂,
              stdSimplex.δ_comp_yonedaEquiv_symm, (e₁.map (fiberIncl f i)).tgt_eq]
            have hy1 : (SSet.yonedaEquiv.symm ((fiberIncl f i).app (op ⦋0⦌) y)).app (op ⦋0⦌)
                (stdSimplex.obj₀Equiv.symm 0) = (fiberIncl f i).app (op ⦋0⦌) y :=
              yonedaEquiv_symm_app_zero _
            rw [hy1]
            exact fiberIncl_app_proj f i y
          · have h2 : (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3)).app (op ⦋0⦌)
                (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm 2 := rfl
            change f.app (op ⦋0⦌) ((SSet.yonedaEquiv.symm σ.simplex).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 2)) = _
            rw [← h2]
            change f.app (op ⦋0⦌) (((stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3)) ≫
              SSet.yonedaEquiv.symm σ.simplex).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
            rw [Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₁,
              stdSimplex.δ_comp_yonedaEquiv_symm, (e₂.map (fiberIncl f i)).tgt_eq]
            have hy2 : (SSet.yonedaEquiv.symm ((fiberIncl f i).app (op ⦋0⦌) y)).app (op ⦋0⦌)
                (stdSimplex.obj₀Equiv.symm 0) = (fiberIncl f i).app (op ⦋0⦌) y :=
              yonedaEquiv_symm_app_zero _
            rw [hy2]
            exact fiberIncl_app_proj f i y
        let τ : (Δ[2] : SSet.{u}) ⟶ correspondenceFiber f i :=
          pullback.lift (SSet.yonedaEquiv.symm σ.simplex) (stdSimplex.isTerminalObj₀.from _)
            (by rw [hProj, SSet.comp_const])
        have hτ : τ ≫ fiberIncl f i = SSet.yonedaEquiv.symm σ.simplex := pullback.lift_fst _ _ _
        have hMono1 : Function.Injective ((fiberIncl f i).app (op ⦋1⦌)) := by
          intro a b hab
          have hEq : (SSet.yonedaEquiv.symm a : (Δ[1] : SSet.{u}) ⟶ correspondenceFiber f i) =
              SSet.yonedaEquiv.symm b := by
            apply pullback.hom_ext
            · apply SSet.yonedaEquiv.injective
              rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
                Equiv.apply_symm_apply, hab]
            · exact stdSimplex.isTerminalObj₀.hom_ext _ _
          exact SSet.yonedaEquiv.symm.injective hEq
        have c' : SSet.Edge.CompStruct e₁ (SSet.Edge.id _) e₂ :=
          { simplex := SSet.yonedaEquiv τ
            d₂ := hMono1 (by
              change (fiberIncl f i).app (op ⦋1⦌) ((correspondenceFiber f i).δ 2 (SSet.yonedaEquiv τ)) = _
              rw [SSet.δ_naturality_apply, ← SSet.yonedaEquiv_comp, hτ,
                ← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_comp_yonedaEquiv_symm,
                Equiv.apply_symm_apply]
              exact σ.d₂)
            d₀ := hMono1 (by
              change (fiberIncl f i).app (op ⦋1⦌) ((correspondenceFiber f i).δ 0 (SSet.yonedaEquiv τ)) = _
              rw [SSet.δ_naturality_apply, ← SSet.yonedaEquiv_comp, hτ,
                ← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_comp_yonedaEquiv_symm,
                Equiv.apply_symm_apply]
              exact σ.d₀.trans (by
                change (Edge.id _).edge = ((SSet.Edge.id _).map (fiberIncl f i)).edge
                rw [SSet.Edge.map_id]))
            d₁ := hMono1 (by
              change (fiberIncl f i).app (op ⦋1⦌) ((correspondenceFiber f i).δ 1 (SSet.yonedaEquiv τ)) = _
              rw [SSet.δ_naturality_apply, ← SSet.yonedaEquiv_comp, hτ,
                ← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_comp_yonedaEquiv_symm,
                Equiv.apply_symm_apply]
              exact σ.d₁) }
        have hc' := SSet.HomotopyCategory.homMk_comp_homMk c'
        rw [SSet.HomotopyCategory.homMk_id, Category.comp_id] at hc'
        exact hc'
  exact ⟨⟨fun u ↦ ⟨(hFull _ _ u).choose, (hFull _ _ u).choose_spec⟩⟩,
    ⟨fun h ↦ hFaith _ _ _ _ h⟩⟩

/-! #### Universal properties of Cartesian and coCartesian edges over `0 ⟶ 1` in `hM` -/

private theorem edge_over_id_of_endpoints (f : M ⟶ (Δ[1] : SSet.{u}))
    {d : (correspondenceFiber f 0) _⦋0⦌} {c : (correspondenceFiber f 1) _⦋0⦌}
    (e : M.Edge ((fiberIncl f 0).app (op ⦋0⦌) d) ((fiberIncl f 1).app (op ⦋0⦌) c)) :
    SSet.yonedaEquiv.symm e.edge ≫ f = 𝟙 (Δ[1] : SSet.{u}) := by
  let g : (Δ[1] : SSet.{u}) ⟶ Δ[1] := SSet.yonedaEquiv.symm e.edge ≫ f
  rcases stdSimplex1_edge_cases g with h | ⟨i, h⟩
  · exact h
  · exfalso
    have h0 : g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm 0 := by
      have hsrc : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
          (fiberIncl f 0).app (op ⦋0⦌) d := by
        have h' : (stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
            stdSimplex.obj₀Equiv.symm 0 := rfl
        rw [← h']
        change ((stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌)) _ = _
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq]
        exact yonedaEquiv_symm_app_zero _
      change f.app (op ⦋0⦌) ((SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) = _
      rw [hsrc]
      exact fiberIncl_app_proj f 0 d
    have h1 : g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = stdSimplex.obj₀Equiv.symm 1 := by
      have htgt : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
          (fiberIncl f 1).app (op ⦋0⦌) c := by
        have h' : (stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
            stdSimplex.obj₀Equiv.symm 1 := rfl
        rw [← h']
        change ((stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌)) _ = _
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq]
        exact yonedaEquiv_symm_app_zero _
      change f.app (op ⦋0⦌) ((SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 1)) = _
      rw [htgt]
      exact fiberIncl_app_proj f 1 c
    have hc0 := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm 0)
    have hc1 := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm 1)
    simp only [SSet.const_app,
      show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from SimplexCategory.Hom.ext_zero_left _ _ rfl,
      op_id, Functor.map_id_apply] at hc0 hc1
    rw [h0] at hc0
    rw [h1] at hc1
    have hEq : (0 : Fin 2) = 1 :=
      stdSimplex.obj₀Equiv.symm.injective (hc0.trans hc1.symm)
    exact (by decide : (0 : Fin 2) ≠ 1) hEq

private theorem exists_factor_cartesian (f : M ⟶ (Δ[1] : SSet.{u})) [InnerFibration f]
    {d d' : (correspondenceFiber f 0) _⦋0⦌} {c : (correspondenceFiber f 1) _⦋0⦌}
    (e : M.Edge ((fiberIncl f 0).app (op ⦋0⦌) d) ((fiberIncl f 1).app (op ⦋0⦌) c))
    (he : IsCartesianEdge f (SSet.yonedaEquiv.symm e.edge))
    (u : SSet.HomotopyCategory.mk ((fiberIncl f 0).app (op ⦋0⦌) d') ⟶
      SSet.HomotopyCategory.mk ((fiberIncl f 1).app (op ⦋0⦌) c)) :
    ∃ v : SSet.HomotopyCategory.mk d' ⟶ SSet.HomotopyCategory.mk d,
      (SSet.mapHomotopyCategory (fiberIncl f 0)).map v ≫ SSet.HomotopyCategory.homMk e = u := by
  let : M.Quasicategory := quasicategory_of_innerFibration f
  obtain ⟨uEdge, rfl⟩ := exists_homMk u
  have heBase : SSet.yonedaEquiv.symm e.edge ≫ f = 𝟙 _ := edge_over_id_of_endpoints f e
  have huBase : SSet.yonedaEquiv.symm uEdge.edge ≫ f = 𝟙 _ := edge_over_id_of_endpoints f uEdge
  have htgt : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge =
      stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm uEdge.edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq,
      uEdge.tgt_eq]
  obtain ⟨σ, hσ0, hσ1, _⟩ := exists_triangle_of_isCartesianEdge f he htgt (heBase.trans huBase.symm)
  let gEdge : M.Edge ((fiberIncl f 0).app (op ⦋0⦌) d') ((fiberIncl f 0).app (op ⦋0⦌) d) :=
    SSet.Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ σ))
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← stdSimplex_δ_comp_δ_01,
          Category.assoc, hσ1, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
        exact uEdge.src_eq)
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex_δ_comp_δ_03,
          Category.assoc, hσ0, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
        exact e.src_eq)
  obtain ⟨vEdge, hvEdge⟩ := lift_edge_to_fiber f 0 gEdge
  refine ⟨SSet.HomotopyCategory.homMk vEdge, ?_⟩
  rw [SSet.mapHomotopyCategory_map_homMk, hvEdge]
  have cStruct : SSet.Edge.CompStruct gEdge e uEdge :=
    { simplex := SSet.yonedaEquiv σ
      d₂ := by change M.δ 2 _ = _; rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl
      d₀ := by change M.δ 0 _ = _; rw [← stdSimplex.yonedaEquiv_δ_comp, hσ0, Equiv.apply_symm_apply]; rfl
      d₁ := by change M.δ 1 _ = _; rw [← stdSimplex.yonedaEquiv_δ_comp, hσ1, Equiv.apply_symm_apply]; rfl }
  exact SSet.HomotopyCategory.homMk_comp_homMk cStruct

private theorem lastOuterHornFinalEdge_one :
    LeanFormalizations.Quasicategories.lastOuterHornFinalEdge.{u} 1 =
      stdSimplex.δ (0 : Fin 3) ≫ horn.ι (3 : Fin 4) 0 (by decide) := by
  apply (cancel_mono (horn 3 (3 : Fin 4)).ι).1
  refine (LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_comp_inclusion 1).trans ?_
  rw [Category.assoc, horn.ι_ι]
  change stdSimplex.map _ = stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫
    stdSimplex.map (SimplexCategory.δ (0 : Fin 4))
  rw [← Functor.map_comp]
  apply congrArg stdSimplex.map
  ext i : 3
  fin_cases i <;> decide

private theorem firstOuterHornInitialEdge_one :
    LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{u} 1 =
      stdSimplex.δ (2 : Fin 3) ≫ horn.ι (0 : Fin 4) 3 (by decide) := by
  apply (cancel_mono (horn 3 (0 : Fin 4)).ι).1
  refine (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι 1).trans ?_
  rw [Category.assoc, horn.ι_ι]
  change stdSimplex.map _ = stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫
    stdSimplex.map (SimplexCategory.δ (3 : Fin 4))
  rw [← Functor.map_comp]
  apply congrArg stdSimplex.map
  ext i : 3
  fin_cases i <;> decide

private theorem unique_factor_cartesian (f : M ⟶ (Δ[1] : SSet.{u})) [InnerFibration f]
    {d d' : (correspondenceFiber f 0) _⦋0⦌} {c : (correspondenceFiber f 1) _⦋0⦌}
    (e : M.Edge ((fiberIncl f 0).app (op ⦋0⦌) d) ((fiberIncl f 1).app (op ⦋0⦌) c))
    (he : IsCartesianEdge f (SSet.yonedaEquiv.symm e.edge))
    {v₁ v₂ : SSet.HomotopyCategory.mk d' ⟶ SSet.HomotopyCategory.mk d}
    (hEq : (SSet.mapHomotopyCategory (fiberIncl f 0)).map v₁ ≫ SSet.HomotopyCategory.homMk e =
      (SSet.mapHomotopyCategory (fiberIncl f 0)).map v₂ ≫ SSet.HomotopyCategory.homMk e) :
    v₁ = v₂ := by
  let : M.Quasicategory := quasicategory_of_innerFibration f
  let : (correspondenceFiber f 0).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd f (SSet.const (stdSimplex.obj₀Equiv.symm 0)))
  obtain ⟨a₁, rfl⟩ := exists_homMk v₁
  obtain ⟨a₂, rfl⟩ := exists_homMk v₂
  obtain ⟨uEdge, huEdge⟩ := exists_homMk
    ((SSet.mapHomotopyCategory (fiberIncl f 0)).map (SSet.HomotopyCategory.homMk a₁) ≫
      SSet.HomotopyCategory.homMk e)
  rw [SSet.mapHomotopyCategory_map_homMk] at huEdge hEq
  have h1 : SSet.HomotopyCategory.homMk (a₁.map (fiberIncl f 0)) ≫ SSet.HomotopyCategory.homMk e =
      SSet.HomotopyCategory.homMk uEdge := huEdge.symm
  have h2 : SSet.HomotopyCategory.homMk (a₂.map (fiberIncl f 0)) ≫ SSet.HomotopyCategory.homMk e =
      SSet.HomotopyCategory.homMk uEdge := hEq.symm.trans huEdge.symm
  obtain ⟨σ₁⟩ := exists_compStruct_of_homMk_comp (a₁.map (fiberIncl f 0)) e uEdge h1
  obtain ⟨σ₂⟩ := exists_compStruct_of_homMk_comp (a₂.map (fiberIncl f 0)) e uEdge h2
  let σ₃ := SSet.Edge.CompStruct.idComp uEdge
  let faces : ∀ j : Fin 4, j ≠ 3 → ((Δ[2] : SSet.{u}) ⟶ M) := fun j _ ↦
    if j = 0 then SSet.yonedaEquiv.symm σ₂.simplex
    else if j = 1 then SSet.yonedaEquiv.symm σ₁.simplex
    else SSet.yonedaEquiv.symm σ₃.simplex
  have hCompat : horn.IsCompatible faces := by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;>
      try (exfalso; simp_all; done)
    · change stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm σ₂.simplex =
        stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm σ₁.simplex
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, σ₂.d₀, σ₁.d₀]
    · change stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm σ₂.simplex =
        stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm σ₃.simplex
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, σ₂.d₁, σ₃.d₀]
      rfl
    · change stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm σ₁.simplex =
        stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm σ₃.simplex
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, σ₁.d₁, σ₃.d₁]
      rfl
  let hMap : (Λ[3, 3] : SSet.{u}) ⟶ M := hCompat.desc
  let baseSimplex : (Δ[3] : SSet.{u}) ⟶ Δ[1] :=
    stdSimplex.map (SimplexCategory.Hom.mk ⟨fun i ↦ if i = 3 then 1 else 0, by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all⟩)
  have hFaceBase (j : Fin 4) (hj : j ≠ 3) :
      faces j hj ≫ f = stdSimplex.δ j ≫ baseSimplex := by
    let m2 : (⦋2⦌ : SimplexCategory) ⟶ ⦋1⦌ :=
      SimplexCategory.Hom.mk ⟨fun k ↦ if k = 2 then 1 else 0, by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all⟩
    have hBaseEq : stdSimplex.δ j ≫ baseSimplex = stdSimplex.map m2 := by
      change stdSimplex.map (SimplexCategory.δ j) ≫ stdSimplex.map _ = stdSimplex.map m2
      rw [← CategoryTheory.Functor.map_comp]
      congr 1
      ext k : 3
      fin_cases j
      · fin_cases k <;> decide
      · fin_cases k <;> decide
      · fin_cases k <;> decide
      · exact absurd rfl hj
    rw [hBaseEq]
    have hTriBase {d₁ d₂ : (correspondenceFiber f 0) _⦋0⦌}
        (a : M.Edge ((fiberIncl f 0).app (op ⦋0⦌) d₁) ((fiberIncl f 0).app (op ⦋0⦌) d₂))
        (b : M.Edge ((fiberIncl f 0).app (op ⦋0⦌) d₂) ((fiberIncl f 1).app (op ⦋0⦌) c))
        (u' : M.Edge ((fiberIncl f 0).app (op ⦋0⦌) d₁) ((fiberIncl f 1).app (op ⦋0⦌) c))
        (s : SSet.Edge.CompStruct a b u') :
        SSet.yonedaEquiv.symm s.simplex ≫ f = stdSimplex.map m2 := by
      let m := stdSimplex.fullyFaithful.preimage (SSet.yonedaEquiv.symm s.simplex ≫ f)
      have hm : stdSimplex.map m = SSet.yonedaEquiv.symm s.simplex ≫ f :=
        stdSimplex.fullyFaithful.map_preimage _
      rw [← hm]
      congr 1
      ext k : 3
      have hVert (k : Fin 3) :
          (SSet.yonedaEquiv.symm s.simplex ≫ f).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k) =
            stdSimplex.obj₀Equiv.symm (if k = 2 then 1 else 0) := by
        fin_cases k
        · have h0 : (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3)).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm 0 := rfl
          change f.app (op ⦋0⦌) ((SSet.yonedaEquiv.symm s.simplex).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0)) = _
          rw [← h0]
          change f.app (op ⦋0⦌) (((stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3)) ≫
            SSet.yonedaEquiv.symm s.simplex).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
          rw [Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, s.d₂,
            stdSimplex.δ_comp_yonedaEquiv_symm, a.src_eq]
          rw [show (SSet.yonedaEquiv.symm ((fiberIncl f 0).app (op ⦋0⦌) d₁)).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0) = (fiberIncl f 0).app (op ⦋0⦌) d₁ from
            yonedaEquiv_symm_app_zero _]
          exact fiberIncl_app_proj f 0 d₁
        · have h1 : (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3)).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm 1 := rfl
          change f.app (op ⦋0⦌) ((SSet.yonedaEquiv.symm s.simplex).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 1)) = _
          rw [← h1]
          change f.app (op ⦋0⦌) (((stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3)) ≫
            SSet.yonedaEquiv.symm s.simplex).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
          rw [Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, s.d₂,
            stdSimplex.δ_comp_yonedaEquiv_symm, a.tgt_eq]
          rw [show (SSet.yonedaEquiv.symm ((fiberIncl f 0).app (op ⦋0⦌) d₂)).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0) = (fiberIncl f 0).app (op ⦋0⦌) d₂ from
            yonedaEquiv_symm_app_zero _]
          exact fiberIncl_app_proj f 0 d₂
        · have h2 : (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3)).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm 2 := rfl
          change f.app (op ⦋0⦌) ((SSet.yonedaEquiv.symm s.simplex).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 2)) = _
          rw [← h2]
          change f.app (op ⦋0⦌) (((stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3)) ≫
            SSet.yonedaEquiv.symm s.simplex).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
          rw [Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, s.d₁,
            stdSimplex.δ_comp_yonedaEquiv_symm, u'.tgt_eq]
          rw [show (SSet.yonedaEquiv.symm ((fiberIncl f 1).app (op ⦋0⦌) c)).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0) = (fiberIncl f 1).app (op ⦋0⦌) c from
            yonedaEquiv_symm_app_zero _]
          exact fiberIncl_app_proj f 1 c
      have hk := hVert k
      rw [← hm] at hk
      exact stdSimplex.obj₀Equiv.symm.injective hk
    fin_cases j
    · exact hTriBase (a₂.map (fiberIncl f 0)) e uEdge σ₂
    · exact hTriBase (a₁.map (fiberIncl f 0)) e uEdge σ₁
    · exact hTriBase (SSet.Edge.id _) uEdge uEdge σ₃
    · exact absurd rfl hj
  have sq : CommSq hMap (horn 3 (3 : Fin 4)).ι f baseSimplex := ⟨by
    apply horn.hom_ext'
    intro j hj
    rw [← Category.assoc, hCompat.ι_desc, ← Category.assoc, horn.ι_ι]
    exact hFaceBase j hj⟩
  have hFinal : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge 1 ≫ hMap =
      SSet.yonedaEquiv.symm e.edge := by
    rw [lastOuterHornFinalEdge_one, Category.assoc, hCompat.ι_desc]
    change stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm σ₂.simplex = _
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, σ₂.d₀]
  obtain ⟨l⟩ := ((isCartesianEdge_iff_hasLift_lastOuterHorn f _).1 he 1 sq hFinal).exists_lift
  let missing := stdSimplex.δ (3 : Fin 4) ≫ l.l
  have hFace (j : Fin 4) (hj : j ≠ 3) : stdSimplex.δ j ≫ l.l = faces j hj := by
    have hfac : (horn 3 (3 : Fin 4)).ι ≫ l.l = hMap := l.fac_left
    rw [← horn.ι_ι (3 : Fin 4) j hj, Category.assoc, hfac]
    exact hCompat.ι_desc j hj
  have hm0 : stdSimplex.δ (0 : Fin 3) ≫ missing =
      SSet.yonedaEquiv.symm (a₂.map (fiberIncl f 0)).edge := by
    change stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) ≫ l.l = _
    have hEq : (stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) : (Δ[1] : SSet.{u}) ⟶ Δ[3]) =
        stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) := by
      change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
      congr 1; ext i : 3; fin_cases i <;> decide
    rw [← Category.assoc, hEq, Category.assoc, hFace 0 (by decide)]
    change stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm σ₂.simplex = _
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, σ₂.d₂]
  have hm1 : stdSimplex.δ (1 : Fin 3) ≫ missing =
      SSet.yonedaEquiv.symm (a₁.map (fiberIncl f 0)).edge := by
    change stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) ≫ l.l = _
    have hEq : (stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) : (Δ[1] : SSet.{u}) ⟶ Δ[3]) =
        stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) := by
      change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
      congr 1; ext i : 3; fin_cases i <;> decide
    rw [← Category.assoc, hEq, Category.assoc, hFace 1 (by decide)]
    change stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm σ₁.simplex = _
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, σ₁.d₂]
  have hm2 : stdSimplex.δ (2 : Fin 3) ≫ missing =
      SSet.yonedaEquiv.symm (SSet.Edge.id ((fiberIncl f 0).app (op ⦋0⦌) d')).edge := by
    change stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) ≫ l.l = _
    have hEq : (stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) : (Δ[1] : SSet.{u}) ⟶ Δ[3]) =
        stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) := by
      change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
      congr 1; ext i : 3; fin_cases i <;> decide
    rw [← Category.assoc, hEq, Category.assoc, hFace 2 (by decide)]
    change stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm σ₃.simplex = _
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, σ₃.d₂]
    rfl
  have cMiss : SSet.Edge.CompStruct (SSet.Edge.id ((fiberIncl f 0).app (op ⦋0⦌) d'))
      (a₂.map (fiberIncl f 0)) (a₁.map (fiberIncl f 0)) :=
    { simplex := SSet.yonedaEquiv missing
      d₂ := by change M.δ 2 _ = _; rw [← stdSimplex.yonedaEquiv_δ_comp, hm2, Equiv.apply_symm_apply]; rfl
      d₀ := by change M.δ 0 _ = _; rw [← stdSimplex.yonedaEquiv_δ_comp, hm0, Equiv.apply_symm_apply]; rfl
      d₁ := by change M.δ 1 _ = _; rw [← stdSimplex.yonedaEquiv_δ_comp, hm1, Equiv.apply_symm_apply]; rfl }
  have hMapEq : (SSet.mapHomotopyCategory (fiberIncl f 0)).map (SSet.HomotopyCategory.homMk a₁) =
      (SSet.mapHomotopyCategory (fiberIncl f 0)).map (SSet.HomotopyCategory.homMk a₂) := by
    rw [SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk]
    have hc := SSet.HomotopyCategory.homMk_comp_homMk cMiss
    rw [SSet.HomotopyCategory.homMk_id, Category.id_comp] at hc
    exact hc.symm
  exact (fiberIncl_mapHomotopyCategory_full_faithful f 0).2.map_injective hMapEq

private theorem isCartesianEdge_iff_isIso_factor (f : M ⟶ (Δ[1] : SSet.{u})) [InnerFibration f]
    {d d' : (correspondenceFiber f 0) _⦋0⦌} {c : (correspondenceFiber f 1) _⦋0⦌}
    (e : M.Edge ((fiberIncl f 0).app (op ⦋0⦌) d) ((fiberIncl f 1).app (op ⦋0⦌) c))
    (he : IsCartesianEdge f (SSet.yonedaEquiv.symm e.edge))
    (w : M.Edge ((fiberIncl f 0).app (op ⦋0⦌) d') ((fiberIncl f 1).app (op ⦋0⦌) c))
    {v : SSet.HomotopyCategory.mk d' ⟶ SSet.HomotopyCategory.mk d}
    (hv : (SSet.mapHomotopyCategory (fiberIncl f 0)).map v ≫ SSet.HomotopyCategory.homMk e =
      SSet.HomotopyCategory.homMk w) :
    IsCartesianEdge f (SSet.yonedaEquiv.symm w.edge) ↔ IsIso v := by
  let : M.Quasicategory := quasicategory_of_innerFibration f
  let : (correspondenceFiber f 0).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd f (SSet.const (stdSimplex.obj₀Equiv.symm 0)))
  obtain ⟨g, rfl⟩ := exists_homMk v
  rw [SSet.mapHomotopyCategory_map_homMk] at hv
  obtain ⟨σ⟩ := exists_compStruct_of_homMk_comp (g.map (fiberIncl f 0)) e w hv
  have hTri : IsCartesianEdge f (SSet.yonedaEquiv.symm (g.map (fiberIncl f 0)).edge) ↔
      IsCartesianEdge f (SSet.yonedaEquiv.symm w.edge) := by
    have h0 : stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm σ.simplex =
        SSet.yonedaEquiv.symm e.edge := by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₀]
    have h1 : stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm σ.simplex =
        SSet.yonedaEquiv.symm w.edge := by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₁]
    have h2 : stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm σ.simplex =
        SSet.yonedaEquiv.symm (g.map (fiberIncl f 0)).edge := by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₂]
    have hProp := isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last f
      (SSet.yonedaEquiv.symm σ.simplex) (h0.symm ▸ he)
    rwa [h2, h1] at hProp
  have hIsoBase : IsIso (SSet.HomotopyCategory.homMk ((g.map (fiberIncl f 0)).map f)) := by
    have hConst : ((g.map (fiberIncl f 0)).map f).edge =
        (SSet.Edge.id (stdSimplex.obj₀Equiv.symm (0 : Fin 2))).edge := by
      have hC := fiberIncl_edge_over_const f 0 (g.map (fiberIncl f 0))
      have hY := congrArg SSet.yonedaEquiv hC
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hY
      exact hY.trans (by ext k; rfl)
    have hIff := isIso_homMk_iff_of_edge_eq ((g.map (fiberIncl f 0)).map f)
      (SSet.Edge.id (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) hConst
    rw [hIff, SSet.HomotopyCategory.homMk_id]
    infer_instance
  have hVert : IsCartesianEdge f (SSet.yonedaEquiv.symm (g.map (fiberIncl f 0)).edge) ↔
      IsIso (SSet.HomotopyCategory.homMk (g.map (fiberIncl f 0))) := by
    rw [isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map f (g.map (fiberIncl f 0))]
    exact (and_iff_left hIsoBase).symm
  have hFF := fiberIncl_mapHomotopyCategory_full_faithful f 0
  let : (SSet.mapHomotopyCategory (fiberIncl f 0)).Full := hFF.1
  let : (SSet.mapHomotopyCategory (fiberIncl f 0)).Faithful := hFF.2
  have hRefl : IsIso (SSet.HomotopyCategory.homMk (g.map (fiberIncl f 0))) ↔
      IsIso (SSet.HomotopyCategory.homMk g) := by
    rw [← SSet.mapHomotopyCategory_map_homMk]
    exact ⟨fun h ↦ @isIso_of_fully_faithful _ _ _ _ (SSet.mapHomotopyCategory (fiberIncl f 0)) _ _ _ _ _ h,
      fun h ↦ Functor.map_isIso (SSet.mapHomotopyCategory (fiberIncl f 0)) (SSet.HomotopyCategory.homMk g)⟩
  exact hTri.symm.trans (hVert.trans hRefl)

private theorem exists_factor_cocartesian (f : M ⟶ (Δ[1] : SSet.{u})) [InnerFibration f]
    {d : (correspondenceFiber f 0) _⦋0⦌} {c c' : (correspondenceFiber f 1) _⦋0⦌}
    (φ : M.Edge ((fiberIncl f 0).app (op ⦋0⦌) d) ((fiberIncl f 1).app (op ⦋0⦌) c))
    (hφ : IsCocartesianEdge f (SSet.yonedaEquiv.symm φ.edge))
    (u : SSet.HomotopyCategory.mk ((fiberIncl f 0).app (op ⦋0⦌) d) ⟶
      SSet.HomotopyCategory.mk ((fiberIncl f 1).app (op ⦋0⦌) c')) :
    ∃ v : SSet.HomotopyCategory.mk c ⟶ SSet.HomotopyCategory.mk c',
      SSet.HomotopyCategory.homMk φ ≫ (SSet.mapHomotopyCategory (fiberIncl f 1)).map v = u := by
  let : M.Quasicategory := quasicategory_of_innerFibration f
  obtain ⟨uEdge, rfl⟩ := exists_homMk u
  have hφBase : SSet.yonedaEquiv.symm φ.edge ≫ f = 𝟙 _ := edge_over_id_of_endpoints f φ
  have huBase : SSet.yonedaEquiv.symm uEdge.edge ≫ f = 𝟙 _ := edge_over_id_of_endpoints f uEdge
  have hsrc : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm φ.edge =
      stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm uEdge.edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, φ.src_eq,
      uEdge.src_eq]
  let H := horn₂₀.isPushout.{u}
  let dHorn := H.desc (SSet.yonedaEquiv.symm φ.edge) (SSet.yonedaEquiv.symm uEdge.edge) hsrc
  have hd2 : horn₂₀.ι₀₁ ≫ dHorn = SSet.yonedaEquiv.symm φ.edge := H.inl_desc _ _ _
  have hd1 : horn₂₀.ι₀₂ ≫ dHorn = SSet.yonedaEquiv.symm uEdge.edge := H.inr_desc _ _ _
  let m0 : (⦋2⦌ : SimplexCategory) ⟶ ⦋1⦌ :=
    SimplexCategory.Hom.mk ⟨fun k ↦ if k = 0 then 0 else 1, by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all⟩
  let baseTwo : (Δ[2] : SSet.{u}) ⟶ Δ[1] := stdSimplex.map m0
  have sq : CommSq dHorn (horn 2 (0 : Fin 3)).ι f baseTwo := ⟨by
    apply H.hom_ext
    · rw [← Category.assoc, hd2, hφBase, ← Category.assoc, horn.ι_ι]
      change 𝟙 _ = stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ stdSimplex.map m0
      rw [← CategoryTheory.Functor.map_comp]
      have hId : SimplexCategory.δ (2 : Fin 3) ≫ m0 = 𝟙 ⦋1⦌ := by
        ext k : 3; fin_cases k <;> decide
      rw [hId, CategoryTheory.Functor.map_id]
    · rw [← Category.assoc, hd1, huBase, ← Category.assoc, horn.ι_ι]
      change 𝟙 _ = stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ stdSimplex.map m0
      rw [← CategoryTheory.Functor.map_comp]
      have hId : SimplexCategory.δ (1 : Fin 3) ≫ m0 = 𝟙 ⦋1⦌ := by
        ext k : 3; fin_cases k <;> decide
      rw [hId, CategoryTheory.Functor.map_id]⟩
  have hInit : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{u} 0 ≫ dHorn =
      SSet.yonedaEquiv.symm φ.edge := by
    have hEq : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{u} 0 = horn₂₀.ι₀₁ := by
      apply (cancel_mono (horn 2 (0 : Fin 3)).ι).1
      rw [LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι, horn.ι_ι]
      congr 1
      ext k : 3; fin_cases k <;> decide
    rw [hEq, hd2]
  obtain ⟨l⟩ := ((isCocartesianEdge_iff_hasLift_firstOuterHorn f _).1 hφ 0 sq hInit).exists_lift
  have hσ2 : stdSimplex.δ (2 : Fin 3) ≫ l.l = SSet.yonedaEquiv.symm φ.edge := by
    rw [← horn.ι_ι (0 : Fin 3) 2 (by decide), Category.assoc, l.fac_left]
    exact hd2
  have hσ1 : stdSimplex.δ (1 : Fin 3) ≫ l.l = SSet.yonedaEquiv.symm uEdge.edge := by
    rw [← horn.ι_ι (0 : Fin 3) 1 (by decide), Category.assoc, l.fac_left]
    exact hd1
  let gEdge : M.Edge ((fiberIncl f 1).app (op ⦋0⦌) c) ((fiberIncl f 1).app (op ⦋0⦌) c') :=
    SSet.Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ l.l))
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← stdSimplex_δ_comp_δ_03,
          Category.assoc, hσ2, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
        exact φ.tgt_eq)
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← stdSimplex_δ_comp_δ_02,
          Category.assoc, hσ1, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
        exact uEdge.tgt_eq)
  obtain ⟨vEdge, hvEdge⟩ := lift_edge_to_fiber f 1 gEdge
  refine ⟨SSet.HomotopyCategory.homMk vEdge, ?_⟩
  rw [SSet.mapHomotopyCategory_map_homMk, hvEdge]
  have cStruct : SSet.Edge.CompStruct φ gEdge uEdge :=
    { simplex := SSet.yonedaEquiv l.l
      d₂ := by change M.δ 2 _ = _; rw [← stdSimplex.yonedaEquiv_δ_comp, hσ2, Equiv.apply_symm_apply]; rfl
      d₀ := by change M.δ 0 _ = _; rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl
      d₁ := by change M.δ 1 _ = _; rw [← stdSimplex.yonedaEquiv_δ_comp, hσ1, Equiv.apply_symm_apply]; rfl }
  exact SSet.HomotopyCategory.homMk_comp_homMk cStruct

private theorem unique_factor_cocartesian (f : M ⟶ (Δ[1] : SSet.{u})) [InnerFibration f]
    {d : (correspondenceFiber f 0) _⦋0⦌} {c c' : (correspondenceFiber f 1) _⦋0⦌}
    (φ : M.Edge ((fiberIncl f 0).app (op ⦋0⦌) d) ((fiberIncl f 1).app (op ⦋0⦌) c))
    (hφ : IsCocartesianEdge f (SSet.yonedaEquiv.symm φ.edge))
    {v₁ v₂ : SSet.HomotopyCategory.mk c ⟶ SSet.HomotopyCategory.mk c'}
    (hEq : SSet.HomotopyCategory.homMk φ ≫ (SSet.mapHomotopyCategory (fiberIncl f 1)).map v₁ =
      SSet.HomotopyCategory.homMk φ ≫ (SSet.mapHomotopyCategory (fiberIncl f 1)).map v₂) :
    v₁ = v₂ := by
  let : M.Quasicategory := quasicategory_of_innerFibration f
  let : (correspondenceFiber f 1).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd f (SSet.const (stdSimplex.obj₀Equiv.symm 1)))
  obtain ⟨a₁, rfl⟩ := exists_homMk v₁
  obtain ⟨a₂, rfl⟩ := exists_homMk v₂
  obtain ⟨uEdge, huEdge⟩ := exists_homMk
    (SSet.HomotopyCategory.homMk φ ≫
      (SSet.mapHomotopyCategory (fiberIncl f 1)).map (SSet.HomotopyCategory.homMk a₁))
  rw [SSet.mapHomotopyCategory_map_homMk] at huEdge hEq
  have h1 : SSet.HomotopyCategory.homMk φ ≫ SSet.HomotopyCategory.homMk (a₁.map (fiberIncl f 1)) =
      SSet.HomotopyCategory.homMk uEdge := huEdge.symm
  have h2 : SSet.HomotopyCategory.homMk φ ≫ SSet.HomotopyCategory.homMk (a₂.map (fiberIncl f 1)) =
      SSet.HomotopyCategory.homMk uEdge := hEq.symm.trans huEdge.symm
  obtain ⟨σ₁⟩ := exists_compStruct_of_homMk_comp φ (a₁.map (fiberIncl f 1)) uEdge h1
  obtain ⟨σ₂⟩ := exists_compStruct_of_homMk_comp φ (a₂.map (fiberIncl f 1)) uEdge h2
  let σ₃ := SSet.Edge.CompStruct.compId uEdge
  -- Vertices `(d, c, c', c')`: d₁ = (d, c', c') = σ₃, d₂ = (d, c, c') = σ₁, d₃ = (d, c, c') = σ₂
  -- Missing face d₀ = (c, c', c') has edges (c, c') = a₂, (c', c') = id, (c, c') = a₁!
  let faces : ∀ j : Fin 4, j ≠ 0 → ((Δ[2] : SSet.{u}) ⟶ M) := fun j _ ↦
    if j = 1 then SSet.yonedaEquiv.symm σ₃.simplex
    else if j = 2 then SSet.yonedaEquiv.symm σ₁.simplex
    else SSet.yonedaEquiv.symm σ₂.simplex
  have hCompat : horn.IsCompatible faces := by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;>
      try (exfalso; simp_all; done)
    · change stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm σ₃.simplex =
        stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm σ₁.simplex
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, σ₃.d₁, σ₁.d₁]
      rfl
    · change stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm σ₃.simplex =
        stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm σ₂.simplex
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, σ₃.d₂, σ₂.d₁]
      rfl
    · change stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm σ₁.simplex =
        stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm σ₂.simplex
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, σ₁.d₂, σ₂.d₂]
  let hMap : (Λ[3, 0] : SSet.{u}) ⟶ M := hCompat.desc
  let baseSimplex : (Δ[3] : SSet.{u}) ⟶ Δ[1] :=
    stdSimplex.map (SimplexCategory.Hom.mk ⟨fun i ↦ if i = 0 then 0 else 1, by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all⟩)
  have hFaceBase (j : Fin 4) (hj : j ≠ 0) :
      faces j hj ≫ f = stdSimplex.δ j ≫ baseSimplex := by
    let m0 : (⦋2⦌ : SimplexCategory) ⟶ ⦋1⦌ :=
      SimplexCategory.Hom.mk ⟨fun k ↦ if k = 0 then 0 else 1, by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all⟩
    have hBaseEq : stdSimplex.δ j ≫ baseSimplex = stdSimplex.map m0 := by
      change stdSimplex.map (SimplexCategory.δ j) ≫ stdSimplex.map _ = stdSimplex.map m0
      rw [← CategoryTheory.Functor.map_comp]
      congr 1
      ext k : 3
      fin_cases j
      · exact absurd rfl hj
      · fin_cases k <;> decide
      · fin_cases k <;> decide
      · fin_cases k <;> decide
    rw [hBaseEq]
    have hTriBase {c₁ c₂ : (correspondenceFiber f 1) _⦋0⦌}
        (b : M.Edge ((fiberIncl f 0).app (op ⦋0⦌) d) ((fiberIncl f 1).app (op ⦋0⦌) c₁))
        (a : M.Edge ((fiberIncl f 1).app (op ⦋0⦌) c₁) ((fiberIncl f 1).app (op ⦋0⦌) c₂))
        (u' : M.Edge ((fiberIncl f 0).app (op ⦋0⦌) d) ((fiberIncl f 1).app (op ⦋0⦌) c₂))
        (s : SSet.Edge.CompStruct b a u') :
        SSet.yonedaEquiv.symm s.simplex ≫ f = stdSimplex.map m0 := by
      let m := stdSimplex.fullyFaithful.preimage (SSet.yonedaEquiv.symm s.simplex ≫ f)
      have hm : stdSimplex.map m = SSet.yonedaEquiv.symm s.simplex ≫ f :=
        stdSimplex.fullyFaithful.map_preimage _
      rw [← hm]
      congr 1
      ext k : 3
      have hVert (k : Fin 3) :
          (SSet.yonedaEquiv.symm s.simplex ≫ f).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k) =
            stdSimplex.obj₀Equiv.symm (if k = 0 then 0 else 1) := by
        fin_cases k
        · have h0 : (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3)).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm 0 := rfl
          change f.app (op ⦋0⦌) ((SSet.yonedaEquiv.symm s.simplex).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0)) = _
          rw [← h0]
          change f.app (op ⦋0⦌) (((stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3)) ≫
            SSet.yonedaEquiv.symm s.simplex).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
          rw [Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, s.d₂,
            stdSimplex.δ_comp_yonedaEquiv_symm, b.src_eq]
          rw [show (SSet.yonedaEquiv.symm ((fiberIncl f 0).app (op ⦋0⦌) d)).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0) = (fiberIncl f 0).app (op ⦋0⦌) d from
            yonedaEquiv_symm_app_zero _]
          exact fiberIncl_app_proj f 0 d
        · have h1 : (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3)).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm 1 := rfl
          change f.app (op ⦋0⦌) ((SSet.yonedaEquiv.symm s.simplex).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 1)) = _
          rw [← h1]
          change f.app (op ⦋0⦌) (((stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3)) ≫
            SSet.yonedaEquiv.symm s.simplex).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
          rw [Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, s.d₂,
            stdSimplex.δ_comp_yonedaEquiv_symm, b.tgt_eq]
          rw [show (SSet.yonedaEquiv.symm ((fiberIncl f 1).app (op ⦋0⦌) c₁)).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0) = (fiberIncl f 1).app (op ⦋0⦌) c₁ from
            yonedaEquiv_symm_app_zero _]
          exact fiberIncl_app_proj f 1 c₁
        · have h2 : (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3)).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm 2 := rfl
          change f.app (op ⦋0⦌) ((SSet.yonedaEquiv.symm s.simplex).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 2)) = _
          rw [← h2]
          change f.app (op ⦋0⦌) (((stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3)) ≫
            SSet.yonedaEquiv.symm s.simplex).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
          rw [Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, s.d₁,
            stdSimplex.δ_comp_yonedaEquiv_symm, u'.tgt_eq]
          rw [show (SSet.yonedaEquiv.symm ((fiberIncl f 1).app (op ⦋0⦌) c₂)).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0) = (fiberIncl f 1).app (op ⦋0⦌) c₂ from
            yonedaEquiv_symm_app_zero _]
          exact fiberIncl_app_proj f 1 c₂
      have hk := hVert k
      rw [← hm] at hk
      exact stdSimplex.obj₀Equiv.symm.injective hk
    fin_cases j
    · exact absurd rfl hj
    · exact hTriBase uEdge (SSet.Edge.id _) uEdge σ₃
    · exact hTriBase φ (a₁.map (fiberIncl f 1)) uEdge σ₁
    · exact hTriBase φ (a₂.map (fiberIncl f 1)) uEdge σ₂
  have sq : CommSq hMap (horn 3 (0 : Fin 4)).ι f baseSimplex := ⟨by
    apply horn.hom_ext'
    intro j hj
    rw [← Category.assoc, hCompat.ι_desc, ← Category.assoc, horn.ι_ι]
    exact hFaceBase j hj⟩
  have hInit : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge 1 ≫ hMap =
      SSet.yonedaEquiv.symm φ.edge := by
    rw [firstOuterHornInitialEdge_one, Category.assoc, hCompat.ι_desc]
    change stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm σ₂.simplex = _
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, σ₂.d₂]
  obtain ⟨l⟩ := ((isCocartesianEdge_iff_hasLift_firstOuterHorn f _).1 hφ 1 sq hInit).exists_lift
  let missing := stdSimplex.δ (0 : Fin 4) ≫ l.l
  have hFace (j : Fin 4) (hj : j ≠ 0) : stdSimplex.δ j ≫ l.l = faces j hj := by
    have hfac : (horn 3 (0 : Fin 4)).ι ≫ l.l = hMap := l.fac_left
    rw [← horn.ι_ι (0 : Fin 4) j hj, Category.assoc, hfac]
    exact hCompat.ι_desc j hj
  have hm0 : stdSimplex.δ (0 : Fin 3) ≫ missing =
      SSet.yonedaEquiv.symm (SSet.Edge.id ((fiberIncl f 1).app (op ⦋0⦌) c')).edge := by
    change stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) ≫ l.l = _
    have hEq : (stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) : (Δ[1] : SSet.{u}) ⟶ Δ[3]) =
        stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) := by
      change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
      congr 1
    rw [← Category.assoc, hEq, Category.assoc, hFace 1 (by decide)]
    change stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm σ₃.simplex = _
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, σ₃.d₀]
    rfl
  have hm1 : stdSimplex.δ (1 : Fin 3) ≫ missing =
      SSet.yonedaEquiv.symm (a₁.map (fiberIncl f 1)).edge := by
    change stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) ≫ l.l = _
    have hEq : (stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) : (Δ[1] : SSet.{u}) ⟶ Δ[3]) =
        stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) := by
      change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
      congr 1; ext i : 3; fin_cases i <;> decide
    rw [← Category.assoc, hEq, Category.assoc, hFace 2 (by decide)]
    change stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm σ₁.simplex = _
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, σ₁.d₀]
  have hm2 : stdSimplex.δ (2 : Fin 3) ≫ missing =
      SSet.yonedaEquiv.symm (a₂.map (fiberIncl f 1)).edge := by
    change stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) ≫ l.l = _
    have hEq : (stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) : (Δ[1] : SSet.{u}) ⟶ Δ[3]) =
        stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) := by
      change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
      congr 1; ext i : 3; fin_cases i <;> decide
    rw [← Category.assoc, hEq, Category.assoc, hFace 3 (by decide)]
    change stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm σ₂.simplex = _
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, σ₂.d₀]
  have cMiss : SSet.Edge.CompStruct (a₂.map (fiberIncl f 1))
      (SSet.Edge.id ((fiberIncl f 1).app (op ⦋0⦌) c')) (a₁.map (fiberIncl f 1)) :=
    { simplex := SSet.yonedaEquiv missing
      d₂ := by change M.δ 2 _ = _; rw [← stdSimplex.yonedaEquiv_δ_comp, hm2, Equiv.apply_symm_apply]; rfl
      d₀ := by change M.δ 0 _ = _; rw [← stdSimplex.yonedaEquiv_δ_comp, hm0, Equiv.apply_symm_apply]; rfl
      d₁ := by change M.δ 1 _ = _; rw [← stdSimplex.yonedaEquiv_δ_comp, hm1, Equiv.apply_symm_apply]; rfl }
  have hMapEq : (SSet.mapHomotopyCategory (fiberIncl f 1)).map (SSet.HomotopyCategory.homMk a₁) =
      (SSet.mapHomotopyCategory (fiberIncl f 1)).map (SSet.HomotopyCategory.homMk a₂) := by
    rw [SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk]
    have hc := SSet.HomotopyCategory.homMk_comp_homMk cMiss
    rw [SSet.HomotopyCategory.homMk_id, Category.comp_id] at hc
    exact hc.symm
  exact (fiberIncl_mapHomotopyCategory_full_faithful f 1).2.map_injective hMapEq

private theorem isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first
    {C D : SSet.{u}} [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    (σ : (Δ[2] : SSet.{u}) ⟶ C)
    (hf : IsCocartesianEdge p (stdSimplex.δ (2 : Fin 3) ≫ σ)) :
    IsCocartesianEdge p (stdSimplex.δ (0 : Fin 3) ≫ σ) ↔
      IsCocartesianEdge p (stdSimplex.δ (1 : Fin 3) ≫ σ) := by
  let : D.op.Quasicategory := quasicategory_op
  let : InnerFibration (SSet.opFunctor.map p) :=
    (SSet.innerFibration_iff _).2
      ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations p).1
        (SSet.mem_innerFibrations p))
  let σOp : (Δ[2] : SSet.{u}) ⟶ C.op := (stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map σ
  have hFace (k : Fin 3) :
      stdSimplex.δ k ≫ σOp =
        LeanFormalizations.Quasicategories.opEdgeMap (stdSimplex.δ k.rev ≫ σ) := by
    dsimp only [σOp, LeanFormalizations.Quasicategories.opEdgeMap]
    rw [← Category.assoc, CategoryTheory.Functor.map_comp, ← Category.assoc]
    congr 1
    rw [Iso.comp_inv_eq, Category.assoc]
    apply SSet.yonedaEquiv.injective
    ext j
    fin_cases k <;> fin_cases j <;> rfl
  have hProp := isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last
    (SSet.opFunctor.map p) σOp (by rw [hFace 0]; exact hf)
  rw [hFace 2, hFace 1] at hProp
  exact hProp

private theorem isIso_homMk_iff_isCocartesianEdge_and_isIso_homMk_map
    {C D : SSet.{u}} [D.Quasicategory] (p : C ⟶ D) [InnerFibration p]
    {x y : C _⦋0⦌} (e : C.Edge x y) :
    IsIso (SSet.HomotopyCategory.homMk e) ↔
      IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge) ∧
        IsIso (SSet.HomotopyCategory.homMk (e.map p)) := by
  let : C.Quasicategory := quasicategory_of_innerFibration p
  let : D.op.Quasicategory := quasicategory_op
  let : C.op.Quasicategory := quasicategory_op
  let : InnerFibration (SSet.opFunctor.map p) :=
    (SSet.innerFibration_iff _).2
      ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations p).1
        (SSet.mem_innerFibrations p))
  let opEdge (X : SSet.{u}) {a b : X _⦋0⦌} (g : X.Edge a b) :
      X.op.Edge (SSet.opObjEquiv.symm b) (SSet.opObjEquiv.symm a) :=
    SSet.Edge.mk (SSet.opObjEquiv.symm g.edge)
      (by
        rw [SSet.op_δ, Equiv.apply_symm_apply]
        exact congrArg SSet.opObjEquiv.symm g.tgt_eq)
      (by
        rw [SSet.op_δ, Equiv.apply_symm_apply]
        exact congrArg SSet.opObjEquiv.symm g.src_eq)
  have hOpIso (X : SSet.{u}) [X.Quasicategory] {a b : X _⦋0⦌} (g : X.Edge a b) :
      IsIso (SSet.HomotopyCategory.homMk g) ↔
        IsIso (SSet.HomotopyCategory.homMk (opEdge X g)) := by
    let : X.op.Quasicategory := quasicategory_op
    rw [isIso_homMk_iff_nonempty_invStruct, isIso_homMk_iff_nonempty_invStruct]
    constructor
    · rintro ⟨inv⟩
      refine ⟨{
        inv := opEdge X inv.inv
        homInvId :=
          { simplex := SSet.opObjEquiv.symm inv.invHomId.simplex
            d₂ := by
              change X.op.δ 2 (SSet.opObjEquiv.symm inv.invHomId.simplex) = _
              rw [SSet.op_δ, Equiv.apply_symm_apply]
              exact congrArg SSet.opObjEquiv.symm inv.invHomId.d₀
            d₀ := by
              change X.op.δ 0 (SSet.opObjEquiv.symm inv.invHomId.simplex) = _
              rw [SSet.op_δ, Equiv.apply_symm_apply]
              exact congrArg SSet.opObjEquiv.symm inv.invHomId.d₂
            d₁ := by
              change X.op.δ 1 (SSet.opObjEquiv.symm inv.invHomId.simplex) =
                X.op.σ 0 (SSet.opObjEquiv.symm b)
              rw [SSet.op_δ, SSet.op_σ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
              exact congrArg SSet.opObjEquiv.symm inv.invHomId.d₁ }
        invHomId :=
          { simplex := SSet.opObjEquiv.symm inv.homInvId.simplex
            d₂ := by
              change X.op.δ 2 (SSet.opObjEquiv.symm inv.homInvId.simplex) = _
              rw [SSet.op_δ, Equiv.apply_symm_apply]
              exact congrArg SSet.opObjEquiv.symm inv.homInvId.d₀
            d₀ := by
              change X.op.δ 0 (SSet.opObjEquiv.symm inv.homInvId.simplex) = _
              rw [SSet.op_δ, Equiv.apply_symm_apply]
              exact congrArg SSet.opObjEquiv.symm inv.homInvId.d₂
            d₁ := by
              change X.op.δ 1 (SSet.opObjEquiv.symm inv.homInvId.simplex) =
                X.op.σ 0 (SSet.opObjEquiv.symm a)
              rw [SSet.op_δ, SSet.op_σ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
              exact congrArg SSet.opObjEquiv.symm inv.homInvId.d₁ } }⟩
    · rintro ⟨inv⟩
      let gInv : X.Edge b a :=
        SSet.Edge.mk (SSet.opObjEquiv inv.inv.edge)
          (by
            rw [SSet.δ_opObjEquiv]
            exact (congrArg SSet.opObjEquiv inv.inv.tgt_eq).trans (Equiv.apply_symm_apply _ _))
          (by
            rw [SSet.δ_opObjEquiv]
            exact (congrArg SSet.opObjEquiv inv.inv.src_eq).trans (Equiv.apply_symm_apply _ _))
      refine ⟨{
        inv := gInv
        homInvId :=
          { simplex := SSet.opObjEquiv inv.invHomId.simplex
            d₂ := by
              change X.δ 2 (SSet.opObjEquiv inv.invHomId.simplex) = _
              rw [SSet.δ_opObjEquiv]
              exact (congrArg SSet.opObjEquiv inv.invHomId.d₀).trans (Equiv.apply_symm_apply _ _)
            d₀ := by
              change X.δ 0 (SSet.opObjEquiv inv.invHomId.simplex) = _
              rw [SSet.δ_opObjEquiv]
              exact (congrArg SSet.opObjEquiv inv.invHomId.d₂).trans (Equiv.apply_symm_apply _ _)
            d₁ := by
              change X.δ 1 (SSet.opObjEquiv inv.invHomId.simplex) = X.σ 0 a
              rw [SSet.δ_opObjEquiv]
              have h := congrArg SSet.opObjEquiv inv.invHomId.d₁
              change SSet.opObjEquiv (X.op.δ 1 inv.invHomId.simplex) =
                SSet.opObjEquiv (X.op.σ 0 (SSet.opObjEquiv.symm a)) at h
              rw [SSet.op_σ, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
              exact h }
        invHomId :=
          { simplex := SSet.opObjEquiv inv.homInvId.simplex
            d₂ := by
              change X.δ 2 (SSet.opObjEquiv inv.homInvId.simplex) = _
              rw [SSet.δ_opObjEquiv]
              exact (congrArg SSet.opObjEquiv inv.homInvId.d₀).trans (Equiv.apply_symm_apply _ _)
            d₀ := by
              change X.δ 0 (SSet.opObjEquiv inv.homInvId.simplex) = _
              rw [SSet.δ_opObjEquiv]
              exact (congrArg SSet.opObjEquiv inv.homInvId.d₂).trans (Equiv.apply_symm_apply _ _)
            d₁ := by
              change X.δ 1 (SSet.opObjEquiv inv.homInvId.simplex) = X.σ 0 b
              rw [SSet.δ_opObjEquiv]
              have h := congrArg SSet.opObjEquiv inv.homInvId.d₁
              change SSet.opObjEquiv (X.op.δ 1 inv.homInvId.simplex) =
                SSet.opObjEquiv (X.op.σ 0 (SSet.opObjEquiv.symm b)) at h
              rw [SSet.op_σ, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
              exact h } }⟩
  have hMain := isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (SSet.opFunctor.map p)
    (opEdge C e)
  rw [hOpIso C e, hOpIso D (e.map p)]
  refine hMain.trans ?_
  have hCartEq : IsPCartesianEdge (SSet.opFunctor.map p) (SSet.yonedaEquiv.symm (opEdge C e).edge) ↔
      IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge) := by
    have hY : SSet.yonedaEquiv.symm (opEdge C e).edge =
        LeanFormalizations.Quasicategories.opEdgeMap (SSet.yonedaEquiv.symm e.edge) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      dsimp only [opEdge, LeanFormalizations.Quasicategories.opEdgeMap]
      rw [SSet.yonedaEquiv_comp]
      change SSet.opObjEquiv.symm e.edge =
        (SSet.opFunctor.map (SSet.yonedaEquiv.symm e.edge)).app (op ⦋1⦌) _
      rw [SSet.opFunctor_map]
      congr 1
      have hId1 : SSet.opObjEquiv (SSet.yonedaEquiv (stdSimplex.opIso ⦋1⦌).inv) =
          SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) := by
        ext i; fin_cases i <;> rfl
      rw [hId1]
      exact (SSet.yonedaEquiv.apply_symm_apply e.edge).symm
    rw [hY]
    rfl
  have hMapEq : ((opEdge C e).map (SSet.opFunctor.map p)).edge = (opEdge D (e.map p)).edge := by
    change (SSet.opFunctor.map p).app (op ⦋1⦌) (SSet.opObjEquiv.symm e.edge) = _
    rw [SSet.opFunctor_map, Equiv.apply_symm_apply]
    rfl
  rw [hCartEq, isIso_homMk_iff_of_edge_eq ((opEdge C e).map (SSet.opFunctor.map p))
    (opEdge D (e.map p)) hMapEq]

private theorem isCocartesianEdge_iff_isIso_factor (f : M ⟶ (Δ[1] : SSet.{u})) [InnerFibration f]
    {d : (correspondenceFiber f 0) _⦋0⦌} {c c' : (correspondenceFiber f 1) _⦋0⦌}
    (φ : M.Edge ((fiberIncl f 0).app (op ⦋0⦌) d) ((fiberIncl f 1).app (op ⦋0⦌) c))
    (hφ : IsCocartesianEdge f (SSet.yonedaEquiv.symm φ.edge))
    (w : M.Edge ((fiberIncl f 0).app (op ⦋0⦌) d) ((fiberIncl f 1).app (op ⦋0⦌) c'))
    {v : SSet.HomotopyCategory.mk c ⟶ SSet.HomotopyCategory.mk c'}
    (hv : SSet.HomotopyCategory.homMk φ ≫ (SSet.mapHomotopyCategory (fiberIncl f 1)).map v =
      SSet.HomotopyCategory.homMk w) :
    IsCocartesianEdge f (SSet.yonedaEquiv.symm w.edge) ↔ IsIso v := by
  let : M.Quasicategory := quasicategory_of_innerFibration f
  let : (correspondenceFiber f 1).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd f (SSet.const (stdSimplex.obj₀Equiv.symm 1)))
  obtain ⟨g, rfl⟩ := exists_homMk v
  rw [SSet.mapHomotopyCategory_map_homMk] at hv
  obtain ⟨σ⟩ := exists_compStruct_of_homMk_comp φ (g.map (fiberIncl f 1)) w hv
  have hTri : IsCocartesianEdge f (SSet.yonedaEquiv.symm (g.map (fiberIncl f 1)).edge) ↔
      IsCocartesianEdge f (SSet.yonedaEquiv.symm w.edge) := by
    have h0 : stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm σ.simplex =
        SSet.yonedaEquiv.symm (g.map (fiberIncl f 1)).edge := by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₀]
    have h1 : stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm σ.simplex =
        SSet.yonedaEquiv.symm w.edge := by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₁]
    have h2 : stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm σ.simplex =
        SSet.yonedaEquiv.symm φ.edge := by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₂]
    have hProp := isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first f
      (SSet.yonedaEquiv.symm σ.simplex) (h2.symm ▸ hφ)
    rwa [h0, h1] at hProp
  have hIsoBase : IsIso (SSet.HomotopyCategory.homMk ((g.map (fiberIncl f 1)).map f)) := by
    have hConst : ((g.map (fiberIncl f 1)).map f).edge =
        (SSet.Edge.id (stdSimplex.obj₀Equiv.symm (1 : Fin 2))).edge := by
      have hC := fiberIncl_edge_over_const f 1 (g.map (fiberIncl f 1))
      have hY := congrArg SSet.yonedaEquiv hC
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hY
      exact hY.trans (by ext k; rfl)
    have hIff := isIso_homMk_iff_of_edge_eq ((g.map (fiberIncl f 1)).map f)
      (SSet.Edge.id (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) hConst
    rw [hIff, SSet.HomotopyCategory.homMk_id]
    infer_instance
  have hVert : IsCocartesianEdge f (SSet.yonedaEquiv.symm (g.map (fiberIncl f 1)).edge) ↔
      IsIso (SSet.HomotopyCategory.homMk (g.map (fiberIncl f 1))) := by
    rw [isIso_homMk_iff_isCocartesianEdge_and_isIso_homMk_map f (g.map (fiberIncl f 1))]
    exact (and_iff_left hIsoBase).symm
  have hFF := fiberIncl_mapHomotopyCategory_full_faithful f 1
  let : (SSet.mapHomotopyCategory (fiberIncl f 1)).Full := hFF.1
  let : (SSet.mapHomotopyCategory (fiberIncl f 1)).Faithful := hFF.2
  have hRefl : IsIso (SSet.HomotopyCategory.homMk (g.map (fiberIncl f 1))) ↔
      IsIso (SSet.HomotopyCategory.homMk g) := by
    rw [← SSet.mapHomotopyCategory_map_homMk]
    exact ⟨fun h ↦ @isIso_of_fully_faithful _ _ _ _ (SSet.mapHomotopyCategory (fiberIncl f 1)) _ _ _ _ _ h,
      fun h ↦ Functor.map_isIso (SSet.mapHomotopyCategory (fiberIncl f 1)) (SSet.HomotopyCategory.homMk g)⟩
  exact hTri.symm.trans (hVert.trans hRefl)

/-! #### Chosen Cartesian and coCartesian lifts and homotopy-category functors -/

private structure ChosenCartesianLift {f : M ⟶ (Δ[1] : SSet.{u})}
    (c : (correspondenceFiber f 1) _⦋0⦌) where
  source : (correspondenceFiber f 0) _⦋0⦌
  edge : M.Edge ((fiberIncl f 0).app (op ⦋0⦌) source) ((fiberIncl f 1).app (op ⦋0⦌) c)
  isCartesian : IsCartesianEdge f (SSet.yonedaEquiv.symm edge.edge)

private def chooseCartesianLift {f : M ⟶ (Δ[1] : SSet.{u})} (hf : IsCartesianFibration f)
    (c : (correspondenceFiber f 1) _⦋0⦌) : ChosenCartesianLift (f := f) c := by
  have hy : SSet.yonedaEquiv.symm ((fiberIncl f 1).app (op ⦋0⦌) c) ≫ f =
      stdSimplex.δ (0 : Fin 2) ≫ 𝟙 (Δ[1] : SSet.{u}) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Category.comp_id,
      fiberIncl_app_proj f 1 c, yonedaEquiv_stdSimplex_δ_zero]
  let hLift := hf.2 (𝟙 (Δ[1] : SSet.{u}))
    (SSet.yonedaEquiv.symm ((fiberIncl f 1).app (op ⦋0⦌) c)) hy
  let eMap : (Δ[1] : SSet.{u}) ⟶ M := Classical.choose hLift
  have heSpec := Classical.choose_spec hLift
  let src0 : (Δ[0] : SSet.{u}) ⟶ correspondenceFiber f 0 :=
    pullback.lift (stdSimplex.δ (1 : Fin 2) ≫ eMap) (𝟙 (Δ[0] : SSet.{u})) (by
      rw [Category.assoc, heSpec.2.1, Category.comp_id, Category.id_comp]
      apply SSet.yonedaEquiv.injective
      exact yonedaEquiv_stdSimplex_δ_one)
  let d : (correspondenceFiber f 0) _⦋0⦌ := SSet.yonedaEquiv src0
  have hd : (fiberIncl f 0).app (op ⦋0⦌) d = M.δ 1 (SSet.yonedaEquiv eMap) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← SSet.yonedaEquiv_comp]
    congr 1
    exact pullback.lift_fst _ _ _
  have hc : (fiberIncl f 1).app (op ⦋0⦌) c = M.δ 0 (SSet.yonedaEquiv eMap) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, heSpec.1, Equiv.apply_symm_apply]
  refine ⟨d, SSet.Edge.mk (SSet.yonedaEquiv eMap) hd.symm hc.symm, ?_⟩
  change IsCartesianEdge f (SSet.yonedaEquiv.symm (SSet.yonedaEquiv eMap))
  rw [Equiv.symm_apply_apply]
  exact heSpec.2.2

/-- **HTT Remark 7.3.1.3.** Given a Cartesian fibration `f : M ⟶ Δ¹`, the associated functor
`q_* : hC ⥤ hD` on homotopy categories from the fiber over `1` to the fiber over `0`. -/
def cartesianFunctor {f : M ⟶ (Δ[1] : SSet.{u})} (hf : IsCartesianFibration f) :
    (correspondenceFiber f 1).HomotopyCategory ⥤
      (correspondenceFiber f 0).HomotopyCategory where
  obj c := SSet.HomotopyCategory.mk
    (chooseCartesianLift hf (SSet.HomotopyCategory.objEquiv c)).source
  map {c₁ c₂} g := by
    let : InnerFibration f := hf.innerFibration
    exact (exists_factor_cartesian f
      (chooseCartesianLift hf (SSet.HomotopyCategory.objEquiv c₂)).edge
      (chooseCartesianLift hf (SSet.HomotopyCategory.objEquiv c₂)).isCartesian
      (SSet.HomotopyCategory.homMk
        (chooseCartesianLift hf (SSet.HomotopyCategory.objEquiv c₁)).edge ≫
        (SSet.mapHomotopyCategory (fiberIncl f 1)).map g)).choose
  map_id c := by
    let : InnerFibration f := hf.innerFibration
    apply unique_factor_cartesian f
      (chooseCartesianLift hf (SSet.HomotopyCategory.objEquiv c)).edge
      (chooseCartesianLift hf (SSet.HomotopyCategory.objEquiv c)).isCartesian
    have h1 := (exists_factor_cartesian f
      (chooseCartesianLift hf (SSet.HomotopyCategory.objEquiv c)).edge
      (chooseCartesianLift hf (SSet.HomotopyCategory.objEquiv c)).isCartesian
      (SSet.HomotopyCategory.homMk
        (chooseCartesianLift hf (SSet.HomotopyCategory.objEquiv c)).edge ≫
        (SSet.mapHomotopyCategory (fiberIncl f 1)).map (𝟙 c))).choose_spec
    exact h1.trans ((congrArg (_ ≫ ·) ((SSet.mapHomotopyCategory (fiberIncl f 1)).map_id c)).trans
      ((Category.comp_id _).trans ((Category.id_comp _).symm.trans
        (congrArg (· ≫ _) ((SSet.mapHomotopyCategory (fiberIncl f 0)).map_id
          (SSet.HomotopyCategory.mk
            (chooseCartesianLift hf (SSet.HomotopyCategory.objEquiv c)).source)).symm))))
  map_comp {c₁ c₂ c₃} g₁ g₂ := by
    let : InnerFibration f := hf.innerFibration
    apply unique_factor_cartesian f
      (chooseCartesianLift hf (SSet.HomotopyCategory.objEquiv c₃)).edge
      (chooseCartesianLift hf (SSet.HomotopyCategory.objEquiv c₃)).isCartesian
    have h12 := (exists_factor_cartesian f
      (chooseCartesianLift hf (SSet.HomotopyCategory.objEquiv c₂)).edge
      (chooseCartesianLift hf (SSet.HomotopyCategory.objEquiv c₂)).isCartesian
      (SSet.HomotopyCategory.homMk
        (chooseCartesianLift hf (SSet.HomotopyCategory.objEquiv c₁)).edge ≫
        (SSet.mapHomotopyCategory (fiberIncl f 1)).map g₁)).choose_spec
    have h23 := (exists_factor_cartesian f
      (chooseCartesianLift hf (SSet.HomotopyCategory.objEquiv c₃)).edge
      (chooseCartesianLift hf (SSet.HomotopyCategory.objEquiv c₃)).isCartesian
      (SSet.HomotopyCategory.homMk
        (chooseCartesianLift hf (SSet.HomotopyCategory.objEquiv c₂)).edge ≫
        (SSet.mapHomotopyCategory (fiberIncl f 1)).map g₂)).choose_spec
    have h13 := (exists_factor_cartesian f
      (chooseCartesianLift hf (SSet.HomotopyCategory.objEquiv c₃)).edge
      (chooseCartesianLift hf (SSet.HomotopyCategory.objEquiv c₃)).isCartesian
      (SSet.HomotopyCategory.homMk
        (chooseCartesianLift hf (SSet.HomotopyCategory.objEquiv c₁)).edge ≫
        (SSet.mapHomotopyCategory (fiberIncl f 1)).map (g₁ ≫ g₂))).choose_spec
    exact h13.trans
      ((congrArg (_ ≫ ·) ((SSet.mapHomotopyCategory (fiberIncl f 1)).map_comp g₁ g₂)).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) h12.symm).trans
            ((Category.assoc _ _ _).trans
              ((congrArg (_ ≫ ·) h23.symm).trans
                ((Category.assoc _ _ _).symm.trans
                  (congrArg (· ≫ _)
                    ((SSet.mapHomotopyCategory (fiberIncl f 0)).map_comp _ _).symm)))))))

private theorem cartesianFunctor_map_spec {f : M ⟶ (Δ[1] : SSet.{u})}
    (hf : IsCartesianFibration f)
    {c₁ c₂ : (correspondenceFiber f 1).HomotopyCategory} (g : c₁ ⟶ c₂) :
    (SSet.mapHomotopyCategory (fiberIncl f 0)).map ((cartesianFunctor hf).map g) ≫
        SSet.HomotopyCategory.homMk
          (chooseCartesianLift hf (SSet.HomotopyCategory.objEquiv c₂)).edge =
      SSet.HomotopyCategory.homMk
          (chooseCartesianLift hf (SSet.HomotopyCategory.objEquiv c₁)).edge ≫
        (SSet.mapHomotopyCategory (fiberIncl f 1)).map g := by
  let : InnerFibration f := hf.innerFibration
  exact (exists_factor_cartesian f
    (chooseCartesianLift hf (SSet.HomotopyCategory.objEquiv c₂)).edge
    (chooseCartesianLift hf (SSet.HomotopyCategory.objEquiv c₂)).isCartesian _).choose_spec

private theorem lift_vertex_to_fiber (f : M ⟶ (Δ[1] : SSet.{u})) (i : Fin 2)
    (x : M _⦋0⦌) (hx : f.app (op ⦋0⦌) x = stdSimplex.obj₀Equiv.symm i) :
    ∃ x' : (correspondenceFiber f i) _⦋0⦌, (fiberIncl f i).app (op ⦋0⦌) x' = x := by
  let m : (Δ[0] : SSet.{u}) ⟶ correspondenceFiber f i :=
    pullback.lift (SSet.yonedaEquiv.symm x) (𝟙 _) (by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Category.id_comp]
      exact hx.trans (by rfl))
  refine ⟨SSet.yonedaEquiv m, ?_⟩
  rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

private theorem homMk_reendpoint {X : SSet.{u}} {x y x' y' : X _⦋0⦌}
    (px : x' = x) (py : y' = y) (g : X.Edge x y) :
    eqToHom (congrArg SSet.HomotopyCategory.mk px) ≫ SSet.HomotopyCategory.homMk g ≫
        eqToHom (congrArg SSet.HomotopyCategory.mk py.symm) =
      SSet.HomotopyCategory.homMk (SSet.Edge.mk g.edge (g.src_eq.trans px.symm)
        (g.tgt_eq.trans py.symm)) := by
  cases px; cases py
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact congrArg SSet.HomotopyCategory.homMk (SSet.Edge.ext rfl)

private theorem eqToHom_comp_cancel {X : Type*} [Category X] {p q r s t w : X}
    (a₁ : p ⟶ q) (f₁ : q ⟶ r) (h : r = s) (f₂ : r ⟶ t) (a₂ : t ⟶ w) :
    (a₁ ≫ f₁ ≫ eqToHom h) ≫ (eqToHom h.symm ≫ f₂ ≫ a₂) = a₁ ≫ (f₁ ≫ f₂) ≫ a₂ := by
  subst h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc]

private theorem fiberMap_mapHomotopyCategory_comm (f : M ⟶ (Δ[1] : SSet.{u})) (P : M' ⟶ M)
    (i : Fin 2) {x y : (correspondenceFiber (P ≫ f) i).HomotopyCategory} (u : x ⟶ y) :
    (SSet.mapHomotopyCategory (fiberIncl f i)).map
        ((SSet.mapHomotopyCategory (fiberMap f P i)).map u) =
      eqToHom (congrArg SSet.HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P i) (op ⦋0⦌))
          (SSet.HomotopyCategory.objEquiv x))) ≫
        (SSet.mapHomotopyCategory P).map ((SSet.mapHomotopyCategory (fiberIncl (P ≫ f) i)).map u) ≫
        eqToHom (congrArg SSet.HomotopyCategory.mk
          (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P i) (op ⦋0⦌))
            (SSet.HomotopyCategory.objEquiv y)).symm) := by
  induction u using SSet.HomotopyCategory.hom_rec with
  | @homMk a b e =>
      have hEdge : ((e.map (fiberIncl (P ≫ f) i)).map P).edge =
          ((e.map (fiberMap f P i)).map (fiberIncl f i)).edge :=
        (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P i) (op ⦋1⦌))
          e.edge).symm
      have hRe := homMk_reendpoint
        (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P i) (op ⦋0⦌)) a)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P i) (op ⦋0⦌)) b)
        ((e.map (fiberIncl (P ≫ f) i)).map P)
      have hEq :
          SSet.Edge.mk ((e.map (fiberIncl (P ≫ f) i)).map P).edge
            (((e.map (fiberIncl (P ≫ f) i)).map P).src_eq.trans
              (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P i) (op ⦋0⦌)) a).symm)
            (((e.map (fiberIncl (P ≫ f) i)).map P).tgt_eq.trans
              (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P i) (op ⦋0⦌)) b).symm) =
          (e.map (fiberMap f P i)).map (fiberIncl f i) :=
        SSet.Edge.ext hEdge
      exact (hRe.trans (congrArg SSet.HomotopyCategory.homMk hEq)).symm
  | @comp a b c u₁ u₂ hu₁ hu₂ =>
      have hL :
          (SSet.mapHomotopyCategory (fiberIncl f i)).map
              ((SSet.mapHomotopyCategory (fiberMap f P i)).map (u₁ ≫ u₂)) =
            (SSet.mapHomotopyCategory (fiberIncl f i)).map
                ((SSet.mapHomotopyCategory (fiberMap f P i)).map u₁) ≫
              (SSet.mapHomotopyCategory (fiberIncl f i)).map
                ((SSet.mapHomotopyCategory (fiberMap f P i)).map u₂) :=
        (congrArg (SSet.mapHomotopyCategory (fiberIncl f i)).map
          ((SSet.mapHomotopyCategory (fiberMap f P i)).map_comp u₁ u₂)).trans
          ((SSet.mapHomotopyCategory (fiberIncl f i)).map_comp _ _)
      have hR :
          (SSet.mapHomotopyCategory P).map
              ((SSet.mapHomotopyCategory (fiberIncl (P ≫ f) i)).map (u₁ ≫ u₂)) =
            (SSet.mapHomotopyCategory P).map
                ((SSet.mapHomotopyCategory (fiberIncl (P ≫ f) i)).map u₁) ≫
              (SSet.mapHomotopyCategory P).map
                ((SSet.mapHomotopyCategory (fiberIncl (P ≫ f) i)).map u₂) :=
        (congrArg (SSet.mapHomotopyCategory P).map
          ((SSet.mapHomotopyCategory (fiberIncl (P ≫ f) i)).map_comp u₁ u₂)).trans
          ((SSet.mapHomotopyCategory P).map_comp _ _)
      have hEqA := congrArg SSet.HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P i) (op ⦋0⦌))
          (SSet.HomotopyCategory.objEquiv a))
      have hEqB := congrArg SSet.HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P i) (op ⦋0⦌))
          (SSet.HomotopyCategory.objEquiv b))
      have hEqC := congrArg SSet.HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P i) (op ⦋0⦌))
          (SSet.HomotopyCategory.objEquiv c))
      have hCanc := eqToHom_comp_cancel (eqToHom hEqA)
        ((SSet.mapHomotopyCategory P).map ((SSet.mapHomotopyCategory (fiberIncl (P ≫ f) i)).map u₁))
        hEqB.symm
        ((SSet.mapHomotopyCategory P).map ((SSet.mapHomotopyCategory (fiberIncl (P ≫ f) i)).map u₂))
        (eqToHom hEqC.symm)
      exact hL.trans ((congrArg (· ≫ _) hu₁).trans ((congrArg (_ ≫ ·) hu₂).trans
        (hCanc.trans (congrArg (fun k ↦ eqToHom hEqA ≫ k ≫ eqToHom hEqC.symm) hR.symm))))

private theorem fiberMap_left_comp_edge (f : M ⟶ (Δ[1] : SSet.{u})) (P : M' ⟶ M)
    {d₁' d₂' : (correspondenceFiber (P ≫ f) 0) _⦋0⦌} {c' : (correspondenceFiber (P ≫ f) 1) _⦋0⦌}
    (u : SSet.HomotopyCategory.mk d₁' ⟶ SSet.HomotopyCategory.mk d₂')
    (e' : M'.Edge ((fiberIncl (P ≫ f) 0).app (op ⦋0⦌) d₂')
      ((fiberIncl (P ≫ f) 1).app (op ⦋0⦌) c')) :
    (SSet.mapHomotopyCategory (fiberIncl f 0)).map
        ((SSet.mapHomotopyCategory (fiberMap f P 0)).map u) ≫
      SSet.HomotopyCategory.homMk
        (SSet.Edge.mk (e'.map P).edge
          ((e'.map P).src_eq.trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P 0) (op ⦋0⦌)) d₂').symm)
          ((e'.map P).tgt_eq.trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P 1) (op ⦋0⦌)) c').symm)) =
      eqToHom (congrArg SSet.HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P 0) (op ⦋0⦌)) d₁')) ≫
      ((SSet.mapHomotopyCategory P).map ((SSet.mapHomotopyCategory (fiberIncl (P ≫ f) 0)).map u) ≫
        (SSet.mapHomotopyCategory P).map (SSet.HomotopyCategory.homMk e')) ≫
      eqToHom (congrArg SSet.HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P 1) (op ⦋0⦌)) c').symm) := by
  have h1 := fiberMap_mapHomotopyCategory_comm f P 0 u
  have h2 := (homMk_reendpoint
    (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P 0) (op ⦋0⦌)) d₂')
    (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P 1) (op ⦋0⦌)) c')
    (e'.map P)).symm
  exact (congrArg (· ≫ _) h1).trans ((congrArg (_ ≫ ·) h2).trans
    (eqToHom_comp_cancel _ _
      (congrArg SSet.HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P 0) (op ⦋0⦌)) d₂').symm)
      _ _))

private theorem fiberMap_right_comp_edge (f : M ⟶ (Δ[1] : SSet.{u})) (P : M' ⟶ M)
    {d' : (correspondenceFiber (P ≫ f) 0) _⦋0⦌} {c₁' c₂' : (correspondenceFiber (P ≫ f) 1) _⦋0⦌}
    (e' : M'.Edge ((fiberIncl (P ≫ f) 0).app (op ⦋0⦌) d')
      ((fiberIncl (P ≫ f) 1).app (op ⦋0⦌) c₁'))
    (u : SSet.HomotopyCategory.mk c₁' ⟶ SSet.HomotopyCategory.mk c₂') :
    SSet.HomotopyCategory.homMk
        (SSet.Edge.mk (e'.map P).edge
          ((e'.map P).src_eq.trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P 0) (op ⦋0⦌)) d').symm)
          ((e'.map P).tgt_eq.trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P 1) (op ⦋0⦌)) c₁').symm)) ≫
      (SSet.mapHomotopyCategory (fiberIncl f 1)).map
        ((SSet.mapHomotopyCategory (fiberMap f P 1)).map u) =
      eqToHom (congrArg SSet.HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P 0) (op ⦋0⦌)) d')) ≫
      ((SSet.mapHomotopyCategory P).map (SSet.HomotopyCategory.homMk e') ≫
        (SSet.mapHomotopyCategory P).map ((SSet.mapHomotopyCategory (fiberIncl (P ≫ f) 1)).map u)) ≫
      eqToHom (congrArg SSet.HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P 1) (op ⦋0⦌)) c₂').symm) := by
  have h1 := (homMk_reendpoint
    (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P 0) (op ⦋0⦌)) d')
    (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P 1) (op ⦋0⦌)) c₁')
    (e'.map P)).symm
  have h2 := fiberMap_mapHomotopyCategory_comm f P 1 u
  exact (congrArg (· ≫ _) h1).trans ((congrArg (_ ≫ ·) h2).trans
    (eqToHom_comp_cancel _ _
      (congrArg SSet.HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P 1) (op ⦋0⦌)) c₁').symm)
      _ _))

private def correspondenceComparisonApp {f : M ⟶ (Δ[1] : SSet.{u})} {P : M' ⟶ M}
    (hf : IsCartesianFibration f) (hfP : IsCartesianFibration (P ≫ f))
    (c' : (correspondenceFiber (P ≫ f) 1).HomotopyCategory) :
    (cartesianFunctor hfP ⋙ SSet.mapHomotopyCategory (fiberMap f P 0)).obj c' ⟶
      (SSet.mapHomotopyCategory (fiberMap f P 1) ⋙ cartesianFunctor hf).obj c' := by
  let : InnerFibration f := hf.innerFibration
  let e' := (chooseCartesianLift hfP (SSet.HomotopyCategory.objEquiv c')).edge
  let e := (chooseCartesianLift hf
    ((fiberMap f P 1).app (op ⦋0⦌) (SSet.HomotopyCategory.objEquiv c'))).edge
  have hSrc : P.app (op ⦋0⦌) ((fiberIncl (P ≫ f) 0).app (op ⦋0⦌)
      (chooseCartesianLift hfP (SSet.HomotopyCategory.objEquiv c')).source) =
      (fiberIncl f 0).app (op ⦋0⦌) ((fiberMap f P 0).app (op ⦋0⦌)
        (chooseCartesianLift hfP (SSet.HomotopyCategory.objEquiv c')).source) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P 0) (op ⦋0⦌)) _).symm
  have hTgt : P.app (op ⦋0⦌) ((fiberIncl (P ≫ f) 1).app (op ⦋0⦌)
      (SSet.HomotopyCategory.objEquiv c')) =
      (fiberIncl f 1).app (op ⦋0⦌) ((fiberMap f P 1).app (op ⦋0⦌)
        (SSet.HomotopyCategory.objEquiv c')) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P 1) (op ⦋0⦌)) _).symm
  let Pe' : M.Edge ((fiberIncl f 0).app (op ⦋0⦌) ((fiberMap f P 0).app (op ⦋0⦌)
      (chooseCartesianLift hfP (SSet.HomotopyCategory.objEquiv c')).source))
      ((fiberIncl f 1).app (op ⦋0⦌) ((fiberMap f P 1).app (op ⦋0⦌)
        (SSet.HomotopyCategory.objEquiv c'))) :=
    SSet.Edge.mk (e'.map P).edge ((e'.map P).src_eq.trans hSrc) ((e'.map P).tgt_eq.trans hTgt)
  exact (exists_factor_cartesian f e
    (chooseCartesianLift hf
      ((fiberMap f P 1).app (op ⦋0⦌) (SSet.HomotopyCategory.objEquiv c'))).isCartesian
    (SSet.HomotopyCategory.homMk Pe')).choose

private theorem correspondenceComparisonApp_spec {f : M ⟶ (Δ[1] : SSet.{u})} {P : M' ⟶ M}
    (hf : IsCartesianFibration f) (hfP : IsCartesianFibration (P ≫ f))
    (c' : (correspondenceFiber (P ≫ f) 1).HomotopyCategory) :
    (SSet.mapHomotopyCategory (fiberIncl f 0)).map (correspondenceComparisonApp hf hfP c') ≫
      SSet.HomotopyCategory.homMk
        (chooseCartesianLift hf
          ((fiberMap f P 1).app (op ⦋0⦌) (SSet.HomotopyCategory.objEquiv c'))).edge =
      SSet.HomotopyCategory.homMk
        (SSet.Edge.mk
          ((chooseCartesianLift hfP (SSet.HomotopyCategory.objEquiv c')).edge.map P).edge
          (((chooseCartesianLift hfP (SSet.HomotopyCategory.objEquiv c')).edge.map P).src_eq.trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P 0) (op ⦋0⦌)) _).symm)
          (((chooseCartesianLift hfP (SSet.HomotopyCategory.objEquiv c')).edge.map P).tgt_eq.trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P 1) (op ⦋0⦌)) _).symm)) := by
  let : InnerFibration f := hf.innerFibration
  exact (exists_factor_cartesian f _
    (chooseCartesianLift hf
      ((fiberMap f P 1).app (op ⦋0⦌) (SSet.HomotopyCategory.objEquiv c'))).isCartesian _).choose_spec

/-- **HTT Remark 7.3.1.3.** Given `M' ⟶[P] M ⟶[f] Δ¹` with `f` and `P ≫ f` Cartesian fibrations,
the canonical natural transformation `α : q'_* ⋙ h(p_*) ⟶ h(p'_*) ⋙ q_*` on homotopy categories. -/
def correspondenceComparison {f : M ⟶ (Δ[1] : SSet.{u})} {P : M' ⟶ M}
    (hf : IsCartesianFibration f) (hfP : IsCartesianFibration (P ≫ f)) :
    cartesianFunctor hfP ⋙ SSet.mapHomotopyCategory (fiberMap f P 0) ⟶
      SSet.mapHomotopyCategory (fiberMap f P 1) ⋙ cartesianFunctor hf where
  app c' := correspondenceComparisonApp hf hfP c'
  naturality c₁' c₂' g := by
    let : InnerFibration f := hf.innerFibration
    let : InnerFibration (P ≫ f) := hfP.innerFibration
    apply unique_factor_cartesian f
      (chooseCartesianLift hf
        ((fiberMap f P 1).app (op ⦋0⦌) (SSet.HomotopyCategory.objEquiv c₂'))).edge
      (chooseCartesianLift hf
        ((fiberMap f P 1).app (op ⦋0⦌) (SSet.HomotopyCategory.objEquiv c₂'))).isCartesian
    have hSpec' :
        (SSet.mapHomotopyCategory P).map
            ((SSet.mapHomotopyCategory (fiberIncl (P ≫ f) 0)).map ((cartesianFunctor hfP).map g)) ≫
          (SSet.mapHomotopyCategory P).map
            (SSet.HomotopyCategory.homMk
              (chooseCartesianLift hfP (SSet.HomotopyCategory.objEquiv c₂')).edge) =
          (SSet.mapHomotopyCategory P).map
            (SSet.HomotopyCategory.homMk
              (chooseCartesianLift hfP (SSet.HomotopyCategory.objEquiv c₁')).edge) ≫
          (SSet.mapHomotopyCategory P).map
            ((SSet.mapHomotopyCategory (fiberIncl (P ≫ f) 1)).map g) :=
      ((SSet.mapHomotopyCategory P).map_comp _ _).symm.trans
        ((congrArg (SSet.mapHomotopyCategory P).map (cartesianFunctor_map_spec hfP g)).trans
          ((SSet.mapHomotopyCategory P).map_comp _ _))
    have hLHS :=
      (congrArg (· ≫ _) ((SSet.mapHomotopyCategory (fiberIncl f 0)).map_comp
        ((SSet.mapHomotopyCategory (fiberMap f P 0)).map ((cartesianFunctor hfP).map g))
        (correspondenceComparisonApp hf hfP c₂'))).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (correspondenceComparisonApp_spec hf hfP c₂')))
    have hRHS :=
      (congrArg (· ≫ _) ((SSet.mapHomotopyCategory (fiberIncl f 0)).map_comp
        (correspondenceComparisonApp hf hfP c₁')
        ((cartesianFunctor hf).map ((SSet.mapHomotopyCategory (fiberMap f P 1)).map g)))).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (cartesianFunctor_map_spec hf
              ((SSet.mapHomotopyCategory (fiberMap f P 1)).map g))).trans
            ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ _) (correspondenceComparisonApp_spec hf hfP c₁')))))
    have hMidL := fiberMap_left_comp_edge f P ((cartesianFunctor hfP).map g)
      (chooseCartesianLift hfP (SSet.HomotopyCategory.objEquiv c₂')).edge
    have hMidR := fiberMap_right_comp_edge f P
      (chooseCartesianLift hfP (SSet.HomotopyCategory.objEquiv c₁')).edge g
    exact hLHS.trans (hMidL.trans ((congrArg (fun x ↦ _ ≫ x ≫ _) hSpec').trans (hMidR.symm.trans hRHS.symm)))

private theorem correspondenceComparison_app_spec {f : M ⟶ (Δ[1] : SSet.{u})} {P : M' ⟶ M}
    (hf : IsCartesianFibration f) (hfP : IsCartesianFibration (P ≫ f))
    (c' : (correspondenceFiber (P ≫ f) 1).HomotopyCategory) :
    (SSet.mapHomotopyCategory (fiberIncl f 0)).map
        ((correspondenceComparison hf hfP).app c') ≫
      SSet.HomotopyCategory.homMk
        (chooseCartesianLift hf
          ((fiberMap f P 1).app (op ⦋0⦌) (SSet.HomotopyCategory.objEquiv c'))).edge =
      SSet.HomotopyCategory.homMk
        (SSet.Edge.mk
          ((chooseCartesianLift hfP (SSet.HomotopyCategory.objEquiv c')).edge.map P).edge
          (((chooseCartesianLift hfP (SSet.HomotopyCategory.objEquiv c')).edge.map P).src_eq.trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P 0) (op ⦋0⦌)) _).symm)
          (((chooseCartesianLift hfP (SSet.HomotopyCategory.objEquiv c')).edge.map P).tgt_eq.trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P 1) (op ⦋0⦌)) _).symm)) :=
  correspondenceComparisonApp_spec hf hfP c'

/-- **HTT Remark 7.3.1.3 (first half).** The canonical natural transformation
`α : q'_* ⋙ h(p_*) ⟶ h(p'_*) ⋙ q_*` is a natural isomorphism if and only if `P` carries
`(P ≫ f)`-Cartesian edges of `M'` to `f`-Cartesian edges of `M`. -/
theorem isIso_correspondenceComparison_iff_preserves_cartesian
    {f : M ⟶ (Δ[1] : SSet.{u})} {P : M' ⟶ M}
    (hf : IsCartesianFibration f) (hfP : IsCartesianFibration (P ≫ f)) :
    IsIso (correspondenceComparison hf hfP) ↔
      ∀ e' : (Δ[1] : SSet.{u}) ⟶ M', IsCartesianEdge (P ≫ f) e' → IsCartesianEdge f (e' ≫ P) := by
  let : InnerFibration f := hf.innerFibration
  let : InnerFibration (P ≫ f) := hfP.innerFibration
  let : M.Quasicategory := quasicategory_of_innerFibration f
  let : M'.Quasicategory := quasicategory_of_innerFibration (P ≫ f)
  rw [NatTrans.isIso_iff_isIso_app]
  constructor
  · intro hIso e' he'
    rcases stdSimplex1_edge_cases (e' ≫ P ≫ f) with hId | ⟨i, hConst⟩
    · have hSrc : (P ≫ f).app (op ⦋0⦌) (M'.δ 1 (SSet.yonedaEquiv e')) =
          stdSimplex.obj₀Equiv.symm 0 := by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← SSet.yonedaEquiv_comp, Category.assoc, hId,
          Category.comp_id]
        exact yonedaEquiv_stdSimplex_δ_one
      have hTgt : (P ≫ f).app (op ⦋0⦌) (M'.δ 0 (SSet.yonedaEquiv e')) =
          stdSimplex.obj₀Equiv.symm 1 := by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← SSet.yonedaEquiv_comp, Category.assoc, hId,
          Category.comp_id]
        exact yonedaEquiv_stdSimplex_δ_zero
      obtain ⟨d', hd'⟩ := lift_vertex_to_fiber (P ≫ f) 0 _ hSrc
      obtain ⟨c', hc'⟩ := lift_vertex_to_fiber (P ≫ f) 1 _ hTgt
      let eEdge : M'.Edge ((fiberIncl (P ≫ f) 0).app (op ⦋0⦌) d')
          ((fiberIncl (P ≫ f) 1).app (op ⦋0⦌) c') :=
        SSet.Edge.mk (SSet.yonedaEquiv e') hd'.symm hc'.symm
      have heEdge : IsCartesianEdge (P ≫ f) (SSet.yonedaEquiv.symm eEdge.edge) := by
        change IsCartesianEdge (P ≫ f) (SSet.yonedaEquiv.symm (SSet.yonedaEquiv e'))
        rw [Equiv.symm_apply_apply]
        exact he'
      obtain ⟨v', hv'⟩ := exists_factor_cartesian (P ≫ f)
        (chooseCartesianLift hfP c').edge (chooseCartesianLift hfP c').isCartesian
        (SSet.HomotopyCategory.homMk eEdge)
      have hv'Iso : IsIso v' := (isCartesianEdge_iff_isIso_factor (P ≫ f)
        (chooseCartesianLift hfP c').edge (chooseCartesianLift hfP c').isCartesian eEdge hv').1 heEdge
      have hPeChosen : IsCartesianEdge f
          (SSet.yonedaEquiv.symm ((chooseCartesianLift hfP c').edge.map P).edge) := by
        have h := (isCartesianEdge_iff_isIso_factor f
          (chooseCartesianLift hf ((fiberMap f P 1).app (op ⦋0⦌) c')).edge
          (chooseCartesianLift hf ((fiberMap f P 1).app (op ⦋0⦌) c')).isCartesian
          (SSet.Edge.mk ((chooseCartesianLift hfP c').edge.map P).edge
            (((chooseCartesianLift hfP c').edge.map P).src_eq.trans
              (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P 0) (op ⦋0⦌)) _).symm)
            (((chooseCartesianLift hfP c').edge.map P).tgt_eq.trans
              (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P 1) (op ⦋0⦌)) _).symm))
          (correspondenceComparison_app_spec hf hfP (SSet.HomotopyCategory.mk c'))).2
          (hIso (SSet.HomotopyCategory.mk c'))
        exact h
      -- Now use `v'` (an iso in `D'`) and `α` (an iso in `D`) to factor `e' ≫ P` through the
      -- chosen `f`-Cartesian lift at `fiberMap f P 1 c'`.
      have hComp0 : SSet.mapHomotopyCategory (fiberMap f P 0) ⋙
          SSet.mapHomotopyCategory (fiberIncl f 0) =
          SSet.mapHomotopyCategory (fiberIncl (P ≫ f) 0) ⋙ SSet.mapHomotopyCategory P := by
        rw [← mapHomotopyCategory_comp_eq, ← mapHomotopyCategory_comp_eq, fiberMap_comp_fst]
      let PeEdge : M.Edge ((fiberIncl f 0).app (op ⦋0⦌) ((fiberMap f P 0).app (op ⦋0⦌) d'))
          ((fiberIncl f 1).app (op ⦋0⦌) ((fiberMap f P 1).app (op ⦋0⦌) c')) :=
        SSet.Edge.mk (eEdge.map P).edge
          ((eEdge.map P).src_eq.trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P 0) (op ⦋0⦌)) d').symm)
          ((eEdge.map P).tgt_eq.trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P 1) (op ⦋0⦌)) c').symm)
      have hFactor :
          (SSet.mapHomotopyCategory (fiberIncl f 0)).map
              ((SSet.mapHomotopyCategory (fiberMap f P 0)).map v' ≫
                (correspondenceComparison hf hfP).app (SSet.HomotopyCategory.mk c')) ≫
            SSet.HomotopyCategory.homMk
              (chooseCartesianLift hf ((fiberMap f P 1).app (op ⦋0⦌) c')).edge =
          SSet.HomotopyCategory.homMk PeEdge := by
        have hStep1 := (congrArg (· ≫ _)
          ((SSet.mapHomotopyCategory (fiberIncl f 0)).map_comp
            ((SSet.mapHomotopyCategory (fiberMap f P 0)).map v')
            ((correspondenceComparison hf hfP).app (SSet.HomotopyCategory.mk c')))).trans
          ((Category.assoc _ _ _).trans
            (congrArg (_ ≫ ·) (correspondenceComparison_app_spec hf hfP (SSet.HomotopyCategory.mk c'))))
        refine hStep1.trans ?_
        have hPv' :
            (SSet.mapHomotopyCategory P).map ((SSet.mapHomotopyCategory (fiberIncl (P ≫ f) 0)).map v') ≫
              (SSet.mapHomotopyCategory P).map (SSet.HomotopyCategory.homMk (chooseCartesianLift hfP c').edge) =
              (SSet.mapHomotopyCategory P).map (SSet.HomotopyCategory.homMk eEdge) :=
          ((SSet.mapHomotopyCategory P).map_comp _ _).symm.trans
            (congrArg (SSet.mapHomotopyCategory P).map hv')
        exact (fiberMap_left_comp_edge f P v' (chooseCartesianLift hfP c').edge).trans
          ((congrArg (fun x ↦ _ ≫ x ≫ _) hPv').trans
            (homMk_reendpoint
              (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P 0) (op ⦋0⦌)) d')
              (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P 1) (op ⦋0⦌)) c')
              (eEdge.map P)))
      have hIsoComp : IsIso ((SSet.mapHomotopyCategory (fiberMap f P 0)).map v' ≫
          (correspondenceComparison hf hfP).app (SSet.HomotopyCategory.mk c')) := by
        have h1 : IsIso ((SSet.mapHomotopyCategory (fiberMap f P 0)).map v') :=
          Functor.map_isIso _ v'
        have h2 : IsIso ((correspondenceComparison hf hfP).app (SSet.HomotopyCategory.mk c')) :=
          hIso (SSet.HomotopyCategory.mk c')
        exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2
      have hRes := (isCartesianEdge_iff_isIso_factor f
        (chooseCartesianLift hf ((fiberMap f P 1).app (op ⦋0⦌) c')).edge
        (chooseCartesianLift hf ((fiberMap f P 1).app (op ⦋0⦌) c')).isCartesian
        PeEdge hFactor).2 hIsoComp
      have hEqEdge : SSet.yonedaEquiv.symm PeEdge.edge = e' ≫ P := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
        rfl
      rwa [hEqEdge] at hRes
    · -- `e'` lies over a degenerate edge `const i`: Cartesian ↔ iso in `hM'`, preserved by `P`!
      let eEdge := SSet.Edge.mk' (SSet.yonedaEquiv e')
      have hBaseIso' : IsIso (SSet.HomotopyCategory.homMk (eEdge.map (P ≫ f))) := by
        have hE : (eEdge.map (P ≫ f)).edge =
            (SSet.Edge.id (stdSimplex.obj₀Equiv.symm i)).edge := by
          have hY := congrArg SSet.yonedaEquiv hConst
          rw [SSet.yonedaEquiv_comp] at hY
          exact hY.trans (by ext k; rfl)
        rw [isIso_homMk_iff_of_edge_eq _ (SSet.Edge.id (stdSimplex.obj₀Equiv.symm i)) hE,
          SSet.HomotopyCategory.homMk_id]
        infer_instance
      have heIso' : IsIso (SSet.HomotopyCategory.homMk eEdge) :=
        (isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (P ≫ f) eEdge).2
          ⟨by simpa only [eEdge, SSet.Edge.mk'_edge, Equiv.symm_apply_apply] using he', hBaseIso'⟩
      have heIso : IsIso (SSet.HomotopyCategory.homMk (eEdge.map P)) :=
        Functor.map_isIso (SSet.mapHomotopyCategory P) (SSet.HomotopyCategory.homMk eEdge)
      have hCart := ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map f (eEdge.map P)).1
        heIso).1
      have hEqEdge : SSet.yonedaEquiv.symm (eEdge.map P).edge = e' ≫ P := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
        rfl
      rwa [hEqEdge] at hCart
  · intro hPres c'
    have hPeCart : IsCartesianEdge f
        (SSet.yonedaEquiv.symm
          ((chooseCartesianLift hfP (SSet.HomotopyCategory.objEquiv c')).edge.map P).edge) := by
      have h := hPres _ (chooseCartesianLift hfP (SSet.HomotopyCategory.objEquiv c')).isCartesian
      have hEq : SSet.yonedaEquiv.symm
          ((chooseCartesianLift hfP (SSet.HomotopyCategory.objEquiv c')).edge.map P).edge =
          SSet.yonedaEquiv.symm
            (chooseCartesianLift hfP (SSet.HomotopyCategory.objEquiv c')).edge.edge ≫ P := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rfl
      rwa [hEq]
    exact (isCartesianEdge_iff_isIso_factor f
      (chooseCartesianLift hf ((fiberMap f P 1).app (op ⦋0⦌) (SSet.HomotopyCategory.objEquiv c'))).edge
      (chooseCartesianLift hf ((fiberMap f P 1).app (op ⦋0⦌) (SSet.HomotopyCategory.objEquiv c'))).isCartesian
      _ (correspondenceComparison_app_spec hf hfP c')).1 hPeCart

/-- When `P` preserves Cartesian edges, `correspondenceComparison hf hfP` upgrades to a natural
isomorphism `q'_* ⋙ h(p_*) ≅ h(p'_*) ⋙ q_*`. -/
def correspondenceNatIso {f : M ⟶ (Δ[1] : SSet.{u})} {P : M' ⟶ M}
    (hf : IsCartesianFibration f) (hfP : IsCartesianFibration (P ≫ f))
    (hPres : ∀ e' : (Δ[1] : SSet.{u}) ⟶ M',
      IsCartesianEdge (P ≫ f) e' → IsCartesianEdge f (e' ≫ P)) :
    cartesianFunctor hfP ⋙ SSet.mapHomotopyCategory (fiberMap f P 0) ≅
      SSet.mapHomotopyCategory (fiberMap f P 1) ⋙ cartesianFunctor hf :=
  @asIso _ _ _ _ (correspondenceComparison hf hfP)
    ((isIso_correspondenceComparison_iff_preserves_cartesian hf hfP).2 hPres)

/-! #### CoCartesian functor, correspondence adjunction, and push-pull criterion -/

private structure ChosenCocartesianLift {f : M ⟶ (Δ[1] : SSet.{u})}
    (d : (correspondenceFiber f 0) _⦋0⦌) where
  target : (correspondenceFiber f 1) _⦋0⦌
  edge : M.Edge ((fiberIncl f 0).app (op ⦋0⦌) d) ((fiberIncl f 1).app (op ⦋0⦌) target)
  isCocartesian : IsCocartesianEdge f (SSet.yonedaEquiv.symm edge.edge)

private def chooseCocartesianLift {f : M ⟶ (Δ[1] : SSet.{u})} (hcf : IsCocartesianFibration f)
    (d : (correspondenceFiber f 0) _⦋0⦌) : ChosenCocartesianLift (f := f) d := by
  have hx : SSet.yonedaEquiv.symm ((fiberIncl f 0).app (op ⦋0⦌) d) ≫ f =
      stdSimplex.δ (1 : Fin 2) ≫ 𝟙 (Δ[1] : SSet.{u}) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Category.comp_id,
      fiberIncl_app_proj f 0 d, yonedaEquiv_stdSimplex_δ_one]
  let hLift := ((isCocartesianFibration_iff_exists_isCocartesianEdge f).1 hcf).2
    (𝟙 (Δ[1] : SSet.{u})) (SSet.yonedaEquiv.symm ((fiberIncl f 0).app (op ⦋0⦌) d)) hx
  let eMap : (Δ[1] : SSet.{u}) ⟶ M := Classical.choose hLift
  have heSpec := Classical.choose_spec hLift
  let tgt1 : (Δ[0] : SSet.{u}) ⟶ correspondenceFiber f 1 :=
    pullback.lift (stdSimplex.δ (0 : Fin 2) ≫ eMap) (𝟙 (Δ[0] : SSet.{u})) (by
      rw [Category.assoc, heSpec.2.1, Category.comp_id, Category.id_comp]
      apply SSet.yonedaEquiv.injective
      exact yonedaEquiv_stdSimplex_δ_zero)
  let c : (correspondenceFiber f 1) _⦋0⦌ := SSet.yonedaEquiv tgt1
  have hd : (fiberIncl f 0).app (op ⦋0⦌) d = M.δ 1 (SSet.yonedaEquiv eMap) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, heSpec.1, Equiv.apply_symm_apply]
  have hc : (fiberIncl f 1).app (op ⦋0⦌) c = M.δ 0 (SSet.yonedaEquiv eMap) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← SSet.yonedaEquiv_comp]
    congr 1
    exact pullback.lift_fst _ _ _
  refine ⟨c, SSet.Edge.mk (SSet.yonedaEquiv eMap) hd.symm hc.symm, ?_⟩
  change IsCocartesianEdge f (SSet.yonedaEquiv.symm (SSet.yonedaEquiv eMap))
  rw [Equiv.symm_apply_apply]
  exact heSpec.2.2

/-- **HTT Remark 7.3.1.3.** Given a coCartesian fibration `f : M ⟶ Δ¹`, the associated left adjoint
functor `q^* : hD ⥤ hC` on homotopy categories from the fiber over `0` to the fiber over `1`. -/
def cocartesianFunctor {f : M ⟶ (Δ[1] : SSet.{u})} (hcf : IsCocartesianFibration f) :
    (correspondenceFiber f 0).HomotopyCategory ⥤
      (correspondenceFiber f 1).HomotopyCategory where
  obj d := SSet.HomotopyCategory.mk
    (chooseCocartesianLift hcf (SSet.HomotopyCategory.objEquiv d)).target
  map {d₁ d₂} g := by
    let : InnerFibration f := ((isCocartesianFibration_iff_exists_isCocartesianEdge f).1 hcf).1
    exact (exists_factor_cocartesian f
      (chooseCocartesianLift hcf (SSet.HomotopyCategory.objEquiv d₁)).edge
      (chooseCocartesianLift hcf (SSet.HomotopyCategory.objEquiv d₁)).isCocartesian
      ((SSet.mapHomotopyCategory (fiberIncl f 0)).map g ≫
        SSet.HomotopyCategory.homMk
          (chooseCocartesianLift hcf (SSet.HomotopyCategory.objEquiv d₂)).edge)).choose
  map_id d := by
    let : InnerFibration f := ((isCocartesianFibration_iff_exists_isCocartesianEdge f).1 hcf).1
    apply unique_factor_cocartesian f
      (chooseCocartesianLift hcf (SSet.HomotopyCategory.objEquiv d)).edge
      (chooseCocartesianLift hcf (SSet.HomotopyCategory.objEquiv d)).isCocartesian
    have h1 := (exists_factor_cocartesian f
      (chooseCocartesianLift hcf (SSet.HomotopyCategory.objEquiv d)).edge
      (chooseCocartesianLift hcf (SSet.HomotopyCategory.objEquiv d)).isCocartesian
      ((SSet.mapHomotopyCategory (fiberIncl f 0)).map (𝟙 d) ≫
        SSet.HomotopyCategory.homMk
          (chooseCocartesianLift hcf (SSet.HomotopyCategory.objEquiv d)).edge)).choose_spec
    exact h1.trans ((congrArg (· ≫ _) ((SSet.mapHomotopyCategory (fiberIncl f 0)).map_id d)).trans
      ((Category.id_comp _).trans ((Category.comp_id _).symm.trans
        (congrArg (_ ≫ ·) ((SSet.mapHomotopyCategory (fiberIncl f 1)).map_id
          (SSet.HomotopyCategory.mk
            (chooseCocartesianLift hcf (SSet.HomotopyCategory.objEquiv d)).target)).symm))))
  map_comp {d₁ d₂ d₃} g₁ g₂ := by
    let : InnerFibration f := ((isCocartesianFibration_iff_exists_isCocartesianEdge f).1 hcf).1
    apply unique_factor_cocartesian f
      (chooseCocartesianLift hcf (SSet.HomotopyCategory.objEquiv d₁)).edge
      (chooseCocartesianLift hcf (SSet.HomotopyCategory.objEquiv d₁)).isCocartesian
    have h12 := (exists_factor_cocartesian f
      (chooseCocartesianLift hcf (SSet.HomotopyCategory.objEquiv d₁)).edge
      (chooseCocartesianLift hcf (SSet.HomotopyCategory.objEquiv d₁)).isCocartesian
      ((SSet.mapHomotopyCategory (fiberIncl f 0)).map g₁ ≫
        SSet.HomotopyCategory.homMk
          (chooseCocartesianLift hcf (SSet.HomotopyCategory.objEquiv d₂)).edge)).choose_spec
    have h23 := (exists_factor_cocartesian f
      (chooseCocartesianLift hcf (SSet.HomotopyCategory.objEquiv d₂)).edge
      (chooseCocartesianLift hcf (SSet.HomotopyCategory.objEquiv d₂)).isCocartesian
      ((SSet.mapHomotopyCategory (fiberIncl f 0)).map g₂ ≫
        SSet.HomotopyCategory.homMk
          (chooseCocartesianLift hcf (SSet.HomotopyCategory.objEquiv d₃)).edge)).choose_spec
    have h13 := (exists_factor_cocartesian f
      (chooseCocartesianLift hcf (SSet.HomotopyCategory.objEquiv d₁)).edge
      (chooseCocartesianLift hcf (SSet.HomotopyCategory.objEquiv d₁)).isCocartesian
      ((SSet.mapHomotopyCategory (fiberIncl f 0)).map (g₁ ≫ g₂) ≫
        SSet.HomotopyCategory.homMk
          (chooseCocartesianLift hcf (SSet.HomotopyCategory.objEquiv d₃)).edge)).choose_spec
    exact h13.trans
      ((congrArg (· ≫ _) ((SSet.mapHomotopyCategory (fiberIncl f 0)).map_comp g₁ g₂)).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) h23.symm).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ _) h12.symm).trans
                ((Category.assoc _ _ _).trans
                  (congrArg (_ ≫ ·)
                    ((SSet.mapHomotopyCategory (fiberIncl f 1)).map_comp _ _).symm)))))))

private theorem cocartesianFunctor_map_spec {f : M ⟶ (Δ[1] : SSet.{u})}
    (hcf : IsCocartesianFibration f)
    {d₁ d₂ : (correspondenceFiber f 0).HomotopyCategory} (g : d₁ ⟶ d₂) :
    SSet.HomotopyCategory.homMk
        (chooseCocartesianLift hcf (SSet.HomotopyCategory.objEquiv d₁)).edge ≫
      (SSet.mapHomotopyCategory (fiberIncl f 1)).map ((cocartesianFunctor hcf).map g) =
      (SSet.mapHomotopyCategory (fiberIncl f 0)).map g ≫
        SSet.HomotopyCategory.homMk
          (chooseCocartesianLift hcf (SSet.HomotopyCategory.objEquiv d₂)).edge := by
  let : InnerFibration f := ((isCocartesianFibration_iff_exists_isCocartesianEdge f).1 hcf).1
  exact (exists_factor_cocartesian f
    (chooseCocartesianLift hcf (SSet.HomotopyCategory.objEquiv d₁)).edge
    (chooseCocartesianLift hcf (SSet.HomotopyCategory.objEquiv d₁)).isCocartesian _).choose_spec

private def correspondenceUnitApp {f : M ⟶ (Δ[1] : SSet.{u})}
    (hf : IsCartesianFibration f) (hcf : IsCocartesianFibration f)
    (d : (correspondenceFiber f 0).HomotopyCategory) :
    d ⟶ (cartesianFunctor hf).obj ((cocartesianFunctor hcf).obj d) := by
  let : InnerFibration f := hf.innerFibration
  exact (exists_factor_cartesian f
    (chooseCartesianLift hf
      (chooseCocartesianLift hcf (SSet.HomotopyCategory.objEquiv d)).target).edge
    (chooseCartesianLift hf
      (chooseCocartesianLift hcf (SSet.HomotopyCategory.objEquiv d)).target).isCartesian
    (SSet.HomotopyCategory.homMk
      (chooseCocartesianLift hcf (SSet.HomotopyCategory.objEquiv d)).edge)).choose

private theorem correspondenceUnitApp_spec {f : M ⟶ (Δ[1] : SSet.{u})}
    (hf : IsCartesianFibration f) (hcf : IsCocartesianFibration f)
    (d : (correspondenceFiber f 0).HomotopyCategory) :
    (SSet.mapHomotopyCategory (fiberIncl f 0)).map (correspondenceUnitApp hf hcf d) ≫
        SSet.HomotopyCategory.homMk
          (chooseCartesianLift hf
            (chooseCocartesianLift hcf (SSet.HomotopyCategory.objEquiv d)).target).edge =
      SSet.HomotopyCategory.homMk
        (chooseCocartesianLift hcf (SSet.HomotopyCategory.objEquiv d)).edge := by
  let : InnerFibration f := hf.innerFibration
  exact (exists_factor_cartesian f _
    (chooseCartesianLift hf
      (chooseCocartesianLift hcf (SSet.HomotopyCategory.objEquiv d)).target).isCartesian _).choose_spec

private def correspondenceCounitApp {f : M ⟶ (Δ[1] : SSet.{u})}
    (hf : IsCartesianFibration f) (hcf : IsCocartesianFibration f)
    (c : (correspondenceFiber f 1).HomotopyCategory) :
    (cocartesianFunctor hcf).obj ((cartesianFunctor hf).obj c) ⟶ c := by
  let : InnerFibration f := hf.innerFibration
  exact (exists_factor_cocartesian f
    (chooseCocartesianLift hcf
      (chooseCartesianLift hf (SSet.HomotopyCategory.objEquiv c)).source).edge
    (chooseCocartesianLift hcf
      (chooseCartesianLift hf (SSet.HomotopyCategory.objEquiv c)).source).isCocartesian
    (SSet.HomotopyCategory.homMk
      (chooseCartesianLift hf (SSet.HomotopyCategory.objEquiv c)).edge)).choose

private theorem correspondenceCounitApp_spec {f : M ⟶ (Δ[1] : SSet.{u})}
    (hf : IsCartesianFibration f) (hcf : IsCocartesianFibration f)
    (c : (correspondenceFiber f 1).HomotopyCategory) :
    SSet.HomotopyCategory.homMk
        (chooseCocartesianLift hcf
          (chooseCartesianLift hf (SSet.HomotopyCategory.objEquiv c)).source).edge ≫
      (SSet.mapHomotopyCategory (fiberIncl f 1)).map (correspondenceCounitApp hf hcf c) =
      SSet.HomotopyCategory.homMk
        (chooseCartesianLift hf (SSet.HomotopyCategory.objEquiv c)).edge := by
  let : InnerFibration f := hf.innerFibration
  exact (exists_factor_cocartesian f _
    (chooseCocartesianLift hcf
      (chooseCartesianLift hf (SSet.HomotopyCategory.objEquiv c)).source).isCocartesian _).choose_spec

/-- When `f : M ⟶ Δ¹` is both a Cartesian and a coCartesian fibration, `cocartesianFunctor hcf` is
left adjoint to `cartesianFunctor hf` on homotopy categories. -/
def correspondenceAdjunction {f : M ⟶ (Δ[1] : SSet.{u})}
    (hf : IsCartesianFibration f) (hcf : IsCocartesianFibration f) :
    cocartesianFunctor hcf ⊣ cartesianFunctor hf :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun d ↦ correspondenceUnitApp hf hcf d
          naturality := fun d₁ d₂ g ↦ by
            let : InnerFibration f := hf.innerFibration
            apply unique_factor_cartesian f
              (chooseCartesianLift hf
                (chooseCocartesianLift hcf (SSet.HomotopyCategory.objEquiv d₂)).target).edge
              (chooseCartesianLift hf
                (chooseCocartesianLift hcf (SSet.HomotopyCategory.objEquiv d₂)).target).isCartesian
            dsimp only [Functor.id_map, Functor.comp_map]
            have hu1 := correspondenceUnitApp_spec hf hcf d₁
            have hu2 := correspondenceUnitApp_spec hf hcf d₂
            exact (congrArg (· ≫ _) ((SSet.mapHomotopyCategory (fiberIncl f 0)).map_comp g _)).trans
              ((Category.assoc _ _ _).trans
                ((congrArg (_ ≫ ·) hu2).trans
                  ((cocartesianFunctor_map_spec hcf g).symm.trans
                    ((congrArg (· ≫ _) hu1.symm).trans
                      ((Category.assoc _ _ _).trans
                        ((congrArg (_ ≫ ·)
                          (cartesianFunctor_map_spec hf ((cocartesianFunctor hcf).map g)).symm).trans
                          ((Category.assoc _ _ _).symm.trans
                            (congrArg (· ≫ _)
                              ((SSet.mapHomotopyCategory (fiberIncl f 0)).map_comp _ _).symm)))))))) }
      counit :=
        { app := fun c ↦ correspondenceCounitApp hf hcf c
          naturality := fun c₁ c₂ g ↦ by
            let : InnerFibration f := hf.innerFibration
            apply unique_factor_cocartesian f
              (chooseCocartesianLift hcf
                (chooseCartesianLift hf (SSet.HomotopyCategory.objEquiv c₁)).source).edge
              (chooseCocartesianLift hcf
                (chooseCartesianLift hf (SSet.HomotopyCategory.objEquiv c₁)).source).isCocartesian
            dsimp only [Functor.id_map, Functor.comp_map]
            have hv1 := correspondenceCounitApp_spec hf hcf c₁
            have hv2 := correspondenceCounitApp_spec hf hcf c₂
            have hMapC := cocartesianFunctor_map_spec hcf ((cartesianFunctor hf).map g)
            exact (congrArg (_ ≫ ·) ((SSet.mapHomotopyCategory (fiberIncl f 1)).map_comp
              ((cocartesianFunctor hcf).map ((cartesianFunctor hf).map g))
              (correspondenceCounitApp hf hcf c₂))).trans
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ _) hMapC).trans
                  ((Category.assoc _ _ _).trans
                    ((congrArg (_ ≫ ·) hv2).trans
                      ((cartesianFunctor_map_spec hf g).trans
                        ((congrArg (· ≫ _) hv1.symm).trans
                          ((Category.assoc _ _ _).trans
                            (congrArg (_ ≫ ·)
                              ((SSet.mapHomotopyCategory (fiberIncl f 1)).map_comp
                                (correspondenceCounitApp hf hcf c₁) g).symm)))))))) }
      left_triangle := by
        ext d
        let : InnerFibration f := hf.innerFibration
        apply unique_factor_cocartesian f
          (chooseCocartesianLift hcf (SSet.HomotopyCategory.objEquiv d)).edge
          (chooseCocartesianLift hcf (SSet.HomotopyCategory.objEquiv d)).isCocartesian
        have hu := correspondenceUnitApp_spec hf hcf d
        have hv := correspondenceCounitApp_spec hf hcf ((cocartesianFunctor hcf).obj d)
        have hMapU := cocartesianFunctor_map_spec hcf (correspondenceUnitApp hf hcf d)
        have hLHS :=
          (congrArg (_ ≫ ·) ((SSet.mapHomotopyCategory (fiberIncl f 1)).map_comp
            ((cocartesianFunctor hcf).map (correspondenceUnitApp hf hcf d))
            (correspondenceCounitApp hf hcf ((cocartesianFunctor hcf).obj d)))).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ _) hMapU).trans
                ((Category.assoc _ _ _).trans
                  ((congrArg (_ ≫ ·) hv).trans hu))))
        have hRHS :
            SSet.HomotopyCategory.homMk
                (chooseCocartesianLift hcf (SSet.HomotopyCategory.objEquiv d)).edge ≫
              (SSet.mapHomotopyCategory (fiberIncl f 1)).map
                (𝟙 ((cocartesianFunctor hcf).obj d)) =
              SSet.HomotopyCategory.homMk
                (chooseCocartesianLift hcf (SSet.HomotopyCategory.objEquiv d)).edge :=
          (congrArg (_ ≫ ·) ((SSet.mapHomotopyCategory (fiberIncl f 1)).map_id
            ((cocartesianFunctor hcf).obj d))).trans (Category.comp_id _)
        dsimp only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app, Functor.associator,
          Iso.refl_hom, NatTrans.id_app]
        have hSimp :
            (cocartesianFunctor hcf).map (correspondenceUnitApp hf hcf d) ≫
              𝟙 (((cocartesianFunctor hcf ⋙ cartesianFunctor hf) ⋙ cocartesianFunctor hcf).obj d) ≫
              correspondenceCounitApp hf hcf ((cocartesianFunctor hcf).obj d) =
            (cocartesianFunctor hcf).map (correspondenceUnitApp hf hcf d) ≫
              correspondenceCounitApp hf hcf ((cocartesianFunctor hcf).obj d) :=
          congrArg (_ ≫ ·) (Category.id_comp _)
        exact (congrArg (fun x : (cocartesianFunctor hcf).obj d ⟶ (cocartesianFunctor hcf).obj d ↦
            SSet.HomotopyCategory.homMk
              (chooseCocartesianLift hcf (SSet.HomotopyCategory.objEquiv d)).edge ≫
            (SSet.mapHomotopyCategory (fiberIncl f 1)).map x) hSimp).trans (hLHS.trans hRHS.symm)
      right_triangle := by
        ext c
        let : InnerFibration f := hf.innerFibration
        apply unique_factor_cartesian f
          (chooseCartesianLift hf (SSet.HomotopyCategory.objEquiv c)).edge
          (chooseCartesianLift hf (SSet.HomotopyCategory.objEquiv c)).isCartesian
        have hu := correspondenceUnitApp_spec hf hcf ((cartesianFunctor hf).obj c)
        have hv := correspondenceCounitApp_spec hf hcf c
        have hMapV := cartesianFunctor_map_spec hf (correspondenceCounitApp hf hcf c)
        have hLHS :=
          (congrArg (· ≫ _) ((SSet.mapHomotopyCategory (fiberIncl f 0)).map_comp
            (correspondenceUnitApp hf hcf ((cartesianFunctor hf).obj c))
            ((cartesianFunctor hf).map (correspondenceCounitApp hf hcf c)))).trans
            ((Category.assoc _ _ _).trans
              ((congrArg (_ ≫ ·) hMapV).trans
                ((Category.assoc _ _ _).symm.trans
                  ((congrArg (· ≫ _) hu).trans hv))))
        have hRHS :
            (SSet.mapHomotopyCategory (fiberIncl f 0)).map
                (𝟙 ((cartesianFunctor hf).obj c)) ≫
              SSet.HomotopyCategory.homMk
                (chooseCartesianLift hf (SSet.HomotopyCategory.objEquiv c)).edge =
              SSet.HomotopyCategory.homMk
                (chooseCartesianLift hf (SSet.HomotopyCategory.objEquiv c)).edge :=
          (congrArg (· ≫ _) ((SSet.mapHomotopyCategory (fiberIncl f 0)).map_id
            ((cartesianFunctor hf).obj c))).trans (Category.id_comp _)
        dsimp only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app, Functor.associator,
          Iso.refl_hom, NatTrans.id_app]
        have hSimp :
            correspondenceUnitApp hf hcf ((cartesianFunctor hf).obj c) ≫
              𝟙 (((cartesianFunctor hf ⋙ cocartesianFunctor hcf) ⋙ cartesianFunctor hf).obj c) ≫
              (cartesianFunctor hf).map (correspondenceCounitApp hf hcf c) =
            correspondenceUnitApp hf hcf ((cartesianFunctor hf).obj c) ≫
              (cartesianFunctor hf).map (correspondenceCounitApp hf hcf c) :=
          congrArg (_ ≫ ·) (Category.id_comp _)
        exact (congrArg (fun x : (cartesianFunctor hf).obj c ⟶ (cartesianFunctor hf).obj c ↦
            (SSet.mapHomotopyCategory (fiberIncl f 0)).map x ≫
            SSet.HomotopyCategory.homMk
              (chooseCartesianLift hf (SSet.HomotopyCategory.objEquiv c)).edge) hSimp).trans
          (hLHS.trans hRHS.symm) }

private theorem correspondenceAdjunction_unit_spec {f : M ⟶ (Δ[1] : SSet.{u})}
    (hf : IsCartesianFibration f) (hcf : IsCocartesianFibration f)
    (d : (correspondenceFiber f 0).HomotopyCategory) :
    (SSet.mapHomotopyCategory (fiberIncl f 0)).map ((correspondenceAdjunction hf hcf).unit.app d) ≫
        SSet.HomotopyCategory.homMk
          (chooseCartesianLift hf
            (chooseCocartesianLift hcf (SSet.HomotopyCategory.objEquiv d)).target).edge =
      SSet.HomotopyCategory.homMk
        (chooseCocartesianLift hcf (SSet.HomotopyCategory.objEquiv d)).edge :=
  correspondenceUnitApp_spec hf hcf d

private theorem correspondenceAdjunction_counit_spec {f : M ⟶ (Δ[1] : SSet.{u})}
    (hf : IsCartesianFibration f) (hcf : IsCocartesianFibration f)
    (c : (correspondenceFiber f 1).HomotopyCategory) :
    SSet.HomotopyCategory.homMk
        (chooseCocartesianLift hcf
          (chooseCartesianLift hf (SSet.HomotopyCategory.objEquiv c)).source).edge ≫
      (SSet.mapHomotopyCategory (fiberIncl f 1)).map ((correspondenceAdjunction hf hcf).counit.app c) =
      SSet.HomotopyCategory.homMk
        (chooseCartesianLift hf (SSet.HomotopyCategory.objEquiv c)).edge :=
  correspondenceCounitApp_spec hf hcf c

/-- **HTT Remark 7.3.1.3 (push-pull triangle).** In `hM`, composing the chosen `f`-coCartesian
morphism `ψ : P(d') ⟶ q^*(p_*(d'))` with the push-pull component `γ_{d'}` yields `[P(φ_{d'})]`. -/
private theorem pushPullTransformation_correspondence_spec
    {f : M ⟶ (Δ[1] : SSet.{u})} {P : M' ⟶ M}
    (hf : IsCartesianFibration f) (hfP : IsCartesianFibration (P ≫ f))
    (hcf : IsCocartesianFibration f) (hcfP : IsCocartesianFibration (P ≫ f))
    (hPres : ∀ e' : (Δ[1] : SSet.{u}) ⟶ M',
      IsCartesianEdge (P ≫ f) e' → IsCartesianEdge f (e' ≫ P))
    (d' : (correspondenceFiber (P ≫ f) 0).HomotopyCategory) :
    SSet.HomotopyCategory.homMk
        (chooseCocartesianLift hcf
          ((fiberMap f P 0).app (op ⦋0⦌) (SSet.HomotopyCategory.objEquiv d'))).edge ≫
      (SSet.mapHomotopyCategory (fiberIncl f 1)).map
        ((pushPullTransformation (correspondenceAdjunction hfP hcfP)
          (correspondenceAdjunction hf hcf)
          (correspondenceNatIso hf hfP hPres)).app d') =
      SSet.HomotopyCategory.homMk
        (SSet.Edge.mk
          ((chooseCocartesianLift hcfP (SSet.HomotopyCategory.objEquiv d')).edge.map P).edge
          (((chooseCocartesianLift hcfP (SSet.HomotopyCategory.objEquiv d')).edge.map P).src_eq.trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P 0) (op ⦋0⦌)) _).symm)
          (((chooseCocartesianLift hcfP (SSet.HomotopyCategory.objEquiv d')).edge.map P).tgt_eq.trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P 1) (op ⦋0⦌)) _).symm)) := by
  let : InnerFibration f := hf.innerFibration
  let : InnerFibration (P ≫ f) := hfP.innerFibration
  have hStep :
      SSet.HomotopyCategory.homMk
          (chooseCocartesianLift hcf
            ((fiberMap f P 0).app (op ⦋0⦌) (SSet.HomotopyCategory.objEquiv d'))).edge ≫
        (SSet.mapHomotopyCategory (fiberIncl f 1)).map
          ((pushPullTransformation (correspondenceAdjunction hfP hcfP)
            (correspondenceAdjunction hf hcf)
            (correspondenceNatIso hf hfP hPres)).app d') =
        (SSet.mapHomotopyCategory (fiberIncl f 0)).map
            ((SSet.mapHomotopyCategory (fiberMap f P 0)).map
              ((correspondenceAdjunction hfP hcfP).unit.app d')) ≫
          (SSet.mapHomotopyCategory (fiberIncl f 0)).map
            ((correspondenceComparison hf hfP).app ((cocartesianFunctor hcfP).obj d')) ≫
          SSet.HomotopyCategory.homMk
            (chooseCartesianLift hf
              ((fiberMap f P 1).app (op ⦋0⦌)
                (SSet.HomotopyCategory.objEquiv ((cocartesianFunctor hcfP).obj d')))).edge := by
    have hm1 := (SSet.mapHomotopyCategory (fiberIncl f 1)).map_comp
      ((cocartesianFunctor hcf).map ((SSet.mapHomotopyCategory (fiberMap f P 0)).map
        ((correspondenceAdjunction hfP hcfP).unit.app d')))
      ((cocartesianFunctor hcf).map ((correspondenceComparison hf hfP).app
        ((cocartesianFunctor hcfP).obj d')) ≫
        (correspondenceAdjunction hf hcf).counit.app
          ((SSet.mapHomotopyCategory (fiberMap f P 1)).obj ((cocartesianFunctor hcfP).obj d')))
    have hm2 := (SSet.mapHomotopyCategory (fiberIncl f 1)).map_comp
      ((cocartesianFunctor hcf).map ((correspondenceComparison hf hfP).app
        ((cocartesianFunctor hcfP).obj d')))
      ((correspondenceAdjunction hf hcf).counit.app
        ((SSet.mapHomotopyCategory (fiberMap f P 1)).obj ((cocartesianFunctor hcfP).obj d')))
    have hMap1 := cocartesianFunctor_map_spec hcf
      ((SSet.mapHomotopyCategory (fiberMap f P 0)).map
        ((correspondenceAdjunction hfP hcfP).unit.app d'))
    have hMap2 := cocartesianFunctor_map_spec hcf
      ((correspondenceComparison hf hfP).app ((cocartesianFunctor hcfP).obj d'))
    have hCou := correspondenceAdjunction_counit_spec hf hcf
      ((SSet.mapHomotopyCategory (fiberMap f P 1)).obj ((cocartesianFunctor hcfP).obj d'))
    exact (congrArg (_ ≫ ·) (hm1.trans (congrArg (_ ≫ ·) hm2))).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hMap1).trans
          ((Category.assoc _ _ _).trans
            (congrArg (_ ≫ ·)
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ _) hMap2).trans
                  ((Category.assoc _ _ _).trans
                    (congrArg (_ ≫ ·) hCou))))))))
  refine hStep.trans ?_
  refine (congrArg (_ ≫ ·) (correspondenceComparison_app_spec hf hfP
    ((cocartesianFunctor hcfP).obj d'))).trans ?_
  have hUnitP :
      (SSet.mapHomotopyCategory P).map
          ((SSet.mapHomotopyCategory (fiberIncl (P ≫ f) 0)).map
            ((correspondenceAdjunction hfP hcfP).unit.app d')) ≫
        (SSet.mapHomotopyCategory P).map
          (SSet.HomotopyCategory.homMk
            (chooseCartesianLift hfP
              (chooseCocartesianLift hcfP (SSet.HomotopyCategory.objEquiv d')).target).edge) =
      (SSet.mapHomotopyCategory P).map
        (SSet.HomotopyCategory.homMk
          (chooseCocartesianLift hcfP (SSet.HomotopyCategory.objEquiv d')).edge) :=
    ((SSet.mapHomotopyCategory P).map_comp _ _).symm.trans
      (congrArg (SSet.mapHomotopyCategory P).map (correspondenceAdjunction_unit_spec hfP hcfP d'))
  exact (fiberMap_left_comp_edge f P ((correspondenceAdjunction hfP hcfP).unit.app d')
      (chooseCartesianLift hfP
        (chooseCocartesianLift hcfP (SSet.HomotopyCategory.objEquiv d')).target).edge).trans
    ((congrArg (fun x ↦ _ ≫ x ≫ _) hUnitP).trans
      (homMk_reendpoint
        (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P 0) (op ⦋0⦌))
          (SSet.HomotopyCategory.objEquiv d'))
        (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P 1) (op ⦋0⦌))
          (chooseCocartesianLift hcfP (SSet.HomotopyCategory.objEquiv d')).target)
        ((chooseCocartesianLift hcfP (SSet.HomotopyCategory.objEquiv d')).edge.map P)))

/-- **HTT Remark 7.3.1.3 (second half).** Suppose `f : M ⟶ Δ¹` and `P ≫ f : M' ⟶ Δ¹` are both
Cartesian and coCartesian fibrations, and `P` preserves Cartesian edges so that the induced
homotopy-category square commutes via `correspondenceNatIso hf hfP hPres`. Left adjointability
of this commuting square holds precisely when `P` sends every `(P ≫ f)`-coCartesian edge in `M'`
to an `f`-coCartesian edge in `M`. -/
theorem isLeftAdjointable_correspondenceNatIso_iff_preserves_cocartesian
    {f : M ⟶ (Δ[1] : SSet.{u})} {P : M' ⟶ M}
    (hf : IsCartesianFibration f) (hfP : IsCartesianFibration (P ≫ f))
    (hcf : IsCocartesianFibration f) (hcfP : IsCocartesianFibration (P ≫ f))
    (hPres : ∀ e' : (Δ[1] : SSet.{u}) ⟶ M',
      IsCartesianEdge (P ≫ f) e' → IsCartesianEdge f (e' ≫ P)) :
    IsLeftAdjointable (correspondenceNatIso hf hfP hPres) ↔
      ∀ e' : (Δ[1] : SSet.{u}) ⟶ M',
        IsCocartesianEdge (P ≫ f) e' → IsCocartesianEdge f (e' ≫ P) := by
  let : InnerFibration f := hf.innerFibration
  let : InnerFibration (P ≫ f) := hfP.innerFibration
  let : M.Quasicategory := quasicategory_of_innerFibration f
  let : M'.Quasicategory := quasicategory_of_innerFibration (P ≫ f)
  rw [isLeftAdjointable_iff_isIso_pushPullTransformation
    (correspondenceAdjunction hfP hcfP) (correspondenceAdjunction hf hcf),
    NatTrans.isIso_iff_isIso_app]
  constructor
  · intro hIso e' he'
    rcases stdSimplex1_edge_cases (e' ≫ P ≫ f) with hId | ⟨i, hConst⟩
    · have hSrc : (P ≫ f).app (op ⦋0⦌) (M'.δ 1 (SSet.yonedaEquiv e')) =
          stdSimplex.obj₀Equiv.symm 0 := by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← SSet.yonedaEquiv_comp, Category.assoc, hId,
          Category.comp_id]
        exact yonedaEquiv_stdSimplex_δ_one
      have hTgt : (P ≫ f).app (op ⦋0⦌) (M'.δ 0 (SSet.yonedaEquiv e')) =
          stdSimplex.obj₀Equiv.symm 1 := by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← SSet.yonedaEquiv_comp, Category.assoc, hId,
          Category.comp_id]
        exact yonedaEquiv_stdSimplex_δ_zero
      obtain ⟨d', hd'⟩ := lift_vertex_to_fiber (P ≫ f) 0 _ hSrc
      obtain ⟨c', hc'⟩ := lift_vertex_to_fiber (P ≫ f) 1 _ hTgt
      let eEdge : M'.Edge ((fiberIncl (P ≫ f) 0).app (op ⦋0⦌) d')
          ((fiberIncl (P ≫ f) 1).app (op ⦋0⦌) c') :=
        SSet.Edge.mk (SSet.yonedaEquiv e') hd'.symm hc'.symm
      have heEdge : IsCocartesianEdge (P ≫ f) (SSet.yonedaEquiv.symm eEdge.edge) := by
        change IsCocartesianEdge (P ≫ f) (SSet.yonedaEquiv.symm (SSet.yonedaEquiv e'))
        rw [Equiv.symm_apply_apply]
        exact he'
      obtain ⟨v', hv'⟩ := exists_factor_cocartesian (P ≫ f)
        (chooseCocartesianLift hcfP d').edge (chooseCocartesianLift hcfP d').isCocartesian
        (SSet.HomotopyCategory.homMk eEdge)
      have hv'Iso : IsIso v' := (isCocartesianEdge_iff_isIso_factor (P ≫ f)
        (chooseCocartesianLift hcfP d').edge (chooseCocartesianLift hcfP d').isCocartesian
        eEdge hv').1 heEdge
      have hComp1 : SSet.mapHomotopyCategory (fiberMap f P 1) ⋙
          SSet.mapHomotopyCategory (fiberIncl f 1) =
          SSet.mapHomotopyCategory (fiberIncl (P ≫ f) 1) ⋙ SSet.mapHomotopyCategory P := by
        rw [← mapHomotopyCategory_comp_eq, ← mapHomotopyCategory_comp_eq, fiberMap_comp_fst]
      let PeEdge : M.Edge ((fiberIncl f 0).app (op ⦋0⦌) ((fiberMap f P 0).app (op ⦋0⦌) d'))
          ((fiberIncl f 1).app (op ⦋0⦌) ((fiberMap f P 1).app (op ⦋0⦌) c')) :=
        SSet.Edge.mk (eEdge.map P).edge
          ((eEdge.map P).src_eq.trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P 0) (op ⦋0⦌)) d').symm)
          ((eEdge.map P).tgt_eq.trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P 1) (op ⦋0⦌)) c').symm)
      have hFactor :
          SSet.HomotopyCategory.homMk
              (chooseCocartesianLift hcf ((fiberMap f P 0).app (op ⦋0⦌) d')).edge ≫
            (SSet.mapHomotopyCategory (fiberIncl f 1)).map
              ((pushPullTransformation (correspondenceAdjunction hfP hcfP)
                (correspondenceAdjunction hf hcf)
                (correspondenceNatIso hf hfP hPres)).app (SSet.HomotopyCategory.mk d') ≫
                (SSet.mapHomotopyCategory (fiberMap f P 1)).map v') =
          SSet.HomotopyCategory.homMk PeEdge := by
        have hStep1 :=
          (congrArg (_ ≫ ·) ((SSet.mapHomotopyCategory (fiberIncl f 1)).map_comp
            ((pushPullTransformation (correspondenceAdjunction hfP hcfP)
              (correspondenceAdjunction hf hcf)
              (correspondenceNatIso hf hfP hPres)).app (SSet.HomotopyCategory.mk d'))
            ((SSet.mapHomotopyCategory (fiberMap f P 1)).map v'))).trans
            ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ _) (pushPullTransformation_correspondence_spec hf hfP hcf hcfP hPres
                (SSet.HomotopyCategory.mk d'))))
        refine hStep1.trans ?_
        have hPv' :
            (SSet.mapHomotopyCategory P).map (SSet.HomotopyCategory.homMk (chooseCocartesianLift hcfP d').edge) ≫
              (SSet.mapHomotopyCategory P).map ((SSet.mapHomotopyCategory (fiberIncl (P ≫ f) 1)).map v') =
              (SSet.mapHomotopyCategory P).map (SSet.HomotopyCategory.homMk eEdge) :=
          ((SSet.mapHomotopyCategory P).map_comp _ _).symm.trans
            (congrArg (SSet.mapHomotopyCategory P).map hv')
        exact (fiberMap_right_comp_edge f P (chooseCocartesianLift hcfP d').edge v').trans
          ((congrArg (fun x ↦ _ ≫ x ≫ _) hPv').trans
            (homMk_reendpoint
              (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P 0) (op ⦋0⦌)) d')
              (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberMap_comp_fst f P 1) (op ⦋0⦌)) c')
              (eEdge.map P)))
      have hIsoComp : IsIso
          ((pushPullTransformation (correspondenceAdjunction hfP hcfP)
            (correspondenceAdjunction hf hcf)
            (correspondenceNatIso hf hfP hPres)).app (SSet.HomotopyCategory.mk d') ≫
            (SSet.mapHomotopyCategory (fiberMap f P 1)).map v') := by
        have h1 : IsIso ((pushPullTransformation (correspondenceAdjunction hfP hcfP)
            (correspondenceAdjunction hf hcf)
            (correspondenceNatIso hf hfP hPres)).app (SSet.HomotopyCategory.mk d')) :=
          hIso (SSet.HomotopyCategory.mk d')
        have h2 : IsIso ((SSet.mapHomotopyCategory (fiberMap f P 1)).map v') :=
          Functor.map_isIso _ v'
        exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2
      have hRes := (isCocartesianEdge_iff_isIso_factor f
        (chooseCocartesianLift hcf ((fiberMap f P 0).app (op ⦋0⦌) d')).edge
        (chooseCocartesianLift hcf ((fiberMap f P 0).app (op ⦋0⦌) d')).isCocartesian
        PeEdge hFactor).2 hIsoComp
      have hEqEdge : SSet.yonedaEquiv.symm PeEdge.edge = e' ≫ P := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
        rfl
      rwa [hEqEdge] at hRes
    · -- `e'` lies over a degenerate edge `const i`: coCartesian ↔ iso in `hM'`, preserved by `P`!
      let eEdge := SSet.Edge.mk' (SSet.yonedaEquiv e')
      have hBaseIso' : IsIso (SSet.HomotopyCategory.homMk (eEdge.map (P ≫ f))) := by
        have hE : (eEdge.map (P ≫ f)).edge =
            (SSet.Edge.id (stdSimplex.obj₀Equiv.symm i)).edge := by
          have hY := congrArg SSet.yonedaEquiv hConst
          rw [SSet.yonedaEquiv_comp] at hY
          exact hY.trans (by ext k; rfl)
        rw [isIso_homMk_iff_of_edge_eq _ (SSet.Edge.id (stdSimplex.obj₀Equiv.symm i)) hE,
          SSet.HomotopyCategory.homMk_id]
        infer_instance
      have heIso' : IsIso (SSet.HomotopyCategory.homMk eEdge) :=
        (isIso_homMk_iff_isCocartesianEdge_and_isIso_homMk_map (P ≫ f) eEdge).2
          ⟨by simpa only [eEdge, SSet.Edge.mk'_edge, Equiv.symm_apply_apply] using he', hBaseIso'⟩
      have heIso : IsIso (SSet.HomotopyCategory.homMk (eEdge.map P)) :=
        Functor.map_isIso (SSet.mapHomotopyCategory P) (SSet.HomotopyCategory.homMk eEdge)
      have hCocart := ((isIso_homMk_iff_isCocartesianEdge_and_isIso_homMk_map f (eEdge.map P)).1
        heIso).1
      have hEqEdge : SSet.yonedaEquiv.symm (eEdge.map P).edge = e' ≫ P := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
        rfl
      rwa [hEqEdge] at hCocart
  · intro hPresCocart d'
    have hPeCocart : IsCocartesianEdge f
        (SSet.yonedaEquiv.symm
          ((chooseCocartesianLift hcfP (SSet.HomotopyCategory.objEquiv d')).edge.map P).edge) := by
      have h := hPresCocart _
        (chooseCocartesianLift hcfP (SSet.HomotopyCategory.objEquiv d')).isCocartesian
      have hEq : SSet.yonedaEquiv.symm
          ((chooseCocartesianLift hcfP (SSet.HomotopyCategory.objEquiv d')).edge.map P).edge =
          SSet.yonedaEquiv.symm
            (chooseCocartesianLift hcfP (SSet.HomotopyCategory.objEquiv d')).edge.edge ≫ P := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rfl
      rwa [hEq]
    exact (isCocartesianEdge_iff_isIso_factor f
      (chooseCocartesianLift hcf
        ((fiberMap f P 0).app (op ⦋0⦌) (SSet.HomotopyCategory.objEquiv d'))).edge
      (chooseCocartesianLift hcf
        ((fiberMap f P 0).app (op ⦋0⦌) (SSet.HomotopyCategory.objEquiv d'))).isCocartesian
      _ (pushPullTransformation_correspondence_spec hf hfP hcf hcfP hPres d')).1 hPeCocart

end CorrespondenceCriterion

end

end HigherToposTheory.LeftAdjointableSquares
