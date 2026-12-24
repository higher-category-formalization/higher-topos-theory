module

import HigherToposTheory

/-! Public API regression test for HTT Notation 6.5.3.6 (`SemisimplicialObjects`) through the
Book root `HigherToposTheory`. -/

open CategoryTheory Opposite SSet HigherToposTheory
open scoped CategoryTheory.Prod Simplicial

universe u

example : Function.Bijective SemiSimplexCategory.toSimplexCategory.obj :=
  semiSimplexToSimplex_obj_bijective

example {n m : SemiSimplexCategory}
    (f : SemiSimplexCategory.toSimplexCategory.obj n ⟶
      SemiSimplexCategory.toSimplexCategory.obj m) :
    f ∈ Set.range (SemiSimplexCategory.toSimplexCategory.map (X := n) (Y := m)) ↔
      Function.Injective f.toOrderHom :=
  mem_range_toSimplexCategory_map_iff f

example {C : SSet.{u}} [C.Quasicategory] :
    (semisimplicialObjectCategory C).Quasicategory :=
  inferInstance

example {C : SSet.{u}} (U : SimplicialObjectIn C) (n : ℕ) :
    U.toSemisimplicial.degree n = U.degree n :=
  U.toSemisimplicial_degree n

example {C : SSet.{u}} (U : SemisimplicialObjectIn C) {n : ℕ} (i : Fin (n + 2)) :
    SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ U.face i = U.degree (n + 1) ∧
      SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ U.face i = U.degree n :=
  ⟨U.face_source i, U.face_target i⟩

example {C : SSet.{u}} [C.Quasicategory] (n : ℕ) (U : SimplicialObjectIn C) :
    SemiSimplexCoskeletal.IsCoskeletal n (simplexNerveOpIso.{u}.hom ≫ U) ↔
      SemiSimplexCoskeletal.IsSemiCoskeletal n
        (semiSimplexNerveOpIso.{u}.hom ≫ U.toSemisimplicial) :=
  isCoskeletal_iff_isSemiCoskeletal_toSemisimplicial n U

example {C : SSet.{u}} [C.Quasicategory]
    (q : simplicialRightCone (simplexCategoryNerve.{u}).op ⟶ C) :
    IsColimitDiagram q ↔
      IsColimitDiagram
        (simplicialJoinBifunctor.map
          (semiSimplexNerveOpInclusion.{u} ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ q) :=
  isColimitDiagram_toSemisimplicial_iff q

noncomputable example (D : Type u) [SmallCategory D] :
    nerve (SemiSimplexCategoryᵒᵖ ⥤ D) ≅ semisimplicialObjectCategory (nerve D) :=
  ordinarySemisimplicialObjectNerveIso D
