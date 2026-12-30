module

public import HigherToposTheory.Chapter2.OrdinaryCorrespondences
public import HigherToposTheory.Chapter1.ClosedSelfEnrichment
public import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
public import HigherToposTheory.Chapter3.OppositeFunctorSimplicialSets
public import HigherToposTheory.Chapter4.FullVertexImageFunctor
public import HigherToposTheory.Chapter4.PointedMappingFiberComparison
public import HigherToposTheory.Chapter5.AdjointFunctorPairings
public import HigherToposTheory.Chapter5.KappaFilteredColimitObjects
public import HigherToposTheory.Chapter5.LocallySmallFunctorQuasicategories
public import HigherToposTheory.Chapter5.PresheafColimitAdjunction
public import HigherToposTheory.Chapter5.PresheafRestrictionAdjoint
public import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
public import HigherToposTheory.Chapter5.RepresentableEvaluationFunctors
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.ComposableArrows.Basic
import HigherToposTheory.Chapter7.TensoringCorepresentedAdjunction

/-!
# Variance reversal for represented correspondences (§2.3.1, p. 98)

This module formalizes the source clarification for
[HTT §2.3.1, April 9, 2017, printed p. 98 (PDF p. 116)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=116)
(the final ordinary-category paragraph before §2.3.2, following Proposition 2.3.1.5)
together with the higher `∞`-categorical full-mapping-space receiver for small
`∞`-categories.

## Attribution

- **Ordinary-category clarification, Lean proof, and counterexample witness**:
  adapted from `@Yonoha` (Keima Akasaka),
  [Hub #3852](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3852)
  (`leftRepresentedFunctor`, `leftRepresentedFunctor_fullyFaithful`,
  `leftRepresentedFunctor_map_app`, `rightRepresentedFunctor`,
  `adjunctionOfRepresentedIso`, `representedIso_iff_adjunction`, and the
  `Discrete Unit → Fin 2` non-invertible counterexamples
  `ordinaryWitness_no_covariant_map`, `ordinaryWitness_no_covariant_functor`,
  `ordinaryWitness_source_core_not_full`).
- **Higher `∞`-categorical full-mapping-space receiver**:
  implementing the `2026-12-24` design of `@Yonoha` (Keima Akasaka),
  [Hub #3852#issuecomment-8030594838](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3852#issuecomment-8030594838)
  (`covariantYonedaEmbedding`, `inftyLeftRepresentedRow`, `inftyLeftRepresented`,
  `inftyRightRepresentedCol`, `inftyRightRepresented`, their full faithfulness on
  full functor quasicategories without passing to cores, exact evaluated variance
  reversal, replete essential image characterizations, the column-presentation
  adjunction criterion `columnRepresented_areHomotopic_iff_isQuasicategoryLeftAdjoint`,
  and the explicit fixed-vertex row/column comparison
  `areHomotopic_row_eval_column_eval`).

## Scope

1. **Ordinary categories**: For `F : C ⥤ D`, the represented correspondence
   `M_F(x, y) = (F.obj x ⟶ y)` acts contravariantly on natural transformations
   `α : F ⟶ G` via precomposition `f ↦ α.app x ≫ f`, yielding a fully faithful
   functor `(C ⥤ D)ᵒᵖ ⥤ Correspondence C D` (`leftRepresentedFunctor`) and an
   induced contravariant collage functor `Collage M_G ⥤ Collage M_F` commuting
   strictly over `[1]` (`collageMapOfNatTrans`). On `C = Discrete Unit` and
   `D = Fin 2`, the unique non-invertible arrow `0 ⟶ 1` produces a transformation
   `F₀ ⟶ F₁` with a morphism `M_{F₁} ⟶ M_{F₀}` and no morphism `M_{F₀} ⟶ M_{F₁}`
   (even up to isomorphism of images, or at the collage level over `[1]`).
2. **Small `∞`-categories**: For small quasicategories `C, D : SSet.{u}` with
   `U = SSet.uliftFunctor.{u + 1, u}` and
   `CorrespondenceSpaces C D = (ihom (U.obj (C.op ⊗ D))).obj spaces.{u}`:
   - `inftyLeftRepresented C D : U.obj (functorSimplicialSet C D).op ⟶ CorrespondenceSpaces C D`
     and `inftyRightRepresented C D : U.obj (functorSimplicialSet D C) ⟶ CorrespondenceSpaces C D`
     are `SimplicialMap.IsFullyFaithful` on the full functor quasicategories.
   - Their replete essential images are characterized respectively by rowwise
     corepresentability (`mem_essentialImage_inftyLeftRepresented_iff`) and
     columnwise representability (`mem_essentialImage_inftyRightRepresented_iff`).
   - In the column presentation, `AreHomotopic (columnLeftRepresented F) (columnRightRepresented G)`
     holds if and only if `IsQuasicategoryLeftAdjoint F G`
     (`columnRepresented_areHomotopic_iff_isQuasicategoryLeftAdjoint`).
   - On `C = Δ[0]` and `D = Δ[1]`, the non-degenerate edge `0 ⟶ 1` gives an explicit
     non-invertible transformation whose reversed image under `inftyLeftRepresented`
     is non-invertible while no covariant edge or covariant functor with the same
     objects exists (`inftyWitness_no_covariant_edge`, `inftyWitness_no_covariant_functor`).
   - Following `@Yonoha`'s scope note in `#issuecomment-8030594838`, the comparison
     between the row kernel built from `j_{D.op}` and the column kernel built from
     `j_D` is kept explicit: `areHomotopic_row_eval_column_eval` establishes the
     fixed-vertex comparison at each `x : C _⦋0⦌`, without claiming a full
     two-variable coherent equivalence of the two whole kernels.
-/

open CategoryTheory Opposite Limits MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory.OrdinaryCorrespondence
open LeanFormalizations.Quasicategories
open SSet
open scoped Simplicial MonoidalCategory

namespace HigherToposTheory.RepresentedCorrespondenceVariance

/-! ## Section 1: Ordinary represented-correspondence variance reversal -/

@[expose] public section Ordinary

universe v u w

variable (C : Type u) (D : Type w) [Category.{v} C] [Category.{v} D]

/-- The contravariant represented-correspondence embedding
`Fun(C, D)ᵒᵖ ⥤ Correspondence C D`, sending `F : C ⥤ D` to `M_F(x, y) = (F.obj x ⟶ y)`
and `α : F ⟶ G` to precomposition `M_G ⟶ M_F`. -/
def leftRepresentedFunctor : (C ⥤ D)ᵒᵖ ⥤ Correspondence C D :=
  (Functor.opUnopEquiv C D).functor ⋙
    (Functor.whiskeringRight _ _ _).obj coyoneda ⋙
    Functor.currying.functor

/-- `leftRepresentedFunctor` is fully faithful on all natural transformations with
source `(C ⥤ D)ᵒᵖ`. -/
def leftRepresentedFunctor_fullyFaithful : (leftRepresentedFunctor C D).FullyFaithful :=
  (Functor.opUnopEquiv C D).fullyFaithfulFunctor.comp
    (Coyoneda.fullyFaithful.whiskeringRight _ |>.comp Functor.currying.fullyFaithfulFunctor)

/-- On a natural transformation `α : F ⟶ G`, `leftRepresentedFunctor` reverses direction
and acts on `(x, y)` by precomposition `f ↦ α.app x ≫ f`. -/
theorem leftRepresentedFunctor_map_app {F G : C ⥤ D} (α : F ⟶ G) (x : C) (y : D)
    (f : G.obj x ⟶ y) :
    (((leftRepresentedFunctor C D).map α.op).app (op x, y)) f = α.app x ≫ f := rfl

/-- The covariant right-represented correspondence embedding
`Fun(D, C) ⥤ Correspondence C D`, sending `G : D ⥤ C` to `M^G(x, y) = (x ⟶ G.obj y)`
and `β : G ⟶ G'` to postcomposition `M^G ⟶ M^{G'}`. -/
def rightRepresentedFunctor : (D ⥤ C) ⥤ Correspondence C D :=
  (Functor.whiskeringRight D C (Cᵒᵖ ⥤ Type v)).obj yoneda ⋙
    Functor.currying.functor ⋙
    (Functor.whiskeringLeft (Cᵒᵖ × D) (D × Cᵒᵖ) (Type v)).obj (Prod.braiding Cᵒᵖ D).functor

/-- `rightRepresentedFunctor` is fully faithful on all natural transformations. -/
def rightRepresentedFunctor_fullyFaithful : (rightRepresentedFunctor C D).FullyFaithful :=
  (Yoneda.fullyFaithful.whiskeringRight _).comp
    (Functor.currying.fullyFaithfulFunctor.comp
      { preimage := fun φ =>
          { app := fun p => φ.app (p.2, p.1)
            naturality := fun {p q} f =>
              φ.naturality (X := (p.2, p.1)) (Y := (q.2, q.1)) (f.2, f.1) }
        map_preimage := fun _ => rfl
        preimage_map := fun _ => rfl })

/-- On a natural transformation `β : G ⟶ G'`, `rightRepresentedFunctor` acts covariantly
at `(x, y)` by postcomposition `l ↦ l ≫ β.app y`. -/
theorem rightRepresentedFunctor_map_app {G G' : D ⥤ C} (β : G ⟶ G') (x : C) (y : D)
    (l : x ⟶ G.obj y) :
    (((rightRepresentedFunctor C D).map β).app (op x, y)) l = l ≫ β.app y := rfl

@[simp]
theorem leftRepresentedFunctor_obj_map (F : C ⥤ D) {x x' : C} {y y' : D}
    (f : x' ⟶ x) (g : y ⟶ y') (m : F.obj x ⟶ y) :
    (((leftRepresentedFunctor C D).obj (op F)).map
      (show (op x, y) ⟶ (op x', y') from (f.op, g))) m = F.map f ≫ m ≫ g := by
  change (F.map f ≫ m) ≫ g = F.map f ≫ m ≫ g
  exact Category.assoc _ _ _

@[simp]
theorem rightRepresentedFunctor_obj_map (G : D ⥤ C) {x x' : C} {y y' : D}
    (f : x' ⟶ x) (g : y ⟶ y') (l : x ⟶ G.obj y) :
    (((rightRepresentedFunctor C D).obj G).map
      (show (op x, y) ⟶ (op x', y') from (f.op, g))) l = f ≫ l ≫ G.map g := rfl

variable {C D}

/-- A natural transformation `φ : M ⟶ N` of ordinary correspondences induces a functor
on collages that is the identity on both fibers and applies `φ` on mixed homs. -/
def collageMapOfCorrespondenceHom {M N : Correspondence C D} (φ : M ⟶ N) :
    Collage M ⥤ Collage N where
  obj x := x
  map := by
    rintro (x | x) (y | y) f
    · exact f
    · exact φ.app (op x, y) f
    · exact PEmpty.elim f
    · exact f
  map_id := by rintro (x | x) <;> rfl
  map_comp := by
    rintro (a | a) (b | b) (c | c) f g
    all_goals try exact PEmpty.elim f
    all_goals try exact PEmpty.elim g
    · rfl
    · change φ.app (op a, c) (M.map (show (op b, c) ⟶ (op a, c) from (f.op, 𝟙 c)) g) =
        N.map (show (op b, c) ⟶ (op a, c) from (f.op, 𝟙 c)) (φ.app (op b, c) g)
      exact ConcreteCategory.congr_hom
        (φ.naturality (show (op b, c) ⟶ (op a, c) from (f.op, 𝟙 c))) g
    · change φ.app (op a, c) (M.map (show (op a, b) ⟶ (op a, c) from (𝟙 (op a), g)) f) =
        N.map (show (op a, b) ⟶ (op a, c) from (𝟙 (op a), g)) (φ.app (op a, b) f)
      exact ConcreteCategory.congr_hom
        (φ.naturality (show (op a, b) ⟶ (op a, c) from (𝟙 (op a), g))) f
    · rfl

/-- The induced collage functor commutes strictly with the projection to `[1]`. -/
theorem collageMapOfCorrespondenceHom_projection {M N : Correspondence C D} (φ : M ⟶ N) :
    collageMapOfCorrespondenceHom φ ⋙ projection N = projection M :=
  Functor.hext (by rintro (x | x) <;> rfl)
    (by rintro (a | a) (b | b) _ <;> exact heq_of_eq (Subsingleton.elim _ _))

/-- A natural transformation `α : F ⟶ G` induces a functor of represented-correspondence
collages in the **opposite** direction `Collage M_G ⥤ Collage M_F` over `[1]`. -/
def collageMapOfNatTrans {F G : C ⥤ D} (α : F ⟶ G) :
    Collage ((leftRepresentedFunctor C D).obj (op G)) ⥤
      Collage ((leftRepresentedFunctor C D).obj (op F)) :=
  collageMapOfCorrespondenceHom ((leftRepresentedFunctor C D).map α.op)

/-- `collageMapOfNatTrans α` commutes strictly with the projections to `[1]`. -/
theorem collageMapOfNatTrans_projection {F G : C ⥤ D} (α : F ⟶ G) :
    collageMapOfNatTrans α ⋙ projection ((leftRepresentedFunctor C D).obj (op F)) =
      projection ((leftRepresentedFunctor C D).obj (op G)) :=
  collageMapOfCorrespondenceHom_projection _

theorem collageMapOfNatTrans_id (F : C ⥤ D) :
    collageMapOfNatTrans (𝟙 F) = 𝟭 _ := by
  refine Functor.hext (by rintro (x | x) <;> rfl) ?_
  rintro (x | x) (y | y) f
  · rfl
  · refine heq_of_eq ?_
    change 𝟙 (F.obj x) ≫ f = f
    exact @Category.id_comp D _ _ _ f
  · exact PEmpty.elim f
  · rfl

theorem collageMapOfNatTrans_comp {F G H : C ⥤ D} (α : F ⟶ G) (β : G ⟶ H) :
    collageMapOfNatTrans (α ≫ β) = collageMapOfNatTrans β ⋙ collageMapOfNatTrans α := by
  refine Functor.hext (by rintro (x | x) <;> rfl) ?_
  rintro (x | x) (y | y) f
  · rfl
  · refine heq_of_eq ?_
    change (α.app x ≫ β.app x) ≫ f = α.app x ≫ (β.app x ≫ f)
    exact Category.assoc (α.app x) (β.app x) f
  · exact PEmpty.elim f
  · rfl

variable (C D)

/-- An isomorphism `M_F ≅ M^G` of ordinary correspondences constructs an adjunction `F ⊣ G`. -/
def adjunctionOfRepresentedIso {F : C ⥤ D} {G : D ⥤ C}
    (e : (leftRepresentedFunctor C D).obj (op F) ≅ (rightRepresentedFunctor C D).obj G) :
    F ⊣ G :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun x y => (e.app (op x, y)).toEquiv
    homEquiv_naturality_left_symm := by
      intro x' x y f g
      have h := e.inv.naturality_apply (show (op x, y) ⟶ (op x', y) from (f.op, 𝟙 y)) g
      change e.inv.app (op x', y) (f ≫ g ≫ G.map (𝟙 y)) =
        (F.map f ≫ e.inv.app (op x, y) g) ≫ 𝟙 y at h
      change e.inv.app (op x', y) (f ≫ g) = F.map f ≫ e.inv.app (op x, y) g
      simpa using h
    homEquiv_naturality_right := by
      intro x y y' f g
      have h := e.hom.naturality_apply (show (op x, y) ⟶ (op x, y') from ((𝟙 x).op, g)) f
      change e.hom.app (op x, y') ((F.map (𝟙 x) ≫ f) ≫ g) =
        𝟙 x ≫ e.hom.app (op x, y) f ≫ G.map g at h
      change e.hom.app (op x, y') (f ≫ g) = e.hom.app (op x, y) f ≫ G.map g
      have e1 : (F.map (𝟙 x) ≫ f) ≫ g = f ≫ g := by rw [F.map_id, Category.id_comp]
      have e2 : 𝟙 x ≫ e.hom.app (op x, y) f ≫ G.map g = e.hom.app (op x, y) f ≫ G.map g := by
        let k : x ⟶ G.obj y := e.hom.app (op x, y) f
        change 𝟙 x ≫ k ≫ G.map g = k ≫ G.map g
        rw [Category.id_comp]
      exact (congrArg (fun k => e.hom.app (op x, y') k) e1.symm).trans (h.trans e2)
  }

/-- An adjunction `F ⊣ G` induces an explicit isomorphism `M_F ≅ M^G` of correspondences. -/
def representedIsoOfAdjunction {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) :
    (leftRepresentedFunctor C D).obj (op F) ≅ (rightRepresentedFunctor C D).obj G :=
  NatIso.ofComponents
    (fun xy => (adj.homEquiv xy.1.unop xy.2).toIso)
    (by
      rintro ⟨a, b⟩ ⟨c, d⟩ ⟨f, g⟩
      ext m
      let m' : F.obj a.unop ⟶ b := m
      change adj.homEquiv c.unop d ((F.map f.unop ≫ m') ≫ g) =
        f.unop ≫ adj.homEquiv a.unop b m' ≫ G.map g
      rw [Category.assoc, adj.homEquiv_naturality_left, adj.homEquiv_naturality_right])

/-- The adjunction criterion for ordinary correspondences: `M_F ≅ M^G` iff `F ⊣ G`. -/
theorem representedIso_iff_adjunction {F : C ⥤ D} {G : D ⥤ C} :
    Nonempty ((leftRepresentedFunctor C D).obj (op F) ≅ (rightRepresentedFunctor C D).obj G) ↔
      Nonempty (F ⊣ G) :=
  ⟨fun ⟨e⟩ => ⟨adjunctionOfRepresentedIso C D e⟩, fun ⟨a⟩ => ⟨representedIsoOfAdjunction C D a⟩⟩

/-- Given adjunctions `F ⊣ G` and `F' ⊣ G'` and a transformation `α : F ⟶ F'`, the mate
`G' ⟶ G` is `G' --(η G')--> G F G' --(G α G')--> G F' G' --(G ε')--> G`. -/
def ordinaryMate {F F' : C ⥤ D} {G G' : D ⥤ C} (a : F ⊣ G) (a' : F' ⊣ G') (α : F ⟶ F') :
    G' ⟶ G :=
  Functor.whiskerLeft G' a.unit ≫
    Functor.whiskerLeft G' (Functor.whiskerRight α G) ≫
    Functor.whiskerRight a'.counit G

/-- Under `representedIsoOfAdjunction`, the reversed correspondence map
`(leftRepresentedFunctor C D).map α.op : M_{F'} ⟶ M_F` corresponds to the mate
`ordinaryMate a a' α : G' ⟶ G` via `rightRepresentedFunctor`. -/
theorem ordinaryMate_corresponds_to_leftRepresented {F F' : C ⥤ D} {G G' : D ⥤ C}
    (a : F ⊣ G) (a' : F' ⊣ G') (α : F ⟶ F') :
    (representedIsoOfAdjunction C D a').inv ≫
      (leftRepresentedFunctor C D).map α.op ≫
      (representedIsoOfAdjunction C D a).hom =
    (rightRepresentedFunctor C D).map (ordinaryMate C D a a' α) := by
  ext ⟨x, y⟩ l
  let l' : x.unop ⟶ G'.obj y := l
  change a.homEquiv x.unop y (α.app x.unop ≫ (a'.homEquiv x.unop y).symm l') =
    l' ≫ a.unit.app (G'.obj y) ≫ G.map (α.app (G'.obj y)) ≫ G.map (a'.counit.app y)
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_counit]
  simp only [Functor.map_comp]
  have hu : l' ≫ a.unit.app (G'.obj y) = a.unit.app x.unop ≫ G.map (F.map l') :=
    a.unit.naturality l'
  rw [← Category.assoc l' (a.unit.app (G'.obj y)), hu, Category.assoc]
  congr 1
  change G.map (α.app x.unop) ≫ G.map (F'.map l') ≫ G.map (a'.counit.app y) =
    G.map (F.map l') ≫ G.map (α.app (G'.obj y)) ≫ G.map (a'.counit.app y)
  rw [← Category.assoc, ← Category.assoc, ← G.map_comp, ← G.map_comp,
    ← G.map_comp, ← G.map_comp, ← α.naturality l']

end Ordinary

/-! ## Section 2: Concrete ordinary non-invertible witness (`Discrete Unit → Fin 2`) -/

@[expose] public section OrdinaryWitness

/-- The one-object discrete category `1`. -/
abbrev OrdinaryWitnessSource := Discrete Unit

/-- The constant functor `1 ⥤ Fin 2` picking `0`. -/
abbrev ordinaryWitnessF₀ : OrdinaryWitnessSource ⥤ Fin 2 := (Functor.const _).obj 0

/-- The constant functor `1 ⥤ Fin 2` picking `1`. -/
abbrev ordinaryWitnessF₁ : OrdinaryWitnessSource ⥤ Fin 2 := (Functor.const _).obj 1

/-- The unique natural transformation `F₀ ⟶ F₁` induced by `0 ≤ 1` in `Fin 2`. -/
def ordinaryWitnessAlpha : ordinaryWitnessF₀ ⟶ ordinaryWitnessF₁ :=
  (Functor.const OrdinaryWitnessSource).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))

/-- There is no covariant morphism `M_{F₀} ⟶ M_{F₁}` in `Correspondence (Discrete Unit) (Fin 2)`. -/
theorem ordinaryWitness_no_covariant_map :
    ¬ Nonempty ((leftRepresentedFunctor OrdinaryWitnessSource (Fin 2)).obj (op ordinaryWitnessF₀) ⟶
      (leftRepresentedFunctor OrdinaryWitnessSource (Fin 2)).obj (op ordinaryWitnessF₁)) := by
  rintro ⟨h⟩
  let a : (1 : Fin 2) ⟶ 0 := h.app (op (Discrete.mk ()), (0 : Fin 2)) (𝟙 (0 : Fin 2))
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom a)

/-- The contravariant morphism `M_{F₁} ⟶ M_{F₀}` exists, given by `leftRepresentedFunctor`. -/
theorem ordinaryWitness_exists_contravariant_map :
    Nonempty ((leftRepresentedFunctor OrdinaryWitnessSource (Fin 2)).obj (op ordinaryWitnessF₁) ⟶
      (leftRepresentedFunctor OrdinaryWitnessSource (Fin 2)).obj (op ordinaryWitnessF₀)) :=
  ⟨(leftRepresentedFunctor OrdinaryWitnessSource (Fin 2)).map ordinaryWitnessAlpha.op⟩

/-- No covariant functor `(1 ⥤ [1]) ⥤ Correspondence 1 [1]` can agree with `F ↦ M_F` on
`F₀` and `F₁`, even up to isomorphism of its two images. -/
theorem ordinaryWitness_no_covariant_functor
    (H : (OrdinaryWitnessSource ⥤ Fin 2) ⥤ Correspondence OrdinaryWitnessSource (Fin 2))
    (e₀ : H.obj ordinaryWitnessF₀ ≅
      (leftRepresentedFunctor OrdinaryWitnessSource (Fin 2)).obj (op ordinaryWitnessF₀))
    (e₁ : H.obj ordinaryWitnessF₁ ≅
      (leftRepresentedFunctor OrdinaryWitnessSource (Fin 2)).obj (op ordinaryWitnessF₁)) :
    False :=
  ordinaryWitness_no_covariant_map ⟨e₀.inv ≫ H.map ordinaryWitnessAlpha ≫ e₁.hom⟩

/-- Even at the collage level over `[1]`, there is no covariant functor
`Collage M_{F₀} ⥤ Collage M_{F₁}` preserving the left object `inl ()` and right object `inr 0`. -/
theorem ordinaryWitness_no_covariant_collage_functor
    (K : Collage ((leftRepresentedFunctor OrdinaryWitnessSource (Fin 2)).obj (op ordinaryWitnessF₀)) ⥤
      Collage ((leftRepresentedFunctor OrdinaryWitnessSource (Fin 2)).obj (op ordinaryWitnessF₁)))
    (hL : K.obj (Sum.inl (Discrete.mk ())) = Sum.inl (Discrete.mk ()))
    (hR : K.obj (Sum.inr (0 : Fin 2)) = Sum.inr (0 : Fin 2)) :
    False := by
  let M₀ := (leftRepresentedFunctor OrdinaryWitnessSource (Fin 2)).obj (op ordinaryWitnessF₀)
  let M₁ := (leftRepresentedFunctor OrdinaryWitnessSource (Fin 2)).obj (op ordinaryWitnessF₁)
  let x₀ : Collage M₀ := Sum.inl (Discrete.mk ())
  let y₀ : Collage M₀ := Sum.inr (0 : Fin 2)
  let x₁ : Collage M₁ := Sum.inl (Discrete.mk ())
  let y₁ : Collage M₁ := Sum.inr (0 : Fin 2)
  let m : x₀ ⟶ y₀ := 𝟙 (0 : Fin 2)
  let km : x₁ ⟶ y₁ := eqToHom hL.symm ≫ K.map m ≫ eqToHom hR
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom (show (1 : Fin 2) ⟶ 0 from km))

/-- Taking the maximal subgroupoid (core) only on the source fails fullness: `F₁ ≇ F₀`
while a non-invertible morphism `M_{F₁} ⟶ M_{F₀}` exists. -/
theorem ordinaryWitness_source_core_not_full :
    ¬ Nonempty (ordinaryWitnessF₁ ≅ ordinaryWitnessF₀) ∧
      Nonempty ((leftRepresentedFunctor OrdinaryWitnessSource (Fin 2)).obj (op ordinaryWitnessF₁) ⟶
        (leftRepresentedFunctor OrdinaryWitnessSource (Fin 2)).obj (op ordinaryWitnessF₀)) := by
  refine ⟨?_, ordinaryWitness_exists_contravariant_map⟩
  rintro ⟨e⟩
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom (e.hom.app (Discrete.mk ())))

end OrdinaryWitness

/-! ## Section 3: Higher `∞`-categorical full-mapping-space receiver (`@Yonoha`, #3852) -/

public section HigherReceiver

universe u

noncomputable section

private theorem functionSpaceVertexEquiv_eq_yoneda_curry_fst {A C : SSet.{v}} (f : A ⟶ C) :
    SSet.functionSpaceVertexEquiv A C f = SSet.yonedaEquiv (curry (fst A (Δ[0] : SSet.{v}) ≫ f)) := by
  simp only [functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply, Iso.homCongr_apply,
    Iso.refl_hom, Category.comp_id, curry', ← curry_natural_left,
    CartesianMonoidalCategory.rightUnitor_hom]
  rw [← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst]

private theorem evalAtVertex_functionSpaceVertexEquiv {K C : SSet.{v}}
    (F : K ⟶ C) (x : K _⦋0⦌) :
    (evalAtVertex x C).app (op ⦋0⦌) (SSet.functionSpaceVertexEquiv K C F) =
      F.app (op ⦋0⦌) x := by
  have h := congrArg SSet.yonedaEquiv
    (comp_evalAtVertex x (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv K C F)))
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
  refine h.trans ?_
  have hu : uncurry (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv K C F)) =
      fst K Δ[0] ≫ F := by
    rw [functionSpaceVertexEquiv_eq_yoneda_curry_fst, Equiv.symm_apply_apply, uncurry_curry]
  rw [hu, ← Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.yonedaEquiv_comp,
    SSet.yonedaEquiv_const]

private theorem pre_comp_evalAtVertex {K L Z : SSet.{v}} (f : K ⟶ L) (x : K _⦋0⦌) :
    (pre f).app Z ≫ evalAtVertex x Z = evalAtVertex (f.app (op ⦋0⦌) x) Z := by
  have h : uncurry ((pre f).app Z) = (f ▷ ((ihom L).obj Z)) ≫ (ihom.ev L).app Z := by
    rw [← Category.id_comp ((pre f).app Z), uncurry_pre_app, uncurry_id_eq_ev]
  rw [comp_evalAtVertex, h, ← Category.id_comp (evalAtVertex (f.app (op ⦋0⦌) x) Z),
    comp_evalAtVertex, uncurry_id_eq_ev, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [SSet.const_comp]
  · simp

private theorem essentialImageProperty_comp_inv_iff {A B C : SSet.{v}}
    (f : A ⟶ B) (e : C ≅ B) (x : C _⦋0⦌) :
    essentialImageProperty (f ≫ e.inv) (HomotopyCategory.mk x) ↔
      essentialImageProperty f (HomotopyCategory.mk (e.hom.app (op ⦋0⦌) x)) := by
  constructor
  · rintro ⟨v, ⟨iso⟩⟩
    obtain ⟨a, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective v
    have hPost : f.app (op ⦋0⦌) a = e.hom.app (op ⦋0⦌) ((f ≫ e.inv).app (op ⦋0⦌) a) := by
      change _ = ((f ≫ e.inv) ≫ e.hom).app (op ⦋0⦌) a
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have iso' : HomotopyCategory.mk ((f ≫ e.inv).app (op ⦋0⦌) a) ≅ HomotopyCategory.mk x :=
      eqToIso (SSet.mapHomotopyCategory_obj_mk (f ≫ e.inv) a).symm ≪≫ iso
    refine ⟨HomotopyCategory.mk a, ⟨?_⟩⟩
    exact eqToIso (SSet.mapHomotopyCategory_obj_mk f a) ≪≫
      eqToIso (congrArg HomotopyCategory.mk hPost) ≪≫
      eqToIso (SSet.mapHomotopyCategory_obj_mk e.hom ((f ≫ e.inv).app (op ⦋0⦌) a)).symm ≪≫
      (SSet.mapHomotopyCategory e.hom).mapIso iso' ≪≫
      eqToIso (SSet.mapHomotopyCategory_obj_mk e.hom x)
  · rintro ⟨v, ⟨iso⟩⟩
    obtain ⟨a, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective v
    have hM : e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x) = x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) x
    have iso' : HomotopyCategory.mk (f.app (op ⦋0⦌) a) ≅
        HomotopyCategory.mk (e.hom.app (op ⦋0⦌) x) :=
      eqToIso (SSet.mapHomotopyCategory_obj_mk f a).symm ≪≫ iso
    refine ⟨HomotopyCategory.mk a, ⟨?_⟩⟩
    exact eqToIso (SSet.mapHomotopyCategory_obj_mk (f ≫ e.inv) a) ≪≫
      eqToIso (SSet.mapHomotopyCategory_obj_mk e.inv (f.app (op ⦋0⦌) a)).symm ≪≫
      (SSet.mapHomotopyCategory e.inv).mapIso iso' ≪≫
      eqToIso (SSet.mapHomotopyCategory_obj_mk e.inv (e.hom.app (op ⦋0⦌) x)) ≪≫
      eqToIso (congrArg HomotopyCategory.mk hM)

private def preIso {A B : SSet.{v}} (e : A ≅ B) (Z : SSet.{v}) :
    (ihom B).obj Z ≅ (ihom A).obj Z where
  hom := (pre e.hom).app Z
  inv := (pre e.inv).app Z
  hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id]; rfl
  inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id]; rfl

/-- Explicit degreewise identity isomorphism comparing `U(Aᵒᵖ)` and `(U A)ᵒᵖ` without
silently dropping the universe lift. -/
def uliftOpIso (A : SSet.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj A.op ≅ ((SSet.uliftFunctor.{u + 1, u}).obj A).op :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; rfl)

/-- The covariant Yoneda embedding `U(Dᵒᵖ) ⟶ Fun(U D, S_u)` of a small `∞`-category `D`,
obtained by transporting `printedYonedaEmbedding D.op` along `(opFunctorCompOpFunctorIso.app D).inv`. -/
def covariantYonedaEmbedding (D : SSet.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj D.op ⟶
      (ihom ((SSet.uliftFunctor.{u + 1, u}).obj D)).obj spaces.{u} :=
  printedYonedaEmbedding D.op ≫
    (pre ((SSet.uliftFunctor.{u + 1, u}).map (opFunctorCompOpFunctorIso.app D).inv)).app spaces.{u}

/-- `covariantYonedaEmbedding D` is fully faithful for every small quasicategory `D`. -/
theorem covariantYonedaEmbedding_isFullyFaithful (D : SSet.{u}) [D.Quasicategory] :
    SimplicialMap.IsFullyFaithful (covariantYonedaEmbedding D) := by
  let U := SSet.uliftFunctor.{u + 1, u}
  let : D.op.Quasicategory := quasicategory_op
  let : (U.obj D.op).Quasicategory := (quasicategory_ulift_iff D.op).2 inferInstance
  let : ((ihom (U.obj D.op.op)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (U.obj D)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let e : (ihom (U.obj D.op.op)).obj spaces.{u} ≅ (ihom (U.obj D)).obj spaces.{u} :=
    preIso (U.mapIso (opFunctorCompOpFunctorIso.app D).symm) spaces.{u}
  have he : SimplicialMap.IsFullyFaithful e.hom :=
    ((SimplicialMap.isGeometricEquivalence_iff e.hom).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences e.hom
        (categoricalEquivalences.of_isIso e.hom))).1
  exact (printedYonedaEmbedding_isFullyFaithful D.op).comp he

/-- Postcomposition `(ihom K).map` preserves full faithfulness between quasicategories
(Gepner–Haugseng–Nikolaus, Lemma 5.2; reusing the Book-local factorization via
`isCategoricalEquivalence_toFullVertexImage_iff` and
`isIso_toFullVertexImage_ihom_fullSubcategory`). -/
theorem isFullyFaithful_ihom_map {K X Y : SSet.{v}} [X.Quasicategory] [Y.Quasicategory]
    {i : X ⟶ Y} (hi : SimplicialMap.IsFullyFaithful i) :
    SimplicialMap.IsFullyFaithful ((ihom K).map i) := by
  let : (fullVertexImage i : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  have heq : categoricalEquivalences (toFullVertexImage i) :=
    ((isCategoricalEquivalence_toFullVertexImage_iff i).2 hi).categoricalEquivalences
  have h1 : categoricalEquivalences ((ihom K).map (toFullVertexImage i)) :=
    SSet.categoricalEquivalences.ihom_map heq K
  have hPost : (ihom K).map i = (ihom K).map (toFullVertexImage i) ≫
      (ihom K).map (fullVertexImage i).ι := by
    rw [← Functor.map_comp, toFullVertexImage_ι]
  rw [hPost]
  let : IsIso (toFullVertexImage ((ihom K).map (fullVertexImage i).ι)) :=
    isIso_toFullVertexImage_ihom_fullSubcategory K _
  rw [← toFullVertexImage_ι ((ihom K).map (fullVertexImage i).ι)]
  let : ((ihom K).obj X).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom K).obj (fullVertexImage i : SSet.{v})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom K).obj Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (fullVertexImage ((ihom K).map (fullVertexImage i).ι) : SSet.{v}).Quasicategory :=
    fullSubcategory_quasicategory _
  exact SimplicialMap.IsFullyFaithful.comp
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ h1)).1
    (SimplicialMap.IsFullyFaithful.comp
      ((SimplicialMap.isGeometricEquivalence_iff _).1
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
          (categoricalEquivalences.of_isIso _))).1
      (isFullyFaithful_fullSubcategory_ι _))

/-- The `∞`-category `E = Fun(U(Cᵒᵖ × D), S_u)` of space-valued correspondences from `C` to `D`. -/
abbrev CorrespondenceSpaces (C D : SSet.{u}) : SSet.{u + 1} :=
  (ihom ((SSet.uliftFunctor.{u + 1, u}).obj (C.op ⊗ D))).obj spaces.{u}

/-- The row-curried presentation `Fun(U Cᵒᵖ, Fun(U D, S_u))` of `CorrespondenceSpaces C D`. -/
abbrev CorrespondenceSpacesRow (C D : SSet.{u}) : SSet.{u + 1} :=
  (ihom ((SSet.uliftFunctor.{u + 1, u}).obj C.op)).obj
    ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj D)).obj spaces.{u})

/-- The column-curried presentation `Fun(U D, Fun(U Cᵒᵖ, S_u))` of `CorrespondenceSpaces C D`. -/
abbrev CorrespondenceSpacesCol (C D : SSet.{u}) : SSet.{u + 1} :=
  (ihom ((SSet.uliftFunctor.{u + 1, u}).obj D)).obj
    ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj C.op)).obj spaces.{u})

/-- Canonical isomorphism `CorrespondenceSpaces C D ≅ CorrespondenceSpacesRow C D`. -/
def correspondenceFunctorRowIso (C D : SSet.{u}) :
    CorrespondenceSpaces C D ≅ CorrespondenceSpacesRow C D :=
  preIso (asIso (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u} C.op D)) spaces.{u} ≪≫
    preIso (β_ ((SSet.uliftFunctor.{u + 1, u}).obj D) ((SSet.uliftFunctor.{u + 1, u}).obj C.op))
      spaces.{u} ≪≫
    (selfEnrichmentTensorIso ((SSet.uliftFunctor.{u + 1, u}).obj D)
      ((SSet.uliftFunctor.{u + 1, u}).obj C.op)).app spaces.{u}

/-- Canonical isomorphism `CorrespondenceSpaces C D ≅ CorrespondenceSpacesCol C D`. -/
def correspondenceFunctorColIso (C D : SSet.{u}) :
    CorrespondenceSpaces C D ≅ CorrespondenceSpacesCol C D :=
  preIso (asIso (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u} C.op D)) spaces.{u} ≪≫
    (selfEnrichmentTensorIso ((SSet.uliftFunctor.{u + 1, u}).obj C.op)
      ((SSet.uliftFunctor.{u + 1, u}).obj D)).app spaces.{u}

/-- The row-curried contravariant represented-correspondence embedding
`L_row : U(Fun(C, D)ᵒᵖ) ⟶ Fun(U Cᵒᵖ, Fun(U D, S_u))`. -/
def inftyLeftRepresentedRow (C D : SSet.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj (functorSimplicialSet C D).op ⟶
      CorrespondenceSpacesRow C D :=
  (SSet.uliftFunctor.{u + 1, u}).map (functorSimplicialSetOpIso C D).hom ≫
    simplicialULiftExpComparison.{u, u + 1} C.op D.op ≫
    (ihom ((SSet.uliftFunctor.{u + 1, u}).obj C.op)).map (covariantYonedaEmbedding D)

/-- The contravariant represented-correspondence embedding on the full functor quasicategory:
`L : U(Fun(C, D)ᵒᵖ) ⟶ Fun(U(Cᵒᵖ × D), S_u)`. -/
def inftyLeftRepresented (C D : SSet.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj (functorSimplicialSet C D).op ⟶
      CorrespondenceSpaces C D :=
  inftyLeftRepresentedRow C D ≫ (correspondenceFunctorRowIso C D).inv

/-- The column-curried covariant right-represented embedding
`R_col : U(Fun(D, C)) ⟶ Fun(U D, Fun(U Cᵒᵖ, S_u))`. -/
def inftyRightRepresentedCol (C D : SSet.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj (functorSimplicialSet D C) ⟶
      CorrespondenceSpacesCol C D :=
  simplicialULiftExpComparison.{u, u + 1} D C ≫
    (ihom ((SSet.uliftFunctor.{u + 1, u}).obj D)).map (printedYonedaEmbedding C)

/-- The covariant right-represented correspondence embedding on the full functor quasicategory:
`R : U(Fun(D, C)) ⟶ Fun(U(Cᵒᵖ × D), S_u)`. -/
def inftyRightRepresented (C D : SSet.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj (functorSimplicialSet D C) ⟶
      CorrespondenceSpaces C D :=
  inftyRightRepresentedCol C D ≫ (correspondenceFunctorColIso C D).inv

/-- `inftyLeftRepresentedRow C D` is fully faithful on the entire opposite functor
quasicategory `U(Fun(C, D)ᵒᵖ)` (no passage to cores). -/
theorem inftyLeftRepresentedRow_isFullyFaithful (C D : SSet.{u})
    [C.Quasicategory] [D.Quasicategory] :
    SimplicialMap.IsFullyFaithful (inftyLeftRepresentedRow C D) := by
  let U := SSet.uliftFunctor.{u + 1, u}
  let : (functorSimplicialSet C D).Quasicategory := functorSimplicialSet_quasicategory C D
  let : (functorSimplicialSet C D).op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  let : (functorSimplicialSet C.op D.op).Quasicategory :=
    functorSimplicialSet_quasicategory C.op D.op
  let : (U.obj (functorSimplicialSet C D).op).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : (U.obj (functorSimplicialSet C.op D.op)).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : (U.obj D.op).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : ((ihom (U.obj C.op)).obj (U.obj D.op)).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (U.obj D)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (CorrespondenceSpacesRow C D).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have h1 : SimplicialMap.IsFullyFaithful (U.map (functorSimplicialSetOpIso C D).hom) :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (categoricalEquivalences.of_isIso _))).1
  have : IsIso (simplicialULiftExpComparison.{u, u + 1} C.op D.op) :=
    isIso_simplicialULiftExpComparison C.op D.op
  have h2 : SimplicialMap.IsFullyFaithful (simplicialULiftExpComparison.{u, u + 1} C.op D.op) :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (categoricalEquivalences.of_isIso _))).1
  have h3 : SimplicialMap.IsFullyFaithful
      ((ihom (U.obj C.op)).map (covariantYonedaEmbedding D)) :=
    isFullyFaithful_ihom_map (covariantYonedaEmbedding_isFullyFaithful D)
  exact h1.comp (h2.comp h3)

/-- `inftyLeftRepresented C D` is fully faithful on the entire opposite functor
quasicategory `U(Fun(C, D)ᵒᵖ)` (no passage to cores). -/
theorem inftyLeftRepresented_isFullyFaithful (C D : SSet.{u})
    [C.Quasicategory] [D.Quasicategory] :
    SimplicialMap.IsFullyFaithful (inftyLeftRepresented C D) := by
  let U := SSet.uliftFunctor.{u + 1, u}
  let : (functorSimplicialSet C D).Quasicategory := functorSimplicialSet_quasicategory C D
  let : (functorSimplicialSet C D).op.Quasicategory := quasicategory_op
  let : (U.obj (functorSimplicialSet C D).op).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : ((ihom (U.obj D)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (CorrespondenceSpacesRow C D).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (CorrespondenceSpaces C D).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hIso : SimplicialMap.IsFullyFaithful (correspondenceFunctorRowIso C D).inv :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (categoricalEquivalences.of_isIso _))).1
  exact (inftyLeftRepresentedRow_isFullyFaithful C D).comp hIso

/-- `inftyRightRepresentedCol C D` is fully faithful on the entire functor quasicategory
`U(Fun(D, C))`. -/
theorem inftyRightRepresentedCol_isFullyFaithful (C D : SSet.{u})
    [C.Quasicategory] [D.Quasicategory] :
    SimplicialMap.IsFullyFaithful (inftyRightRepresentedCol C D) := by
  let U := SSet.uliftFunctor.{u + 1, u}
  let : (functorSimplicialSet D C).Quasicategory := functorSimplicialSet_quasicategory D C
  let : (U.obj (functorSimplicialSet D C)).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : (U.obj C).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : ((ihom (U.obj D)).obj (U.obj C)).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (U.obj C.op)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (CorrespondenceSpacesCol C D).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have : IsIso (simplicialULiftExpComparison.{u, u + 1} D C) :=
    isIso_simplicialULiftExpComparison D C
  have h1 : SimplicialMap.IsFullyFaithful (simplicialULiftExpComparison.{u, u + 1} D C) :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (categoricalEquivalences.of_isIso _))).1
  have h2 : SimplicialMap.IsFullyFaithful
      ((ihom (U.obj D)).map (printedYonedaEmbedding C)) :=
    isFullyFaithful_ihom_map (printedYonedaEmbedding_isFullyFaithful C)
  exact h1.comp h2

/-- `inftyRightRepresented C D` is fully faithful on the entire functor quasicategory
`U(Fun(D, C))`. -/
theorem inftyRightRepresented_isFullyFaithful (C D : SSet.{u})
    [C.Quasicategory] [D.Quasicategory] :
    SimplicialMap.IsFullyFaithful (inftyRightRepresented C D) := by
  let U := SSet.uliftFunctor.{u + 1, u}
  let : (functorSimplicialSet D C).Quasicategory := functorSimplicialSet_quasicategory D C
  let : (U.obj (functorSimplicialSet D C)).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : ((ihom (U.obj C.op)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (CorrespondenceSpacesCol C D).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (CorrespondenceSpaces C D).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hIso : SimplicialMap.IsFullyFaithful (correspondenceFunctorColIso C D).inv :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (categoricalEquivalences.of_isIso _))).1
  exact (inftyRightRepresentedCol_isFullyFaithful C D).comp hIso

/-! ### Exact evaluated variance reversal -/

set_option backward.isDefEq.respectTransparency false in
private theorem simplicialULiftExpComparison_comp_evalAtVertex {A B : SSet.{u}}
    (a : A _⦋0⦌) :
    simplicialULiftExpComparison.{u, u + 1} A B ≫
      evalAtVertex (ULift.up a : ((SSet.uliftFunctor.{u + 1, u}).obj A) _⦋0⦌)
        ((SSet.uliftFunctor.{u + 1, u}).obj B) =
      (SSet.uliftFunctor.{u + 1, u}).map (evalAtVertex a B) := by
  let U := SSet.uliftFunctor.{u + 1, u}
  rw [comp_evalAtVertex, simplicialULiftExpComparison, uncurry_curry]
  have hLift : lift (SSet.const (ULift.up a : (U.obj A) _⦋0⦌)) (𝟙 (U.obj ((ihom A).obj B))) ≫
      Functor.LaxMonoidal.μ U A ((ihom A).obj B) =
      U.map (lift (SSet.const a) (𝟙 ((ihom A).obj B))) := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro t
    apply ULift.ext
    apply Prod.ext
    · exact congrArg ULift.down
        (ConcreteCategory.congr_hom
          (NatTrans.congr_app (Functor.Monoidal.μ_fst U A ((ihom A).obj B)) d) _)
    · exact congrArg ULift.down
        (ConcreteCategory.congr_hom
          (NatTrans.congr_app (Functor.Monoidal.μ_snd U A ((ihom A).obj B)) d) _)
  rw [← Category.assoc, hLift, ← Functor.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Exact evaluated reversal for `inftyLeftRepresentedRow`: evaluating at `x : C _⦋0⦌`
factors through `opFunctor.map (evalAtVertex x D)` (reversing arrows!) followed by
`covariantYonedaEmbedding D`. -/
theorem inftyLeftRepresentedRow_comp_evalAtVertex {C D : SSet.{u}} (x : C _⦋0⦌) :
    inftyLeftRepresentedRow C D ≫
      evalAtVertex (ULift.up (opObjEquiv.symm x) :
          ((SSet.uliftFunctor.{u + 1, u}).obj C.op) _⦋0⦌)
        ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj D)).obj spaces.{u}) =
      (SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map (evalAtVertex x D)) ≫
        covariantYonedaEmbedding D := by
  unfold inftyLeftRepresentedRow
  rw [Category.assoc, Category.assoc, ihom_map_comp_evalAtVertex,
    ← Category.assoc (simplicialULiftExpComparison.{u, u + 1} C.op D.op),
    simplicialULiftExpComparison_comp_evalAtVertex,
    ← Category.assoc, ← Functor.map_comp,
    functorSimplicialSetOpIso_hom_evalAtVertex]

set_option backward.isDefEq.respectTransparency false in
/-- Exact evaluated covariance for `inftyRightRepresentedCol`: evaluating at `y : D _⦋0⦌`
factors through `U.map (evalAtVertex y C)` followed by `printedYonedaEmbedding C`. -/
theorem inftyRightRepresentedCol_comp_evalAtVertex {C D : SSet.{u}} (y : D _⦋0⦌) :
    inftyRightRepresentedCol C D ≫
      evalAtVertex (ULift.up y : ((SSet.uliftFunctor.{u + 1, u}).obj D) _⦋0⦌)
        ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj C.op)).obj spaces.{u}) =
      (SSet.uliftFunctor.{u + 1, u}).map (evalAtVertex y C) ≫ printedYonedaEmbedding C := by
  unfold inftyRightRepresentedCol
  rw [Category.assoc, ihom_map_comp_evalAtVertex,
    ← Category.assoc, simplicialULiftExpComparison_comp_evalAtVertex]

/-! ### Replete essential image characterizations -/

set_option backward.isDefEq.respectTransparency false in
/-- Replete essential image of `inftyLeftRepresentedRow`: a row-curried correspondence
`M : Fun(U Cᵒᵖ, Fun(U D, S_u))` lies in the essential image of `inftyLeftRepresentedRow C D`
iff every row `M(x, -)` lies in the essential image of `covariantYonedaEmbedding D`. -/
theorem mem_essentialImage_inftyLeftRepresentedRow_iff {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (M : (CorrespondenceSpacesRow C D) _⦋0⦌) :
    essentialImageProperty (inftyLeftRepresentedRow C D) (HomotopyCategory.mk M) ↔
      ∀ x : C _⦋0⦌, essentialImageProperty (covariantYonedaEmbedding D)
        (HomotopyCategory.mk ((evalAtVertex (ULift.up (opObjEquiv.symm x) :
            ((SSet.uliftFunctor.{u + 1, u}).obj C.op) _⦋0⦌)
          ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj D)).obj spaces.{u})).app (op ⦋0⦌) M)) := by
  let U := SSet.uliftFunctor.{u + 1, u}
  let : D.op.Quasicategory := quasicategory_op
  let : (U.obj D.op).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : ((ihom (U.obj D)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (CorrespondenceSpacesRow C D).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  constructor
  · rintro ⟨v, ⟨e⟩⟩ x
    obtain ⟨f, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective v
    let kx : (U.obj C.op) _⦋0⦌ := ULift.up (opObjEquiv.symm x)
    let ev := evalAtVertex (K := U.obj C.op) kx ((ihom (U.obj D)).obj spaces.{u})
    have hEq := congrArg (fun k : U.obj (functorSimplicialSet C D).op ⟶
        ((ihom (U.obj D)).obj spaces.{u}) ↦ k.app (op ⦋0⦌) f)
      (inftyLeftRepresentedRow_comp_evalAtVertex (C := C) (D := D) x)
    refine ⟨HomotopyCategory.mk ((U.map (opFunctor.map (evalAtVertex x D))).app (op ⦋0⦌) f),
      ⟨eqToIso (congrArg HomotopyCategory.mk hEq.symm) ≪≫
        (SSet.mapHomotopyCategory ev).mapIso e⟩⟩
  · intro hrows
    let p : U.obj C.op ⟶ ((ihom (U.obj D)).obj spaces.{u}) :=
      (functionSpaceVertexEquiv _ _).symm M
    have hp : ∀ k : (U.obj C.op) _⦋0⦌,
        essentialImageProperty (covariantYonedaEmbedding D)
          (HomotopyCategory.mk (p.app (op ⦋0⦌) k)) := by
      intro k
      obtain ⟨x, hx⟩ := opObjEquiv.symm.surjective k.down
      have hk : k = ULift.up (opObjEquiv.symm x) := ULift.ext hx.symm
      subst hk
      let kx : (U.obj C.op) _⦋0⦌ := ULift.up (opObjEquiv.symm x)
      have hEv : p.app (op ⦋0⦌) kx =
          (evalAtVertex (K := U.obj C.op) kx _).app (op ⦋0⦌) M := by
        have h := evalAtVertex_functionSpaceVertexEquiv p kx
        rw [Equiv.apply_symm_apply] at h
        exact h.symm
      rw [hEv]
      exact hrows x
    obtain ⟨d, hd⟩ := exists_areHomotopic_comp_of_essentialImage
      (covariantYonedaEmbedding_isFullyFaithful D) p hp
    have : IsIso (simplicialULiftExpComparison.{u, u + 1} C.op D.op) :=
      isIso_simplicialULiftExpComparison C.op D.op
    let eDomain : U.obj (functorSimplicialSet C D).op ≅ (ihom (U.obj C.op)).obj (U.obj D.op) :=
      U.mapIso (functorSimplicialSetOpIso C D) ≪≫
        asIso (simplicialULiftExpComparison.{u, u + 1} C.op D.op)
    let f : (U.obj (functorSimplicialSet C D).op) _⦋0⦌ :=
      eDomain.inv.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ d)
    have hImage : (inftyLeftRepresentedRow C D).app (op ⦋0⦌) f =
        functionSpaceVertexEquiv _ _ (d ≫ covariantYonedaEmbedding D) := by
      have hFactor : inftyLeftRepresentedRow C D =
          eDomain.hom ≫ (ihom (U.obj C.op)).map (covariantYonedaEmbedding D) := by
        unfold inftyLeftRepresentedRow eDomain
        simp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Category.assoc]
        rfl
      rw [hFactor]
      change ((ihom (U.obj C.op)).map (covariantYonedaEmbedding D)).app (op ⦋0⦌)
        ((eDomain.inv ≫ eDomain.hom).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ d)) = _
      rw [Iso.inv_hom_id]
      exact functionSpaceVertexEquiv_post d (covariantYonedaEmbedding D)
    obtain ⟨e⟩ := hd
    have hM : functionSpaceVertexEquiv _ _ p = M := Equiv.apply_symm_apply _ _
    refine ⟨HomotopyCategory.mk f, ⟨?_⟩⟩
    rw [SSet.mapHomotopyCategory_obj_mk, hImage, ← hM]
    exact e

set_option backward.isDefEq.respectTransparency false in
/-- Replete essential image of `inftyLeftRepresented`: a correspondence functor
`M : Fun(U(Cᵒᵖ × D), S_u)` lies in the essential image of `inftyLeftRepresented C D`
iff every row of its curried form lies in the essential image of `covariantYonedaEmbedding D`. -/
theorem mem_essentialImage_inftyLeftRepresented_iff {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (M : (CorrespondenceSpaces C D) _⦋0⦌) :
    essentialImageProperty (inftyLeftRepresented C D) (HomotopyCategory.mk M) ↔
      ∀ x : C _⦋0⦌, essentialImageProperty (covariantYonedaEmbedding D)
        (HomotopyCategory.mk ((evalAtVertex (ULift.up (opObjEquiv.symm x) :
            ((SSet.uliftFunctor.{u + 1, u}).obj C.op) _⦋0⦌)
          ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj D)).obj spaces.{u})).app (op ⦋0⦌)
            ((correspondenceFunctorRowIso C D).hom.app (op ⦋0⦌) M))) :=
  (essentialImageProperty_comp_inv_iff (inftyLeftRepresentedRow C D)
    (correspondenceFunctorRowIso C D) M).trans
    (mem_essentialImage_inftyLeftRepresentedRow_iff _)

set_option backward.isDefEq.respectTransparency false in
/-- Replete essential image of `inftyRightRepresentedCol`: a column-curried correspondence
`M : Fun(U D, Fun(U Cᵒᵖ, S_u))` lies in the essential image of `inftyRightRepresentedCol C D`
iff every column `M(-, y)` lies in the essential image of `printedYonedaEmbedding C`. -/
theorem mem_essentialImage_inftyRightRepresentedCol_iff {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (M : (CorrespondenceSpacesCol C D) _⦋0⦌) :
    essentialImageProperty (inftyRightRepresentedCol C D) (HomotopyCategory.mk M) ↔
      ∀ y : D _⦋0⦌, essentialImageProperty (printedYonedaEmbedding C)
        (HomotopyCategory.mk ((evalAtVertex (ULift.up y :
            ((SSet.uliftFunctor.{u + 1, u}).obj D) _⦋0⦌)
          ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj C.op)).obj spaces.{u})).app (op ⦋0⦌) M)) := by
  let U := SSet.uliftFunctor.{u + 1, u}
  let : (U.obj C).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : ((ihom (U.obj C.op)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (CorrespondenceSpacesCol C D).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  constructor
  · rintro ⟨v, ⟨e⟩⟩ y
    obtain ⟨g, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective v
    let ky : (U.obj D) _⦋0⦌ := ULift.up y
    let ev := evalAtVertex (K := U.obj D) ky ((ihom (U.obj C.op)).obj spaces.{u})
    have hEq := congrArg (fun k : U.obj (functorSimplicialSet D C) ⟶
        ((ihom (U.obj C.op)).obj spaces.{u}) ↦ k.app (op ⦋0⦌) g)
      (inftyRightRepresentedCol_comp_evalAtVertex (C := C) (D := D) y)
    refine ⟨HomotopyCategory.mk ((U.map (evalAtVertex y C)).app (op ⦋0⦌) g),
      ⟨eqToIso (congrArg HomotopyCategory.mk hEq.symm) ≪≫
        (SSet.mapHomotopyCategory ev).mapIso e⟩⟩
  · intro hcols
    let p : U.obj D ⟶ ((ihom (U.obj C.op)).obj spaces.{u}) :=
      (functionSpaceVertexEquiv _ _).symm M
    have hp : ∀ k : (U.obj D) _⦋0⦌,
        essentialImageProperty (printedYonedaEmbedding C)
          (HomotopyCategory.mk (p.app (op ⦋0⦌) k)) := by
      intro k
      let ky : (U.obj D) _⦋0⦌ := ULift.up k.down
      have hk : k = ky := rfl
      have hEv : p.app (op ⦋0⦌) ky =
          (evalAtVertex (K := U.obj D) ky _).app (op ⦋0⦌) M := by
        have h := evalAtVertex_functionSpaceVertexEquiv p ky
        rw [Equiv.apply_symm_apply] at h
        exact h.symm
      rw [hk, hEv]
      exact hcols k.down
    obtain ⟨d, hd⟩ := exists_areHomotopic_comp_of_essentialImage
      (printedYonedaEmbedding_isFullyFaithful C) p hp
    have : IsIso (simplicialULiftExpComparison.{u, u + 1} D C) :=
      isIso_simplicialULiftExpComparison D C
    let eDomain : U.obj (functorSimplicialSet D C) ≅ (ihom (U.obj D)).obj (U.obj C) :=
      asIso (simplicialULiftExpComparison.{u, u + 1} D C)
    let g : (U.obj (functorSimplicialSet D C)) _⦋0⦌ :=
      eDomain.inv.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ d)
    have hImage : (inftyRightRepresentedCol C D).app (op ⦋0⦌) g =
        functionSpaceVertexEquiv _ _ (d ≫ printedYonedaEmbedding C) := by
      change ((ihom (U.obj D)).map (printedYonedaEmbedding C)).app (op ⦋0⦌)
        ((eDomain.inv ≫ eDomain.hom).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ d)) = _
      rw [Iso.inv_hom_id]
      exact functionSpaceVertexEquiv_post d (printedYonedaEmbedding C)
    obtain ⟨e⟩ := hd
    have hM : functionSpaceVertexEquiv _ _ p = M := Equiv.apply_symm_apply _ _
    refine ⟨HomotopyCategory.mk g, ⟨?_⟩⟩
    rw [SSet.mapHomotopyCategory_obj_mk, hImage, ← hM]
    exact e

set_option backward.isDefEq.respectTransparency false in
/-- Replete essential image of `inftyRightRepresented`: a correspondence functor
`M : Fun(U(Cᵒᵖ × D), S_u)` lies in the essential image of `inftyRightRepresented C D`
iff every column of its curried form lies in the essential image of `printedYonedaEmbedding C`. -/
theorem mem_essentialImage_inftyRightRepresented_iff {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (M : (CorrespondenceSpaces C D) _⦋0⦌) :
    essentialImageProperty (inftyRightRepresented C D) (HomotopyCategory.mk M) ↔
      ∀ y : D _⦋0⦌, essentialImageProperty (printedYonedaEmbedding C)
        (HomotopyCategory.mk ((evalAtVertex (ULift.up y :
            ((SSet.uliftFunctor.{u + 1, u}).obj D) _⦋0⦌)
          ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj C.op)).obj spaces.{u})).app (op ⦋0⦌)
            ((correspondenceFunctorColIso C D).hom.app (op ⦋0⦌) M))) :=
  (essentialImageProperty_comp_inv_iff (inftyRightRepresentedCol C D)
    (correspondenceFunctorColIso C D) M).trans
    (mem_essentialImage_inftyRightRepresentedCol_iff _)

/-! ### Column-presentation adjunction receiver and explicit row/column vertex comparison -/

/-- The column-presentation left-represented correspondence `U D ⟶ P(C)` of `F : C ⟶ D`:
`j_D` followed by presheaf restriction along `U(Fᵒᵖ)`. -/
def columnLeftRepresented {C D : SSet.{u}} (F : C ⟶ D) :
    (SSet.uliftFunctor.{u + 1, u}).obj D ⟶
      (ihom ((SSet.uliftFunctor.{u + 1, u}).obj C.op)).obj spaces.{u} :=
  printedYonedaEmbedding D ≫
    (pre ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map F))).app spaces.{u}

/-- The column-presentation right-represented correspondence `U D ⟶ P(C)` of `G : D ⟶ C`:
`U G ≫ j_C`. -/
def columnRightRepresented {C D : SSet.{u}} (G : D ⟶ C) :
    (SSet.uliftFunctor.{u + 1, u}).obj D ⟶
      (ihom ((SSet.uliftFunctor.{u + 1, u}).obj C.op)).obj spaces.{u} :=
  (SSet.uliftFunctor.{u + 1, u}).map G ≫ printedYonedaEmbedding C

/-- **Higher adjunction criterion (column presentation)**: for small `∞`-categories `C, D`,
`columnLeftRepresented F` is homotopic to `columnRightRepresented G` in `Fun(U D, P(C))`
if and only if `F` is left adjoint to `G`. -/
theorem columnRepresented_areHomotopic_iff_isQuasicategoryLeftAdjoint
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D) (G : D ⟶ C) :
    AreHomotopic (columnLeftRepresented F) (columnRightRepresented G) ↔
      IsQuasicategoryLeftAdjoint F G := by
  let U := SSet.uliftFunctor.{u + 1, u}
  constructor
  · intro hEquiv
    let : (U.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
    let : (U.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
    let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
    let : (printedPresheaves D).Quasicategory := functorSimplicialSet_quasicategory _ _
    obtain ⟨Pf, hAdj, -, hYon⟩ := exists_presheafRestriction_leftAdjoint F
    have hAdjU : IsQuasicategoryLeftAdjoint (U.map F) (U.map G) :=
      isQuasicategoryLeftAdjoint_of_fullyFaithful
        (printedYonedaEmbedding_isFullyFaithful C)
        (printedYonedaEmbedding_isFullyFaithful D)
        hAdj hYon hEquiv
    exact isQuasicategoryLeftAdjoint_of_uliftFunctor_map hAdjU
  · intro hAdj
    exact hAdj.areHomotopic_printedYonedaEmbedding

set_option backward.isDefEq.respectTransparency false in
/-- Explicit fixed-vertex comparison between the row presentation (`j_{Dᵒᵖ}`) and the
column presentation (`j_D`): at every vertex `x : C _⦋0⦌`, the `x`-row of `F` built
from `covariantYonedaEmbedding D` is homotopic to evaluating `columnLeftRepresented F`
at `x`. (As noted in `#issuecomment-8030594838`, separate vertexwise homotopies are kept
explicit and are not claimed to assemble automatically into a coherent two-variable
equivalence of the two whole kernels.) -/
theorem areHomotopic_row_eval_column_eval {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (F : C ⟶ D) (x : C _⦋0⦌) :
    AreHomotopic
      (columnLeftRepresented F ≫ evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u})
      ((functionSpaceVertexEquiv ((SSet.uliftFunctor.{u + 1, u}).obj D) spaces.{u}).symm
        ((covariantYonedaEmbedding D).app (op ⦋0⦌)
          (ULift.up (opObjEquiv.symm (F.app (op ⦋0⦌) x))))) := by
  let U := SSet.uliftFunctor.{u + 1, u}
  have hCol : columnLeftRepresented F ≫ evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u} =
      printedYonedaEmbedding D ≫
        evalAtVertex (printedYonedaEvaluationVertex (F.app (op ⦋0⦌) x)) spaces.{u} := by
    unfold columnLeftRepresented
    rw [Category.assoc, pre_comp_evalAtVertex]
    rfl
  have hRow : (covariantYonedaEmbedding D).app (op ⦋0⦌)
      (ULift.up (opObjEquiv.symm (F.app (op ⦋0⦌) x))) =
      functionSpaceVertexEquiv (U.obj D) spaces.{u}
        (printedCovariantYonedaRestriction (F.app (op ⦋0⦌) x)) := by
    let y := F.app (op ⦋0⦌) x
    let h : D ⟶ D.op.op := (opFunctorCompOpFunctorIso.app D).inv
    change ((pre (U.map h)).app spaces.{u}).app (op ⦋0⦌)
      (printedYonedaVertex (opObjEquiv.symm y : D.op _⦋0⦌)) = _
    rw [printedYonedaPresheaf_asVertex (opObjEquiv.symm y : D.op _⦋0⦌)]
    refine (functionSpaceVertexEquiv_pre (U.map h)
      (printedYonedaPresheaf (opObjEquiv.symm y : D.op _⦋0⦌))).trans ?_
    rw [← printedCovariantYonedaRestriction_eq_map_printedYonedaPresheaf y]
  rw [hCol, hRow, Equiv.symm_apply_apply]
  exact areHomotopic_printedYonedaEmbedding_evalAtVertex (F.app (op ⦋0⦌) x)

/-! ## Section 4: Concrete higher `∞`-categorical non-invertible witness (`Δ⁰ → Δ¹`) -/

section HigherWitness

/-- The constant functor `Δ[0] ⟶ Δ[1]` picking vertex `0`. -/
def inftyWitnessF₀ : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) :=
  SSet.const (stdSimplex.obj₀Equiv.symm 0)

/-- The constant functor `Δ[0] ⟶ Δ[1]` picking vertex `1`. -/
def inftyWitnessF₁ : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) :=
  SSet.const (stdSimplex.obj₀Equiv.symm 1)

/-- The vertex of `Fun(Δ[0], Δ[1])` corresponding to `inftyWitnessF₀`. -/
abbrev inftyWitnessV₀ : (functorSimplicialSet (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u})) _⦋0⦌ :=
  (functorSimplicialSetVertexEquiv (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u})).symm inftyWitnessF₀

/-- The vertex of `Fun(Δ[0], Δ[1])` corresponding to `inftyWitnessF₁`. -/
abbrev inftyWitnessV₁ : (functorSimplicialSet (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u})) _⦋0⦌ :=
  (functorSimplicialSetVertexEquiv (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u})).symm inftyWitnessF₁

/-- The non-invertible natural transformation `F₀ ⟹ F₁` in `Fun(Δ[0], Δ[1])` induced by
the unique non-degenerate `1`-simplex `0 ⟶ 1` of `Δ[1]`. -/
def inftyWitnessAlpha : Edge (inftyWitnessV₀.{u}) (inftyWitnessV₁.{u}) :=
  (functorSimplicialSetEdgeEquiv inftyWitnessF₀ inftyWitnessF₁).symm
    (simplicialHomotopyOfCylinder (snd (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}))
      (by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
        apply stdSimplex.objEquiv.injective; ext i; rfl)
      (by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
        apply stdSimplex.objEquiv.injective; ext i; rfl))

/-- There is no morphism `1 ⟶ 0` in the homotopy category of `Δ[1]`. -/
private theorem no_backward_hom_stdSimplexOne :
    ¬ Nonempty (HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm (1 : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌) ⟶
      HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm (0 : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌)) := by
  rintro ⟨m⟩
  obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom m
  let φ : Fin 2 →o Fin 2 := (stdSimplex.objEquiv e.edge).toOrderHom
  have h0 : φ 0 = 1 := by
    have hs := congrArg (fun v : (Δ[1] : SSet.{u}) _⦋0⦌ =>
      (stdSimplex.objEquiv v).toOrderHom 0) e.src_eq
    exact hs
  have h1 : φ 1 = 0 := by
    have ht := congrArg (fun v : (Δ[1] : SSet.{u}) _⦋0⦌ =>
      (stdSimplex.objEquiv v).toOrderHom 0) e.tgt_eq
    exact ht
  have hle : φ 0 ≤ φ 1 := φ.monotone (by decide : (0 : Fin 2) ≤ 1)
  rw [h0, h1] at hle
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hle

/-- There is no morphism `F₁ ⟶ F₀` in `h(Fun(Δ[0], Δ[1]))`. -/
theorem inftyWitness_no_backward_functor_hom :
    ¬ Nonempty (HomotopyCategory.mk (inftyWitnessV₁.{u}) ⟶
      HomotopyCategory.mk (inftyWitnessV₀.{u})) := by
  rintro ⟨m⟩
  let ev := evalAtVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 1) : (Δ[0] : SSet.{u}) _⦋0⦌)
    (Δ[1] : SSet.{u})
  have h1 : ev.app (op ⦋0⦌) inftyWitnessV₁ = stdSimplex.obj₀Equiv.symm (1 : Fin 2) := by
    rw [inftyWitnessV₁, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      evalAtVertex_functionSpaceVertexEquiv]
    rfl
  have h0 : ev.app (op ⦋0⦌) inftyWitnessV₀ = stdSimplex.obj₀Equiv.symm (0 : Fin 2) := by
    rw [inftyWitnessV₀, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      evalAtVertex_functionSpaceVertexEquiv]
    rfl
  exact no_backward_hom_stdSimplexOne
    ⟨eqToHom (congrArg HomotopyCategory.mk h1.symm) ≫
      (SSet.mapHomotopyCategory ev).map m ≫
      eqToHom (congrArg HomotopyCategory.mk h0)⟩

/-- `inftyWitnessAlpha` is genuinely non-invertible in `h(Fun(Δ[0], Δ[1]))`. -/
theorem inftyWitnessAlpha_not_isIso :
    ¬ IsIso (HomotopyCategory.homMk (inftyWitnessAlpha.{u})) := by
  intro hIso
  exact inftyWitness_no_backward_functor_hom ⟨inv (HomotopyCategory.homMk inftyWitnessAlpha)⟩

/-- The image of `F₀` under `inftyLeftRepresented Δ[0] Δ[1]`. -/
abbrev inftyWitnessL₀ : (CorrespondenceSpaces (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u})) _⦋0⦌ :=
  (inftyLeftRepresented Δ[0] Δ[1]).app (op ⦋0⦌) (ULift.up (opObjEquiv.symm inftyWitnessV₀))

/-- The image of `F₁` under `inftyLeftRepresented Δ[0] Δ[1]`. -/
abbrev inftyWitnessL₁ : (CorrespondenceSpaces (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u})) _⦋0⦌ :=
  (inftyLeftRepresented Δ[0] Δ[1]).app (op ⦋0⦌) (ULift.up (opObjEquiv.symm inftyWitnessV₁))

set_option backward.isDefEq.respectTransparency false in
private def uliftEdge {X : SSet.{u}} {x y : X _⦋0⦌} (e : Edge x y) :
    Edge (X := (SSet.uliftFunctor.{u + 1, u}).obj X) (ULift.up x) (ULift.up y) where
  edge := ULift.up e.edge
  src_eq := congrArg ULift.up e.src_eq
  tgt_eq := congrArg ULift.up e.tgt_eq

/-- The reversed edge `M_{F₁} ⟶ M_{F₀}` in `CorrespondenceSpaces Δ[0] Δ[1]` induced by
`inftyWitnessAlpha : F₀ ⟶ F₁`. -/
def inftyWitnessReversedEdge : Edge (inftyWitnessL₁.{u}) (inftyWitnessL₀.{u}) :=
  (uliftEdge (opEdge inftyWitnessAlpha)).map (inftyLeftRepresented Δ[0] Δ[1])

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- There is no morphism `M_{F₀} ⟶ M_{F₁}` in `h(CorrespondenceSpaces Δ[0] Δ[1])`. -/
theorem inftyWitness_no_covariant_hom :
    ¬ Nonempty (HomotopyCategory.mk (inftyWitnessL₀.{u}) ⟶
      HomotopyCategory.mk (inftyWitnessL₁.{u})) := by
  rintro ⟨m⟩
  let F := functorSimplicialSet (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u})
  let L := inftyLeftRepresented (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u})
  let : F.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : F.op.Quasicategory := quasicategory_op
  let : ((SSet.uliftFunctor.{u + 1, u}).obj F.op).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : (CorrespondenceSpaces (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨hFull⟩ :=
    (inftyLeftRepresented_isFullyFaithful (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u})).ordinary
  let u₀ : ((SSet.uliftFunctor.{u + 1, u}).obj F.op) _⦋0⦌ :=
    ULift.up (opObjEquiv.symm (inftyWitnessV₀.{u}))
  let u₁ : ((SSet.uliftFunctor.{u + 1, u}).obj F.op) _⦋0⦌ :=
    ULift.up (opObjEquiv.symm (inftyWitnessV₁.{u}))
  let m' : (SSet.mapHomotopyCategory L).obj (HomotopyCategory.mk u₀) ⟶
      (SSet.mapHomotopyCategory L).obj (HomotopyCategory.mk u₁) :=
    eqToHom (SSet.mapHomotopyCategory_obj_mk L u₀) ≫ m ≫
      eqToHom (SSet.mapHomotopyCategory_obj_mk L u₁).symm
  let preM : HomotopyCategory.mk u₀ ⟶ HomotopyCategory.mk u₁ := hFull.preimage m'
  obtain ⟨eU, -⟩ := exists_edge_of_homotopyCategory_hom preM
  let eOp : Edge (opObjEquiv.symm (inftyWitnessV₀.{u})) (opObjEquiv.symm (inftyWitnessV₁.{u})) :=
    { edge := eU.edge.down
      src_eq := congrArg ULift.down eU.src_eq
      tgt_eq := congrArg ULift.down eU.tgt_eq }
  let eBack : Edge (inftyWitnessV₁.{u}) (inftyWitnessV₀.{u}) :=
    ((opEdge eOp).map (opFunctorCompOpFunctorIso.app F).hom).ofEq
      (Equiv.apply_symm_apply _ _) (Equiv.apply_symm_apply _ _)
  exact inftyWitness_no_backward_functor_hom ⟨HomotopyCategory.homMk eBack⟩

/-- There is no covariant edge `M_{F₀} ⟶ M_{F₁}` in `CorrespondenceSpaces Δ[0] Δ[1]`. -/
theorem inftyWitness_no_covariant_edge :
    ¬ Nonempty (Edge (inftyWitnessL₀.{u}) (inftyWitnessL₁.{u})) := by
  rintro ⟨e⟩
  exact inftyWitness_no_covariant_hom ⟨HomotopyCategory.homMk e⟩

/-- The reversed edge `M_{F₁} ⟶ M_{F₀}` in `CorrespondenceSpaces Δ[0] Δ[1]` is genuinely
non-invertible (and witnesses that `inftyLeftRepresented` preserves non-invertible
transformations rather than passing to cores). -/
theorem inftyWitnessReversedEdge_not_isIso :
    ¬ IsIso (HomotopyCategory.homMk (inftyWitnessReversedEdge.{u})) := by
  intro hIso
  exact inftyWitness_no_covariant_hom ⟨inv (HomotopyCategory.homMk inftyWitnessReversedEdge)⟩

/-- No covariant simplicial map `H : U(Fun(Δ[0], Δ[1])) ⟶ CorrespondenceSpaces Δ[0] Δ[1]`
can map `F₀` and `F₁` to objects equivalent to `M_{F₀}` and `M_{F₁}` in the homotopy category. -/
theorem inftyWitness_no_covariant_functor
    (H : (SSet.uliftFunctor.{u + 1, u}).obj (functorSimplicialSet (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u})) ⟶
      CorrespondenceSpaces (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}))
    (e₀ : HomotopyCategory.mk (H.app (op ⦋0⦌) (ULift.up inftyWitnessV₀)) ≅
      HomotopyCategory.mk (inftyWitnessL₀.{u}))
    (e₁ : HomotopyCategory.mk (H.app (op ⦋0⦌) (ULift.up inftyWitnessV₁)) ≅
      HomotopyCategory.mk (inftyWitnessL₁.{u})) :
    False :=
  inftyWitness_no_covariant_hom
    ⟨e₀.inv ≫ HomotopyCategory.homMk ((uliftEdge inftyWitnessAlpha).map H) ≫ e₁.hom⟩

end HigherWitness

end

end HigherReceiver

end HigherToposTheory.RepresentedCorrespondenceVariance
