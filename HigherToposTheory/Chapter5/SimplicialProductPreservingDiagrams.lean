module

public import HigherToposTheory.Chapter5.SimplicialProductPreservingModel
import all HigherToposTheory.Chapter2.CoherentDiagramProjective

/-!
# HTT Lemma 5.5.9.9 for arbitrary small simplicial categories admitting finite products

Formalization of [HTT Lemma 5.5.9.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=537)
(April 9, 2017, printed p. 519, PDF p. 537):

Let `D` be a small simplicial category admitting finite products (`FiniteProducts D`), let
`CovariantDiagram D` denote the category of covariant simplicial functors `D → Set_Δ` equipped with
the projective model structure, and let `CovariantStrictDiagram Q` denote the full subcategory of
strictly finite-product-preserving simplicial functors equipped with the transferred model structure
of `Chapter5/SimplicialProductPreservingModel.lean`. Then:

1. The reflection adjunction `covariantReflectionAdjunction Q : F ⊣ G` is a Quillen adjunction
   (`covariant_reflection_isQuillenAdjunction`).
2. If `F : CovariantDiagram D` is projectively cofibrant and weakly preserves finite products,
   then the unit map `F ⟶ (G ∘ F)(F)` is a weak equivalence (unconditionally, with no Kan-complex
   assumption on values of `F`: `covariant_unit_weakEquivalence`,
   `covariant_unit_weakEquivalence_component`).

We also package the combined statement in covariant simplicial variance (`covariant_lemma_5_5_9_9`),
presheaf simplicial variance (`presheaf_lemma_5_5_9_9`), and ordinary-category variance
(`ordinary_lemma_5_5_9_9`), together with projective cofibrancy of free simplicial diagrams
(`isCofibrant_free`, `isCofibrant_covariantFree`).
-/

public section

open CategoryTheory CategoryTheory.EnrichedCategory CategoryTheory.Limits
open HomotopicalAlgebra MorphismProperty Opposite SSet
open HigherToposTheory.EnrichedProductReflection
open HigherToposTheory.SimplicialProductPreservingModel
open scoped Simplicial

universe u

namespace HigherToposTheory.SimplicialProductPreservingDiagrams

noncomputable section

/-! ### Section 1: Projective cofibrancy of free simplicial diagrams -/

private theorem mono_initial_to_sset (K : SSet.{u}) : Mono (initial.to K) := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [CategoryTheory.mono_iff_injective]
  intro x _ _
  have hEmpty : IsEmpty ((⊥_ SSet.{u}).obj d) := by
    let e : (⊥_ SSet.{u}).obj d ≅ ⊥_ (Type u) :=
      Limits.PreservesInitial.iso ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d)
    exact ⟨fun y ↦ (Types.initialIso.hom (e.hom y)).elim⟩
  exact hEmpty.elim x

/-- Every free simplicial diagram `(SimplicialPresheafDiagram.free b).obj K` is projectively
cofibrant in `SimplicialPresheafDiagram.projectiveModelCategory B`. -/
theorem isCofibrant_free {B : SmallSimplicialCategory.{u}} (b : B) (K : SSet.{u}) :
    letI := SimplicialPresheafDiagram.projectiveModelCategory B
    IsCofibrant ((SimplicialPresheafDiagram.free b).obj K) := by
  let := SimplicialPresheafDiagram.projectiveModelCategory B
  rw [SimplicialPresheafDiagram.projectiveModelCategory_isCofibrant_iff]
  unfold SimplicialPresheafDiagram.ProjectivelyCofibrant
  intro X Y p hp
  have hMono : monomorphisms SSet.{u} (initial.to K) := mono_initial_to_sset K
  have hLiftK : HasLiftingProperty (initial.to K) (SimplicialPresheafDiagram.component p b) :=
    hp b _ hMono
  have hLiftFree : HasLiftingProperty ((SimplicialPresheafDiagram.free b).map (initial.to K)) p :=
    ((SimplicialPresheafDiagram.freeAdjunction b).hasLiftingProperty_iff (initial.to K) p).2 hLiftK
  let : (SimplicialPresheafDiagram.free b).IsLeftAdjoint :=
    (SimplicialPresheafDiagram.freeAdjunction b).isLeftAdjoint
  let eInit : (SimplicialPresheafDiagram.free b).obj (⊥_ SSet.{u}) ≅
      ⊥_ (SimplicialPresheafDiagram B) :=
    Limits.PreservesInitial.iso (SimplicialPresheafDiagram.free b)
  have hEq : initial.to ((SimplicialPresheafDiagram.free b).obj K) =
      eInit.inv ≫ (SimplicialPresheafDiagram.free b).map (initial.to K) :=
    initialIsInitial.hom_ext _ _
  rw [hEq]
  exact HasLiftingProperty.of_comp_left eInit.inv _ p

/-! ### Section 2: Covariant simplicial diagrams and finite-product preservation -/

/-- Covariant simplicial diagrams `D → SSet.{u}` on a small simplicial category `D`, realized as
simplicial presheaves on `Dᵒᵖ`. -/
abbrev CovariantDiagram (D : SmallSimplicialCategory.{u}) :=
  SimplicialPresheafDiagram (EnrichedCat.of SSet.{u} Dᵒᵖ)

/-- Strictly finite-product-preserving covariant simplicial diagrams `D → SSet.{u}` for a choice
of finite products `Q : FiniteProducts D`. -/
abbrev CovariantStrictDiagram {D : SmallSimplicialCategory.{u}} (Q : FiniteProducts D) :=
  StrictDiagram Q.toOppositeProducts

/-- The inclusion `G : A ⊆ Set_Δ^D` of strictly finite-product-preserving covariant simplicial
diagrams into all covariant simplicial diagrams. -/
abbrev covariantInclusion {D : SmallSimplicialCategory.{u}} (Q : FiniteProducts D) :
    CovariantStrictDiagram Q ⥤ CovariantDiagram D :=
  inclusion Q.toOppositeProducts

/-- The reflection left adjoint `F : Set_Δ^D ⥤ A` onto strictly finite-product-preserving
covariant simplicial diagrams. -/
abbrev covariantReflection {D : SmallSimplicialCategory.{u}} (Q : FiniteProducts D) :
    CovariantDiagram D ⥤ CovariantStrictDiagram Q :=
  reflection Q.toOppositeProducts

/-- The reflection adjunction `F ⊣ G` for covariant simplicial diagrams on `D`. -/
abbrev covariantReflectionAdjunction {D : SmallSimplicialCategory.{u}} (Q : FiniteProducts D) :
    covariantReflection Q ⊣ covariantInclusion Q :=
  reflectionAdjunction Q.toOppositeProducts

/-- The projective model structure on covariant simplicial diagrams `D → SSet.{u}`. -/
@[instance_reducible]
def covariantProjectiveModelCategory (D : SmallSimplicialCategory.{u}) :
    ModelCategory (CovariantDiagram D) :=
  SimplicialPresheafDiagram.projectiveModelCategory (EnrichedCat.of SSet.{u} Dᵒᵖ)

/-- The transferred combinatorial simplicial model structure on strictly finite-product-preserving
covariant simplicial diagrams `D → SSet.{u}`. -/
@[instance_reducible]
def covariantStrictModelCategory {D : SmallSimplicialCategory.{u}} (Q : FiniteProducts D) :
    ModelCategory (CovariantStrictDiagram Q) :=
  SimplicialProductPreservingModel.modelCategory Q.toOppositeProducts

/-- Strict preservation of finite products by a covariant simplicial diagram `F : D → SSet.{u}`. -/
@[expose] def CovariantPreservesProducts {D : SmallSimplicialCategory.{u}}
    (Q : FiniteProducts D) (F : CovariantDiagram D) : Prop :=
  Diagram.PreservesProducts Q.toOppositeProducts F

/-- Weak preservation of finite products (up to weak homotopy equivalence) by a covariant
simplicial diagram `F : D → SSet.{u}`. -/
@[expose] def CovariantWeaklyPreservesProducts {D : SmallSimplicialCategory.{u}}
    (Q : FiniteProducts D) (F : CovariantDiagram D) : Prop :=
  Diagram.WeaklyPreservesProducts Q.toOppositeProducts F

/-- Direct covariant characterization of strict finite-product preservation in terms of finite
families `X : Family D` and the projections `Q.π X i`. -/
theorem covariantPreservesProducts_iff {D : SmallSimplicialCategory.{u}}
    (Q : FiniteProducts D) (F : CovariantDiagram D) :
    CovariantPreservesProducts Q F ↔
      ∀ (X : Family D) (n : SimplexCategoryᵒᵖ),
        Function.Bijective (fun v : (F.presheaf.value (op (Q.obj X))).obj n ↦
          fun i : Fin X.size ↦ Diagram.act F ((Q.π X i).app n PUnit.unit) v) := by
  rw [CovariantPreservesProducts, Diagram.preservesProducts_iff]
  constructor
  · intro h X n
    exact h ⟨X.size, fun i ↦ op (X.obj i)⟩ n
  · intro h X n
    exact h ⟨X.size, fun i ↦ (X.obj i).unop⟩ n

/-- Every strictly product-preserving covariant simplicial diagram weakly preserves finite
products. -/
theorem covariantWeaklyPreservesProducts_of_preserves {D : SmallSimplicialCategory.{u}}
    (Q : FiniteProducts D) (F : CovariantDiagram D) (hF : CovariantPreservesProducts Q F) :
    CovariantWeaklyPreservesProducts Q F :=
  weaklyPreservesProducts_of_preserves Q.toOppositeProducts F hF

/-- Weak finite-product preservation of covariant simplicial diagrams is invariant under
pointwise weak homotopy equivalences. -/
theorem covariantWeaklyPreservesProducts_iff_of_weakEquivalence
    {D : SmallSimplicialCategory.{u}} (Q : FiniteProducts D) {F G : CovariantDiagram D}
    (f : F ⟶ G)
    (hf : SimplicialPresheafDiagram.projectiveWeakEquivalences (EnrichedCat.of SSet.{u} Dᵒᵖ) f) :
    CovariantWeaklyPreservesProducts Q F ↔ CovariantWeaklyPreservesProducts Q G :=
  weaklyPreservesProducts_iff_of_weakEquivalence Q.toOppositeProducts f hf

/-- Every free covariant simplicial diagram `(SimplicialPresheafDiagram.free (op d)).obj K` is
projectively cofibrant. -/
theorem isCofibrant_covariantFree {D : SmallSimplicialCategory.{u}} (d : D) (K : SSet.{u}) :
    letI := covariantProjectiveModelCategory D
    IsCofibrant ((SimplicialPresheafDiagram.free (B := EnrichedCat.of SSet.{u} Dᵒᵖ) (op d)).obj K) :=
  isCofibrant_free (B := EnrichedCat.of SSet.{u} Dᵒᵖ) (op d) K

/-! ### Section 3: HTT Lemma 5.5.9.9 (covariant, presheaf, and ordinary-category forms) -/

/-- **HTT Lemma 5.5.9.9 (1)** (April 9, 2017, printed p. 519, PDF p. 537), in covariant
orientation for an arbitrary small simplicial category `D` admitting finite products:
the reflection adjunction `covariantReflectionAdjunction Q : F ⊣ G` is a Quillen adjunction. -/
theorem covariant_reflection_isQuillenAdjunction {D : SmallSimplicialCategory.{u}}
    (Q : FiniteProducts D) :
    letI := covariantProjectiveModelCategory D
    letI := covariantStrictModelCategory Q
    IsQuillenAdjunction (covariantReflectionAdjunction Q) :=
  SimplicialProductPreservingModel.reflection_isQuillenAdjunction Q.toOppositeProducts

/-- **HTT Lemma 5.5.9.9 (2)** (April 9, 2017, printed p. 519, PDF p. 537), in covariant
orientation for an arbitrary small simplicial category `D` admitting finite products,
unconditionally (with no Kan-complex hypothesis): if `F : CovariantDiagram D` is projectively
cofibrant and weakly preserves finite products, then the reflection unit
`F ⟶ (G ∘ F)(F)` is a weak equivalence. -/
theorem covariant_unit_weakEquivalence {D : SmallSimplicialCategory.{u}}
    (Q : FiniteProducts D) (F : CovariantDiagram D)
    (hw : CovariantWeaklyPreservesProducts Q F) :
    letI := covariantProjectiveModelCategory D
    [IsCofibrant F] → WeakEquivalence ((covariantReflectionAdjunction Q).unit.app F) :=
  SimplicialProductPreservingModel.unit_weakEquivalence Q.toOppositeProducts F hw

/-- Weak equivalences in `covariantProjectiveModelCategory D` are precisely objectwise weak
homotopy equivalences of simplicial sets. -/
theorem covariant_weakEquivalence_iff {D : SmallSimplicialCategory.{u}}
    {F G : CovariantDiagram D} (f : F ⟶ G) :
    letI := covariantProjectiveModelCategory D
    WeakEquivalence f ↔
      SimplicialPresheafDiagram.projectiveWeakEquivalences (EnrichedCat.of SSet.{u} Dᵒᵖ) f := by
  let := covariantProjectiveModelCategory D
  exact weakEquivalence_iff f

/-- Pointwise component form of **HTT Lemma 5.5.9.9 (2)**: at every object `d : D`, the
component of the reflection unit `F ⟶ (G ∘ F)(F)` is a weak homotopy equivalence of simplicial
sets. -/
theorem covariant_unit_weakEquivalence_component {D : SmallSimplicialCategory.{u}}
    (Q : FiniteProducts D) (F : CovariantDiagram D)
    (hw : CovariantWeaklyPreservesProducts Q F)
    (hCof : letI := covariantProjectiveModelCategory D; IsCofibrant F) (d : D) :
    simplicialGeometricWeakEquivalences
      (SimplicialPresheafDiagram.component ((covariantReflectionAdjunction Q).unit.app F) (op d)) := by
  let := covariantProjectiveModelCategory D
  have hWE : WeakEquivalence ((covariantReflectionAdjunction Q).unit.app F) :=
    covariant_unit_weakEquivalence Q F hw
  exact (covariant_weakEquivalence_iff _).1 hWE (op d)

/-- **HTT Lemma 5.5.9.9** (combined statement, covariant simplicial orientation): for any small
simplicial category `D` admitting finite products (`Q : FiniteProducts D`), (1) the reflection
adjunction `covariantReflectionAdjunction Q` is a Quillen adjunction, and (2) its unit is a
weak equivalence at every projectively cofibrant weakly product-preserving covariant simplicial
diagram `F`. -/
theorem covariant_lemma_5_5_9_9 {D : SmallSimplicialCategory.{u}} (Q : FiniteProducts D) :
    (letI := covariantProjectiveModelCategory D
     letI := covariantStrictModelCategory Q
     IsQuillenAdjunction (covariantReflectionAdjunction Q)) ∧
    (letI := covariantProjectiveModelCategory D
     ∀ (F : CovariantDiagram D), CovariantWeaklyPreservesProducts Q F →
       [IsCofibrant F] → WeakEquivalence ((covariantReflectionAdjunction Q).unit.app F)) :=
  ⟨covariant_reflection_isQuillenAdjunction Q, fun F hw ↦ covariant_unit_weakEquivalence Q F hw⟩

/-- **HTT Lemma 5.5.9.9** (combined statement, presheaf simplicial orientation): for any small
simplicial category `C` with `P : Products C` (finite products in `Cᵒᵖ`), (1) the reflection
adjunction `reflectionAdjunction P` is a Quillen adjunction, and (2) its unit is a weak
equivalence at every projectively cofibrant weakly product-preserving simplicial presheaf
diagram `F`. -/
theorem presheaf_lemma_5_5_9_9 {C : SmallSimplicialCategory.{u}} (P : Products C) :
    (letI := SimplicialPresheafDiagram.projectiveModelCategory C
     letI := SimplicialProductPreservingModel.modelCategory P
     IsQuillenAdjunction (reflectionAdjunction P)) ∧
    (letI := SimplicialPresheafDiagram.projectiveModelCategory C
     ∀ (F : SimplicialPresheafDiagram C), Diagram.WeaklyPreservesProducts P F →
       [IsCofibrant F] → WeakEquivalence ((reflectionAdjunction P).unit.app F)) :=
  ⟨SimplicialProductPreservingModel.reflection_isQuillenAdjunction P,
    fun F hw ↦ SimplicialProductPreservingModel.unit_weakEquivalence P F hw⟩

/-- **HTT Lemma 5.5.9.9** (combined statement, ordinary-category form matching Proposition 5.5.9.2):
for any ordinary small category `C` admitting finite products, (1) the reflection adjunction
`ProductPreservingDiagramModel.reflectionAdjunction` is a Quillen adjunction, and (2) its unit is
a weak equivalence at every projectively cofibrant weakly finite-product-preserving diagram
`F : C ⥤ SSet.{u}`. -/
theorem ordinary_lemma_5_5_9_9 (C : Type u) [SmallCategory C] [HasFiniteProducts C] :
    (letI := ProductPreservingDiagramModel.modelCategory (C := C)
     letI := projectiveKanQuillenModelCategory C
     IsQuillenAdjunction (ProductPreservingDiagramModel.reflectionAdjunction (C := C))) ∧
    (letI := projectiveKanQuillenModelCategory C
     ∀ (F : C ⥤ SSet.{u}), ProductPreservingDiagramModel.WeaklyPreservesFiniteProducts F →
       [IsCofibrant F] →
       WeakEquivalence ((ProductPreservingDiagramModel.reflectionAdjunction (C := C)).unit.app F)) :=
  ⟨ProductPreservingDiagramModel.reflection_isQuillenAdjunction (C := C),
    fun F hw ↦ ProductPreservingDiagramModel.unit_weakEquivalence F hw⟩

end

end HigherToposTheory.SimplicialProductPreservingDiagrams
