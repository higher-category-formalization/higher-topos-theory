module

public import HigherToposTheory.Chapter5.ProductPreservingDiagramModel
import HigherToposTheory.Chapter1.SimplicialGeometricEnrichment
import all HigherToposTheory.Chapter5.ProductPreservingDiagramModel
import all HigherToposTheory.Chapter5.ProductExtensionAlpha
import all HigherToposTheory.Chapter5.EnrichedProductExtensionCofibrancy
import all HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import all HigherToposTheory.Chapter1.ProjectiveDiagramModel

/-!
# Strictly product-preserving diagrams model weakly product-preserving ones

[HTT Lemma 5.5.9.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=537) and
[HTT Proposition 5.5.9.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=535) (Bergner),
April 2017, printed pp. 517-520.

Let `C` be a small category with finite products. The unit of the reflection onto strictly
product-preserving simplicial diagrams is a weak equivalence at each projectively cofibrant
diagram that preserves finite products up to weak homotopy equivalence. It follows that the right
derived functor of the inclusion is fully faithful, with the weakly product-preserving diagrams as
its essential image.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open HomotopicalAlgebra MorphismProperty

universe u

namespace HigherToposTheory.ProductPreservingDiagramModel

noncomputable section

set_option backward.isDefEq.respectTransparency false

open EnrichedProductReflection

variable {C : Type u} [SmallCategory C] [HasFiniteProducts C]

/-- A simplicial diagram preserves finite products up to weak homotopy equivalence when, for every
finite family of objects, the map from the value at the product to the product of the values is a
weak homotopy equivalence. The empty family says that the value at the terminal object is weakly
contractible. No value is required to be a Kan complex. -/
@[expose] def WeaklyPreservesFiniteProducts (F : C ⥤ SSet.{u}) : Prop :=
  ∀ (J : Type) [Finite J] (X : J → C), simplicialGeometricWeakEquivalences (piComparison F X)

section WeakPreservation

private local instance : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty :=
  Diagram.weakEquivalences_twoOutOfThree

private theorem geom_iso_comp_iff {X Y Z : SSet.{u}} (e : X ⟶ Y) [IsIso e] (f : Y ⟶ Z) :
    simplicialGeometricWeakEquivalences (e ≫ f) ↔ simplicialGeometricWeakEquivalences f :=
  simplicialGeometricWeakEquivalences.precomp_iff _ _ (Diagram.weakEquivalence_of_isIso e)

private theorem geom_comp_iso_iff {X Y Z : SSet.{u}} (f : X ⟶ Y) (e : Y ⟶ Z) [IsIso e] :
    simplicialGeometricWeakEquivalences (f ≫ e) ↔ simplicialGeometricWeakEquivalences f :=
  simplicialGeometricWeakEquivalences.postcomp_iff _ _ (Diagram.weakEquivalence_of_isIso e)

private theorem piComparison_iff_productMap (F : C ⥤ SSet.{u}) {k : ℕ} (X : Fin k → C) :
    simplicialGeometricWeakEquivalences (piComparison F X) ↔
      simplicialGeometricWeakEquivalences (productMap F X) := by
  let e := (productIsProduct fun i ↦ F.obj (X i)).conePointUniqueUpToIso
    (tupleIsLimit fun i ↦ F.obj (X i))
  have h : piComparison F X ≫ e.hom = productMap F X := by
    apply (tupleIsLimit fun i ↦ F.obj (X i)).hom_ext
    rintro ⟨i⟩
    rw [Category.assoc, IsLimit.conePointUniqueUpToIso_hom_comp]
    exact piComparison_comp_π F X i
  rw [← h, geom_comp_iso_iff]

/-- It suffices to test families indexed by the standard finite types. -/
private theorem weaklyPreserves_iff_productMap (F : C ⥤ SSet.{u}) :
    WeaklyPreservesFiniteProducts F ↔ ∀ (k : ℕ) (X : Fin k → C),
      simplicialGeometricWeakEquivalences (productMap F X) := by
  refine ⟨fun h k X ↦ (piComparison_iff_productMap F X).1 (h _ X), fun h J _ X ↦ ?_⟩
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  have sq : F.map (Pi.reindex e.symm X).hom ≫ piComparison F X =
      piComparison F (X ∘ e.symm) ≫ (Pi.reindex e.symm fun j ↦ F.obj (X j)).hom := by
    apply Pi.hom_ext
    intro j
    obtain ⟨i, rfl⟩ := e.symm.surjective j
    rw [Category.assoc, Category.assoc, piComparison_comp_π, ← F.map_comp, Pi.reindex_hom_π]
    exact ((congrArg (piComparison F (X ∘ e.symm) ≫ ·)
      (Pi.reindex_hom_π e.symm (fun j ↦ F.obj (X j)) i)).trans
        (piComparison_comp_π F (X ∘ e.symm) i)).symm
  rw [← geom_iso_comp_iff (F.map (Pi.reindex e.symm X).hom), sq, geom_comp_iso_iff]
  exact (piComparison_iff_productMap F _).2 (h k _)

/-- Every diagram that preserves finite products strictly does so up to weak equivalence. -/
theorem weaklyPreservesFiniteProducts_of_preserves (F : C ⥤ SSet.{u}) [PreservesFiniteProducts F] :
    WeaklyPreservesFiniteProducts F := by
  rw [weaklyPreserves_iff_productMap]
  intro k X
  have := (preservesFiniteProducts_iff F).1 inferInstance k X
  exact Diagram.weakEquivalence_of_isIso _

private def tupleMap {k : ℕ} {A B : Fin k → SSet.{u}} (f : ∀ i, A i ⟶ B i) : tuple A ⟶ tuple B :=
  tupleLift fun i ↦ tupleProjection A i ≫ f i

private def tupleSucc {k : ℕ} (A : Fin (k + 1) → SSet.{u}) :
    tuple A ⟶ A 0 ⊗ tuple (fun i ↦ A i.succ) :=
  CartesianMonoidalCategory.lift (tupleProjection A 0) (tupleLift fun i ↦ tupleProjection A i.succ)

private instance {k : ℕ} (A : Fin (k + 1) → SSet.{u}) : IsIso (tupleSucc A) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  refine (isIso_iff_bijective _).2 ⟨fun x y h ↦ ?_, fun z ↦ ⟨Fin.cons z.1 z.2, rfl⟩⟩
  obtain ⟨h₀, h₁⟩ := Prod.mk.inj
    (show (x 0, fun i : Fin k ↦ x i.succ) = (y 0, fun i : Fin k ↦ y i.succ) from h)
  exact funext fun i ↦ Fin.cases h₀ (fun j ↦ congrFun h₁ j) i

/-- Finite products of weak homotopy equivalences are weak homotopy equivalences. -/
private theorem tupleMap_weakEquivalence {k : ℕ} {A B : Fin k → SSet.{u}} (f : ∀ i, A i ⟶ B i)
    (hf : ∀ i, simplicialGeometricWeakEquivalences (f i)) :
    simplicialGeometricWeakEquivalences (tupleMap f) := by
  induction k with
  | zero =>
    have : IsIso (tupleMap f) := by
      rw [NatTrans.isIso_iff_isIso_app]
      exact fun n ↦ (isIso_iff_bijective _).2
        ⟨fun _ _ _ ↦ funext fun i ↦ i.elim0, fun _ ↦ ⟨fun i ↦ i.elim0, funext fun i ↦ i.elim0⟩⟩
    exact Diagram.weakEquivalence_of_isIso _
  | succ k ih =>
    have sq : tupleMap f ≫ tupleSucc B = tupleSucc A ≫ (f 0 ⊗ₘ tupleMap fun i ↦ f i.succ) := rfl
    rw [← geom_comp_iso_iff _ (tupleSucc B), sq, geom_iso_comp_iff]
    exact simplicialGeometricWeakEquivalences_tensor _ _ (hf 0) (ih _ fun i ↦ hf i.succ)

/-- Preservation of finite products up to weak equivalence is invariant under pointwise weak
homotopy equivalences. -/
theorem weaklyPreservesFiniteProducts_iff_of_weakEquivalence {F G : C ⥤ SSet.{u}} (f : F ⟶ G)
    (hf : ∀ c, simplicialGeometricWeakEquivalences (f.app c)) :
    WeaklyPreservesFiniteProducts F ↔ WeaklyPreservesFiniteProducts G := by
  rw [weaklyPreserves_iff_productMap, weaklyPreserves_iff_productMap]
  refine forall_congr' fun k ↦ forall_congr' fun X ↦ ?_
  have sq : f.app _ ≫ productMap G X = productMap F X ≫ tupleMap fun i ↦ f.app (X i) := by
    apply (tupleIsLimit fun i ↦ G.obj (X i)).hom_ext
    rintro ⟨i⟩
    exact (f.naturality (Pi.π X i)).symm
  rw [← simplicialGeometricWeakEquivalences.precomp_iff (f.app _) (productMap G X) (hf _), sq]
  exact (simplicialGeometricWeakEquivalences.postcomp_iff _ _
    (tupleMap_weakEquivalence _ fun i ↦ hf _)).symm

end WeakPreservation

section Unit

open scoped SSet.modelCategoryQuillen

omit [HasFiniteProducts C] in
private theorem enrich_projectivelyCofibrant (F : C ⥤ SSet.{u})
    (hF : letI := projectiveKanQuillenModelCategory C; IsCofibrant F)
    {I : SimplicialPresheafDiagram (Base (C := C))} (hI : IsInitial I) :
    Diagram.projectiveCofibrations (Base (C := C)) (hI.to (enrich F)) := by
  let := projectiveKanQuillenModelCategory C
  have := hF
  intro P Q p hp
  have hp' : trivialFibrations (C ⥤ SSet.{u}) (ordinaryFunctor.map p) := by
    let := kanQuillenModelCategory.{u}
    have h (c : C) : trivialFibrations SSet.{u} (SimplicialPresheafDiagram.component p (op c)) := by
      rw [trivialFibrations_eq_boundaryRlp]
      exact hp (op c)
    refine ⟨?_, ?_⟩
    · rw [projectiveKanQuillenModelCategory_fibrations_eq_hornRlp,
        ← modelCategoryQuillen.fibrations_eq]
      exact fun c ↦ (h c).1
    · rw [projectiveKanQuillenModelCategory_geometricWeakEquivalences]
      exact fun c ↦ (h c).2
  refine ⟨fun {f g} _ ↦ ?_⟩
  let g' : F ⟶ ordinaryDiagram Q := (ordinaryEnrichIso F).inv ≫ ordinaryFunctor.map g
  let sq : CommSq (initial.to (ordinaryDiagram P)) (initial.to F) (ordinaryFunctor.map p) g' :=
    ⟨initial.hom_ext _ _⟩
  have := ((mem_trivialFibrations_iff _).1 hp').1
  have := ((mem_trivialFibrations_iff _).1 hp').2
  let l : enrich F ⟶ P :=
    (ordinaryHomEquiv _ _).symm ((ordinaryEnrichIso F).hom ≫ sq.lift)
  refine ⟨⟨⟨l, hI.hom_ext _ _, ?_⟩⟩⟩
  apply (ordinaryHomEquiv _ _).injective
  change ordinaryFunctor.map (l ≫ p) = ordinaryFunctor.map g
  have hl : ordinaryFunctor.map l = (ordinaryEnrichIso F).hom ≫ sq.lift :=
    (ordinaryHomEquiv _ _).apply_symm_apply _
  rw [Functor.map_comp, hl, Category.assoc, sq.fac_right]
  exact (ordinaryEnrichIso F).hom_inv_id_assoc _

private theorem enrich_weaklyPreserves (F : C ⥤ SSet.{u}) (hF : WeaklyPreservesFiniteProducts F) :
    Diagram.WeaklyPreservesProducts products (enrich F) := by
  intro X
  have h := (weaklyPreserves_iff_productMap F).1 hF X.size fun i ↦ (X.obj i).unop
  have e : Diagram.productComparison products (enrich F) X =
      productMap F (fun i ↦ (X.obj i).unop) := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro v
    exact funext fun i ↦ enrich_act F (Pi.π (fun j ↦ (X.obj j).unop) i) v
  rw [e]
  exact h

private theorem reflectionUnit_app (F : C ⥤ SSet.{u}) (c : C) :
    (reflectionUnit F).app c =
      SimplicialPresheafDiagram.component (Diagram.unit products (enrich F)) (op c) := by
  change 𝟙 _ ≫ _ = _
  exact Category.id_comp _

/-- The second assertion of Lemma 5.5.9.9 for a diagram of Kan complexes. -/
private theorem reflectionUnit_weakEquivalence_of_kanComplex (F : C ⥤ SSet.{u})
    (hF : letI := projectiveKanQuillenModelCategory C; IsCofibrant F)
    (hw : WeaklyPreservesFiniteProducts F) (hK : ∀ c, (F.obj c).KanComplex) (c : C) :
    simplicialGeometricWeakEquivalences ((reflectionUnit F).app c) := by
  have : (Diagram.terminalValue products (enrich F)).KanComplex := hK _
  rw [reflectionUnit_app]
  exact Diagram.unit_weakEquivalence_of_kanComplex products
    (Diagram.isInitialOfEmpty (Diagram.emptyDiagram _) fun _ _ ↦ ⟨fun p ↦ p.elim⟩)
    (enrich_projectivelyCofibrant F hF _) (enrich_weaklyPreserves F hw) (op c)

omit [HasFiniteProducts C] in
private theorem weakEquivalences_ambient_iff {F G : C ⥤ SSet.{u}} (f : F ⟶ G) :
    letI := projectiveKanQuillenModelCategory C
    WeakEquivalence f ↔ ∀ c, simplicialGeometricWeakEquivalences (f.app c) := by
  let := projectiveKanQuillenModelCategory C
  rw [weakEquivalence_iff, projectiveKanQuillenModelCategory_geometricWeakEquivalences]
  rfl

private theorem weakEquivalence_strict_iff {X Y : Diagram C} (f : X ⟶ Y) :
    letI := projectiveKanQuillenModelCategory C
    letI := (modelCategory (C := C)).categoryWithWeakEquivalences
    WeakEquivalence f ↔ WeakEquivalence ((inclusion C).map f) := by
  let := projectiveKanQuillenModelCategory C
  let strict := modelCategory (C := C)
  let : CategoryWithWeakEquivalences (Diagram C) := strict.categoryWithWeakEquivalences
  rw [weakEquivalences_ambient_iff, weakEquivalence_iff]
  exact weakEquivalences_iff f

omit [HasFiniteProducts C] in
private theorem kanComplex_of_isFibrant (F : C ⥤ SSet.{u})
    (hF : letI := projectiveKanQuillenModelCategory C; IsFibrant F) (c : C) :
    (F.obj c).KanComplex := by
  let := projectiveKanQuillenModelCategory C
  have hf := (fibration_iff _).1 ((isFibrant_iff F).1 hF)
  rw [projectiveKanQuillenModelCategory_fibrations_eq_hornRlp] at hf
  have : Fibration ((terminal.from F).app c) :=
    (modelCategoryQuillen.fibration_iff ((terminal.from F).app c)).2 (hf c)
  exact (isFibrant_iff_of_isTerminal ((terminal.from F).app c)
    (terminalIsTerminal.isTerminalObj ((evaluation C SSet.{u}).obj c) _)).2 this

private theorem reflectionAdjunction_unit_app (F : C ⥤ SSet.{u}) :
    (reflectionAdjunction (C := C)).unit.app F = reflectionUnit F := by
  change reflectionUnit F ≫ (inclusion C).map (𝟙 (reflectionObj F)) = _
  exact Category.comp_id _

/-- HTT Lemma 5.5.9.9(2). If a simplicial diagram `F` on a small category with finite products is
projectively cofibrant and preserves finite products up to weak homotopy equivalence, then the
unit from `F` to its strictly product-preserving reflection is a weak equivalence. The first
assertion of the lemma is `reflection_isQuillenAdjunction`. The source states the lemma for a
simplicial category `C`, although it takes the adjunction from Proposition 5.5.9.2, where `C` is an
ordinary category. For simplicial `C` see `unit_weakEquivalence_of_kanComplex`, which assumes that
the value at the terminal object is a Kan complex. -/
theorem unit_weakEquivalence (F : C ⥤ SSet.{u}) (hw : WeaklyPreservesFiniteProducts F) :
    letI := projectiveKanQuillenModelCategory C
    [IsCofibrant F] → WeakEquivalence ((reflectionAdjunction (C := C)).unit.app F) := by
  let := projectiveKanQuillenModelCategory C
  let strict := modelCategory (C := C)
  let : CategoryWithWeakEquivalences (Diagram C) := strict.categoryWithWeakEquivalences
  intro _
  let j := FibrantObject.HoCat.iResolutionObj F
  let F' := FibrantObject.HoCat.resolutionObj F
  have : IsCofibrant F' := isCofibrant_of_cofibration j
  have hw' : WeaklyPreservesFiniteProducts F' :=
    (weaklyPreservesFiniteProducts_iff_of_weakEquivalence j
      ((weakEquivalences_ambient_iff j).1 inferInstance)).1 hw
  have h' : WeakEquivalence ((reflectionAdjunction (C := C)).unit.app F') := by
    rw [weakEquivalences_ambient_iff, reflectionAdjunction_unit_app]
    exact reflectionUnit_weakEquivalence_of_kanComplex F' inferInstance hw'
      (kanComplex_of_isFibrant F' inferInstance)
  have hj : WeakEquivalence ((inclusion C).map (reflection.map j)) :=
    (weakEquivalence_strict_iff _).1
      ((reflection_isQuillenAdjunction (C := C)).map_cofibrant_weakEquivalence j)
  have sq := (reflectionAdjunction (C := C)).unit.naturality j
  have : WeakEquivalence ((reflectionAdjunction (C := C)).unit.app F ≫
      (inclusion C).map (reflection.map j)) := by
    change WeakEquivalence ((reflectionAdjunction (C := C)).unit.app F ≫
      (reflection ⋙ inclusion C).map j)
    rw [← sq]
    change WeakEquivalence (j ≫ (reflectionAdjunction (C := C)).unit.app F')
    infer_instance
  exact weakEquivalence_of_postcomp _ ((inclusion C).map (reflection.map j))

end Unit

section Derived

/-- The localization of all simplicial diagrams at the pointwise weak homotopy equivalences. This
is the homotopy category of the projective model category. Its objects are those of the diagram
category. -/
abbrev HomotopyCategory (C : Type u) [SmallCategory C] :=
  letI := projectiveKanQuillenModelCategory C
  (weakEquivalences (C ⥤ SSet.{u})).Localization

/-- The localization functor of simplicial diagrams. -/
abbrev toHomotopyCategory (C : Type u) [SmallCategory C] :
    (C ⥤ SSet.{u}) ⥤ HomotopyCategory C :=
  letI := projectiveKanQuillenModelCategory C
  (weakEquivalences (C ⥤ SSet.{u})).Q

/-- The homotopy category of the model category of strictly product-preserving diagrams, as the
localization at its weak equivalences. -/
abbrev StrictHomotopyCategory (C : Type u) [SmallCategory C] [HasFiniteProducts C] :=
  letI := (modelCategory (C := C)).categoryWithWeakEquivalences
  (weakEquivalences (Diagram C)).Localization

/-- The localization functor of strictly product-preserving diagrams. -/
abbrev toStrictHomotopyCategory (C : Type u) [SmallCategory C] [HasFiniteProducts C] :
    Diagram C ⥤ StrictHomotopyCategory C :=
  letI := (modelCategory (C := C)).categoryWithWeakEquivalences
  (weakEquivalences (Diagram C)).Q

/-- The right derived functor `RG` of the inclusion of strictly product-preserving diagrams into
all simplicial diagrams with the projective model structure. -/
@[expose] def derivedInclusion (C : Type u) [SmallCategory C] [HasFiniteProducts C] :
    StrictHomotopyCategory C ⥤ HomotopyCategory C :=
  letI := projectiveKanQuillenModelCategory C
  letI := modelCategory (C := C)
  (reflection_isQuillenAdjunction (C := C)).rightDerived

/-- The canonical comparison from the inclusion to its right derived functor. -/
def derivedInclusionComparison (C : Type u) [SmallCategory C] [HasFiniteProducts C] :
    inclusion C ⋙ toHomotopyCategory C ⟶ toStrictHomotopyCategory C ⋙ derivedInclusion C :=
  letI := projectiveKanQuillenModelCategory C
  letI := modelCategory (C := C)
  (reflection_isQuillenAdjunction (C := C)).rightComparison

private def derivedReflection (C : Type u) [SmallCategory C] [HasFiniteProducts C] :
    HomotopyCategory C ⥤ StrictHomotopyCategory C :=
  letI := projectiveKanQuillenModelCategory C
  letI := modelCategory (C := C)
  (reflection_isQuillenAdjunction (C := C)).leftDerived

private def derivedReflectionComparison (C : Type u) [SmallCategory C] [HasFiniteProducts C] :
    toHomotopyCategory C ⋙ derivedReflection C ⟶ reflection ⋙ toStrictHomotopyCategory C :=
  letI := projectiveKanQuillenModelCategory C
  letI := modelCategory (C := C)
  (reflection_isQuillenAdjunction (C := C)).leftComparison

private def derivedAdjunction (C : Type u) [SmallCategory C] [HasFiniteProducts C] :
    derivedReflection C ⊣ derivedInclusion C :=
  letI := projectiveKanQuillenModelCategory C
  letI := modelCategory (C := C)
  (reflection_isQuillenAdjunction (C := C)).derivedAdjunction

omit [HasFiniteProducts C] in
private theorem isIso_toHomotopyCategory_map_iff {F G : C ⥤ SSet.{u}} (f : F ⟶ G) :
    IsIso ((toHomotopyCategory C).map f) ↔
      ∀ c, simplicialGeometricWeakEquivalences (f.app c) := by
  let := projectiveKanQuillenModelCategory C
  rw [← weakEquivalences_ambient_iff]
  exact (weakEquivalence_iff_localization_isIso f).symm

private theorem isIso_toStrictHomotopyCategory_map_iff {X Y : Diagram C} (f : X ⟶ Y) :
    IsIso ((toStrictHomotopyCategory C).map f) ↔
      ∀ c, simplicialGeometricWeakEquivalences (f.hom.app c) := by
  let := modelCategory (C := C)
  let : CategoryWithWeakEquivalences (Diagram C) :=
    (modelCategory (C := C)).categoryWithWeakEquivalences
  exact (weakEquivalence_iff_localization_isIso f).symm.trans
    ((weakEquivalence_iff f).trans (weakEquivalences_iff f))

private theorem derivedInclusionComparison_isIso_of_fibrant (Y : Diagram C)
    (hY : letI := modelCategory (C := C); IsFibrant Y) :
    IsIso ((derivedInclusionComparison C).app Y) := by
  let := projectiveKanQuillenModelCategory C
  let := modelCategory (C := C)
  have := hY
  exact (reflection_isQuillenAdjunction (C := C)).isIso_rightComparison Y

/-- The inclusion preserves all weak equivalences, so its right derived functor is computed by the
inclusion itself at every strictly product-preserving diagram, fibrant or not. -/
instance derivedInclusionComparison_isIso : IsIso (derivedInclusionComparison C) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro Y
  obtain ⟨Z, i, hZ, hi⟩ : ∃ (Z : Diagram C) (i : Y ⟶ Z),
      (letI := modelCategory (C := C); IsFibrant Z) ∧
        ∀ c, simplicialGeometricWeakEquivalences (i.hom.app c) := by
    let := modelCategory (C := C)
    let : CategoryWithWeakEquivalences (Diagram C) :=
      (modelCategory (C := C)).categoryWithWeakEquivalences
    exact ⟨_, FibrantObject.HoCat.iResolutionObj Y, inferInstance,
      (weakEquivalences_iff _).1 ((weakEquivalence_iff _).1 inferInstance)⟩
  have := derivedInclusionComparison_isIso_of_fibrant Z hZ
  have : IsIso ((toStrictHomotopyCategory C).map i) :=
    (isIso_toStrictHomotopyCategory_map_iff i).2 hi
  have : IsIso ((toHomotopyCategory C).map ((inclusion C).map i)) :=
    (isIso_toHomotopyCategory_map_iff _).2 hi
  have sq := (derivedInclusionComparison C).naturality i
  have : IsIso ((derivedInclusionComparison C).app Y ≫
      (derivedInclusion C).map ((toStrictHomotopyCategory C).map i)) := by
    change IsIso ((derivedInclusionComparison C).app Y ≫
      (toStrictHomotopyCategory C ⋙ derivedInclusion C).map i)
    rw [← sq]
    change IsIso ((toHomotopyCategory C).map ((inclusion C).map i) ≫ _)
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((derivedInclusion C).map ((toStrictHomotopyCategory C).map i))

/-- The derived adjunct of a map out of the reflection of a cofibrant diagram. -/
private theorem derivedAdjunction_unit_comp {X : C ⥤ SSet.{u}} {Y : Diagram C}
    (f : reflection.obj X ⟶ Y) :
    (derivedAdjunction C).unit.app ((toHomotopyCategory C).obj X) ≫
        (derivedInclusion C).map ((derivedReflectionComparison C).app X ≫
          (toStrictHomotopyCategory C).map f) =
      (toHomotopyCategory C).map
        ((reflectionAdjunction (C := C)).unit.app X ≫ (inclusion C).map f) ≫
          (derivedInclusionComparison C).app Y := by
  let := projectiveKanQuillenModelCategory C
  let := modelCategory (C := C)
  have h := (reflection_isQuillenAdjunction (C := C)).derived_homEquiv f
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit] at h
  exact h

private theorem derivedReflectionComparison_isIso (X : C ⥤ SSet.{u})
    (hX : letI := projectiveKanQuillenModelCategory C; IsCofibrant X) :
    IsIso ((derivedReflectionComparison C).app X) := by
  let := projectiveKanQuillenModelCategory C
  let := modelCategory (C := C)
  have := hX
  exact (reflection_isQuillenAdjunction (C := C)).isIso_leftComparison X

omit [HasFiniteProducts C] in
/-- A cofibrant approximation by a pointwise weak homotopy equivalence. -/
private theorem exists_cofibrant (F : C ⥤ SSet.{u}) :
    ∃ (X : C ⥤ SSet.{u}) (p : X ⟶ F),
      (letI := projectiveKanQuillenModelCategory C; IsCofibrant X) ∧
        ∀ c, simplicialGeometricWeakEquivalences (p.app c) := by
  let := projectiveKanQuillenModelCategory C
  exact ⟨_, CofibrantObject.HoCat.pResolutionObj F, inferInstance,
    (weakEquivalences_ambient_iff _).1 inferInstance⟩

private theorem unit_app_weakEquivalence (X : C ⥤ SSet.{u})
    (hX : letI := projectiveKanQuillenModelCategory C; IsCofibrant X)
    (hw : WeaklyPreservesFiniteProducts X) (c : C) :
    simplicialGeometricWeakEquivalences (((reflectionAdjunction (C := C)).unit.app X).app c) := by
  let := projectiveKanQuillenModelCategory C
  have := hX
  exact (weakEquivalences_ambient_iff _).1 (unit_weakEquivalence X hw) c

private theorem derivedUnit_isIso_of_cofibrant (X : C ⥤ SSet.{u})
    (hX : letI := projectiveKanQuillenModelCategory C; IsCofibrant X)
    (hw : WeaklyPreservesFiniteProducts X) :
    IsIso ((derivedAdjunction C).unit.app ((toHomotopyCategory C).obj X)) := by
  have e₁ : (derivedReflectionComparison C).app X ≫
      (toStrictHomotopyCategory C).map (𝟙 (reflection.obj X)) =
        (derivedReflectionComparison C).app X := by
    rw [CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  have e₂ : (reflectionAdjunction (C := C)).unit.app X ≫
      (inclusion C).map (𝟙 (reflection.obj X)) = (reflectionAdjunction (C := C)).unit.app X :=
    Category.comp_id _
  have h := derivedAdjunction_unit_comp (𝟙 (reflection.obj X))
  rw [e₁, e₂] at h
  have := derivedReflectionComparison_isIso X hX
  have : IsIso ((toHomotopyCategory C).map ((reflectionAdjunction (C := C)).unit.app X)) :=
    (isIso_toHomotopyCategory_map_iff _).2 (unit_app_weakEquivalence X hX hw)
  have : IsIso ((derivedAdjunction C).unit.app ((toHomotopyCategory C).obj X) ≫
      (derivedInclusion C).map ((derivedReflectionComparison C).app X)) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_right _
    ((derivedInclusion C).map ((derivedReflectionComparison C).app X))

private theorem derivedUnit_isIso (F : C ⥤ SSet.{u}) (hw : WeaklyPreservesFiniteProducts F) :
    IsIso ((derivedAdjunction C).unit.app ((toHomotopyCategory C).obj F)) := by
  obtain ⟨X, p, hX, hp⟩ := exists_cofibrant F
  have : IsIso ((toHomotopyCategory C).map p) := (isIso_toHomotopyCategory_map_iff p).2 hp
  have := derivedUnit_isIso_of_cofibrant X hX
    ((weaklyPreservesFiniteProducts_iff_of_weakEquivalence p hp).2 hw)
  exact (NatTrans.isIso_app_iff_of_iso (derivedAdjunction C).unit
    (asIso ((toHomotopyCategory C).map p))).1 this

/-- Step (i) of the proof of Proposition 5.5.9.2. -/
private instance derivedCounit_isIso : IsIso (derivedAdjunction C).counit := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro Z
  obtain ⟨Y, rfl⟩ : ∃ Y, (toStrictHomotopyCategory C).obj Y = Z :=
    (Localization.Construction.objEquiv _).surjective Z
  obtain ⟨X, p, hX, hp⟩ := exists_cofibrant Y.obj
  have : PreservesFiniteProducts Y.obj := Y.property
  have hw : WeaklyPreservesFiniteProducts X :=
    (weaklyPreservesFiniteProducts_iff_of_weakEquivalence p hp).2
      (weaklyPreservesFiniteProducts_of_preserves Y.obj)
  let f : reflection.obj X ⟶ Y := ((reflectionAdjunction (C := C)).homEquiv X Y).symm p
  have hf : (reflectionAdjunction (C := C)).unit.app X ≫ (inclusion C).map f = p :=
    ((reflectionAdjunction (C := C)).homEquiv_unit X Y f).symm.trans
      (Equiv.apply_symm_apply _ _)
  have : IsIso ((toStrictHomotopyCategory C).map f) := by
    refine (isIso_toStrictHomotopyCategory_map_iff f).2 fun c ↦ ?_
    have := Diagram.weakEquivalences_twoOutOfThree.{u}
    refine simplicialGeometricWeakEquivalences.of_precomp _ _
      (unit_app_weakEquivalence X hX hw c) ?_
    have hc : ((reflectionAdjunction (C := C)).unit.app X).app c ≫ f.hom.app c = p.app c :=
      congrArg (fun g ↦ g.app c) hf
    exact hc ▸ hp c
  have := derivedReflectionComparison_isIso X hX
  have := derivedUnit_isIso X hw
  let e := asIso ((derivedReflectionComparison C).app X ≫ (toStrictHomotopyCategory C).map f)
  refine (NatTrans.isIso_app_iff_of_iso (derivedAdjunction C).counit e).1 ?_
  have ht := (derivedAdjunction C).left_triangle_components ((toHomotopyCategory C).obj X)
  have : IsIso ((derivedReflection C).map
      ((derivedAdjunction C).unit.app ((toHomotopyCategory C).obj X)) ≫
        (derivedAdjunction C).counit.app ((derivedReflection C).obj
          ((toHomotopyCategory C).obj X))) := by
    rw [ht]
    exact IsIso.id _
  have h : IsIso ((derivedAdjunction C).counit.app ((derivedReflection C).obj
      ((toHomotopyCategory C).obj X))) :=
    IsIso.of_isIso_comp_left ((derivedReflection C).map
      ((derivedAdjunction C).unit.app ((toHomotopyCategory C).obj X))) _
  exact h

/-- HTT Proposition 5.5.9.2 (Bergner), first assertion. The right derived functor of the inclusion
of strictly product-preserving diagrams is fully faithful. -/
def derivedInclusionFullyFaithful (C : Type u) [SmallCategory C] [HasFiniteProducts C] :
    (derivedInclusion C).FullyFaithful :=
  (derivedAdjunction C).fullyFaithfulROfIsIsoCounit

instance : (derivedInclusion C).Full := (derivedInclusionFullyFaithful C).full

instance : (derivedInclusion C).Faithful := (derivedInclusionFullyFaithful C).faithful

private theorem exists_bifibrant (F : C ⥤ SSet.{u}) :
    ∃ X : C ⥤ SSet.{u}, (letI := projectiveKanQuillenModelCategory C
      IsCofibrant X ∧ IsFibrant X) ∧
      (WeaklyPreservesFiniteProducts X ↔ WeaklyPreservesFiniteProducts F) ∧
        Nonempty ((toHomotopyCategory C).obj X ≅ (toHomotopyCategory C).obj F) := by
  obtain ⟨X, p, hX, hp⟩ := exists_cofibrant F
  let := projectiveKanQuillenModelCategory C
  have := hX
  let j := FibrantObject.HoCat.iResolutionObj X
  have hj := (weakEquivalences_ambient_iff j).1 inferInstance
  have : IsIso ((toHomotopyCategory C).map p) := (isIso_toHomotopyCategory_map_iff p).2 hp
  have : IsIso ((toHomotopyCategory C).map j) := (isIso_toHomotopyCategory_map_iff j).2 hj
  exact ⟨_, ⟨isCofibrant_of_cofibration j, inferInstance⟩,
    (weaklyPreservesFiniteProducts_iff_of_weakEquivalence j hj).symm.trans
      (weaklyPreservesFiniteProducts_iff_of_weakEquivalence p hp),
    ⟨(asIso ((toHomotopyCategory C).map j)).symm ≪≫ asIso ((toHomotopyCategory C).map p)⟩⟩

/-- Preservation of finite products up to weak homotopy equivalence depends only on the
isomorphism class in the homotopy category. -/
theorem weaklyPreservesFiniteProducts_iff_of_iso {F G : C ⥤ SSet.{u}}
    (e : (toHomotopyCategory C).obj F ≅ (toHomotopyCategory C).obj G) :
    WeaklyPreservesFiniteProducts F ↔ WeaklyPreservesFiniteProducts G := by
  obtain ⟨X, hX, hXF, ⟨a⟩⟩ := exists_bifibrant F
  obtain ⟨Y, hY, hYG, ⟨b⟩⟩ := exists_bifibrant G
  rw [← hXF, ← hYG]
  let := projectiveKanQuillenModelCategory C
  have := hX.1
  have := hY.2
  obtain ⟨f, hf⟩ := map_surjective_of_isLocalization (X := X) (Y := Y) (toHomotopyCategory C)
    (a ≪≫ e ≪≫ b.symm).hom
  exact weaklyPreservesFiniteProducts_iff_of_weakEquivalence f
    ((isIso_toHomotopyCategory_map_iff f).1 (hf ▸ inferInstance))

/-- HTT Proposition 5.5.9.2 (Bergner), second assertion. A simplicial diagram, as an object of the
homotopy category, belongs to the essential image of the right derived functor of the inclusion
exactly when it preserves finite products up to weak homotopy equivalence. -/
theorem essImage_derivedInclusion_iff (F : C ⥤ SSet.{u}) :
    (derivedInclusion C).essImage ((toHomotopyCategory C).obj F) ↔
      WeaklyPreservesFiniteProducts F := by
  constructor
  · rintro ⟨Z, ⟨e⟩⟩
    obtain ⟨Y, rfl⟩ : ∃ Y, (toStrictHomotopyCategory C).obj Y = Z :=
      (Localization.Construction.objEquiv _).surjective Z
    have : PreservesFiniteProducts Y.obj := Y.property
    exact (weaklyPreservesFiniteProducts_iff_of_iso
      ((asIso (derivedInclusionComparison C)).app Y ≪≫ e)).1
        (weaklyPreservesFiniteProducts_of_preserves Y.obj)
  · intro hw
    have := derivedUnit_isIso F hw
    exact ⟨_, ⟨(asIso ((derivedAdjunction C).unit.app ((toHomotopyCategory C).obj F))).symm⟩⟩

end Derived

end

end HigherToposTheory.ProductPreservingDiagramModel
