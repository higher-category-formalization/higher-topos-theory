module

public import Mathlib.CategoryTheory.Enriched.FunctorCategory
public import Mathlib.CategoryTheory.WithTerminal.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.CategoryTheory.Localization.Predicate

/-!
# Restriction of an enriched chunk to chosen homotopy classes

[HTT Example A.3.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=904),
April 9, 2017, printed p. 886. The two finite diagram factorizations
restrict along the same inclusion of parameter categories. Their weak
equivalence legs keep the middle object in the prescribed homotopy class.
-/

public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra
open CategoryTheory.Enriched.FunctorCategory

universe u v a b k

namespace HigherToposTheory.EnrichedChunk

noncomputable section

variable (V : Type u) [Category.{v} V] [MonoidalCategory V] [HasLimitsOfSize.{0, 0} V]
variable {A : Type a} [Category.{b} A] [EnrichedOrdinaryCategory V A]

/-- A finite family with common source uses the initial cone on the discrete index. -/
abbrev FanShape (n : ℕ) := WithInitial (Discrete (Fin n))

/-- A finite family with common target uses the terminal cocone on the discrete index. -/
abbrev CofanShape (n : ℕ) := WithTerminal (Discrete (Fin n))

/-- The full subcategory of diagrams whose values lie in the given full subcategory. -/
abbrev Families (P : ObjectProperty A) (J : Type) [SmallCategory J] :=
  ObjectProperty.FullSubcategory (fun D : J ⥤ A ↦ ∀ j, P (D.obj j))

scoped instance familyDiagramEnrichment (J : Type) [SmallCategory J] :
    EnrichedOrdinaryCategory V (J ⥤ A) :=
  enrichedOrdinaryCategory V A J

/-- Evaluation uses the actual end projection on enriched Hom objects. -/
@[expose] def evaluation {J : Type} [SmallCategory J] (P : ObjectProperty A) (j : J) :
    EnrichedFunctor V (Families P J) A where
  obj D := D.obj.obj j
  map D E := enrichedHomπ V D.obj E.obj j
  map_id D := enrichedId_π V D.obj j
  map_comp D E F := enrichedComp_π V D.obj E.obj F.obj j

/-- The legs of an enriched functorial factorization are unit-graded natural transformations. -/
abbrev Leg {J : Type} [SmallCategory J] {P : ObjectProperty A}
    (F G : EnrichedFunctor V (Families P J) A) :=
  GradedNatTrans (𝟙_ (Center V)) F G

/-- Take the actual underlying arrow of a leg at a finite input family. -/
@[expose] def Leg.component {J : Type} [SmallCategory J] {P : ObjectProperty A}
    {F G : EnrichedFunctor V (Families P J) A} (α : Leg V F G) (D : Families P J) :
    F.obj D ⟶ G.obj D :=
  (eHomEquiv V).symm (α.app D)

set_option backward.isDefEq.respectTransparency false in
/-- A diagram arrow gives an enriched natural leg between the two evaluations. -/
@[expose] def evaluationLeg {J : Type} [SmallCategory J] (P : ObjectProperty A) {j k : J}
    (f : j ⟶ k) : Leg V (evaluation V P j) (evaluation V P k) where
  app D := (eHomEquiv V) (D.obj.map f)
  naturality D E := by
    erw [← cancel_epi (λ_ (D ⟶[V] E)).inv]
    simp only [Center.tensorUnit_β, Iso.trans_hom, Iso.symm_hom]
    erw [Category.assoc, Iso.inv_hom_id_assoc, rightUnitor_inv_comp_tensorHom_assoc,
      leftUnitor_inv_comp_tensorHom_assoc]
    exact enrichedHom_condition' V D.obj E.obj f

/-- The underlying component of the evaluation leg is the original diagram arrow. -/
@[simp] theorem evaluationLeg_component {J : Type} [SmallCategory J] (P : ObjectProperty A)
    {j k : J} (f : j ⟶ k) (D : Families P J) :
    (evaluationLeg V P f).component V D = D.obj.map f :=
  (eHomEquiv V).symm_apply_apply _

variable [ModelCategory A]

/-- The functorial factorization of the original product map in A.3.4.1(a). -/
structure FanFactorization (P : ObjectProperty A) (n : ℕ) where
  middle : EnrichedFunctor V (Families P (FanShape n)) A
  middle_mem (D : Families P (FanShape n)) : P (middle.obj D)
  left : Leg V (evaluation V P WithInitial.star) middle
  right (i : Fin n) : Leg V middle (evaluation V P (WithInitial.of (Discrete.mk i)))
  factors (D : Families P (FanShape n)) (i : Fin n) :
    left.component V D ≫ (right i).component V D = D.obj.map (WithInitial.homTo (Discrete.mk i))
  trivialCofibration (D : Families P (FanShape n)) : trivialCofibrations A (left.component V D)
  fibration (D : Families P (FanShape n)) :
    fibrations A (Pi.lift (fun i : Fin n ↦ (right i).component V D))

/-- The functorial factorization of the original coproduct map in A.3.4.1(b). -/
structure CofanFactorization (P : ObjectProperty A) (n : ℕ) where
  middle : EnrichedFunctor V (Families P (CofanShape n)) A
  middle_mem (D : Families P (CofanShape n)) : P (middle.obj D)
  left (i : Fin n) : Leg V (evaluation V P (WithTerminal.of (Discrete.mk i))) middle
  right : Leg V middle (evaluation V P WithTerminal.star)
  factors (D : Families P (CofanShape n)) (i : Fin n) :
    (left i).component V D ≫ right.component V D = D.obj.map (WithTerminal.homFrom (Discrete.mk i))
  cofibration (D : Families P (CofanShape n)) :
    cofibrations A (Sigma.desc (fun i : Fin n ↦ (left i).component V D))
  trivialFibration (D : Families P (CofanShape n)) : trivialFibrations A (right.component V D)

/-- The two enriched functorial factorizations for all finite families in a
full subcategory, including the empty family. -/
structure IsChunk (P : ObjectProperty A) : Prop where
  fan (n : ℕ) : Nonempty (FanFactorization V P n)
  cofan (n : ℕ) : Nonempty (CofanFactorization V P n)

/-- The full subcategory of the original chunk cut out by the specified
isomorphism classes in the model homotopy category. -/
@[expose] def repletePart {ι : Type k} (P : ObjectProperty A) (X : ι → A) : ObjectProperty A :=
  fun Y ↦ P Y ∧ ∃ i, Nonempty ((weakEquivalences A).Q.obj Y ≅ (weakEquivalences A).Q.obj (X i))

/-- Regard the same input diagram as a family in the larger full subcategory. -/
@[expose] def includeFamily {J : Type} [SmallCategory J] {P R : ObjectProperty A}
    (h : R ≤ P) (D : Families R J) : Families P J :=
  ⟨D.obj, fun j ↦ h _ (D.property j)⟩

/-- Restriction along the full inclusion acts on the very same enriched maps
of finite input families. -/
@[expose] def restrictFunctor {J : Type} [SmallCategory J] {P R : ObjectProperty A}
    (h : R ≤ P) (F : EnrichedFunctor V (Families P J) A) :
    EnrichedFunctor V (Families R J) A where
  obj D := F.obj (includeFamily h D)
  map D E := F.map (includeFamily h D) (includeFamily h E)
  map_id D := F.map_id (includeFamily h D)
  map_comp D E F' := F.map_comp (includeFamily h D) (includeFamily h E) (includeFamily h F')

/-- Restriction preserves the enriched naturality of the actual factorization legs. -/
@[expose] def Leg.restrict {J : Type} [SmallCategory J] {P R : ObjectProperty A}
    (h : R ≤ P) {F G : EnrichedFunctor V (Families P J) A} (α : Leg V F G) :
    Leg V (restrictFunctor V h F) (restrictFunctor V h G) where
  app D := α.app (includeFamily h D)
  naturality D E := α.naturality (includeFamily h D) (includeFamily h E)

theorem selected_of_weakEquivalence_from {ι : Type k} {P : ObjectProperty A} {X : ι → A}
    {Y Z : A} (hY : repletePart P X Y) (hZ : P Z) (f : Y ⟶ Z)
    (hf : weakEquivalences A f) : repletePart P X Z := by
  obtain ⟨_, i, ⟨e⟩⟩ := hY
  let Q := (weakEquivalences A).Q
  exact ⟨hZ, i, ⟨(Localization.isoOfHom Q (weakEquivalences A) f hf).symm ≪≫ e⟩⟩

theorem selected_of_weakEquivalence_to {ι : Type k} {P : ObjectProperty A} {X : ι → A}
    {Y Z : A} (hY : repletePart P X Y) (hZ : P Z) (f : Z ⟶ Y)
    (hf : weakEquivalences A f) : repletePart P X Z := by
  obtain ⟨_, i, ⟨e⟩⟩ := hY
  let Q := (weakEquivalences A).Q
  exact ⟨hZ, i, ⟨Localization.isoOfHom Q (weakEquivalences A) f hf ≪≫ e⟩⟩

/-- Restrict the factorization of the product map, retaining all of its
components and its enriched functorial dependence on the input family. -/
@[expose] def FanFactorization.restrict {P : ObjectProperty A} {n : ℕ}
    (F : FanFactorization V P n) {ι : Type k} (X : ι → A) :
    FanFactorization V (repletePart P X) n :=
  let h : repletePart P X ≤ P := fun _ hD ↦ hD.1
  { middle := restrictFunctor V h F.middle
    middle_mem D := selected_of_weakEquivalence_from (D.property WithInitial.star)
      (F.middle_mem (includeFamily h D)) (F.left.component V (includeFamily h D))
      ((weakEquivalence_iff _).1
        ((mem_trivialCofibrations_iff _).1 (F.trivialCofibration (includeFamily h D))).2)
    left := F.left.restrict V h
    right := fun i ↦ (F.right i).restrict V h
    factors := fun D i ↦ F.factors (includeFamily h D) i
    trivialCofibration := fun D ↦ F.trivialCofibration (includeFamily h D)
    fibration := fun D ↦ F.fibration (includeFamily h D) }

/-- Restrict the factorization of the coproduct map, retaining all of its
components and its enriched functorial dependence on the input family. -/
@[expose] def CofanFactorization.restrict {P : ObjectProperty A} {n : ℕ}
    (F : CofanFactorization V P n) {ι : Type k} (X : ι → A) :
    CofanFactorization V (repletePart P X) n :=
  let h : repletePart P X ≤ P := fun _ hD ↦ hD.1
  { middle := restrictFunctor V h F.middle
    middle_mem D := selected_of_weakEquivalence_to (D.property WithTerminal.star)
      (F.middle_mem (includeFamily h D)) (F.right.component V (includeFamily h D))
      ((weakEquivalence_iff _).1
        ((mem_trivialFibrations_iff _).1 (F.trivialFibration (includeFamily h D))).2)
    left := fun i ↦ (F.left i).restrict V h
    right := F.right.restrict V h
    factors := fun D i ↦ F.factors (includeFamily h D) i
    cofibration := fun D ↦ F.cofibration (includeFamily h D)
    trivialFibration := fun D ↦ F.trivialFibration (includeFamily h D) }

/-- The restricted choice has the original action on moving fan families. -/
theorem FanFactorization.restrict_middle_map {P : ObjectProperty A} {n : ℕ}
    (F : FanFactorization V P n) {ι : Type k} (X : ι → A)
    (D E : Families (repletePart P X) (FanShape n)) :
    (F.restrict V X).middle.map D E =
      F.middle.map (includeFamily (fun _ h ↦ h.1) D) (includeFamily (fun _ h ↦ h.1) E) := by
  unfold FanFactorization.restrict
  rfl

/-- The restricted choice has the original action on moving cofan families. -/
theorem CofanFactorization.restrict_middle_map {P : ObjectProperty A} {n : ℕ}
    (F : CofanFactorization V P n) {ι : Type k} (X : ι → A)
    (D E : Families (repletePart P X) (CofanShape n)) :
    (F.restrict V X).middle.map D E =
      F.middle.map (includeFamily (fun _ h ↦ h.1) D) (includeFamily (fun _ h ↦ h.1) E) := by
  unfold CofanFactorization.restrict
  rfl

/-- **HTT Example A.3.4.5.** The part of an enriched chunk consisting of
objects in the specified homotopy classes is again an enriched chunk. -/
theorem IsChunk.repletePart {P : ObjectProperty A} (hP : IsChunk V P)
    {ι : Type k} (X : ι → A) : IsChunk V (repletePart P X) where
  fan n := (hP.fan n).map (fun F ↦ F.restrict V X)
  cofan n := (hP.cofan n).map (fun F ↦ F.restrict V X)


end

end HigherToposTheory.EnrichedChunk
