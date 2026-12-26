module

public import HigherToposTheory.Chapter5.AllShapesPrincipalRestriction
public import HigherToposTheory.Chapter5.AllShapesTargets
public import HigherToposTheory.Chapter5.CocompletionInclusionAdjoint
public import HigherToposTheory.Chapter2.NonpositiveCategoryReflection
import all HigherToposTheory.Chapter2.NonpositiveCategoryReflection
import all HigherToposTheory.Chapter5.FreeCocompletionTransitivity
import HigherToposTheory.Chapter5.FreeCocompletionIdempotent

/-!
# The all-shapes reflector in a fixed universe

In the bottom-to-top specialization of HTT Corollary 5.3.6.10, the test
targets live in the same universe as the input. They are equivalent to
complete lattice nerves, so the unit is the principal lower set of each
reachability class. This unit can identify parallel arrows.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.AllShapes

/-- The reachability reflection is a zero-category. -/
theorem zeroReflection_isZero (C : SSet.{u}) [C.Quasicategory] :
    IsNCategory 0 (zeroCategoryReflection C) := isNCategory_zero_nerve _

/-- The vertices of the Book's zero-category reflection, ordered by existence of an edge. -/
abbrev ReachabilityPoset (C : SSet.{u}) [C.Quasicategory] : Type u :=
  (zeroCategoryReflection C) _⦋0⦌

noncomputable instance (C : SSet.{u}) [C.Quasicategory] : PartialOrder (ReachabilityPoset C) :=
  (zeroReflection_isZero C).vertexPartialOrder

private noncomputable def reachabilityIso (C : SSet.{u}) [C.Quasicategory] :
    zeroCategoryReflection C ≅ nerve (ReachabilityPoset C) :=
  (zeroReflection_isZero C).exists_iso_nerve_vertexPartialOrder.choose

private noncomputable def reachabilityUnit (C : SSet.{u}) [C.Quasicategory] :
    C ⟶ nerve (ReachabilityPoset C) := zeroCategoryReflectionUnit C ≫ (reachabilityIso C).hom

/-- The fixed-universe completion, the nerve of the lattice of lower sets. -/
noncomputable abbrev lowerSetCompletion (C : SSet.{u}) [C.Quasicategory] : SSet.{u} :=
  nerve (LowerSet (ReachabilityPoset C))

instance (C : SSet.{u}) [C.Quasicategory] : (lowerSetCompletion C).Quasicategory :=
  inferInstanceAs (nerve (LowerSet (ReachabilityPoset C))).Quasicategory

/-- On the specified input this sends each vertex to the principal lower set of its class. -/
noncomputable def lowerSetUnit (C : SSet.{u}) [C.Quasicategory] : C ⟶ lowerSetCompletion C :=
  reachabilityUnit C ≫ principalNerve (ReachabilityPoset C)

/-- The class of a specified vertex in the reachability poset. -/
noncomputable def reachabilityClass (C : SSet.{u}) [C.Quasicategory] (x : C _⦋0⦌) :
    ReachabilityPoset C := (zeroCategoryReflectionUnit C).app (op ⦋0⦌) x

/-- The unit at a vertex is literally its principal lower set. -/
@[simp] theorem lowerSetUnit_vertex (C : SSet.{u}) [C.Quasicategory] (x : C _⦋0⦌) :
    nerveEquiv ((lowerSetUnit C).app (op ⦋0⦌) x) = LowerSet.Iic (reachabilityClass C x) := by
  change nerveEquiv ((principalNerve _).app (op ⦋0⦌) ((reachabilityUnit C).app _ x)) = _
  rw [principalNerve_vertex]
  exact congrArg LowerSet.Iic ((zeroReflection_isZero C).exists_iso_nerve_vertexPartialOrder.choose_spec
    ((zeroCategoryReflectionUnit C).app (op ⦋0⦌) x))

/-- The order on the specified classes is exactly existence of an original edge. -/
theorem reachabilityClass_le_iff (C : SSet.{u}) [C.Quasicategory] (x y : C _⦋0⦌) :
    reachabilityClass C x ≤ reachabilityClass C y ↔ Nonempty (Edge x y) := by
  change Nonempty (Edge ((zeroCategoryReflectionUnit C).app (op ⦋0⦌) x)
    ((zeroCategoryReflectionUnit C).app (op ⦋0⦌) y)) ↔ _
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨a⟩ ↦ ⟨a.map (zeroCategoryReflectionUnit C)⟩⟩
  let := edgePreorder C
  have h : vertexValue (zeroCategoryReflectionUnit C) x ≤ vertexValue (zeroCategoryReflectionUnit C) y :=
    leOfHom (nerve.homEquiv e)
  rw [zeroUnit_vertex, zeroUnit_vertex] at h
  exact h

/-- Each element of the reachability poset has an original representative. -/
theorem reachabilityClass_surjective (C : SSet.{u}) [C.Quasicategory] :
    Function.Surjective (reachabilityClass C) := by
  intro z
  let := edgePreorder C
  let a := vertexRepresentative C (nerveEquiv z)
  refine ⟨a, (nerveEquiv (C := ZeroVertices C)).injective ?_⟩
  exact (zeroUnit_vertex C a).trans (toAntisymmetrization_ofAntisymmetrization _ _)

/-- The lower-set completion has all colimits indexed in the input universe. -/
theorem lowerSetCompletion_admits (C : SSet.{u}) [C.Quasicategory] :
    AdmitsColimitsIndexedBy (⊤ : ObjectProperty SSet.{u}) (lowerSetCompletion C) :=
  admitsAllColimits_iff_completeLatticeNerve.2
    ⟨LowerSet (ReachabilityPoset C), inferInstance, 𝟙 _, categoricalEquivalences.id_mem _⟩

/-- For every complete lattice the unit induces an isomorphism of the actual
functor simplicial sets, with all-colimit preservation imposed at the source. -/
theorem isIso_lowerSetRestriction (C : SSet.{u}) [C.Quasicategory]
    (Q : Type u) [CompleteLattice Q] :
    IsIso ((functorsPreservingColimits (⊤ : ObjectProperty SSet.{u})
      (lowerSetCompletion C) (nerve Q)).ι ≫ (pre (lowerSetUnit C)).app (nerve Q)) := by
  have h := isIso_principalRestriction (ReachabilityPoset C) Q
  have hz := isIso_pre_of_bijective_on_products (zeroCategoryReflectionUnit C)
    (fun T ↦ zero_precomp_bijective C T (nerve Q) (isNCategory_zero_nerve Q))
  have hu : IsIso ((pre (reachabilityUnit C)).app (nerve Q)) := by
    have eq : (pre (reachabilityUnit C)).app (nerve Q) =
        (pre (reachabilityIso C).hom).app (nerve Q) ≫ (pre (zeroCategoryReflectionUnit C)).app (nerve Q) :=
      congrArg (fun f ↦ f.app (nerve Q)) (pre_map (zeroCategoryReflectionUnit C) (reachabilityIso C).hom)
    let G := internalHom (C := SSet.{u})
    let : IsIso ((pre (reachabilityIso C).hom).app (nerve Q)) :=
      inferInstanceAs (IsIso ((G.map (reachabilityIso C).hom.op).app (nerve Q)))
    rw [eq]
    infer_instance
  let j := principalNerve (ReachabilityPoset C)
  have eq : (pre (lowerSetUnit C)).app (nerve Q) =
      (pre j).app (nerve Q) ≫ (pre (reachabilityUnit C)).app (nerve Q) :=
    congrArg (fun f ↦ f.app (nerve Q)) (pre_map (reachabilityUnit C) j)
  rw [eq, ← Category.assoc]
  infer_instance

/-- The unit comparison for a general cocomplete target is a categorical
equivalence on functors and their transformations, by transport from its
complete-lattice model. -/
theorem categoricalEquivalences_lowerSetRestriction {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory]
    (hD : AdmitsColimitsIndexedBy (⊤ : ObjectProperty SSet.{u}) D) :
    categoricalEquivalences ((functorsPreservingColimits (⊤ : ObjectProperty SSet.{u})
      (lowerSetCompletion C) D).ι ≫ (pre (lowerSetUnit C)).app D) := by
  obtain ⟨Q, _, e, he⟩ := admitsAllColimits_iff_completeLatticeNerve.1 hD
  let P := lowerSetCompletion C
  let j := lowerSetUnit C
  let K : ObjectProperty SSet.{u} := ⊤
  have hex : ∃ s : (functorsPreservingColimits K P (nerve Q) : SSet.{u}) ⟶
      (functorsPreservingColimits K P D : SSet.{u}),
      s ≫ (functorsPreservingColimits K P D).ι =
        (functorsPreservingColimits K P (nerve Q)).ι ≫ (ihom P).map e ∧ categoricalEquivalences s := by
    rw [← functorsCarryingToColimits_colimitDiagramsIndexedBy,
      ← functorsCarryingToColimits_colimitDiagramsIndexedBy]
    exact categoricalEquivalences_postcomp_functorsCarryingToColimits (colimitDiagramsIndexedBy K P) he
  obtain ⟨s, hs, hse⟩ := hex
  apply categoricalEquivalences.of_precomp s _ hse
  have hnat := (pre j).naturality e
  change categoricalEquivalences (s ≫ (functorsPreservingColimits K P D).ι ≫ (pre j).app D)
  rw [← Category.assoc, hs, Category.assoc, hnat, ← Category.assoc]
  have := isIso_lowerSetRestriction C Q
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (((SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ he).functorSimplicialSet_postcomp C).categoricalEquivalences)

/-- The lower-set unit satisfies the Book's fixed-universe free-cocompletion
predicate for bottom-to-top, tested on every quasicategory with all colimits. -/
theorem isFreeCocompletion_lowerSetUnit (C : SSet.{u}) [C.Quasicategory] :
    IsFreeCocompletion (⊤ : ObjectProperty SSet.{u})
      (colimitDiagramsIndexedBy (⊥ : ObjectProperty SSet.{u}) C) (lowerSetUnit C) := by
  rw [colimitDiagramsIndexedBy_bot, IsFreeCocompletion.empty_iff]
  exact ⟨inferInstance, lowerSetCompletion_admits C, fun _ _ h ↦ categoricalEquivalences_lowerSetRestriction h⟩

open CocompletionInclusionAdjoint

/-- The completed input as an object of the Book's all-shapes category. -/
noncomputable abbrev lowerSetObject (C : SSet.{u}) [C.Quasicategory] :
    ColimitQuasicategory (⊤ : ObjectProperty SSet.{u}) :=
  ⟨⟨lowerSetCompletion C, inferInstance⟩, lowerSetCompletion_admits C⟩

/-- The specified lower-set unit induces a geometric weak equivalence on the
original enriched Kan mapping spaces of the bottom-to-top inclusion. -/
theorem lowerSetUnit_isUniversal (C : SSet.{u}) [C.Quasicategory] :
    let X : catInfinityColimitSimplicial (⊥ : ObjectProperty SSet.{u}) :=
      ⟨⟨C, inferInstance⟩, fun _ h _ ↦ False.elim h⟩
    let P := lowerSetObject C
    let J := catInfinityColimitSimplicialInclusion
      (bot_le : (⊥ : ObjectProperty SSet.{u}) ≤ ⊤)
    ∃ h : PreservesColimitsIndexedBy (⊥ : ObjectProperty SSet.{u}) (lowerSetUnit C),
      ∀ D : catInfinityColimitSimplicial (⊤ : ObjectProperty SSet.{u}),
        simplicialGeometricWeakEquivalences
          (J.map P D ≫ eHomWhiskerRight SSet.{u + 1}
            (ForgetEnrichment.homOf SSet.{u + 1}
              (colimitPreservingPoint (C := X.1) (D := P.1) (lowerSetUnit C) h :
                𝟙_ SSet.{u + 1} ⟶ (X ⟶[SSet.{u + 1}] J.obj P)))
            (ForgetEnrichment.of SSet.{u + 1} (J.obj D))) := by
  let X : catInfinityColimitSimplicial (⊥ : ObjectProperty SSet.{u}) :=
    ⟨⟨C, inferInstance⟩, fun _ h _ ↦ False.elim h⟩
  let P := lowerSetObject C
  exact simplicialGeometricWeakEquivalences_precompose_of_isFreeCocompletion bot_le X P
    (lowerSetUnit C) (isFreeCocompletion_lowerSetUnit C)

/-- The actual inclusion of all-shapes-cocomplete quasicategories and
colimit-preserving functors into the unrestricted fixed-universe category
has a left adjoint. -/
theorem exists_leftAdjoint_allShapesInclusion :
    ∃ L : catInfinityColimit (⊥ : ObjectProperty SSet.{u}) ⟶ catInfinityColimit ⊤,
      IsQuasicategoryLeftAdjoint L (catInfinityColimitInclusion
        (show (⊥ : ObjectProperty SSet.{u}) ≤ ⊤ from bot_le)) := by
  have family (C : ColimitQuasicategory (⊥ : ObjectProperty SSet.{u})) :
      ∃ (P : ColimitQuasicategory (⊤ : ObjectProperty SSet.{u})) (j : C.1.1 ⟶ P.1.1),
        IsFreeCocompletion (⊤ : ObjectProperty SSet.{u}) (colimitDiagramsIndexedBy ⊥ C.1.1) j := by
    let := C.1.2
    exact ⟨lowerSetObject C.1.1, lowerSetUnit C.1.1, isFreeCocompletion_lowerSetUnit C.1.1⟩
  obtain ⟨L, hL, _⟩ := exists_leftAdjoint_catInfinityColimitInclusion bot_le family
  exact ⟨L, hL⟩

/-- Any left adjoint to the specified inclusion takes an input, up to an
isomorphism in the target homotopy category, to its lattice of lower sets. -/
theorem leftAdjoint_allShapes_objIso {L : catInfinityColimit (⊥ : ObjectProperty SSet.{u}) ⟶
    catInfinityColimit (⊤ : ObjectProperty SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (catInfinityColimitInclusion
      (bot_le : (⊥ : ObjectProperty SSet.{u}) ≤ ⊤)))
    (C : ColimitQuasicategory (⊥ : ObjectProperty SSet.{u})) :
    letI := C.1.2
    Nonempty (HomotopyCategory.mk (L.app (op ⦋0⦌)
      ((coherentNerveVertexEquiv (catInfinityColimitSimplicial ⊥)).symm C)) ≅
      HomotopyCategory.mk ((coherentNerveVertexEquiv (catInfinityColimitSimplicial ⊤)).symm
        (lowerSetObject C.1.1))) := by
  let := C.1.2
  exact catInfinityColimitInclusion_leftAdjoint_objIso hL C (lowerSetObject C.1.1)
    (lowerSetUnit C.1.1) (isFreeCocompletion_lowerSetUnit C.1.1)

end HigherToposTheory.AllShapes
